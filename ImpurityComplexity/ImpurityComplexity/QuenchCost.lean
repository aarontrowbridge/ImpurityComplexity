import ImpurityComplexity.TheoremOneCost
import ImpurityComplexity.QuenchSectorBounds

/-!
# The number of operations for an impurity with a counter

The correlator `qsec` of an impurity with a counter and auxiliary modes is a product of matrix
exponentials on the sector. `cost_secGen` computes the generator from the entries of the impurity
Hamiltonian, of the coupling operators and of the modes; `cost_qsec` gives the correlator up to `δ`
with a number of operations polynomial in the dimension `N` of the sector, the dimension `d` of the
impurity, the number `D` of modes, the number `n` of channels, the number of steps, `g T` and
`log (1/δ)`, for all instances at once.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate Arith
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {i : Type*} [Fintype i] [DecidableEq i] {n K : ℕ} {P : Matrix i i ℂ}
variable {J : Type*} [Fintype J] [LinearOrder J] {R : ℤ → Prop} [DecidablePred R]

/-! ## Constant matrices -/

section gmat
variable {a : Type*} [Fintype a] [DecidableEq a]

lemma gmat_add {X Y : Matrix a a ℂ} (hX : GMat X) (hY : GMat Y) : GMat (X + Y) := fun p q =>
  gauss.add_mem (hX p q) (hY p q)

lemma gmat_sec {M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ} (hM : GMat M) :
    GMat (sec R M) := fun p q => hM p.1 q.1

lemma gmat_cP (hP : GMat P) : GMat (cP P K) := hP.kron .one

lemma gmat_up : GMat (up K) := fun _ _ => g_ite gauss.one_mem gauss.zero_mem

lemma gmat_ao {Q X : Matrix a a ℂ} (hQ : GMat Q) (hX : GMat X) (left o : Bool) :
    GMat (ao Q X left o) := by
  unfold ao eop
  split_ifs
  · exact hX.sl
  · exact hQ.sp.mul hX.sr
  · exact hX.sr

lemma gmat_co (re : Bool) (k : Fin 4) : co re k ∈ gauss := by
  have h := gauss.neg_mem I_mem_gauss
  have h1 := gauss.neg_mem gauss.one_mem
  have h2 := I_mem_gauss
  cases re <;> fin_cases k <;> simp [co] <;> assumption

lemma gmat_zeroK : GMat (zeroK K) := fun _ _ => g_ite gauss.one_mem gauss.zero_mem

end gmat

/-! ## Linear pieces of the generator -/

section linear
variable {a : Type*} [Fintype a] [DecidableEq a]

lemma ao_add (Q X Y : Matrix a a ℂ) (left o : Bool) :
    ao Q (X + Y) left o = ao Q X left o + ao Q Y left o := by
  unfold ao eop tw sl sr
  split_ifs <;> simp [add_kronecker, kronecker_add, transpose_add, Matrix.mul_add]

lemma ao_smul (Q X : Matrix a a ℂ) (c : ℂ) (left o : Bool) :
    ao Q (c • X) left o = c • ao Q X left o := by
  unfold ao eop tw sl sr
  split_ifs <;> simp [smul_kronecker, kronecker_smul, transpose_smul]

lemma sec_add (M M' : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) :
    sec R (M + M') = sec R M + sec R M' := rfl
lemma sec_smul (c : ℂ) (M : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) :
    sec R (c • M) = c • sec R M := rfl
lemma sec_sum {α : Type*} (s : Finset α)
    (M : α → Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) :
    sec R (∑ x ∈ s, M x) = ∑ x ∈ s, sec R (M x) := by
  ext p q; simp [sec, Matrix.sum_apply]

/-- `X ↦ sec (ext (c • ao P' (X ⊗ Z) left o) * W)`: impurity operators on the sector. -/
def aoL (R : ℤ → Prop) [DecidablePred R] (J : Type*) [Fintype J] [LinearOrder J]
    (P' : Matrix (i × Fin K) (i × Fin K) ℂ) (Z : Matrix (Fin K) (Fin K) ℂ) (c : ℂ) (left o : Bool)
    (W : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) :
    Matrix i i ℂ →ₗ[ℂ] Matrix (Sec R i J K) (Sec R i J K) ℂ where
  toFun X := sec R (ext _ (c • ao P' (X ⊗ₖ Z) left o) * W)
  map_add' X Y := by
    rw [add_kronecker, ao_add, smul_add, ext_add, Matrix.add_mul, sec_add]
  map_smul' b X := by
    rw [smul_kronecker, ao_smul, smul_comm, ext_smul, Matrix.smul_mul, sec_smul]; rfl

lemma aoL_apply (P' : Matrix (i × Fin K) (i × Fin K) ℂ) (Z : Matrix (Fin K) (Fin K) ℂ) (c : ℂ)
    (left o : Bool) (W : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ) (X : Matrix i i ℂ) :
    aoL R J P' Z c left o W X = sec R (ext _ (c • ao P' (X ⊗ₖ Z) left o) * W) := rfl

lemma gmat_aoL {P' : Matrix (i × Fin K) (i × Fin K) ℂ} {Z : Matrix (Fin K) (Fin K) ℂ} {c : ℂ}
    {W : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ} (hP : GMat P') (hZ : GMat Z)
    (hc : c ∈ gauss) (hW : GMat W) (left o : Bool) (p q : i) :
    GMat (aoL R J P' Z c left o W (Matrix.single p q 1)) :=
  gmat_sec (((gmat_ao hP ((GMat.single p q).kron hZ) left o).smul hc).ext.mul hW)

/-- The external operator on the sector. -/
lemma secAct_eq (A : Matrix i i ℂ) (left o : Bool) :
    secAct R J P K A left o = aoL R J (cP P K) 1 1 left o 1 A := by
  rw [aoL_apply, one_smul, Matrix.mul_one]; rfl

/-- The impurity part of the generator on the sector. -/
noncomputable def hL (P : Matrix i i ℂ) : Matrix i i ℂ →ₗ[ℂ] Matrix (Sec R i J K) (Sec R i J K) ℂ :=
  aoL R J (cP P K) 1 (-Complex.I) true false 1 + aoL R J (cP P K) 1 Complex.I false false 1

lemma hL_apply (h : Matrix i i ℂ) :
    hL (R := R) (J := J) (K := K) P h = sec R (ext _ (lgen true (h ⊗ₖ 1))) := by
  rw [hL, LinearMap.add_apply, aoL_apply, aoL_apply, Matrix.mul_one, Matrix.mul_one, ← sec_add,
    ← ext_add, ← lgen_ao]

/-- The matrix of a coupling with the counter. -/
def upZ (K : ℕ) (k : Fin 4) : Matrix (Fin K) (Fin K) ℂ := if dag k then (up K)ᴴ else up K

/-- The impurity operator of a coupling. -/
def opY (O : Fin n → Matrix i i ℂ) (q : Fin 4 × Fin n) : Matrix i i ℂ :=
  if dag q.1 then (O q.2)ᴴ else O q.2

lemma opk_up (O : Fin n → Matrix i i ℂ) (q : Fin 4 × Fin n) :
    opk (fun c => O c ⊗ₖ up K) q = opY O q ⊗ₖ upZ K q.1 := by
  unfold opk opY upZ
  split_ifs
  · rw [conjTranspose_kronecker]
  · rfl

lemma gmat_upZ (k : Fin 4) : GMat (upZ K k) := by
  unfold upZ; split_ifs
  · exact gmat_up.H
  · exact gmat_up

/-- The coupling `c` with the mode `k` annihilated (`cr = false`) or created. -/
noncomputable def cplL (R : ℤ → Prop) [DecidablePred R] (J : Type*) [Fintype J] [LinearOrder J]
    (P : Matrix i i ℂ) (K : ℕ) (cr : Bool) (c : Fin (4 * n)) (k : Lex (J ⊕ J)) :
    Matrix i i ℂ →ₗ[ℂ] Matrix (Sec R i J K) (Sec R i J K) ℂ :=
  aoL R J (cP P K) (upZ K (dec c).1) (co true (dec c).1) (lft (dec c).1) true
    (if cr then efd (sp (cP P K)) k else ef (sp (cP P K)) k)

/-- **The generator on the sector**, as a combination of constant matrices. -/
lemma secGen_eq (G' : Fam J n) (h : Matrix i i ℂ) (O : Fin n → Matrix i i ℂ) (on : Bool) :
    secGen R G' P K h O on = hL P h +
      (∑ k, z0 G' on k • sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k) +
        (∑ p : Fin (4 * n) × Lex (J ⊕ J), G'.fv (Fam.ty (dec p.1).1) (dec p.1).2 1 0 0 p.2 •
            cplL R J P K false p.1 p.2 (opY O (dec p.1)) +
          ∑ p : Fin (4 * n) × Lex (J ⊕ J), y0 G' (dec p.1).1 (dec p.1).2 p.2 •
            cplL R J P K true p.1 p.2 (opY O (dec p.1)))) := by
  have e : ∀ (c : Fin (4 * n)) (W : Matrix (QIx (i × Fin K) J) (QIx (i × Fin K) J) ℂ),
      sec R (ext (Lex (J ⊕ J)) (co true (dec c).1 • ao (cP P K) (opk (fun c => O c ⊗ₖ up K) (dec c))
        (lft (dec c).1) true) * W) =
        aoL R J (cP P K) (upZ K (dec c).1) (co true (dec c).1) (lft (dec c).1) true W
          (opY O (dec c)) := fun c W => by rw [aoL_apply, opk_up]
  rw [secGen, qauxGen, sec_add, sec_add, hL_apply, sec_sum, sec_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_add, sec_add, Finset.mul_sum, Finset.mul_sum, sec_sum, sec_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    rw [Matrix.mul_smul, sec_smul, e] <;> rfl

end linear

/-! ## Costs of combinations -/

section combos
variable {Ω : Type*} {S : Set (Ω → ℂ)} {κ ι : Type*} [Fintype κ] [Fintype ι] {k k' : ℕ}

/-- `∑ x_a φ_a(Y_a)` with linear maps `φ_a` of constant coefficients and computed `x_a`, `Y_a`. -/
lemma cost_bilin {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m] {x : α → Ω → ℂ}
    (hx : ∀ a, Computes S {x a} k) {Y : α → Ω → Matrix m m ℂ}
    (hY : ∀ a p q, Computes S {fun ω => Y a ω p q} k') (φ : α → Matrix m m ℂ →ₗ[ℂ] Matrix κ ι ℂ)
    (hφ : ∀ a p q, GMat (φ a (Matrix.single p q 1))) :
    Computes S (mEnt fun ω => ∑ a, x a ω • φ a (Y a ω))
      (Fintype.card α * (Fintype.card m * Fintype.card m) * (k + (k' + 1)) + Fintype.card κ *
        Fintype.card ι * (3 * (Fintype.card α * (Fintype.card m * Fintype.card m)) + 1)) := by
  have e : ∀ ω, ∑ a, x a ω • φ a (Y a ω) = ∑ r : α × (m × m),
      (x r.1 ω * Y r.1 ω r.2.1 r.2.2) • φ r.1 (Matrix.single r.2.1 r.2.2 1) := by
    intro ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y a ω)]
    rw [map_sum, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : Matrix.single p q (Y a ω p q) = Y a ω p q • Matrix.single p q (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e1, map_smul, smul_smul]
  have := cost_lincomb (S := S) (x := fun r : α × (m × m) => fun ω => x r.1 ω * Y r.1 ω r.2.1 r.2.2)
    (fun r => (hx r.1).mul (hY r.1 r.2.1 r.2.2)) (R := fun r => φ r.1 (Matrix.single r.2.1 r.2.2 1))
    fun r => hφ r.1 r.2.1 r.2.2
  rw [Fintype.card_prod, Fintype.card_prod] at this
  rw [funext e]
  exact this

end combos

/-! ## The generator from the input numbers -/

section gen
variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The numbers of a family of modes. -/
def famEnt (G' : Ω → Fam J n) : Set (Ω → ℂ) :=
  Set.range (fun j ω => (G' ω).w j) ∪ (Set.range (fun p : Fin n × J => fun ω => (G' ω).a p.1 p.2) ∪
    Set.range fun p : Fin n × J => fun ω => (G' ω).b p.1 p.2)

variable {G' : Ω → Fam J n} (hG : famEnt G' ⊆ S)
include hG

lemma w_mem (j : J) : (fun ω => (G' ω).w j) ∈ S := hG (.inl ⟨j, rfl⟩)
lemma a_mem (c : Fin n) (j : J) : (fun ω => (G' ω).a c j) ∈ S := hG (.inr (.inl ⟨(c, j), rfl⟩))
lemma b_mem (c : Fin n) (j : J) : (fun ω => (G' ω).b c j) ∈ S := hG (.inr (.inr ⟨(c, j), rfl⟩))

lemma cost_z0 (on : Bool) (k : Lex (J ⊕ J)) : Computes S {fun ω => z0 (G' ω) on k} 3 := by
  cases on
  · simpa [z0] using (cost_zero (S := S)).le (by norm_num)
  · rcases hk : ofLex k with j | j
    · refine ((cost_gauss (S := S) (gauss.neg_mem I_mem_gauss)).mul
        (Computes.of_subset (sub_single.mpr (w_mem hG j)) 0)).mono subset_rfl
          (Set.singleton_subset_singleton.mpr (funext fun ω => ?_)) (by norm_num)
      simp [z0, Fam.z, hk]
    · refine ((cost_gauss (S := S) (gauss.neg_mem I_mem_gauss)).mul
        (Computes.of_subset (sub_single.mpr (w_mem hG j)) 0)).star.mono subset_rfl
          (Set.singleton_subset_singleton.mpr (funext fun ω => ?_)) (by norm_num)
      simp [z0, Fam.z, hk]

lemma cost_fv (t : Bool) (c : Fin n) (k : Lex (J ⊕ J)) :
    Computes S {fun ω => (G' ω).fv t c 1 0 0 k} 1 := by
  rcases hk : ofLex k with j | j <;> cases t
  · simpa [Fam.fv, hk] using (cost_zero (S := S))
  · simpa [Fam.fv, hk] using (Computes.of_subset (sub_single.mpr (a_mem hG c j)) 1)
  · simpa [Fam.fv, hk] using (Computes.of_subset (sub_single.mpr (a_mem hG c j)) 0).star
  · simpa [Fam.fv, hk] using (cost_zero (S := S))

lemma cost_y0 (q : Fin 4) (c : Fin n) (k : Lex (J ⊕ J)) :
    Computes S {fun ω => y0 (G' ω) q c k} 3 := by
  have z : Computes S {fun _ : Ω => (0 : ℂ)} 3 := cost_zero.le (by norm_num)
  rcases hk : ofLex k with j | j <;> fin_cases q
  · simpa [y0, hk] using z
  · simpa [y0, hk] using (Computes.of_subset (sub_single.mpr (b_mem hG c j)) 3)
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using (Computes.of_subset (sub_single.mpr (b_mem hG c j)) 0).star.neg
  · simpa [y0, hk] using z

omit hG in
lemma cost_opY {O : Ω → Fin n → Matrix i i ℂ} (hO : ∀ c, mEnt (fun ω => O ω c) ⊆ S)
    (q : Fin 4 × Fin n) (p r : i) : Computes S {fun ω => opY (O ω) q p r} 1 := by
  unfold opY
  cases dag q.1
  · simpa using Computes.of_subset (sub_single.mpr (mEnt_sub.mp (hO q.2) p r)) 1
  · simpa using (Computes.of_subset (sub_single.mpr (mEnt_sub.mp (hO q.2) r p)) 0).star

omit hG in
lemma gmat_cplL (hP : GMat P) (cr : Bool) (c : Fin (4 * n)) (k : Lex (J ⊕ J)) (p q : i) :
    GMat (cplL R J P K cr c k (Matrix.single p q 1)) := by
  refine gmat_aoL (gmat_cP hP) (gmat_upZ _) (gmat_co _ _) ?_ _ _ p q
  split_ifs
  · exact (gmat_cP hP).sp.efd k
  · exact (gmat_cP hP).sp.ef k

/-- Operations for the entries of the generator on a sector of dimension `N`. -/
def genCost (N d D n : ℕ) : ℕ :=
  N * N * (3 * (d * d) + 1) + (2 * D * 3 + N * N * (3 * (2 * D) + 1) +
    ((4 * n * (2 * D) * (d * d) * (1 + (1 + 1)) + N * N * (3 * (4 * n * (2 * D) * (d * d)) + 1) +
      (4 * n * (2 * D) * (d * d) * (3 + (1 + 1)) + N * N * (3 * (4 * n * (2 * D) * (d * d)) + 1) +
        N * N)) + N * N) + N * N)

/-- **Cost of the generator** on the sector. -/
theorem cost_secGen (hP : GMat P) (on : Bool) {h : Ω → Matrix i i ℂ} {O : Ω → Fin n → Matrix i i ℂ}
    (hh : mEnt h ⊆ S) (hO : ∀ c, mEnt (fun ω => O ω c) ⊆ S) :
    Computes S (mEnt fun ω => secGen R (G' ω) P K (h ω) (O ω) on)
      (genCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n) := by
  have c1 := cost_linear (S := S) (hL (R := R) (J := J) (K := K) P) (fun p q => by
    rw [hL, LinearMap.add_apply]
    exact gmat_add (gmat_aoL (gmat_cP hP) .one (gauss.neg_mem I_mem_gauss) .one _ _ p q)
      (gmat_aoL (gmat_cP hP) .one I_mem_gauss .one _ _ p q)) hh
  have c2 := cost_lincomb (S := S) (cost_z0 hG on) (R := fun k : Lex (J ⊕ J) =>
    sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k))
    fun k => gmat_sec (((gmat_cP hP).sp.efd k).mul ((gmat_cP hP).sp.ef k))
  have c3 := cost_bilin (S := S) (κ := Sec R i J K) (ι := Sec R i J K)
    (fun p : Fin (4 * n) × Lex (J ⊕ J) => cost_fv hG (Fam.ty (dec p.1).1) (dec p.1).2 p.2)
    (Y := fun p ω => opY (O ω) (dec p.1)) (fun p => cost_opY hO (dec p.1))
    (fun p => cplL R J P K false p.1 p.2) fun p => gmat_cplL hP false p.1 p.2
  have c4 := cost_bilin (S := S) (κ := Sec R i J K) (ι := Sec R i J K)
    (fun p : Fin (4 * n) × Lex (J ⊕ J) => cost_y0 hG (dec p.1).1 (dec p.1).2 p.2)
    (Y := fun p ω => opY (O ω) (dec p.1)) (fun p => cost_opY hO (dec p.1))
    (fun p => cplL R J P K true p.1 p.2) fun p => gmat_cplL hP true p.1 p.2
  have hD : Fintype.card (Lex (J ⊕ J)) = 2 * Fintype.card J := by
    rw [Fintype.card_lex, Fintype.card_sum]; ring
  have hα : Fintype.card (Fin (4 * n) × Lex (J ⊕ J)) = 4 * n * (2 * Fintype.card J) := by
    rw [Fintype.card_prod, Fintype.card_fin, hD]
  rw [hD] at c2
  rw [hα] at c3 c4
  have := cost_madd c1 (cost_madd c2 (cost_madd c3 c4))
  simp only [← secGen_eq] at this
  unfold genCost
  convert this using 2

end gen

/-! ## The correlator -/

section corr
variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- Whether the bath evolves, and side and parity of the operator, are the same for all instances. -/
def QKind (s : Ω → QStep P n) : Prop :=
  ∃ on left o : Bool, ∀ ω, (s ω).on = on ∧ (s ω).left = left ∧ (s ω).o = o

/-- The input numbers of a step: time, entries of the Hamiltonian, the operator and the couplings. -/
def qIn (s : Ω → QStep P n) : Set (Ω → ℂ) :=
  {fun ω => ((s ω).t : ℂ)} ∪ (mEnt (fun ω => (s ω).h) ∪ (mEnt (fun ω => (s ω).A) ∪
    ⋃ c, mEnt fun ω => (s ω).O c))

/-- A step on the sector. -/
noncomputable def qStage (R : ℤ → Prop) [DecidablePred R] (J : Type*) [Fintype J] [LinearOrder J]
    (K : ℕ) (G' : Ω → Fam J n) (s : Ω → QStep P n) : Stage Ω (Sec R i J K) where
  t ω := (s ω).t
  G ω := secGen R (G' ω) P K (s ω).h (s ω).O (s ω).on
  X ω := secAct R J P K (s ω).A (s ω).left (s ω).o

/-- Operations for the entries of a stage. -/
def stCost (N d D n : ℕ) : ℕ := 1 + (genCost N d D n + N * N * (3 * (d * d) + 1))

lemma stCost_le (N d D n : ℕ) :
    stCost N d D n ≤ 150 * ((N + 1) ^ 2 * ((d * d + 1) * (D + 1) * (n + 1))) := by
  set q := (d * d + 1) * (D + 1) * (n + 1) with hq
  set M := (N + 1) ^ 2 * q with hM
  have q0 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q1 : d * d ≤ 1 * q := by rw [one_mul, hq]; nlinarith [Nat.zero_le (d * d * (D + n + D * n))]
  have q2 : 2 * D ≤ 2 * q := by rw [hq]; nlinarith [Nat.zero_le (d * d), Nat.zero_le (D * n)]
  have q3 : 4 * n * (2 * D) * (d * d) ≤ 8 * q := by
    rw [hq]; nlinarith [Nat.zero_le (d * d), Nat.zero_le (D * n), Nat.zero_le (d * d * D * n)]
  have hN : N * N ≤ (N + 1) ^ 2 := by nlinarith
  have m1 : q ≤ M := Nat.le_mul_of_pos_left q (by positivity)
  have m2 : N * N ≤ M := hN.trans (Nat.le_mul_of_pos_right _ q0)
  have h4 : ∀ {a b : ℕ}, a ≤ b * q → N * N * (3 * a + 1) ≤ (3 * b + 1) * M := by
    intro a b h
    calc N * N * (3 * a + 1) ≤ (N + 1) ^ 2 * (3 * (b * q) + 1 * q) := by gcongr; omega
      _ = _ := by rw [hM]; ring
  have a1 := h4 q1
  have a2 := h4 q2
  have a3 := h4 q3
  unfold stCost genCost
  omega

lemma cost_qStage (hP : GMat P) {G' : Ω → Fam J n} (hG : famEnt G' ⊆ S) {s : Ω → QStep P n}
    (hs : qIn s ⊆ S) (hk : QKind s) : Computes S (qStage R J K G' s).ent
      (stCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n) := by
  obtain ⟨on, left, o, hk⟩ := hk
  have h1 : (fun ω => ((s ω).t : ℂ)) ∈ S := hs (.inl rfl)
  have h2 : mEnt (fun ω => (s ω).h) ⊆ S := fun x hx => hs (.inr (.inl hx))
  have h3 : mEnt (fun ω => (s ω).A) ⊆ S := fun x hx => hs (.inr (.inr (.inl hx)))
  have h4 : ∀ c, mEnt (fun ω => (s ω).O c) ⊆ S := fun c x hx =>
    hs (.inr (.inr (.inr (Set.mem_iUnion.mpr ⟨c, hx⟩))))
  have a1 := cost_secGen (R := R) (K := K) hG hP on h2 h4
  have a2 := cost_linear (S := S) (aoL R J (cP P K) 1 1 left o 1)
    (fun p q => gmat_aoL (gmat_cP hP) .one gauss.one_mem .one left o p q) h3
  have eG : (qStage R J K G' s).G = fun ω => secGen R (G' ω) P K (s ω).h (s ω).O on := by
    funext ω
    show secGen R (G' ω) P K (s ω).h (s ω).O (s ω).on = _
    rw [(hk ω).1]
  have eX : (qStage R J K G' s).X = fun ω => aoL R J (cP P K) 1 1 left o 1 (s ω).A := by
    funext ω
    show secAct R J P K (s ω).A (s ω).left (s ω).o = _
    rw [secAct_eq, (hk ω).2.1, (hk ω).2.2]
  rw [Stage.ent, eG, eX]
  exact ((Computes.of_subset (sub_single.mpr h1) 1).union (a1.union a2)).le (by unfold stCost; omega)

lemma qsec_evo (G' : Ω → Fam J n) (σ : Ω → Matrix (i × Fin K) (i × Fin K) ℂ)
    (l : List (Ω → QStep P n)) (ω : Ω) : qsec R (G' ω) (σ ω) (l.map fun s => s ω) =
      secVac R J 1 ⬝ᵥ (evo (l.map (qStage R J K G')) ω *ᵥ secVac R J (σ ω)) := by
  rw [qsec, fn_apply]
  congr 2
  rw [secProd, evo, List.foldr_map, List.foldr_map]
  rfl

lemma cost_vac1 : Computes S (vEnt fun _ : Ω => secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ))
    (Fintype.card (Sec R i J K)) := by
  have := Computes.range (S := S) fun a : Sec R i J K =>
    cost_gauss (z := secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ) a)
      (g_ite (GMat.one _ _) gauss.zero_mem)
  rwa [mul_one] at this

lemma cost_vacσ {Z : Matrix (Fin K) (Fin K) ℂ} (hZ : GMat Z) {σ : Ω → Matrix i i ℂ} (hσ : mEnt σ ⊆ S) :
    Computes S (vEnt fun ω => secVac R J (σ ω ⊗ₖ Z)) (2 * Fintype.card (Sec R i J K)) := by
  have := Computes.range (S := S) (k := 2) (f := fun a ω => secVac R J (σ ω ⊗ₖ Z) a)
    fun a : Sec R i J K => by
    by_cases ha : a.1.2 = ∅
    · have e : (fun ω => secVac R J (σ ω ⊗ₖ Z) a) =
          fun ω => σ ω a.1.1.1.1 a.1.1.2.1 * Z a.1.1.1.2 a.1.1.2.2 := by
        funext ω; simp [secVac, vac, vc, ha]
      rw [e]
      exact (Computes.of_subset (sub_single.mpr (mEnt_sub.mp hσ _ _)) 0).mul (cost_gauss (hZ _ _))
    · have e : (fun ω => secVac R J (σ ω ⊗ₖ Z) a) = fun _ => 0 := by
        funext ω; simp [secVac, vac, ha]
      rw [e]
      exact cost_zero.le (by norm_num)
  rwa [mul_comm] at this

lemma norm_vac1 : ‖secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
  unfold secVac vac vc
  split_ifs
  · exact Folds.norm_one_apply _ _
  · simp

lemma norm_vacσ {Z : Matrix (Fin K) (Fin K) ℂ} (hZ : ∀ a b, ‖Z a b‖ ≤ 1) {σ : Matrix i i ℂ} {V : ℝ}
    (hV : 0 ≤ V) (hσ : ∀ p q, ‖σ p q‖ ≤ V) : ‖secVac R J (σ ⊗ₖ Z)‖ ≤ V := by
  refine (pi_norm_le_iff_of_nonneg hV).mpr fun a => ?_
  unfold secVac vac vc
  split_ifs
  · show ‖σ _ _ * Z _ _‖ ≤ V
    rw [norm_mul]
    exact (mul_le_mul (hσ _ _) (hZ _ _) (norm_nonneg _) hV).trans (mul_one V).le
  · simpa using hV

/-- The bound of `cost_qsec`: `N` the dimension of the sector, `d` of the impurity, `D` modes of each
    type, `n` channels, `J` steps. -/
noncomputable def qsecCost (N d D n J : ℕ) (g T V δ : ℝ) : ℝ :=
  (J + 1) * (N + 1) ^ 2 * (150 * ((d * d + 1) * (D + 1) * (n + 1)) +
    4 * (g * T + 2) * (order N J g T 1 V δ + 3))

/-- **Cost of the correlator of an impurity with a counter.** Let the steps have the same kinds for all
    instances, generators of norm at most `g` on the sector, operators of norm at most one, total time
    at most `T`, and let the initial state have entries of modulus at most `V`. One program computes the
    correlators up to `δ` from the numbers of the modes, the entries of `σ` and the data of the steps in
    at most `qsecCost` operations. -/
theorem cost_qsec (hP : Par P) (hPg : GMat P) {Z : Matrix (Fin K) (Fin K) ℂ} (hZ : GMat Z)
    (hZ1 : ∀ a b, ‖Z a b‖ ≤ 1) {G' : Ω → Fam J n} (hG : famEnt G' ⊆ S) {σ : Ω → Matrix i i ℂ}
    (hσ : mEnt σ ⊆ S) {l : List (Ω → QStep P n)} (hl : ∀ s ∈ l, qIn s ⊆ S ∧ QKind s)
    {g T V δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hV : 1 ≤ V) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ∀ s ∈ l, ‖secGen R (G' ω) P K (s ω).h (s ω).O (s ω).on‖ ≤ g ∧ ‖(s ω).A‖ ≤ 1)
    (h2 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T) (h3 : ∀ ω p q, ‖σ ω p q‖ ≤ V) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ qsecCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n l.length
        g T V δ ∧
      ∀ ω, ‖z ω - qsec R (G' ω) (σ ω ⊗ₖ Z) (l.map fun s => s ω)‖ ≤ δ := by
  set N := Fintype.card (Sec R i J K) with hNdef
  set qR : ℝ := ((Fintype.card i : ℝ) * Fintype.card i + 1) * (Fintype.card J + 1) * (n + 1) with hqR
  have hq : (1 : ℝ) ≤ qR := by
    have := (Fintype.card i).cast_nonneg (α := ℝ)
    have := (Fintype.card J).cast_nonneg (α := ℝ)
    have := n.cast_nonneg (α := ℝ)
    rw [hqR]
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_ <;> nlinarith
  have ho : 0 ≤ order N l.length g T 1 V δ := by
    have a1 := Real.log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith [N.cast_nonneg (α := ℝ)])
    have a2 := Real.log_nonneg hV
    have a3 := Real.log_nonneg (show (1 : ℝ) ≤ 1 / δ by rw [le_div_iff₀ hδ]; linarith)
    have a4 : 0 ≤ g * T := mul_nonneg hg hT
    unfold order; rw [Real.log_one]; positivity
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [N.cast_nonneg (α := ℝ)])
  have hgT : 0 ≤ g * T := mul_nonneg hg hT
  rcases isEmpty_or_nonempty (Sec R i J K) with hE | hE
  · refine ⟨fun _ => 0, 1, cost_zero, ?_, fun ω => ?_⟩
    · unfold qsecCost
      have : (1 : ℝ) ≤ (l.length + 1) * (N + 1) ^ 2 := one_le_mul_of_one_le_of_one_le
        (by linarith [(l.length).cast_nonneg (α := ℝ)]) hN1
      push_cast
      refine one_le_mul_of_one_le_of_one_le this ?_
      have : 0 ≤ 4 * (g * T + 2) * (order N l.length g T 1 V δ + 3) := by positivity
      rw [← hqR]; linarith
    · rw [qsec_evo (J := J) (K := K) G' (fun ω => σ ω ⊗ₖ Z)]
      simpa [dotProduct] using hδ.le
  obtain ⟨z, k₀, c0, n0, e0⟩ := evolution_cost (l.map (qStage R J K G'))
    (fun _ => secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ)) (fun ω => secVac R J (σ ω ⊗ₖ Z))
    (x := 1) (V := V) hg le_rfl hT hV hδ hδ1 (by
      intro ω s hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(s' ω).t_nonneg, (h1 ω s' hs').1,
        norm_secAct_le R J K hP (h1 ω s' hs').2 (s' ω).left (s' ω).o⟩) (by
      intro ω
      rw [List.map_map]; exact h2 ω) (fun ω =>
        (mul_le_mul norm_vac1 (norm_vacσ hZ1 (by linarith) (h3 ω)) (norm_nonneg _)
          zero_le_one).trans (one_mul V).le)
  have cs := Computes.list (S := S) (T := fun s => Stage.ent s) (k := stCost N (Fintype.card i)
    (Fintype.card J) n) (l.map (qStage R J K G')) (by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact cost_qStage hPg hG (hl s' hs').1 (hl s' hs').2)
  rw [List.length_map] at cs n0
  rw [← hNdef] at n0
  refine ⟨z, l.length * stCost N (Fintype.card i) (Fintype.card J) n + ((N + 2 * N) + k₀), ?_, ?_,
    fun ω => ?_⟩
  · refine cs.bind fun S₁ s1 g1 => (cost_vac1.union (cost_vacσ hZ (hσ.trans s1))).bind
      fun S₂ s2 g2 => c0.mono (Set.union_subset g2 (g1.trans s2)) subset_rfl le_rfl
  · have b1 := stCost_le N (Fintype.card i) (Fintype.card J) n
    have b2 : ((l.length * stCost N (Fintype.card i) (Fintype.card J) n : ℕ) : ℝ) ≤
        l.length * (150 * (((N : ℝ) + 1) ^ 2 * qR)) := by
      have : (l.length * stCost N (Fintype.card i) (Fintype.card J) n : ℕ) ≤
          l.length * (150 * ((N + 1) ^ 2 * ((Fintype.card i * Fintype.card i + 1) *
            (Fintype.card J + 1) * (n + 1)))) := Nat.mul_le_mul_left _ b1
      rw [hqR]; exact_mod_cast this
    have b3 : (N : ℝ) + 2 * N ≤ 150 * (((N : ℝ) + 1) ^ 2 * qR) := by
      have : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 * qR := le_mul_of_one_le_right (by positivity) hq
      nlinarith
    unfold qsecCost
    rw [← hqR]
    push_cast at b2 ⊢
    linarith
  · rw [qsec_evo (J := J) (K := K) G' (fun ω => σ ω ⊗ₖ Z)]
    exact e0 ω

end corr

end ImpurityComplexity.Quench
