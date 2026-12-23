import ImpurityComplexity.JiangFamilyBasis
import ImpurityComplexity.JiangFamilyBright

/-!
# The bright Hamiltonian of a family of models

The bright Hamiltonian of the computed dark form is a combination of at most
`4^m + 2 m L + 4 L² + 1` constant matrices with entries in `ℚ + iℚ`, with coefficients from the
impurity Hamiltonian, the bath matrix and the hybridization (`brightH_lin`); its block on a set of
`d` basis states therefore takes `O(d² (4^m + m L + L²))` steps (`LinC.cost`). Its norm is at most
`‖H_imp‖ + v + (L + L²) J + 2 m ω` (`norm_brightH_le`), and the dark one-particle matrix has norm at
most `L² J` (`norm_hDark_le`).
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix

variable {Ω : Type*} {S : Set (Ω → ℂ)} {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ]
  {N N' c c' : ℕ} {X Y : Ω → Matrix ν ν ℂ}

/-- `X` is a combination of at most `N` constant matrices with entries in `ℚ + iℚ`, with
    coefficients computed from `S` in at most `c` steps each. -/
def LinC (S : Set (Ω → ℂ)) (X : Ω → Matrix ν ν ℂ) (N c : ℕ) : Prop :=
  ∃ n ≤ N, ∃ (x : Fin n → Ω → ℂ) (G : Fin n → Matrix ν ν ℂ), (∀ a, Computes S {x a} c) ∧
    (∀ a, GMat (G a)) ∧ ∀ ω, X ω = ∑ a, x a ω • G a

namespace LinC

lemma mono (h : LinC S X N c) (hN : N ≤ N') (hc : c ≤ c') : LinC S X N' c' := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  exact ⟨n, hn.trans hN, x, G, fun a => (h1 a).le hc, h2, h3⟩

lemma single {x : Ω → ℂ} (hx : Computes S {x} c) {G : Matrix ν ν ℂ} (hG : GMat G) :
    LinC S (fun ω => x ω • G) 1 c :=
  ⟨1, le_rfl, fun _ => x, fun _ => G, fun _ => hx, fun _ => hG, fun ω => by simp⟩

lemma zero : LinC S (fun _ => (0 : Matrix ν ν ℂ)) 0 c :=
  ⟨0, le_rfl, fun _ => 0, fun _ => 0, fun a => a.elim0, fun a => a.elim0, fun ω => by simp⟩

lemma add (h : LinC S X N c) (h' : LinC S Y N' c) : LinC S (fun ω => X ω + Y ω) (N + N') c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  obtain ⟨n', hn', x', G', h1', h2', h3'⟩ := h'
  refine ⟨n + n', by omega, Fin.append x x', Fin.append G G', fun a => ?_, fun a => ?_, fun ω => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact h2' i
  · show X ω + Y ω = _
    rw [h3, h3', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma sum {α : Type*} (s : Finset α) {X : α → Ω → Matrix ν ν ℂ} (h : ∀ i ∈ s, LinC S (X i) N c) :
    LinC S (fun ω => ∑ i ∈ s, X i ω) (s.card * N) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (S := S) (c := c)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by rw [Nat.succ_mul]; omega) le_rfl

lemma mulL (h : LinC S X N c) {M : Matrix ν ν ℂ} (hM : GMat M) :
    LinC S (fun ω => M * X ω) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => M * G a, h1, fun a => gmat_mul hM (h2 a), fun ω => ?_⟩
  show M * X ω = _
  rw [h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Matrix.mul_smul _ _ _

lemma mulR (h : LinC S X N c) {M : Matrix ν ν ℂ} (hM : GMat M) :
    LinC S (fun ω => X ω * M) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => G a * M, h1, fun a => gmat_mul (h2 a) hM, fun ω => ?_⟩
  show X ω * M = _
  rw [h3, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Matrix.smul_mul _ _ _

lemma conj (h : LinC S X N c) : LinC S (fun ω => (X ω)ᴴ) N (c + 1) := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, fun a ω => star (x a ω), fun a => (G a)ᴴ, fun a => (h1 a).star,
    fun a => gmat_conjTranspose (h2 a), fun ω => ?_⟩
  show (X ω)ᴴ = _
  rw [h3, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => conjTranspose_smul _ _

lemma neg (h : LinC S X N c) : LinC S (fun ω => -X ω) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => -G a, h1, fun a i j => gauss.neg_mem (h2 a i j), fun ω => ?_⟩
  show -X ω = _
  rw [h3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (smul_neg _ _).symm

/-- **Cost of a block** of a combination of constant matrices. -/
lemma cost (h : LinC S X N c) (f : κ → ν) : Computes S (mEnt fun ω => (X ω).submatrix f f)
    (N * c + Fintype.card κ * Fintype.card κ * (3 * N + 1)) := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  have := cost_lincomb (S := S) h1 (R := fun a => (G a).submatrix f f) fun a i j => h2 a _ _
  rw [Fintype.card_fin] at this
  have e : (fun ω => (X ω).submatrix f f) = fun ω => ∑ a, x a ω • (G a).submatrix f f := by
    funext ω; ext i j; rw [h3]; simp [Matrix.sum_apply]
  rw [e]
  exact this.le (by gcongr)

end LinC

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange Quench
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ}

lemma mul_le_one_of {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul hx hy hy0 zero_le_one).trans (one_mul 1).le

/-! ## Constant matrices of the bright Fock space -/

section Const

variable {a : ℕ}

lemma gmat_imp' {X : IOp m} (hX : GMat X) : GMat (imp X : Op m a) :=
  Arith.gmat_kron hX Arith.gmat_one

lemma gmat_d (α : Fin m) : GMat (d α : Op m a) := gmat_imp' (Arith.gmat_jw α)

lemma gmat_cs (s : Fin a → Bool) (k : Fin a) : GMat (cs (m := m) s k) := by
  refine Arith.gmat_kron Arith.gmat_parity ?_
  split_ifs
  exacts [Arith.gmat_jw k, Arith.gmat_conjTranspose (Arith.gmat_jw k)]

lemma gmat_pb : GMat (pb m a) := Arith.gmat_kron Arith.gmat_parity Arith.gmat_parity

end Const

/-! ## The labels of a type -/

namespace KType

variable (τ : KType m L)

/-- The sign classes of the bright modes. -/
def sb (j : Fin τ.a) : Bool := (τ.band (lo τ.le j)).1

/-- The sign classes of the dark modes. -/
def sd (j : Fin (L - τ.a)) : Bool := (τ.band (hi τ.a j)).1

/-- The Krylov depth of a mode as a number. -/
def dp (k : Fin L) : ℕ := (τ.dep k).getD 0

/-- The bright modes of depth zero. -/
def sh : Finset (Fin τ.a) := Finset.univ.filter fun j => τ.dp (lo τ.le j) = 0

/-- The residual modes. -/
abbrev Res := {k : Fin L // 1 ≤ τ.dp k}

lemma lt_of_res (i : τ.Res) : (i.1 : ℕ) < τ.a := by
  by_contra h
  have h1 := (τ.dark i.1).mpr (not_lt.mp h)
  have h2 := i.2
  rw [dp, dep, h1] at h2
  simp at h2

/-- A residual mode as a bright mode. -/
def rb' (i : τ.Res) : Fin τ.a := ⟨i.1, τ.lt_of_res i⟩

end KType

/-! ## The bright Hamiltonian as a combination of constant matrices -/

section Lin

variable {Ω : Type*} {S : Set (Ω → ℂ)} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ)
  (τ : DType m L) (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (hfr : ∀ ω, 0 < fr ω) {J : Ω → ℝ}
  (hJ0 : ∀ ω, 0 ≤ J ω) (hJ : ∀ ω p, |(D ω).ε p| ≤ J ω) (hH : ∀ ω, (D ω).Himp.IsHermitian)
  (hpar : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))

/-- The number of terms of the bright Hamiltonian. -/
def linN (m L : ℕ) : ℕ := 4 ^ m + 2 * m * L + 4 * L * L + 1

/-- The bright Hamiltonian of the computed dark form. -/
noncomputable def brightH (ω : Ω) : Op m τ.a :=
  ((τ.form (hτ ω)).depthModel (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).H

lemma imp_lin (hS : modelIn D A B ⊆ S) :
    LinC S (fun ω => (imp (D ω).Himp : Op m τ.a)) (4 ^ m) 0 := by
  have h := LinC.sum (S := S) (N := 1) (c := 0)
    (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m)))
    (X := fun x ω => (D ω).Himp x.1 x.2 • (imp (Matrix.single x.1 x.2 (1 : ℂ)) : Op m τ.a))
    fun x _ => .single (comp_mem (hS (Himp_mem D A B ⟨x, rfl⟩))) (gmat_imp' (Arith.gmat_single _ _))
  have hc : (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).card = 4 ^ m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hc, mul_one] at h
  have e : (fun ω => (imp (D ω).Himp : Op m τ.a)) = fun ω => ∑ x : Finset (Fin m) × Finset (Fin m),
      (D ω).Himp x.1 x.2 • (imp (Matrix.single x.1 x.2 (1 : ℂ)) : Op m τ.a) := by
    funext ω
    conv_lhs => rw [Matrix.matrix_eq_sum_single (D ω).Himp]
    rw [Fintype.sum_prod_type]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [imp, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]; exact h

/-- **The bright Hamiltonian is a combination of at most `linN m L` constant matrices**, with
    coefficients computed from the entries of `H_imp`, the bath matrix and the hybridization in at
    most `L + 2` steps each. -/
theorem brightH_lin (hS : modelIn D A B ⊆ S) (hM : maIn D τ ⊆ S) :
    LinC S (brightH D fr τ hτ hfr hJ0 hJ hH hpar) (linN m L) (L + 2) := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have hy : ∀ α k, (fun ω => hybMat (D ω) (τ.basis (D ω)) α k) ∈ S :=
    fun α k => hM (.inr ⟨α, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have hsh : τ.sh.card ≤ L := (Finset.card_le_univ _).trans (by simpa using haL)
  have hres : (Finset.univ : Finset τ.Res).card ≤ L := by
    rw [Finset.card_univ]; exact (Fintype.card_subtype_le _).trans (by simp)
  let M : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω => bathMat (D ω) (τ.basis (D ω))
  let c : Fin τ.a → Op m τ.a := cs τ.sb
  let q : Fin τ.a → Op m τ.a := qa
  have hc : ∀ j, GMat (c j) := fun j => gmat_cs _ j
  have hq : ∀ j, GMat (q j) := fun j => gmat_cs _ j
  let W : Fin m → Ω → Op m τ.a := fun α ω => ∑ j, hybMat (D ω) (τ.basis (D ω)) α (lo τ.le j) • c j
  let X : τ.Res → Ω → Op m τ.a := fun i ω => if (τ.band i.1).1 then
      ∑ k ∈ τ.sh, M ω i.1 (lo τ.le k) • c k else -∑ k ∈ τ.sh, M ω (lo τ.le k) i.1 • (c k)ᴴ
  let rs : Finset (Fin L) := (Finset.univ.filter fun k => 1 ≤ τ.dp k).filter
    fun j => (τ.band j).1 = false
  let Q : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω j k =>
    if (τ.band j).1 then M ω j k else -M ω k j
  have e : brightH D fr τ hτ hfr hJ0 hJ hH hpar = fun ω => (imp (D ω).Himp + ∑ α,
      ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α) + ∑ j ∈ τ.sh, ∑ k ∈ τ.sh,
        M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k) + (∑ j ∈ rs, M ω j j) • (1 : Op m τ.a)) +
      (∑ i : τ.Res, ∑ j : τ.Res, Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) +
      ∑ i : τ.Res, ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i)) := rfl
  have hW : ∀ α, LinC S (W α) L 0 := fun α => by
    have := LinC.sum (S := S) (N := 1) (c := 0) Finset.univ (X := fun (j : Fin τ.a) ω =>
      hybMat (D ω) (τ.basis (D ω)) α (lo τ.le j) • c j) fun j _ =>
        .single (comp_mem (hy α _)) (hc j)
    exact this.mono (by simpa using haL) le_rfl
  have hX : ∀ i, LinC S (X i) L 0 := fun i => by
    by_cases h : (τ.band i.1).1
    · simp only [X, h, ite_true]
      exact (LinC.sum (S := S) (N := 1) (c := 0) τ.sh (X := fun k ω => M ω i.1 (lo τ.le k) • c k)
        fun k _ => .single (comp_mem (hb _ _)) (hc k)).mono (by omega) le_rfl
    · simp only [X, h, Bool.false_eq_true, ite_false]
      exact ((LinC.sum (S := S) (N := 1) (c := 0) τ.sh
        (X := fun k ω => M ω (lo τ.le k) i.1 • (c k)ᴴ)
        fun k _ => .single (comp_mem (hb _ _)) (Arith.gmat_conjTranspose (hc k))).neg).mono
          (by omega) le_rfl
  have h1 := (imp_lin D A B τ hS).mono le_rfl (Nat.zero_le (L + 2))
  have h2 : LinC S (fun ω => ∑ α, ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α)) (2 * m * L) (L + 2) := by
    have := LinC.sum (S := S) (N := 2 * L) (c := 1) Finset.univ (X := fun (α : Fin m) ω =>
      ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α)) fun α _ =>
        ((((hW α).mulL (Arith.gmat_conjTranspose (gmat_d α))).mono le_rfl (Nat.zero_le 1)).add
          ((hW α).conj.mulR (gmat_d α))).mono (by omega) le_rfl
    exact this.mono (by rw [Finset.card_univ, Fintype.card_fin]; exact (by ring : _ = _).le)
      (by omega)
  have h3 : LinC S (fun ω => ∑ j ∈ τ.sh, ∑ k ∈ τ.sh, M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k))
      (L * L) (L + 2) := by
    have := LinC.sum (S := S) (N := L) (c := 0) τ.sh (X := fun j ω => ∑ k ∈ τ.sh,
      M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k)) fun j _ =>
        (LinC.sum (S := S) (N := 1) (c := 0) τ.sh (X := fun k ω =>
          M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k)) fun k _ => .single (comp_mem (hb _ _))
            (Arith.gmat_mul (Arith.gmat_conjTranspose (hc j)) (hc k))).mono (by omega) le_rfl
    exact this.mono (Nat.mul_le_mul_right _ hsh) (by omega)
  have h4 : LinC S (fun ω => (∑ j ∈ rs, M ω j j) • (1 : Op m τ.a)) 1 (L + 2) := by
    refine .single ((cost_sum rs (f := fun j ω => M ω j j) (k := 0) fun j _ =>
      comp_mem (hb j j)).le ?_) Arith.gmat_one
    have : rs.card ≤ L := (Finset.card_le_univ _).trans (by simp)
    omega
  have h5 : LinC S (fun ω => ∑ i : τ.Res, ∑ j : τ.Res,
      Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) (L * L) (L + 2) := by
    have hQ : ∀ j k, Computes S {fun ω => Q ω j k} 2 := fun j k => by
      by_cases h : (τ.band j).1
      · simp only [Q, h, ite_true]; exact (comp_mem (hb _ _)).le (by omega)
      · simp only [Q, h, Bool.false_eq_true, ite_false]
        exact (comp_mem (hb _ _)).neg.le (by omega)
    have := LinC.sum (S := S) (N := L) (c := 2) Finset.univ (X := fun (i : τ.Res) ω =>
      ∑ j : τ.Res, Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) fun i _ =>
        (LinC.sum (S := S) (N := 1) (c := 2) Finset.univ (X := fun (j : τ.Res) ω =>
          Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) fun j _ => .single (hQ _ _)
            (Arith.gmat_mul (Arith.gmat_conjTranspose (hq _)) (hq _))).mono (by omega) le_rfl
    exact this.mono (Nat.mul_le_mul_right _ hres) (by omega)
  have h6 : LinC S (fun ω => ∑ i : τ.Res, ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i)))
      (2 * L * L) (L + 2) := by
    have := LinC.sum (S := S) (N := 2 * L) (c := 1) Finset.univ (X := fun (i : τ.Res) ω =>
      ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i))) fun i _ =>
        ((((hX i).mulL (Arith.gmat_conjTranspose (hq _))).mono le_rfl (Nat.zero_le 1)).add
          ((hX i).conj.mulR (hq _))).mono (by omega) le_rfl
    exact this.mono ((Nat.mul_le_mul_right _ hres).trans (by ring_nf; rfl)) (by omega)
  rw [e]
  exact ((((h1.add h2).add h3).add h4).add h5 |>.add h6).mono
    (by unfold linN; nlinarith) le_rfl

end Lin

/-! ## Norms -/

namespace DarkForm

variable {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω) {J : ℝ} (hJ0 : 0 ≤ J)
  (hJ : ∀ p, |D.ε p| ≤ J)

include hJ0 hJ in
/-- The entries of the bath matrix are at most `J`. -/
lemma norm_bathMat_le (j k : Fin L) : ‖bathMat D T.K.u j k‖ ≤ J := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [T.K.u.orthonormal.1 k, one_mul]
  have := norm_hOne_le (D := D) (P := fun _ => True) hJ0 (fun p _ => hJ p)
    (x := T.K.u j) fun p hp => absurd trivial hp
  rwa [T.K.u.orthonormal.1 j, mul_one] at this

include hJ0 hJ in
/-- **Norm of the dark one-particle matrix.** -/
lemma norm_hDark_le : ‖T.hDark‖ ≤ (L : ℝ) ^ 2 * J := by
  refine (Quench.norm_le_entries (x := J) fun j k => ?_).trans ?_
  · simp only [hDark, of_apply]
    split_ifs
    · exact T.norm_bathMat_le hJ0 hJ _ _
    · rw [norm_zero]; exact hJ0
    · rw [norm_zero]; exact hJ0
    · rw [norm_neg]; exact T.norm_bathMat_le hJ0 hJ _ _
  · rw [Fintype.card_fin]
    have : ((L - T.a : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
    gcongr

lemma norm_xd_le (j : Fin (L - T.a)) : ‖T.xd j‖ ≤ 1 := by
  unfold xd; split_ifs
  · exact norm_jw_le j
  · rw [l2_opNorm_conjTranspose]; exact norm_jw_le j

include hJ0 hJ in
lemma norm_Hdark_le : ‖T.Hdark‖ ≤ (L : ℝ) ^ 2 * J := by
  have h : ∀ j k, ‖bathMat D T.K.u (T.dk j) (T.dk k) • ((T.xd j)ᴴ * T.xd k)‖ ≤ J := fun j k => by
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (T.norm_bathMat_le hJ0 hJ _ _)
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_one_of (T.norm_xd_le j) (norm_nonneg _) (T.norm_xd_le k)
  refine (norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => h j k).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have : ((L - T.a : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
  have h0 : (0 : ℝ) ≤ ((L - T.a : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((L - T.a : ℕ) : ℝ) * (((L - T.a : ℕ) : ℝ) * J) ≤ L * (L * J) := by gcongr
    _ = _ := by ring

include T hJ0 hJ in
lemma norm_Ham_le : ‖D.Ham‖ ≤ ‖D.Himp‖ + D.v + L * J := by
  have hc : ∀ p, ‖(D.c p : Op m L)‖ ≤ 1 := fun p => by
    refine Quench.norm_kron_le ?_ ?_
    · rw [parity]
      exact norm_diag_le _ zero_le_one fun x => by simp
    · unfold c₀; split_ifs
      · exact norm_jw_le p
      · rw [l2_opNorm_conjTranspose]; exact norm_jw_le p
  have hb : ‖(D.Hbath : Op m L)‖ ≤ L * J := by
    refine (norm_sum_le_of_le (f := fun p => (D.ε p : ℂ) • ((D.c p)ᴴ * D.c p)) (n := fun _ => J)
      _ fun p _ => ?_).trans (by simp)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hJ p)
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_one_of (hc p) (norm_nonneg _) (hc p)
  rw [Ham]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_imp_le _) D.norm_Hhyb_le)) hb)

/-- **Norm of the bright Hamiltonian.** -/
theorem norm_brightH_le (hω : 0 < ω) (hH : D.Himp.IsHermitian)
    (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    ‖(T.depthModel hω hJ0 hJ hH hpar).H‖ ≤
      ‖D.Himp‖ + D.v + ((L : ℝ) + L ^ 2) * J + 2 * m * ω := by
  set H := (T.depthModel hω hJ0 hJ hH hpar).H
  have e : H ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ) =
      T.Ufᴴ * D.Ham * T.Uf - 1 ⊗ₖ T.Hdark - T.Vres := by
    rw [T.ham_eq hω hJ0 hJ hH hpar]
    set X := H ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ) +
      1 ⊗ₖ T.Hdark + T.Vres with hX
    have : T.Ufᴴ * (T.Uf * X * T.Ufᴴ) * T.Uf = X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul, Matrix.mul_assoc,
        T.Uf_left, Matrix.mul_one]
    rw [this, hX]; abel
  have h1 : ‖H‖ ≤ ‖H ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ)‖ := by
    have : H = (H ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ)).submatrix
        (fun x => (x, ∅)) fun x => (x, ∅) := by
      ext x y; simp
    conv_lhs => rw [this]
    exact norm_submatrix_le _ fun x y h => (Prod.ext_iff.mp h).1
  refine h1.trans ?_
  rw [e]
  have h2 := (norm_conj_le T.Uf_left D.Ham).trans (T.norm_Ham_le hJ0 hJ)
  have h3 := (Quench.norm_one_kron_le (a := Occ m T.a) T.Hdark).trans (T.norm_Hdark_le hJ0 hJ)
  have h4 := T.norm_Vres (m := m) hω
  calc _ ≤ ‖T.Ufᴴ * D.Ham * T.Uf‖ + ‖(1 : Op m T.a) ⊗ₖ T.Hdark‖ + ‖T.Vres‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (‖D.Himp‖ + D.v + L * J) + (L : ℝ) ^ 2 * J + 2 * m * ω := by gcongr
    _ = _ := by ring

end DarkForm

end ImpurityComplexity.Jiang
