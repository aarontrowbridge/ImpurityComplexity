import ImpurityComplexity.BitEvolution
import ImpurityComplexity.QuenchCostThree

/-!
# Bit complexity of the correlator of an impurity with a counter

The programs of `QuenchCost` with bounds on all values. `bcost_secGen`: the entries of the generator
on the sector, all values at most `genBound d D n c` if the numbers of the modes, the entries of
the Hamiltonian are at most `c` and the amplitudes `a` at most one. `bcost_qsec`: the correlator,
all values at most `genBound + evoBound · (1 + V)`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ} {k k' : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma norm_lincomb_apply_le {α : Type*} [Fintype α] (x : α → ℂ) (Q : α → Matrix κ ι ℂ) {c q : ℝ}
    (hx : ∀ a, ‖x a‖ ≤ c) (hQ : ∀ a i j, ‖Q a i j‖ ≤ q) (i : κ) (j : ι) :
    ‖(∑ a, x a • Q a) i j‖ ≤ Fintype.card α * (c * q) := by
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => c * q) fun a _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul (hx a) (hQ a i j) (norm_nonneg _) ((norm_nonneg _).trans (hx a))

lemma linear_expand {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : Matrix m n ℂ →ₗ[ℂ] Matrix κ ι ℂ) (B : Matrix m n ℂ) :
    φ B = ∑ p : m × n, B p.1 p.2 • φ (Matrix.single p.1 p.2 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single B]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

lemma norm_linear_apply_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : Matrix m n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {B : Matrix m n ℂ} {c q : ℝ} (hB : ∀ p r, ‖B p r‖ ≤ c)
    (hφ : ∀ p r i j, ‖φ (Matrix.single p r 1) i j‖ ≤ q) (i : κ) (j : ι) :
    ‖φ B i j‖ ≤ Fintype.card m * Fintype.card n * (c * q) := by
  rw [linear_expand φ B]
  have := norm_lincomb_apply_le _ _ (fun p : m × n => hB p.1 p.2) (fun p => hφ p.1 p.2) i j
  rwa [Fintype.card_prod, Nat.cast_mul] at this

/-- `∑ x_a φ_a(Y_a)` with linear maps `φ_a` of constant coefficients and computed `x_a`, `Y_a`. -/
lemma bilin_expand {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m] (x : α → ℂ)
    (Y : α → Matrix m m ℂ) (φ : α → Matrix m m ℂ →ₗ[ℂ] Matrix κ ι ℂ) :
    ∑ a, x a • φ a (Y a) = ∑ r : α × (m × m),
      (x r.1 * Y r.1 r.2.1 r.2.2) • φ r.1 (Matrix.single r.2.1 r.2.2 1) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [linear_expand (φ a) (Y a), Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul]

lemma norm_bilin_apply_le {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m] (x : α → ℂ)
    (Y : α → Matrix m m ℂ) (φ : α → Matrix m m ℂ →ₗ[ℂ] Matrix κ ι ℂ) {cx cy q : ℝ}
    (hx : ∀ a, ‖x a‖ ≤ cx) (hY : ∀ a p r, ‖Y a p r‖ ≤ cy)
    (hφ : ∀ a p r i j, ‖φ a (Matrix.single p r 1) i j‖ ≤ q) (i : κ) (j : ι) :
    ‖(∑ a, x a • φ a (Y a)) i j‖ ≤
      Fintype.card α * (Fintype.card m * Fintype.card m) * (cx * cy * q) := by
  rw [bilin_expand]
  have := norm_lincomb_apply_le (fun r : α × (m × m) => x r.1 * Y r.1 r.2.1 r.2.2)
    (fun r => φ r.1 (Matrix.single r.2.1 r.2.2 1)) (c := cx * cy) (q := q) (fun r => by
      rw [norm_mul]
      exact mul_le_mul (hx r.1) (hY r.1 r.2.1 r.2.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hx r.1)))
    (fun r => hφ r.1 r.2.1 r.2.2) i j
  rwa [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at this

/-- `cost_bilin` with bounds. -/
lemma bcost_bilin {α m : Type*} [Fintype α] [Fintype m] [DecidableEq m] {x : α → Ω → ℂ}
    (hx : ∀ a, BComputes R μ S {x a} k) {Y : α → Ω → Matrix m m ℂ}
    (hY : ∀ a p q, BComputes R μ S {fun ω => Y a ω p q} k')
    (φ : α → Matrix m m ℂ →ₗ[ℂ] Matrix κ ι ℂ) (hφ : ∀ a p q, GMat (φ a (Matrix.single p q 1)))
    {cx cy q : ℝ} (hxc : ∀ a ω, ‖x a ω‖ ≤ cx) (hYc : ∀ a ω p r, ‖Y a ω p r‖ ≤ cy)
    (hφq : ∀ a p r i j, ‖φ a (Matrix.single p r 1) i j‖ ≤ q) (hq : q ≤ R) (hxy : cx * cy ≤ R)
    (hR : Fintype.card α * (Fintype.card m * Fintype.card m) * (cx * cy * q) ≤ R) :
    BComputes R μ S (mEnt fun ω => ∑ a, x a ω • φ a (Y a ω))
      (Fintype.card α * (Fintype.card m * Fintype.card m) * (k + (k' + 1)) + Fintype.card κ *
        Fintype.card ι * (3 * (Fintype.card α * (Fintype.card m * Fintype.card m)) + 1)) := by
  have hb : ∀ (r : α × (m × m)) ω, ‖x r.1 ω * Y r.1 ω r.2.1 r.2.2‖ ≤ cx * cy := fun r ω => by
    rw [norm_mul]
    exact mul_le_mul (hxc r.1 ω) (hYc r.1 ω r.2.1 r.2.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hxc r.1 ω))
  have := bcost_lincomb (S := S) (R := R) (μ := μ)
    (x := fun r : α × (m × m) => fun ω => x r.1 ω * Y r.1 ω r.2.1 r.2.2)
    (fun r => (hx r.1).mul (hY r.1 r.2.1 r.2.2) fun ω => (hb r ω).trans hxy)
    (Q := fun r => φ r.1 (Matrix.single r.2.1 r.2.2 1)) (fun r => hφ r.1 r.2.1 r.2.2)
    (c := cx * cy) (q := q) hb (fun r => hφq r.1 r.2.1 r.2.2) hq
    (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; linarith)
  rw [Fintype.card_prod, Fintype.card_prod] at this
  rw [funext fun ω => bilin_expand (x · ω) (Y · ω) φ]
  exact this

end ImpurityComplexity.Arith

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

/-! ## Entries of the constant matrices -/

section consts

lemma entry_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] {M : Matrix a b ℂ} {c : ℝ}
    (h : ‖M‖ ≤ c) (p : a) (q : b) : ‖M p q‖ ≤ c := (norm_apply_le_l2_opNorm M p q).trans h

lemma norm_hL_single (p q : i) :
    ‖hL (R := R) (J := J) (K := K) P (Matrix.single p q 1)‖ ≤ 2 := by
  rw [hL_apply]
  refine (norm_sec_le _).trans ((norm_ext_le _).trans ((norm_lgen_le _).trans ?_))
  have := (norm_kron_one_le (Matrix.single p q (1 : ℂ)) (b := Fin K)).trans (norm_single_le' p q)
  linarith

lemma norm_upZ_le (k : Fin 4) : ‖upZ K k‖ ≤ 1 := by
  unfold upZ; split_ifs
  · rw [l2_opNorm_conjTranspose]; exact norm_up_le
  · exact norm_up_le

lemma norm_secEE (hP : Par P) (k : Lex (J ⊕ J)) :
    ‖sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k)‖ ≤ 1 :=
  (norm_sec_le _).trans ((norm_mul_le _ _).trans (mul_le_one'
    (norm_efd_le (norm_sp_par (cP_par hP)) k) (norm_nonneg _)
      (norm_ef_le (norm_sp_par (cP_par hP)) k)))

lemma norm_cplL_single (hP : Par P) (cr : Bool) (c : Fin (4 * n)) (k : Lex (J ⊕ J)) (p q : i) :
    ‖cplL R J P K cr c k (Matrix.single p q 1)‖ ≤ 1 := by
  rw [cplL, aoL_apply]
  refine (norm_sec_le _).trans ((norm_mul_le _ _).trans (mul_le_one' ?_ (norm_nonneg _) ?_))
  · refine (norm_ext_le _).trans ?_
    rw [norm_smul]
    exact mul_le_one' (norm_co _ _) (norm_nonneg _) (norm_ao_le (cP_par hP)
      (norm_kron_le (norm_single_le' p q) (norm_upZ_le _)) _ _)
  · split_ifs
    · exact norm_efd_le (norm_sp_par (cP_par hP)) k
    · exact norm_ef_le (norm_sp_par (cP_par hP)) k

lemma norm_act_single (hP : Par P) (left o : Bool) (p q : i) :
    ‖aoL R J (cP P K) 1 1 left o 1 (Matrix.single p q 1)‖ ≤ 1 := by
  rw [aoL_apply, one_smul, Matrix.mul_one]
  exact (norm_sec_le _).trans ((norm_ext_le _).trans (norm_ao_le (cP_par hP)
    ((norm_kron_one_le _).trans (norm_single_le' p q)) _ _))

end consts

/-! ## The numbers of the modes -/

section modes
variable {Ω : Type*} {S : Set (Ω → ℂ)} {Rb μ : ℝ} {G' : Ω → Fam J n} {c₀ : ℝ}

lemma norm_z0_le {G : Fam J n} (hw : ∀ j, ‖G.w j‖ ≤ c₀) (on : Bool) (k : Lex (J ⊕ J)) :
    ‖z0 G on k‖ ≤ c₀ := by
  have h0 : 0 ≤ c₀ := (norm_nonneg _).trans (hw (ofLex k |>.elim id id))
  cases on
  · simpa [z0] using h0
  · rcases hk : ofLex k with j | j <;> simpa [z0, Fam.z, hk] using hw j

lemma norm_fv_le {G : Fam J n} (ha : ∀ c j, ‖G.a c j‖ ≤ 1) (t : Bool) (c : Fin n)
    (k : Lex (J ⊕ J)) : ‖G.fv t c 1 0 0 k‖ ≤ 1 := by
  rcases hk : ofLex k with j | j <;> cases t <;> simp [Fam.fv, hk, ha c j]

lemma norm_y0_le {G : Fam J n} (hb : ∀ c j, ‖G.b c j‖ ≤ c₀) (h0 : 0 ≤ c₀) (q : Fin 4) (c : Fin n)
    (k : Lex (J ⊕ J)) : ‖y0 G q c k‖ ≤ c₀ := by
  rcases hk : ofLex k with j | j <;> fin_cases q <;> simp [y0, hk, hb c j, h0]

lemma norm_opY_le {O : Fin n → Matrix i i ℂ} (hO : ∀ c p r, ‖O c p r‖ ≤ 1) (q : Fin 4 × Fin n)
    (p r : i) : ‖opY O q p r‖ ≤ 1 := by
  unfold opY
  split_ifs
  · rw [conjTranspose_apply, norm_star]; exact hO _ _ _
  · exact hO _ _ _

variable (hG : famEnt G' ⊆ S) (hc : 1 ≤ c₀) (hR : c₀ ≤ Rb)
include hG hc hR

lemma bcost_z0 (hw : ∀ ω j, ‖(G' ω).w j‖ ≤ c₀) (on : Bool) (k : Lex (J ⊕ J)) :
    BComputes Rb μ S {fun ω => z0 (G' ω) on k} 3 := by
  have h1 : (1 : ℝ) ≤ Rb := hc.trans hR
  have hI : ‖-Complex.I‖ ≤ Rb := by simpa using h1
  have hm : ∀ j ω, ‖-Complex.I * (G' ω).w j‖ ≤ Rb := fun j ω => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact (hw ω j).trans hR
  cases on
  · simpa [z0] using (bcost_zero (S := S) (μ := μ) (by linarith : (0 : ℝ) ≤ Rb)).le
      (by norm_num : 1 ≤ 3)
  · rcases hk : ofLex k with j | j
    · refine ((bcost_gauss (S := S) (μ := μ) (gauss.neg_mem I_mem_gauss) hI).mul
        (BComputes.of_subset (sub_single.mpr (w_mem hG j)) 0) (hm j)).mono subset_rfl
          (Set.singleton_subset_singleton.mpr (funext fun ω => ?_)) (by norm_num) le_rfl
      simp [z0, Fam.z, hk]
    · refine (((bcost_gauss (S := S) (μ := μ) (gauss.neg_mem I_mem_gauss) hI).mul
        (BComputes.of_subset (sub_single.mpr (w_mem hG j)) 0) (hm j)).star (hm j)).mono
          subset_rfl (Set.singleton_subset_singleton.mpr (funext fun ω => ?_)) (by norm_num) le_rfl
      simp [z0, Fam.z, hk]

lemma bcost_fv (ha : ∀ ω c j, ‖(G' ω).a c j‖ ≤ 1) (t : Bool) (c : Fin n) (k : Lex (J ⊕ J)) :
    BComputes Rb μ S {fun ω => (G' ω).fv t c 1 0 0 k} 1 := by
  have h1 : (1 : ℝ) ≤ Rb := hc.trans hR
  rcases hk : ofLex k with j | j <;> cases t
  · simpa [Fam.fv, hk] using (bcost_zero (S := S) (μ := μ) (by linarith : (0 : ℝ) ≤ Rb))
  · simpa [Fam.fv, hk] using
      (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr (a_mem hG c j)) 1)
  · simpa [Fam.fv, hk] using (BComputes.of_subset (R := Rb) (μ := μ)
      (sub_single.mpr (a_mem hG c j)) 0).star fun ω => (ha ω c j).trans h1
  · simpa [Fam.fv, hk] using (bcost_zero (S := S) (μ := μ) (by linarith : (0 : ℝ) ≤ Rb))

lemma bcost_y0 (hb : ∀ ω c j, ‖(G' ω).b c j‖ ≤ c₀) (q : Fin 4) (c : Fin n) (k : Lex (J ⊕ J)) :
    BComputes Rb μ S {fun ω => y0 (G' ω) q c k} 3 := by
  have h1 : (1 : ℝ) ≤ Rb := hc.trans hR
  have z : BComputes Rb μ S {fun _ : Ω => (0 : ℂ)} 3 := (bcost_zero (by linarith)).le (by norm_num)
  have hb' : ∀ j ω, ‖(G' ω).b c j‖ ≤ Rb := fun j ω => (hb ω c j).trans hR
  rcases hk : ofLex k with j | j <;> fin_cases q
  · simpa [y0, hk] using z
  · simpa [y0, hk] using (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr (b_mem hG c j)) 3)
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using z
  · simpa [y0, hk] using ((BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr (b_mem hG c j))
      0).star (hb' j)).neg h1 fun ω => by rw [norm_star]; exact hb' j ω
  · simpa [y0, hk] using z

omit hG in
lemma bcost_opY {O : Ω → Fin n → Matrix i i ℂ} (hO : ∀ c, mEnt (fun ω => O ω c) ⊆ S)
    (hO1 : ∀ ω c p r, ‖O ω c p r‖ ≤ 1) (q : Fin 4 × Fin n) (p r : i) :
    BComputes Rb μ S {fun ω => opY (O ω) q p r} 1 := by
  have h1 : (1 : ℝ) ≤ Rb := hc.trans hR
  unfold opY
  cases dag q.1
  · simpa using BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr (mEnt_sub.mp (hO q.2) p r)) 1
  · simpa using (BComputes.of_subset (R := Rb) (μ := μ)
      (sub_single.mpr (mEnt_sub.mp (hO q.2) r p)) 0).star fun ω => (hO1 ω q.2 r p).trans h1

end modes

/-! ## The generator -/

/-- A bound for the values of the program for the generator: impurity of dimension `d`, `D` modes of
    each type, `n` channels, numbers of the modes and entries of the Hamiltonian at most `c`. -/
noncomputable def genBound (d D n : ℕ) (c : ℝ) : ℝ :=
  32 * (((d : ℝ) * d + 1) * (D + 1) * (n + 1)) * (c + 1)

section gen
variable {Ω : Type*} {S : Set (Ω → ℂ)} {Rb μ : ℝ} {G' : Ω → Fam J n} {c₀ : ℝ}

lemma genBound_spec {d D n : ℕ} {c : ℝ} (hc : 1 ≤ c) :
    2 ≤ genBound d D n c ∧ c ≤ genBound d D n c ∧
      (d : ℝ) * d * (c * 2) + 2 * D * (c * 1) + (4 * n * (2 * D) * (d * d) * (1 * 1 * 1) +
        4 * n * (2 * D) * (d * d) * (c * 1 * 1)) ≤ genBound d D n c := by
  set M : ℝ := ((d : ℝ) * d + 1) * (D + 1) * (n + 1) with hM
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have a1 : (1 : ℝ) ≤ (d : ℝ) * d + 1 := by nlinarith
  have a2 : (1 : ℝ) ≤ ((d : ℝ) * d + 1) * (D + 1) := one_le_mul_of_one_le_of_one_le a1 (by linarith)
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le a2 (by linarith)
  have m1 : (d : ℝ) * d ≤ M := by
    have : (d : ℝ) * d ≤ (d * d + 1) * 1 * 1 := by linarith
    exact this.trans (by rw [hM]; gcongr <;> linarith)
  have m2 : (D : ℝ) ≤ M := by
    have : (D : ℝ) ≤ 1 * (D + 1) * 1 := by linarith
    exact this.trans (by rw [hM]; gcongr; linarith)
  have m3 : (4 * n * (2 * D) : ℝ) * (d * d) ≤ 8 * M := by
    have : (4 * n * (2 * D) : ℝ) * (d * d) = 8 * ((d * d) * D * n) := by ring
    rw [this, hM]; gcongr <;> linarith
  have e : genBound d D n c = 32 * M * (c + 1) := rfl
  rw [e]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith

theorem bcost_secGen (hG : famEnt G' ⊆ S) (hP : Par P) (hPg : GMat P) (on : Bool)
    {h : Ω → Matrix i i ℂ} {O : Ω → Fin n → Matrix i i ℂ} (hh : mEnt h ⊆ S)
    (hO : ∀ c, mEnt (fun ω => O ω c) ⊆ S) (hc : 1 ≤ c₀) (hw : ∀ ω j, ‖(G' ω).w j‖ ≤ c₀)
    (ha : ∀ ω c j, ‖(G' ω).a c j‖ ≤ 1) (hb : ∀ ω c j, ‖(G' ω).b c j‖ ≤ c₀)
    (hhc : ∀ ω p q, ‖h ω p q‖ ≤ c₀) (hO1 : ∀ ω c p q, ‖O ω c p q‖ ≤ 1)
    (hR : genBound (Fintype.card i) (Fintype.card J) n c₀ ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => secGen R (G' ω) P K (h ω) (O ω) on)
      (genCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n) := by
  obtain ⟨r2, r0, r3⟩ := genBound_spec (d := Fintype.card i) (D := Fintype.card J) (n := n) hc
  replace r2 := r2.trans hR
  replace r0 := r0.trans hR
  replace r3 := r3.trans hR
  have hc0 : 0 ≤ c₀ := by linarith
  have t1 : 0 ≤ (Fintype.card i : ℝ) * Fintype.card i * (c₀ * 2) := by positivity
  have t2 : 0 ≤ 2 * (Fintype.card J : ℝ) * (c₀ * 1) := by positivity
  have t3 : 0 ≤ 4 * (n : ℝ) * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) *
      (1 * 1 * 1) := by positivity
  have t4 : 0 ≤ 4 * (n : ℝ) * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) *
    (c₀ * 1 * 1) := by positivity
  have hD : Fintype.card (Lex (J ⊕ J)) = 2 * Fintype.card J := by
    rw [Fintype.card_lex, Fintype.card_sum]; ring
  have hα : Fintype.card (Fin (4 * n) × Lex (J ⊕ J)) = 4 * n * (2 * Fintype.card J) := by
    rw [Fintype.card_prod, Fintype.card_fin, hD]
  have hDr : (Fintype.card (Lex (J ⊕ J)) : ℝ) = 2 * Fintype.card J := by rw [hD]; push_cast; ring
  have hαr : (Fintype.card (Fin (4 * n) × Lex (J ⊕ J)) : ℝ) = 4 * n * (2 * Fintype.card J) := by
    rw [hα]; push_cast; ring
  have q1 : ∀ p r (a b : Sec R i J K),
      ‖hL (R := R) (J := J) (K := K) P (Matrix.single p r 1) a b‖ ≤ 2 :=
    fun p r a b => entry_le (norm_hL_single p r) a b
  have q2 : ∀ k (a b : Sec R i J K), ‖sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k) a b‖ ≤ 1 :=
    fun k a b => entry_le (norm_secEE hP k) a b
  have q3 : ∀ cr (p : Fin (4 * n) × Lex (J ⊕ J)) x y (a b : Sec R i J K),
      ‖cplL R J P K cr p.1 p.2 (Matrix.single x y 1) a b‖ ≤ 1 :=
    fun cr p x y a b => entry_le (norm_cplL_single hP cr p.1 p.2 x y) a b
  have c1 := bcost_linear (S := S) (R := Rb) (μ := μ) (hL (R := R) (J := J) (K := K) P)
    (fun p q => by
      rw [hL, LinearMap.add_apply]
      exact gmat_add (gmat_aoL (gmat_cP hPg) .one (gauss.neg_mem I_mem_gauss) .one _ _ p q)
        (gmat_aoL (gmat_cP hPg) .one I_mem_gauss .one _ _ p q)) hh hhc q1 r2 (by linarith)
  have c2 := bcost_lincomb (S := S) (R := Rb) (μ := μ) (fun k => bcost_z0 hG hc r0 hw on k)
    (Q := fun k : Lex (J ⊕ J) => sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k))
    (fun k => gmat_sec (((gmat_cP hPg).sp.efd k).mul ((gmat_cP hPg).sp.ef k)))
    (fun k ω => norm_z0_le (hw ω) on k) q2 (by linarith) (by rw [hDr]; linarith)
  have c3 := bcost_bilin (S := S) (R := Rb) (μ := μ) (κ := Sec R i J K) (ι := Sec R i J K)
    (fun p : Fin (4 * n) × Lex (J ⊕ J) => bcost_fv hG hc r0 ha (Fam.ty (dec p.1).1) (dec p.1).2 p.2)
    (Y := fun p ω => opY (O ω) (dec p.1)) (fun p => bcost_opY hc r0 hO hO1 (dec p.1))
    (fun p => cplL R J P K false p.1 p.2) (fun p => gmat_cplL hPg false p.1 p.2) (cx := 1)
    (cy := 1) (q := 1) (fun p ω => norm_fv_le (ha ω) _ _ _)
    (fun p ω => norm_opY_le (hO1 ω) _) (q3 false) (by linarith) (by linarith)
    (by rw [hαr]; nlinarith)
  have c4 := bcost_bilin (S := S) (R := Rb) (μ := μ) (κ := Sec R i J K) (ι := Sec R i J K)
    (fun p : Fin (4 * n) × Lex (J ⊕ J) => bcost_y0 hG hc r0 hb (dec p.1).1 (dec p.1).2 p.2)
    (Y := fun p ω => opY (O ω) (dec p.1)) (fun p => bcost_opY hc r0 hO hO1 (dec p.1))
    (fun p => cplL R J P K true p.1 p.2) (fun p => gmat_cplL hPg true p.1 p.2) (cx := c₀)
    (cy := 1) (q := 1) (fun p ω => norm_y0_le (hb ω) hc0 _ _ _)
    (fun p ω => norm_opY_le (hO1 ω) _) (q3 true) (by linarith) (by linarith)
    (by rw [hαr]; nlinarith)
  have e1 : ∀ ω a b, ‖hL (R := R) (J := J) (K := K) P (h ω) a b‖ ≤
      Fintype.card i * Fintype.card i * (c₀ * 2) := fun ω a b =>
    norm_linear_apply_le _ (hhc ω) q1 a b
  have e2 : ∀ ω a b, ‖(∑ k, z0 (G' ω) on k • sec R (efd (sp (cP P K)) k * ef (sp (cP P K)) k))
      a b‖ ≤ 2 * Fintype.card J * (c₀ * 1) := fun ω a b => by
    have := norm_lincomb_apply_le _ _ (fun k => norm_z0_le (hw ω) on k) q2 a b
    rwa [hDr] at this
  have e3 : ∀ ω a b, ‖(∑ p : Fin (4 * n) × Lex (J ⊕ J), (G' ω).fv (Fam.ty (dec p.1).1)
      (dec p.1).2 1 0 0 p.2 • cplL R J P K false p.1 p.2 (opY (O ω) (dec p.1))) a b‖ ≤
      4 * n * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) * (1 * 1 * 1) :=
    fun ω a b => by
      have := norm_bilin_apply_le (fun p : Fin (4 * n) × Lex (J ⊕ J) =>
        (G' ω).fv (Fam.ty (dec p.1).1) (dec p.1).2 1 0 0 p.2) (fun p => opY (O ω) (dec p.1))
        (fun p => cplL R J P K false p.1 p.2) (fun p => norm_fv_le (ha ω) _ _ _)
        (fun p => norm_opY_le (hO1 ω) (dec p.1)) (q3 false) a b
      rwa [hαr] at this
  have e4 : ∀ ω a b, ‖(∑ p : Fin (4 * n) × Lex (J ⊕ J), y0 (G' ω) (dec p.1).1 (dec p.1).2 p.2 •
      cplL R J P K true p.1 p.2 (opY (O ω) (dec p.1))) a b‖ ≤
      4 * n * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) * (c₀ * 1 * 1) :=
    fun ω a b => by
      have := norm_bilin_apply_le (fun p : Fin (4 * n) × Lex (J ⊕ J) =>
        y0 (G' ω) (dec p.1).1 (dec p.1).2 p.2) (fun p => opY (O ω) (dec p.1))
        (fun p => cplL R J P K true p.1 p.2) (fun p => norm_y0_le (hb ω) hc0 _ _ _)
        (fun p => norm_opY_le (hO1 ω) (dec p.1)) (q3 true) a b
      rwa [hαr] at this
  rw [hD] at c2
  rw [hα] at c3 c4
  have := bcost_madd c1 (bcost_madd c2 (bcost_madd c3 c4 fun ω a b => ?_) fun ω a b => ?_)
    fun ω a b => ?_
  · simp only [← secGen_eq] at this
    unfold genCost
    convert this using 2
  · exact (norm_add_le _ _).trans ((add_le_add (e3 ω a b) (e4 ω a b)).trans (by linarith))
  · refine (norm_add_le _ _).trans ((add_le_add (e2 ω a b) ((norm_add_le _ _).trans
      (add_le_add (e3 ω a b) (e4 ω a b)))).trans (by linarith))
  · refine (norm_add_le _ _).trans ((add_le_add (e1 ω a b) ((norm_add_le _ _).trans
      (add_le_add (e2 ω a b) ((norm_add_le _ _).trans
        (add_le_add (e3 ω a b) (e4 ω a b)))))).trans (by linarith))

end gen

/-! ## The correlator -/

section corr
variable {Ω : Type*} {S : Set (Ω → ℂ)} {Rb μ : ℝ} {G' : Ω → Fam J n} {c₀ : ℝ}

lemma bcost_qStage (hP : Par P) (hPg : GMat P) (hG : famEnt G' ⊆ S) {s : Ω → QStep P n}
    (hs : qIn s ⊆ S) (hk : QKind s) (hc : 1 ≤ c₀) (hw : ∀ ω j, ‖(G' ω).w j‖ ≤ c₀)
    (ha : ∀ ω c j, ‖(G' ω).a c j‖ ≤ 1) (hb : ∀ ω c j, ‖(G' ω).b c j‖ ≤ c₀)
    (hh : ∀ ω p q, ‖(s ω).h p q‖ ≤ c₀) (hA : ∀ ω p q, ‖(s ω).A p q‖ ≤ 1)
    (hR : genBound (Fintype.card i) (Fintype.card J) n c₀ ≤ Rb) :
    BComputes Rb μ S (qStage R J K G' s).ent
      (stCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n) := by
  obtain ⟨on, left, o, hk⟩ := hk
  have h1 : (fun ω => ((s ω).t : ℂ)) ∈ S := hs (.inl rfl)
  have h2 : mEnt (fun ω => (s ω).h) ⊆ S := fun x hx => hs (.inr (.inl hx))
  have h3 : mEnt (fun ω => (s ω).A) ⊆ S := fun x hx => hs (.inr (.inr (.inl hx)))
  have h4 : ∀ c, mEnt (fun ω => (s ω).O c) ⊆ S := fun c x hx =>
    hs (.inr (.inr (.inr (Set.mem_iUnion.mpr ⟨c, hx⟩))))
  have hO1 : ∀ ω c p q, ‖(s ω).O c p q‖ ≤ 1 := fun ω c p q => entry_le ((s ω).O_le c) p q
  obtain ⟨r2, -, r3⟩ := genBound_spec (d := Fintype.card i) (D := Fintype.card J) (n := n) hc
  have hd : (Fintype.card i : ℝ) * Fintype.card i * (1 * 1) ≤ Rb := by
    have : (0 : ℝ) ≤ Fintype.card i * Fintype.card i := by positivity
    have : (0 : ℝ) ≤ 2 * Fintype.card J * (c₀ * 1) := by positivity
    have : (0 : ℝ) ≤ 4 * n * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) *
        (1 * 1 * 1) := by positivity
    have : (0 : ℝ) ≤ 4 * n * (2 * Fintype.card J) * (Fintype.card i * Fintype.card i) *
      (c₀ * 1 * 1) := by positivity
    nlinarith
  have a1 := bcost_secGen (R := R) (K := K) (μ := μ) hG hP hPg on h2 h4 hc hw ha hb hh hO1 hR
  have a2 := bcost_linear (S := S) (R := Rb) (μ := μ) (aoL R J (cP P K) 1 1 left o 1)
    (fun p q => gmat_aoL (gmat_cP hPg) .one gauss.one_mem .one left o p q) h3 (c := 1) (q := 1)
    hA (fun p r a b => entry_le (norm_act_single hP left o p r) a b) (by linarith) hd
  have eG : (qStage R J K G' s).G = fun ω => secGen R (G' ω) P K (s ω).h (s ω).O on := by
    funext ω
    show secGen R (G' ω) P K (s ω).h (s ω).O (s ω).on = _
    rw [(hk ω).1]
  have eX : (qStage R J K G' s).X = fun ω => aoL R J (cP P K) 1 1 left o 1 (s ω).A := by
    funext ω
    show secAct R J P K (s ω).A (s ω).left (s ω).o = _
    rw [secAct_eq, (hk ω).2.1, (hk ω).2.2]
  rw [Stage.ent, eG, eX]
  exact ((BComputes.of_subset (sub_single.mpr h1) 1).union (a1.union a2)).le
    (by unfold stCost; omega)

lemma bcost_vac1 (h1 : 1 ≤ Rb) :
    BComputes Rb μ S (vEnt fun _ : Ω => secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ))
      (Fintype.card (Sec R i J K)) := by
  have := BComputes.range (S := S) (R := Rb) (μ := μ) fun a : Sec R i J K =>
    bcost_gauss (z := secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ) a)
      (g_ite (GMat.one _ _) gauss.zero_mem) ((norm_le_pi_norm _ a).trans (norm_vac1.trans h1))
  rwa [mul_one] at this

lemma bcost_vacσ {Z : Matrix (Fin K) (Fin K) ℂ} (hZ : GMat Z) (hZ1 : ∀ a b, ‖Z a b‖ ≤ 1)
    {σ : Ω → Matrix i i ℂ} (hσ : mEnt σ ⊆ S) {V : ℝ} (hσV : ∀ ω p q, ‖σ ω p q‖ ≤ V) (hV : V ≤ Rb)
    (h1 : 1 ≤ Rb) :
    BComputes Rb μ S (vEnt fun ω => secVac R J (σ ω ⊗ₖ Z)) (2 * Fintype.card (Sec R i J K)) := by
  have := BComputes.range (S := S) (R := Rb) (μ := μ) (k := 2)
    (f := fun a ω => secVac R J (σ ω ⊗ₖ Z) a) fun a : Sec R i J K => by
    by_cases ha : a.1.2 = ∅
    · have e : (fun ω => secVac R J (σ ω ⊗ₖ Z) a) =
          fun ω => σ ω a.1.1.1.1 a.1.1.2.1 * Z a.1.1.1.2 a.1.1.2.2 := by
        funext ω; simp [secVac, vac, vc, ha]
      rw [e]
      exact (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hσ _ _)) 0).mul
        (bcost_gauss (hZ _ _) ((hZ1 _ _).trans h1)) fun ω => by
          rw [norm_mul]
          have h0 : 0 ≤ V := (norm_nonneg _).trans (hσV ω a.1.1.1.1 a.1.1.2.1)
          exact (mul_le_mul (hσV _ _ _) (hZ1 _ _) (norm_nonneg _) h0).trans (by linarith)
    · have e : (fun ω => secVac R J (σ ω ⊗ₖ Z) a) = fun _ => 0 := by
        funext ω; simp [secVac, vac, ha]
      rw [e]
      exact (bcost_zero (by linarith)).le (by norm_num)
  rwa [mul_comm] at this

/-- **Bounded cost of the correlator.** `cost_qsec` with all values at most `Rb`, if the numbers
    of the modes and the entries of the Hamiltonians are at most `c₀` and the amplitudes at most
    one. -/
theorem bcost_qsec (hP : Par P) (hPg : GMat P) {Z : Matrix (Fin K) (Fin K) ℂ} (hZ : GMat Z)
    (hZ1 : ∀ a b, ‖Z a b‖ ≤ 1) (hG : famEnt G' ⊆ S) {σ : Ω → Matrix i i ℂ}
    (hσ : mEnt σ ⊆ S) {l : List (Ω → QStep P n)} (hl : ∀ s ∈ l, qIn s ⊆ S ∧ QKind s)
    {g T V δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hV : 1 ≤ V) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ∀ s ∈ l, ‖secGen R (G' ω) P K (s ω).h (s ω).O (s ω).on‖ ≤ g ∧ ‖(s ω).A‖ ≤ 1)
    (h2 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T) (h3 : ∀ ω p q, ‖σ ω p q‖ ≤ V)
    (hc : 1 ≤ c₀) (hw : ∀ ω j, ‖(G' ω).w j‖ ≤ c₀) (ha : ∀ ω c j, ‖(G' ω).a c j‖ ≤ 1)
    (hb : ∀ ω c j, ‖(G' ω).b c j‖ ≤ c₀) (hh : ∀ s ∈ l, ∀ ω p q, ‖(s ω).h p q‖ ≤ c₀)
    (hR : genBound (Fintype.card i) (Fintype.card J) n c₀ +
      evoBound (Fintype.card (Sec R i J K)) l.length g 1 T V * (1 + V) ≤ Rb) :
    ∃ (z : Ω → ℂ) (k : ℕ), BComputes Rb μ S {z} k ∧
      (k : ℝ) ≤ qsecCost (Fintype.card (Sec R i J K)) (Fintype.card i) (Fintype.card J) n l.length
        g T V δ ∧
      ∀ ω, ‖z ω - qsec R (G' ω) (σ ω ⊗ₖ Z) (l.map fun s => s ω)‖ ≤ δ := by
  set N := Fintype.card (Sec R i J K) with hNdef
  set qR : ℝ := ((Fintype.card i : ℝ) * Fintype.card i + 1) * (Fintype.card J + 1) * (n + 1)
    with hqR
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
  obtain ⟨r2, -, -⟩ := genBound_spec (d := Fintype.card i) (D := Fintype.card J) (n := n) hc
  obtain ⟨e1, -, -⟩ := evoBound_spec (N := N) (J := l.length) hg le_rfl hT (by linarith : 0 ≤ V)
  have hEV : evoBound N l.length g 1 T V * (1 + V) ≤ Rb := by nlinarith
  have hGR : genBound (Fintype.card i) (Fintype.card J) n c₀ ≤ Rb := by nlinarith
  have hVR : V ≤ Rb := by nlinarith
  have hR1 : 1 ≤ Rb := by linarith
  rcases isEmpty_or_nonempty (Sec R i J K) with hE | hE
  · refine ⟨fun _ => 0, 1, bcost_zero (by linarith), ?_, fun ω => ?_⟩
    · unfold qsecCost
      have : (1 : ℝ) ≤ (l.length + 1) * (N + 1) ^ 2 := one_le_mul_of_one_le_of_one_le
        (by linarith [(l.length).cast_nonneg (α := ℝ)]) hN1
      push_cast
      refine one_le_mul_of_one_le_of_one_le this ?_
      have : 0 ≤ 4 * (g * T + 2) * (order N l.length g T 1 V δ + 3) := by positivity
      rw [← hqR]; linarith
    · rw [qsec_evo (J := J) (K := K) G' (fun ω => σ ω ⊗ₖ Z)]
      simpa [dotProduct] using hδ.le
  obtain ⟨z, k₀, c0, n0, e0⟩ := bevolution_cost (R := Rb) (μ := μ) (l.map (qStage R J K G'))
    (fun _ => secVac R J (1 : Matrix (i × Fin K) (i × Fin K) ℂ)) (fun ω => secVac R J (σ ω ⊗ₖ Z))
    (x := 1) (V := V) (U := V) hg le_rfl hT hV hδ hδ1 (by
      intro ω s hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(s' ω).t_nonneg, (h1 ω s' hs').1,
        norm_secAct_le R J K hP (h1 ω s' hs').2 (s' ω).left (s' ω).o⟩) (by
      intro ω
      rw [List.map_map]; exact h2 ω) (fun ω =>
        (mul_le_mul norm_vac1 (norm_vacσ hZ1 (by linarith) (h3 ω)) (norm_nonneg _)
          zero_le_one).trans (one_mul V).le) (by linarith) (fun _ => norm_vac1.trans hV)
      (fun ω => norm_vacσ hZ1 (by linarith) (h3 ω)) (by rw [List.length_map]; exact hEV)
  have cs := BComputes.list (S := S) (R := Rb) (μ := μ) (T := fun s => Stage.ent s)
    (k := stCost N (Fintype.card i) (Fintype.card J) n) (l.map (qStage R J K G')) (by
      intro s hs
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact bcost_qStage hP hPg hG (hl s' hs').1 (hl s' hs').2 hc hw ha hb (hh s' hs')
        (fun ω p q => entry_le (h1 ω s' hs').2 p q) hGR)
  rw [List.length_map] at cs n0
  rw [← hNdef] at n0
  refine ⟨z, l.length * stCost N (Fintype.card i) (Fintype.card J) n + ((N + 2 * N) + k₀), ?_, ?_,
    fun ω => ?_⟩
  · refine cs.bind fun S₁ s1 g1 => ((bcost_vac1 hR1).union
      (bcost_vacσ hZ hZ1 (hσ.trans s1) h3 hVR hR1)).bind
        fun S₂ s2 g2 => c0.mono (Set.union_subset g2 (g1.trans s2)) subset_rfl le_rfl le_rfl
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
