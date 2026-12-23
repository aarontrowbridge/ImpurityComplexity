import ImpurityComplexity.JiangDepthModel

/-!
# Compression lemma and recursion for weighted occupations

Section 4 of Jiang et al. for a Hamiltonian in the bandwise Krylov form (`DepthModel`) and a state
`ρ = S S†`. The monomials `A_I` in the residual-bath annihilators satisfy the commutator identity
`[A_I, H] = B_I + C_I` (`commutator_identity`, Lemma 4.3), from which the weighted joint occupations
`F_q` obey the recursion with commutator term (`recursion`, Corollary 4.8). In a Fock basis the
exponential moment of the depth-weighted occupation controls the support (`support_bound`,
Theorem 4.1, and `card_le`, Lemma B.1).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [LinearOrder β]

namespace DepthModel

variable (M : DepthModel n β)

/-! ## Monomials in the residual-bath annihilators -/

/-- `A_I = a_{i_q} ⋯ a_{i_1}` for `I = {i_1 < ⋯ < i_q}`. -/
noncomputable def A (I : Finset β) : Matrix n n ℂ := ((I.sort (· ≥ ·)).map M.a).prod

/-- The sign `s_I(i)` with `A_I = s_I(i) a_i A_{I∖i}`. -/
def sgn (I : Finset β) (i : β) : ℂ := (-1) ^ (I.filter (i < ·)).card

lemma A_empty : M.A ∅ = 1 := by simp [A]

lemma A_insert {m : β} {I : Finset β} (h : ∀ x ∈ I, x < m) : M.A (insert m I) = M.a m * M.A I := by
  have hm : m ∉ I := fun hm => lt_irrefl _ (h m hm)
  rw [A, Finset.sort_insert (r := (· ≥ ·)) (fun x hx => (h x hx).le) hm]
  simp [A]

lemma sgn_sq (I : Finset β) (i : β) : sgn I i * sgn I i = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

lemma star_sgn (I : Finset β) (i : β) : star (sgn I i) = sgn I i := by simp [sgn]

lemma a_sq (i : β) : M.a i * M.a i = 0 := by
  have h := M.anti i i
  have : (2 : ℂ) • (M.a i * M.a i) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using this

lemma A_erase {I : Finset β} {i : β} (hi : i ∈ I) :
    M.A I = sgn I i • (M.a i * M.A (I.erase i)) := by
  induction I using Finset.induction_on_max generalizing i with
  | empty => simp at hi
  | insert m s hs ih =>
    have hm : m ∉ s := fun hm => lt_irrefl _ (hs m hm)
    rcases eq_or_ne i m with rfl | him
    · rw [M.A_insert hs, Finset.erase_insert hm]
      have : (insert i s).filter (i < ·) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact lt_irrefl _
        · exact not_lt.mpr (hs x hx).le
      simp [sgn, this]
    · have his : i ∈ s := by
        rcases Finset.mem_insert.mp hi with h | h
        · exact absurd h him
        · exact h
      rw [M.A_insert hs, ih his, Finset.erase_insert_of_ne (Ne.symm him),
        M.A_insert (fun x hx => hs x (Finset.mem_of_mem_erase hx)), mul_smul_comm, ← mul_assoc,
        M.anti m i, neg_mul, mul_assoc, smul_neg, ← neg_smul]
      congr 1
      have : (insert m s).filter (i < ·) = insert m (s.filter (i < ·)) := by
        rw [Finset.filter_insert, ite_eq_left (hs i his)]
      rw [sgn, sgn, this, Finset.card_insert_of_notMem (by simp [hm]), pow_succ]
      ring

lemma a_mul_A_of_mem {J : Finset β} {j : β} (hj : j ∈ J) : M.a j * M.A J = 0 := by
  rw [M.A_erase hj, mul_smul_comm, ← mul_assoc, M.a_sq, zero_mul, smul_zero]

lemma a_mul_A_of_notMem {J : Finset β} {j : β} (hj : j ∉ J) :
    M.a j * M.A J = sgn (insert j J) j • M.A (insert j J) := by
  rw [M.A_erase (Finset.mem_insert_self j J), Finset.erase_insert hj, smul_smul, sgn_sq, one_smul]

/-- An operator that anticommutes with every residual-bath annihilator. -/
def Odd (Y : Matrix n n ℂ) : Prop := ∀ k, Y * M.a k = -(M.a k * Y)

lemma odd_a (j : β) : M.Odd (M.a j) := fun k => M.anti j k

lemma odd_X (j : β) : M.Odd (M.X j) := fun k => M.X_anti j k

lemma Odd.add {Y Z : Matrix n n ℂ} (hY : M.Odd Y) (hZ : M.Odd Z) : M.Odd (Y + Z) := fun k => by
  rw [add_mul, mul_add, hY k, hZ k, neg_add]

lemma Odd.smul {Y : Matrix n n ℂ} (hY : M.Odd Y) (c : ℂ) : M.Odd (c • Y) := fun k => by
  rw [smul_mul_assoc, mul_smul_comm, hY k, smul_neg]

lemma Odd.sum {ι : Type*} (s : Finset ι) {Y : ι → Matrix n n ℂ} (hY : ∀ i ∈ s, M.Odd (Y i)) :
    M.Odd (∑ i ∈ s, Y i) := fun k => by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => hY i hi k

lemma Odd.comm {Y : Matrix n n ℂ} (hY : M.Odd Y) (k : β) : M.a k * Y = -(Y * M.a k) := by
  rw [hY k, neg_neg]

lemma Odd.mul_A {Y : Matrix n n ℂ} (hY : M.Odd Y) (I : Finset β) :
    Y * M.A I = (-1 : ℂ) ^ I.card • (M.A I * Y) := by
  induction I using Finset.induction_on_max with
  | empty => simp [A_empty]
  | insert m s hs ih =>
    have hm : m ∉ s := fun hm => lt_irrefl _ (hs m hm)
    rw [M.A_insert hs, ← mul_assoc, hY m, neg_mul, mul_assoc, ih, Finset.card_insert_of_notMem hm,
      mul_smul_comm, ← mul_assoc, pow_succ, mul_neg_one, neg_smul]

lemma commute_A {Y : Matrix n n ℂ} {I : Finset β} (hY : ∀ k ∈ I, Y * M.a k = M.a k * Y) :
    Y * M.A I = M.A I * Y := by
  induction I using Finset.induction_on_max with
  | empty => simp [A_empty]
  | insert m s hs ih =>
    rw [M.A_insert hs, ← mul_assoc, hY m (Finset.mem_insert_self m s), mul_assoc,
      ih fun k hk => hY k (Finset.mem_insert_of_mem hk), mul_assoc]

/-- The occupation number `n_i = a_i† a_i`. -/
noncomputable def num (i : β) : Matrix n n ℂ := (M.a i)ᴴ * M.a i

lemma aH_anti {i j : β} (h : i ≠ j) : (M.a i)ᴴ * M.a j = -(M.a j * (M.a i)ᴴ) := by
  have := M.car i j; simp only [h, ite_false] at this; exact eq_neg_of_add_eq_zero_left this

lemma num_comm {i j : β} (h : i ≠ j) : M.num i * M.a j = M.a j * M.num i := by
  rw [num, mul_assoc, M.anti i j, mul_neg, ← mul_assoc, M.aH_anti h, neg_mul, neg_neg, mul_assoc]

lemma num_commH {i j : β} (h : i ≠ j) : M.num i * (M.a j)ᴴ = (M.a j)ᴴ * M.num i := by
  have h1 := congrArg conjTranspose (M.num_comm h)
  have hn : (M.num i)ᴴ = M.num i := by rw [num, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_mul, conjTranspose_mul, hn] at h1
  exact h1.symm

/-- `A_I† A_I = ∏_{i ∈ I} n_i`, one factor at a time. -/
lemma AH_A_insert {i : β} {J : Finset β} (hi : i ∉ J) :
    (M.A (insert i J))ᴴ * M.A (insert i J) = M.num i * ((M.A J)ᴴ * M.A J) := by
  rw [M.A_erase (Finset.mem_insert_self i J), Finset.erase_insert hi, conjTranspose_smul,
    smul_mul_smul_comm, star_sgn, sgn_sq, one_smul, conjTranspose_mul, mul_assoc, ← mul_assoc
    (M.a i)ᴴ, ← num]
  have h1 : M.num i * M.A J = M.A J * M.num i :=
    M.commute_A fun k hk => M.num_comm fun h => hi (h ▸ hk)
  have h2 : M.num i * (M.A J)ᴴ = (M.A J)ᴴ * M.num i := by
    have := congrArg conjTranspose h1
    have hn : (M.num i)ᴴ = M.num i := by rw [num, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, conjTranspose_mul, hn] at this
    exact this.symm
  rw [← mul_assoc, ← h2, mul_assoc]

/-- `‖A_I‖ ≤ 1`: `1 - A_I A_I†` is positive semidefinite. -/
lemma one_sub_A_AH (I : Finset β) : (1 - M.A I * (M.A I)ᴴ).PosSemidef := by
  induction I using Finset.induction_on_max with
  | empty => simpa [A_empty] using PosSemidef.zero
  | insert m s hs ih =>
    rw [M.A_insert hs, conjTranspose_mul]
    have e : 1 - M.a m * M.A s * ((M.A s)ᴴ * (M.a m)ᴴ) =
        (M.a m)ᴴ * M.a m + M.a m * (1 - M.A s * (M.A s)ᴴ) * (M.a m)ᴴ := by
      have hc := M.car m m
      rw [ite_eq_left rfl] at hc
      rw [mul_sub, sub_mul, mul_one, ← hc]
      simp only [mul_assoc]
      abel
    rw [e]
    exact (posSemidef_conjTranspose_mul_self _).add (ih.mul_mul_conjTranspose_same _)

lemma sgn_insert_self {m : β} {s : Finset β} (hs : ∀ x ∈ s, x < m) : sgn (insert m s) m = 1 := by
  have : (insert m s).filter (m < ·) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact lt_irrefl _
    · exact not_lt.mpr (hs x hx).le
  simp [sgn, this]

lemma sgn_insert_of_mem {m i : β} {s : Finset β} (hs : ∀ x ∈ s, x < m) (hi : i ∈ s) :
    sgn (insert m s) i = -sgn s i := by
  have hm : m ∉ s := fun hm => lt_irrefl _ (hs m hm)
  have : (insert m s).filter (i < ·) = insert m (s.filter (i < ·)) := by
    rw [Finset.filter_insert, ite_eq_left (hs i hi)]
  rw [sgn, sgn, this, Finset.card_insert_of_notMem (by simp [hm]), pow_succ]
  ring

/-! ## The commutator identity -/

lemma aH_mul_comm {i k : β} {Y : Matrix n n ℂ} (hY : Y * M.a i = -(M.a i * Y)) :
    M.a i * ((M.a k)ᴴ * Y) - (M.a k)ᴴ * Y * M.a i = if k = i then Y else 0 := by
  rw [mul_assoc, hY, mul_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm,
    M.car k i]
  split_ifs <;> simp

lemma mul_a_comm {i k : β} {Z : Matrix n n ℂ} (hZ : M.a i * Z = -(Z * M.a i)) :
    M.a i * (Z * M.a k) - Z * M.a k * M.a i = 0 := by
  rw [← mul_assoc, hZ, neg_mul, mul_assoc, mul_assoc, M.anti k i, mul_neg, sub_self]

lemma a_XH (i k : β) : M.a i * (M.X k)ᴴ = -((M.X k)ᴴ * M.a i) := by
  have h := congrArg conjTranspose (M.X_antiH k i)
  simp only [conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose] at h
  exact h

/-- **Lemma 4.2.** `[H, a_i] = -(Σ_j E_ij a_j + X_i)`. -/
theorem H_comm_a (i : β) : M.H * M.a i - M.a i * M.H = -(∑ j, M.E i j • M.a j + M.X i) := by
  have hK : M.a i * M.K - M.K * M.a i = 0 := by rw [M.K_comm i, sub_self]
  have hb : M.a i * M.bathH - M.bathH * M.a i = ∑ j, M.E i j • M.a j := by
    rw [bathH, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, M.aH_mul_comm (M.anti j i), ite_eq_left rfl]
    · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, M.aH_mul_comm (M.anti j i), ite_eq_right hk,
        smul_zero]
  have hh : M.a i * M.hybH - M.hybH * M.a i = M.X i := by
    rw [hybH, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · rw [mul_add, add_mul, add_sub_add_comm, M.aH_mul_comm (M.X_anti i i), ite_eq_left rfl,
        M.mul_a_comm (M.a_XH i i), add_zero]
    · rw [mul_add, add_mul, add_sub_add_comm, M.aH_mul_comm (M.X_anti k i), ite_eq_right hk,
        M.mul_a_comm (M.a_XH i k), add_zero]
  rw [H, mul_add, mul_add, add_mul, add_mul, neg_add, ← hb, ← hh]
  have : M.a i * M.K = M.K * M.a i := (M.K_comm i).symm
  rw [this]
  abel

/-- `[a_i, H] = Σ_j E_ij a_j + X_i`. -/
noncomputable def D (i : β) : Matrix n n ℂ := ∑ j, M.E i j • M.a j + M.X i

lemma a_comm_H (i : β) : M.a i * M.H - M.H * M.a i = M.D i := by
  rw [D, ← neg_neg (∑ j, M.E i j • M.a j + M.X i), ← M.H_comm_a i, neg_sub]

lemma odd_D (i : β) : M.Odd (M.D i) :=
  (Odd.sum M _ fun j _ => (M.odd_a j).smul M _).add M (M.odd_X i)

/-- The bath-replacement contribution `B_I`. -/
noncomputable def B (I : Finset β) : Matrix n n ℂ :=
  ∑ i ∈ I, ∑ j, (sgn I i * M.E i j) • (M.a j * M.A (I.erase i))

/-- The hybridization contribution `C_I`. -/
noncomputable def C (I : Finset β) : Matrix n n ℂ := ∑ i ∈ I, sgn I i • (M.X i * M.A (I.erase i))

lemma comm_A_sum (I : Finset β) :
    M.A I * M.H - M.H * M.A I = ∑ i ∈ I, sgn I i • (M.D i * M.A (I.erase i)) := by
  induction I using Finset.induction_on_max with
  | empty => simp [A_empty]
  | insert m s hs ih =>
    have hm : m ∉ s := fun hm => lt_irrefl _ (hs m hm)
    have e : M.A (insert m s) * M.H - M.H * M.A (insert m s) =
        M.a m * (M.A s * M.H - M.H * M.A s) + (M.a m * M.H - M.H * M.a m) * M.A s := by
      rw [M.A_insert hs]; noncomm_ring
    rw [e, ih, M.a_comm_H, Finset.sum_insert hm, sgn_insert_self hs, Finset.erase_insert hm,
      one_smul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ m := fun h => lt_irrefl _ (h ▸ hs i hi)
    rw [mul_smul_comm, ← mul_assoc, (M.odd_D i).comm M m, neg_mul, mul_assoc,
      ← M.A_insert (fun x hx => hs x (Finset.mem_of_mem_erase hx)),
      Finset.erase_insert_of_ne (Ne.symm hne), sgn_insert_of_mem hs hi, neg_smul, smul_neg]

/-- **Lemma 4.3 (commutator identity).** `[A_I, H] = B_I + C_I`. -/
theorem commutator_identity (I : Finset β) : M.A I * M.H - M.H * M.A I = M.B I + M.C I := by
  rw [comm_A_sum, B, C, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D, add_mul, smul_add, Finset.sum_mul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_smul]

/-- `B_I` as in Eq. (4.19): replacements `i → j ∉ I ∖ {i}` with the signs
    `ε_I(i,j) = s_I(i) s_{I^(i→j)}(j)`; only `j` in the band of `i` contribute (`E_band`). -/
theorem B_eq (I : Finset β) : M.B I = ∑ i ∈ I, ∑ j ∈ Finset.univ.filter (· ∉ I.erase i),
    (sgn I i * sgn (insert j (I.erase i)) j * M.E i j) • M.A (insert j (I.erase i)) := by
  rw [B]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I.erase i
  · rw [ite_eq_right (not_not.mpr hj), M.a_mul_A_of_mem hj, smul_zero]
  · rw [ite_eq_left hj, M.a_mul_A_of_notMem hj, smul_smul]; ring_nf

/-! ## Weighted joint occupations -/

/-- `X ↦ X S` as a vector, so that `⟪vec S X, vec S Y⟫ = Tr (S S† X† Y)` (`inner_vec`). -/
noncomputable def vec (S X : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 fun p => (X * S) p.1 p.2

lemma inner_vec (S X Y : Matrix n n ℂ) :
    inner ℂ (vec S X) (vec S Y) = (S * Sᴴ * (Xᴴ * Y)).trace := by
  have e : (S * Sᴴ * (Xᴴ * Y)).trace = ((X * S)ᴴ * (Y * S)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm S]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e]
  simp only [vec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma vec_zero (S : Matrix n n ℂ) : vec S 0 = 0 := by ext p; simp [vec]

lemma vec_add (S X Y : Matrix n n ℂ) : vec S (X + Y) = vec S X + vec S Y := by
  ext p; simp [vec, add_mul]

lemma vec_smul (S X : Matrix n n ℂ) (c : ℂ) : vec S (c • X) = c • vec S X := by
  ext p; simp [vec]

lemma vec_sum {ι : Type*} (S : Matrix n n ℂ) (s : Finset ι) (X : ι → Matrix n n ℂ) :
    vec S (∑ i ∈ s, X i) = ∑ i ∈ s, vec S (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p; simp [vec]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, vec_add, ih]

lemma norm_vec_sq (S X : Matrix n n ℂ) : ‖vec S X‖ ^ 2 = (S * Sᴴ * (Xᴴ * X)).trace.re := by
  rw [← inner_vec, inner_self_eq_norm_sq_to_K]; norm_cast

variable (h : ℕ → ℝ) (ρ : Matrix n n ℂ) {S : Matrix n n ℂ}

/-- `h(I) = Σ_{i ∈ I} h_{d(i)}`. -/
noncomputable def hI (I : Finset β) : ℝ := ∑ i ∈ I, h (M.depth i)

/-- The band profile `q_ℓ = |{i ∈ I : ℓ(i) = ℓ}|` of `I`. -/
def prof (I : Finset β) : Fin (M.L + 1) → ℕ := fun ℓ => (I.filter (M.band · = ℓ)).card

/-- The joint occupation `x_I = Tr (ρ A_I† A_I) = Tr (ρ ∏_{i ∈ I} n_i)`. -/
noncomputable def occI (I : Finset β) : ℝ := (ρ * ((M.A I)ᴴ * M.A I)).trace.re

/-- The weighted joint occupation `F_q = Σ_{I ∼ q} e^{2λh(I)} x_I`, Eq. (4.11), `λ = 1/4`. -/
noncomputable def F (q : Fin (M.L + 1) → ℕ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (M.prof · = q), Real.exp (M.hI h I / 2) * M.occI ρ I

/-- The commutator contribution `Δ_I = Re Tr (ρ A_I† [H, A_I])`, Eq. (4.21). -/
noncomputable def Δ (I : Finset β) : ℝ := (ρ * ((M.A I)ᴴ * (M.H * M.A I - M.A I * M.H))).trace.re

/-- `α_q = Σ_ℓ q_ℓ ω_ℓ`. -/
noncomputable def α (q : Fin (M.L + 1) → ℕ) : ℝ := ∑ ℓ, (q ℓ : ℝ) * M.ωl ℓ

lemma hI_insert {i : β} {J : Finset β} (hi : i ∉ J) :
    M.hI h (insert i J) = M.hI h J + h (M.depth i) := by
  rw [hI, hI, Finset.sum_insert hi, add_comm]

lemma prof_insert {i : β} {J : Finset β} (hi : i ∉ J) :
    M.prof (insert i J) = M.prof J + Pi.single (M.band i) 1 := by
  funext ℓ
  simp only [prof, Pi.add_apply, Finset.filter_insert]
  by_cases h : M.band i = ℓ
  · subst h; rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [hi])]; simp
  · rw [ite_eq_right h, Pi.single_apply, ite_eq_right (Ne.symm h), add_zero]

lemma occI_eq (hρ : ρ = S * Sᴴ) (I : Finset β) : M.occI ρ I = ‖vec S (M.A I)‖ ^ 2 := by
  rw [occI, norm_vec_sq, hρ]

lemma occI_insert (hρ : ρ = S * Sᴴ) {i : β} {J : Finset β} (hi : i ∉ J) :
    M.occI ρ (insert i J) = ‖vec S (M.a i * M.A J)‖ ^ 2 := by
  rw [M.occI_eq ρ hρ, M.a_mul_A_of_notMem hi, vec_smul, norm_smul]
  have : ‖sgn (insert i J) i‖ = 1 := by
    rcases neg_one_pow_eq_or ℂ ((insert i J).filter (i < ·)).card with h | h <;> simp [sgn, h]
  rw [this, one_mul]

lemma occI_nonneg (hρ : ρ = S * Sᴴ) (I : Finset β) : 0 ≤ M.occI ρ I := by
  rw [M.occI_eq ρ hρ]; positivity

/-- **Corollary 4.4.** -/
theorem sum_Δ (q : Fin (M.L + 1) → ℕ) :
    -∑ I ∈ Finset.univ.filter (M.prof · = q), Real.exp (M.hI h I / 2) * M.Δ ρ I =
      ∑ I ∈ Finset.univ.filter (M.prof · = q),
          Real.exp (M.hI h I / 2) * (ρ * ((M.A I)ᴴ * M.B I)).trace.re +
        ∑ I ∈ Finset.univ.filter (M.prof · = q),
          Real.exp (M.hI h I / 2) * (ρ * ((M.A I)ᴴ * M.C I)).trace.re := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Δ, ← mul_add, ← mul_neg, ← Complex.add_re, ← trace_add, ← mul_add, ← mul_add,
    ← commutator_identity, ← Complex.neg_re, ← trace_neg, ← mul_neg, ← mul_neg, neg_sub]

/-! ## Regrouping by band profile -/

lemma sum_erase {R : Type*} [AddCommMonoid R] (t : β → Prop) [DecidablePred t]
    (P P' : Finset β → Prop) [DecidablePred P] [DecidablePred P']
    (hP : ∀ J i, t i → i ∉ J → (P (insert i J) ↔ P' J)) (f : Finset β → β → R) :
    ∑ I ∈ Finset.univ.filter P, ∑ i ∈ I.filter t, f (I.erase i) i =
      ∑ J ∈ Finset.univ.filter P', ∑ i ∈ Finset.univ.filter (fun i => t i ∧ i ∉ J), f J i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun y _ => ⟨insert y.2 y.1, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨hPI, hiI, hi⟩ := hx
    exact ⟨(hP _ i hi (Finset.notMem_erase i I)).mp (by rwa [Finset.insert_erase hiI]), hi,
      Finset.notMem_erase i I⟩
  · rintro ⟨J, i⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨hPJ, hi, hiJ⟩ := hy
    exact ⟨(hP J i hi hiJ).mpr hPJ, Finset.mem_insert_self i J, hi⟩
  · rintro ⟨I, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.insert_erase hx.2.1]
  · rintro ⟨J, i⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [Finset.erase_insert hy.2.2]
  · intro x _; rfl

/-- Removing one mode of band `ℓ` from `I ∼ q` gives `J ∼ q - e_ℓ`. -/
lemma sum_prof {R : Type*} [AddCommMonoid R] (q : Fin (M.L + 1) → ℕ) (f : Finset β → β → R) :
    ∑ I ∈ Finset.univ.filter (M.prof · = q), ∑ i ∈ I, f (I.erase i) i =
      ∑ ℓ, if 0 < q ℓ then ∑ J ∈ Finset.univ.filter (M.prof · = q - Pi.single ℓ 1),
        ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J), f J i else 0 := by
  have e : ∀ I : Finset β, ∑ i ∈ I, f (I.erase i) i =
      ∑ ℓ, ∑ i ∈ I.filter (M.band · = ℓ), f (I.erase i) i := fun I =>
    (Finset.sum_fiberwise I M.band _).symm
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with hq
  · refine sum_erase _ _ _ (fun J i hi hiJ => ?_) f
    rw [M.prof_insert hiJ, hi, funext_iff, funext_iff]
    refine forall_congr' fun k => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs with hk
    · subst hk; omega
    · omega
  · refine Finset.sum_eq_zero fun I hI => Finset.sum_eq_zero fun i hi => ?_
    exfalso
    rw [Finset.mem_filter] at hI
    have : 0 < M.prof I ℓ := Finset.card_pos.mpr ⟨i, hi⟩
    rw [hI.2] at this
    exact hq this

lemma sum_ωl (I : Finset β) : ∑ i ∈ I, M.ωl (M.band i) = M.α (M.prof I) := by
  rw [← Finset.sum_fiberwise I M.band, α]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    nsmul_eq_mul, prof]

lemma trace_eq_inner (hρ : ρ = S * Sᴴ) (X Y : Matrix n n ℂ) :
    (ρ * (Xᴴ * Y)).trace = inner ℂ (vec S X) (vec S Y) := by rw [inner_vec, hρ]

lemma trace_nonneg_of_psd (hρ : ρ = S * Sᴴ) {Y : Matrix n n ℂ} (hY : Y.PosSemidef)
    (Z : Matrix n n ℂ) : 0 ≤ (ρ * (Zᴴ * Y * Z)).trace.re := by
  have h1 : (ρ * (Zᴴ * Y * Z)).trace = ((Z * S)ᴴ * Y * (Z * S)).trace := by
    rw [hρ, Matrix.mul_assoc, trace_mul_comm S]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hY.conjTranspose_mul_mul_same (Z * S)).trace_nonneg).1

lemma AH_mul_B (I : Finset β) : (M.A I)ᴴ * M.B I =
    ∑ i ∈ I, ∑ j, M.E i j • ((M.a i * M.A (I.erase i))ᴴ * (M.a j * M.A (I.erase i))) := by
  rw [B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.A_erase hi, conjTranspose_smul, star_sgn, mul_smul_comm, smul_mul_assoc, smul_smul,
    show sgn I i * M.E i j * sgn I i = (sgn I i * sgn I i) * M.E i j by ring, sgn_sq, one_mul]

/-- The term `Σ_{i ∈ band ℓ, j} e^{(h(J) + h_i)/2} E_ij Tr (ρ (a_i A_J)† a_j A_J)` of Eq. (4.28),
    `tr[(e^{λD_ℓ} E_ℓ e^{-λD_ℓ}) M^{Jℓ}]` in our convention. -/
noncomputable def bathTerm (J : Finset β) (ℓ : Fin (M.L + 1)) : ℂ :=
  ∑ i ∈ Finset.univ.filter (M.band · = ℓ), ∑ j,
    ((Real.exp ((M.hI h J + h (M.depth i)) / 2) : ℝ) : ℂ) * M.E i j *
      (ρ * ((M.a i * M.A J)ᴴ * (M.a j * M.A J))).trace

/-- **Lemma 4.5 (single-particle bath-energy bound).** -/
theorem bath_energy (hρ : ρ = S * Sᴴ) (hh1 : h 1 = 0) (hh : ∀ d, |h (d + 1) - h d| ≤ 1)
    (J : Finset β) (ℓ : Fin (M.L + 1)) :
    M.ωl ℓ / 2 * ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
        Real.exp (M.hI h (insert i J) / 2) * M.occI ρ (insert i J) ≤
      (M.bathTerm h ρ J ℓ).re := by
  set v : n × n → β → ℂ := fun p i => if M.band i = ℓ then
    (Real.exp ((M.hI h J + h (M.depth i)) / 4) : ℂ) * (M.a i * M.A J * S) p.1 p.2 else 0 with hv
  have key : ∀ p, M.ωl ℓ / 2 * ∑ i, ‖v p i‖ ^ 2 ≤ (∑ i, ∑ j, star (v p i) *
      ((Real.exp (h (M.depth i) / 4) * Real.exp (-(h (M.depth j) / 4)) : ℝ) * M.E i j) *
        v p j).re := fun p =>
    M.pos h hh1 hh ℓ (v p) (fun i hi => by simp [hv, hi])
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => key p)
  have hL : ∑ p, M.ωl ℓ / 2 * ∑ i, ‖v p i‖ ^ 2 = M.ωl ℓ / 2 *
      ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
        Real.exp (M.hI h (insert i J) / 2) * M.occI ρ (insert i J) := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : M.band i = ℓ
    · have e1 : ∑ p, ‖v p i‖ ^ 2 = Real.exp ((M.hI h J + h (M.depth i)) / 4) ^ 2 *
          ‖vec S (M.a i * M.A J)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hv]
        simp only [ite_eq_left hb, norm_mul, Complex.norm_real, mul_pow, vec,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [e1]
      by_cases hiJ : i ∈ J
      · rw [ite_eq_right (fun h => h.2 hiJ), M.a_mul_A_of_mem hiJ, vec_zero]
        simp
      · rw [ite_eq_left ⟨hb, hiJ⟩, ← M.occI_insert ρ hρ hiJ, M.hI_insert h hiJ,
          ← Real.exp_natCast_mul]
        congr 2; push_cast; ring
    · rw [ite_eq_right (fun h => hb h.1)]
      simp [hv, hb]
  have hR : ∑ p, (∑ i, ∑ j, star (v p i) *
      ((Real.exp (h (M.depth i) / 4) * Real.exp (-(h (M.depth j) / 4)) : ℝ) * M.E i j) *
        v p j).re = (M.bathTerm h ρ J ℓ).re := by
    rw [← Complex.re_sum, bathTerm, Finset.sum_filter]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    by_cases hb : M.band i = ℓ
    · rw [ite_eq_left hb]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hbj : M.band j = ℓ
      · rw [trace_eq_inner ρ hρ, vec, vec, EuclideanSpace.inner_toLp_toLp, dotProduct,
          Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hv, hb, hbj, ite_true, star_mul', Complex.star_def, Complex.conj_ofReal,
          Pi.star_apply]
        have e : ((Real.exp (h (M.depth i) / 4) * Real.exp (-(h (M.depth j) / 4)) : ℝ) : ℂ) *
            (Real.exp ((M.hI h J + h (M.depth i)) / 4) : ℂ) *
              (Real.exp ((M.hI h J + h (M.depth j)) / 4) : ℂ) =
            (Real.exp ((M.hI h J + h (M.depth i)) / 2) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          simp only [← Real.exp_add]
          congr 1
          ring
        rw [← e]
        ring
      · have hE : M.E i j = 0 := M.E_band i j (by rw [hb]; exact Ne.symm hbj)
        simp [hE]
    · rw [ite_eq_right hb]
      simp [hv, hb]
  rw [← hL, ← hR]
  convert hsum using 2

/-- **Lemma 4.6 (lower bound on the bath term).** -/
theorem bath_lower (hρ : ρ = S * Sᴴ) (hh1 : h 1 = 0) (hh : ∀ d, |h (d + 1) - h d| ≤ 1)
    (q : Fin (M.L + 1) → ℕ) :
    M.α q / 2 * M.F h ρ q ≤ ∑ I ∈ Finset.univ.filter (M.prof · = q),
      Real.exp (M.hI h I / 2) * (ρ * ((M.A I)ᴴ * M.B I)).trace.re := by
  set f : Finset β → β → ℂ := fun J i => ∑ j,
    ((Real.exp ((M.hI h J + h (M.depth i)) / 2) : ℝ) : ℂ) * M.E i j *
      (ρ * ((M.a i * M.A J)ᴴ * (M.a j * M.A J))).trace with hf
  have h1 : ∑ I ∈ Finset.univ.filter (M.prof · = q),
      Real.exp (M.hI h I / 2) * (ρ * ((M.A I)ᴴ * M.B I)).trace.re =
      (∑ I ∈ Finset.univ.filter (M.prof · = q), ∑ i ∈ I, f (I.erase i) i).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Complex.re_sum, AH_mul_B, Finset.mul_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hf, Finset.mul_sum, trace_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← M.hI_insert h (Finset.notMem_erase i I), Finset.insert_erase hi, mul_smul_comm,
      trace_smul, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]
  have h2 : ∀ J ℓ, ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J), f J i =
      M.bathTerm h ρ J ℓ := by
    intro J ℓ
    rw [bathTerm, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hb : M.band i = ℓ
    · by_cases hiJ : i ∈ J
      · rw [ite_eq_right (fun h => h.2 hiJ), ite_eq_left hb]
        symm; simp [M.a_mul_A_of_mem hiJ]
      · rw [ite_eq_left ⟨hb, hiJ⟩, ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb h.1), ite_eq_right hb]
  rw [h1, M.sum_prof q f, Complex.re_sum]
  set g : Finset β → β → ℝ := fun J i =>
    M.ωl (M.band i) / 2 * (Real.exp (M.hI h (insert i J) / 2) * M.occI ρ (insert i J)) with hg
  have h3 : M.α q / 2 * M.F h ρ q = ∑ ℓ, if 0 < q ℓ then
      ∑ J ∈ Finset.univ.filter (M.prof · = q - Pi.single ℓ 1),
        ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J), g J i else 0 := by
    rw [← M.sum_prof q g, F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.mp hI).2.symm, ← sum_ωl, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hg, Finset.insert_erase hi]
  rw [h3]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  split_ifs with hq
  · rw [Complex.re_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    rw [h2]
    refine le_trans (le_of_eq ?_) (M.bath_energy h ρ hρ hh1 hh J ℓ)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hg]
    beta_reduce
    rw [(Finset.mem_filter.mp hi).2.1]
  · simp

/-- **Lemma 4.7 (upper bound on the source term).** -/
theorem source_upper (hρ : ρ = S * Sᴴ) (hh1 : h 1 = 0) (q : Fin (M.L + 1) → ℕ) :
    ‖∑ I ∈ Finset.univ.filter (M.prof · = q),
        (Real.exp (M.hI h I / 2) : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace‖ ≤
      √(M.α q) * √(M.F h ρ q) *
        √(∑ ℓ, if 0 < q ℓ then M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0) := by
  set P := Finset.univ.filter (M.prof · = q) with hP
  set u : Finset β → EuclideanSpace ℂ (n × n) := fun I => vec S (M.A I)
  set c : Finset β → EuclideanSpace ℂ (n × n) := fun I => vec S (M.C I)
  set w : Finset β → ℝ := fun I => Real.exp (M.hI h I / 2)
  have hωpos : ∀ ℓ, 0 < M.ωl ℓ := fun ℓ => mul_pos (pow_pos two_pos _) M.ω_pos
  -- first Cauchy-Schwarz
  have hCS : ‖∑ I ∈ P, (w I : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace‖ ≤
      √(∑ I ∈ P, w I * ‖u I‖ ^ 2) * √(∑ I ∈ P, w I * ‖c I‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    have e : ∀ I ∈ P, ‖(w I : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace‖ ≤
        (√(w I) * ‖u I‖) * (√(w I) * ‖c I‖) := fun I _ => by
      rw [trace_eq_inner ρ hρ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc w I * ‖inner ℂ (u I) (c I)‖ ≤ w I * (‖u I‖ * ‖c I‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.exp_pos _).le
        _ = _ := by
            rw [show (√(w I) * ‖u I‖) * (√(w I) * ‖c I‖) = (√(w I) * √(w I)) * (‖u I‖ * ‖c I‖) by
              ring, Real.mul_self_sqrt (Real.exp_pos _).le]
    refine (Finset.sum_le_sum e).trans ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq P (fun I => √(w I) * ‖u I‖) (fun I => √(w I) * ‖c I‖)
    rw [← Real.sqrt_mul
      (Finset.sum_nonneg fun I _ => mul_nonneg (Real.exp_pos _).le (by positivity))]
    refine Real.le_sqrt_of_sq_le ?_
    convert this using 2 <;> refine Finset.sum_congr rfl fun I _ => ?_ <;>
      rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
  have hu : ∑ I ∈ P, w I * ‖u I‖ ^ 2 = M.F h ρ q := by
    rw [F]; refine Finset.sum_congr rfl fun I _ => ?_; rw [M.occI_eq ρ hρ]
  -- second Cauchy-Schwarz
  have hc : ∀ I ∈ P, ‖c I‖ ^ 2 ≤ M.α q *
      ∑ i ∈ I, ‖vec S (M.X i * M.A (I.erase i))‖ ^ 2 / M.ωl (M.band i) := by
    intro I hI
    have hn : ‖c I‖ ≤ ∑ i ∈ I, ‖vec S (M.X i * M.A (I.erase i))‖ := by
      simp only [c, C, vec_sum, vec_smul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      have : ‖sgn I i‖ = 1 := by
        rcases neg_one_pow_eq_or ℂ (I.filter (i < ·)).card with h | h <;> simp [sgn, h]
      rw [this, one_mul]
    have hα : M.α q = ∑ i ∈ I, M.ωl (M.band i) := by
      rw [sum_ωl, (Finset.mem_filter.mp hI).2]
    have := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => √(M.ωl (M.band i)))
      (fun i => ‖vec S (M.X i * M.A (I.erase i))‖ / √(M.ωl (M.band i)))
    have e1 : ∑ i ∈ I, √(M.ωl (M.band i)) *
        (‖vec S (M.X i * M.A (I.erase i))‖ / √(M.ωl (M.band i))) =
        ∑ i ∈ I, ‖vec S (M.X i * M.A (I.erase i))‖ :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hωpos _)).ne']
    rw [e1] at this
    calc ‖c I‖ ^ 2 ≤ (∑ i ∈ I, ‖vec S (M.X i * M.A (I.erase i))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := this
      _ = _ := by
          rw [hα]; congr 1
          · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hωpos _).le
          · exact Finset.sum_congr rfl fun i _ => by
              rw [div_pow, Real.sq_sqrt (hωpos _).le]
  -- regroup and use `Σ X_i† X_i ≤ ξ_ℓ`
  have hX : ∀ (J : Finset β) ℓ, ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
      Real.exp (M.hI h (insert i J) / 2) * (‖vec S (M.X i * M.A J)‖ ^ 2 / M.ωl ℓ) ≤
        M.ξ ℓ / M.ωl ℓ * (Real.exp (M.hI h J / 2) * M.occI ρ J) := by
    intro J ℓ
    have e : ∀ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
        Real.exp (M.hI h (insert i J) / 2) * (‖vec S (M.X i * M.A J)‖ ^ 2 / M.ωl ℓ) =
          Real.exp (M.hI h J / 2) / M.ωl ℓ * ‖vec S (M.X i * M.A J)‖ ^ 2 := by
      intro i hi
      rw [M.hI_insert h (Finset.mem_filter.mp hi).2.2]
      by_cases hd : M.depth i = 1
      · rw [hd, hh1, add_zero]; ring
      · rw [M.X_depth i hd, zero_mul, vec_zero]; simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have h4 : ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
        ‖vec S (M.X i * M.A J)‖ ^ 2 ≤ ∑ i ∈ Finset.univ.filter (M.band · = ℓ),
          ‖vec S (M.X i * M.A J)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
        (fun _ _ _ => by positivity)
    have h5 : ∑ i ∈ Finset.univ.filter (M.band · = ℓ), ‖vec S (M.X i * M.A J)‖ ^ 2 ≤
        M.ξ ℓ * M.occI ρ J := by
      have h6 := trace_nonneg_of_psd ρ hρ (M.X_le ℓ) (M.A J)
      have e2 : ∑ i ∈ Finset.univ.filter (M.band · = ℓ), ‖vec S (M.X i * M.A J)‖ ^ 2 =
          (ρ * ((M.A J)ᴴ * (∑ i ∈ Finset.univ.filter (M.band · = ℓ), (M.X i)ᴴ * M.X i) *
            M.A J)).trace.re := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_vec_sq, ← hρ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [e2, occI]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Matrix.mul_one] at h6
      simp only [Complex.real_smul, Complex.re_ofReal_mul] at h6
      linarith
    have hpos : 0 ≤ Real.exp (M.hI h J / 2) / M.ωl ℓ := div_nonneg (Real.exp_pos _).le (hωpos ℓ).le
    calc Real.exp (M.hI h J / 2) / M.ωl ℓ * ∑ i ∈ Finset.univ.filter
          (fun i => M.band i = ℓ ∧ i ∉ J), ‖vec S (M.X i * M.A J)‖ ^ 2
        ≤ Real.exp (M.hI h J / 2) / M.ωl ℓ * (M.ξ ℓ * M.occI ρ J) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) hpos
      _ = _ := by ring
  have hc2 : ∑ I ∈ P, w I * ‖c I‖ ^ 2 ≤ M.α q *
      ∑ ℓ, if 0 < q ℓ then M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0 := by
    have hαnn : 0 ≤ M.α q :=
      Finset.sum_nonneg fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hωpos ℓ).le
    calc ∑ I ∈ P, w I * ‖c I‖ ^ 2 ≤ ∑ I ∈ P, w I * (M.α q *
          ∑ i ∈ I, ‖vec S (M.X i * M.A (I.erase i))‖ ^ 2 / M.ωl (M.band i)) :=
          Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (hc I hI) (Real.exp_pos _).le
      _ = M.α q * ∑ I ∈ P, ∑ i ∈ I, Real.exp (M.hI h (insert i (I.erase i)) / 2) *
          (‖vec S (M.X i * M.A (I.erase i))‖ ^ 2 / M.ωl (M.band i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.insert_erase hi]; ring
      _ = M.α q * ∑ ℓ, if 0 < q ℓ then ∑ J ∈ Finset.univ.filter (M.prof · = q - Pi.single ℓ 1),
          ∑ i ∈ Finset.univ.filter (fun i => M.band i = ℓ ∧ i ∉ J),
            Real.exp (M.hI h (insert i J) / 2) * (‖vec S (M.X i * M.A J)‖ ^ 2 / M.ωl (M.band i))
          else 0 := by
          rw [M.sum_prof q (fun J i => Real.exp (M.hI h (insert i J) / 2) *
            (‖vec S (M.X i * M.A J)‖ ^ 2 / M.ωl (M.band i)))]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) hαnn
          split_ifs with hq
          · rw [F, Finset.mul_sum]
            refine Finset.sum_le_sum fun J _ => ?_
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (hX J ℓ)
            rw [(Finset.mem_filter.mp hi).2.1]
          · exact le_rfl
  have hαnn : 0 ≤ M.α q :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hωpos ℓ).le
  refine hCS.trans ?_
  rw [hu]
  calc √(M.F h ρ q) * √(∑ I ∈ P, w I * ‖c I‖ ^ 2) ≤ √(M.F h ρ q) * √(M.α q *
        ∑ ℓ, if 0 < q ℓ then M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc2) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hαnn]; ring

/-- **Corollary 4.8 (recursion formula with commutator contribution).** -/
theorem recursion (hρ : ρ = S * Sᴴ) (hh1 : h 1 = 0) (hh : ∀ d, |h (d + 1) - h d| ≤ 1)
    (q : Fin (M.L + 1) → ℕ) :
    M.α q / 2 * M.F h ρ q +
        ∑ I ∈ Finset.univ.filter (M.prof · = q), Real.exp (M.hI h I / 2) * M.Δ ρ I ≤
      √(M.α q * M.F h ρ q) *
        √(∑ ℓ, if 0 < q ℓ then M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0) := by
  have h1 := M.sum_Δ h ρ q
  have h2 := M.bath_lower h ρ hρ hh1 hh q
  have h3 := M.source_upper h ρ hρ hh1 q
  have h4 : ∑ I ∈ Finset.univ.filter (M.prof · = q),
      Real.exp (M.hI h I / 2) * (ρ * ((M.A I)ᴴ * M.C I)).trace.re =
      (∑ I ∈ Finset.univ.filter (M.prof · = q),
        (Real.exp (M.hI h I / 2) : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace).re := by
    rw [Complex.re_sum]; simp only [Complex.re_ofReal_mul]
  have h5 := Complex.abs_re_le_norm (∑ I ∈ Finset.univ.filter (M.prof · = q),
    (Real.exp (M.hI h I / 2) : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace)
  have h6 := neg_abs_le (∑ I ∈ Finset.univ.filter (M.prof · = q),
    (Real.exp (M.hI h I / 2) : ℂ) * (ρ * ((M.A I)ᴴ * M.C I)).trace).re
  have hα : 0 ≤ M.α q := Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_pos (pow_pos two_pos _) M.ω_pos).le
  rw [Real.sqrt_mul hα]
  linarith

/-- The exponential moment bound `Σ_I e^{2λh(I)} x_I = Σ_q F_q` of Eq. (4.13). -/
noncomputable def moment : ℝ := ∑ I : Finset β, Real.exp (M.hI h I / 2) * M.occI ρ I

lemma moment_eq : M.moment h ρ = ∑ q ∈ Finset.univ.image M.prof, M.F h ρ q := by
  rw [moment]
  exact (Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_image_of_mem M.prof
    (Finset.mem_univ I)) _).symm

lemma diag_re_nonneg (hρ : ρ = S * Sᴴ) (x : n) : 0 ≤ (ρ x x).re := by
  rw [hρ]; exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose S).diag_nonneg).1

lemma exp_neg_le_half_pow {d : ℕ} (hd : 2 ≤ d) :
    Real.exp (-(8 * ((d : ℝ) - 1))) ≤ (1 / 2) ^ (d + 1) := by
  have h2 : (2 : ℝ) ^ (d + 1) ≤ Real.exp (8 * ((d : ℝ) - 1)) := by
    calc (2 : ℝ) ^ (d + 1) ≤ Real.exp 1 ^ (d + 1) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp ((d + 1 : ℕ) : ℝ) := Real.exp_one_pow _
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          push_cast; linarith
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) h2

namespace Frame

variable {M} (Φ : M.Frame)

lemma AH_A_diag (I : Finset β) :
    (M.A I)ᴴ * M.A I = diagonal fun x => if I ⊆ Φ.occ x then 1 else 0 := by
  induction I using Finset.induction_on with
  | empty => simp [A_empty, diagonal_one]
  | insert i J hi ih =>
    rw [M.AH_A_insert hi, ih, DepthModel.num, Φ.num, diagonal_mul_diagonal]
    congr 1; funext x
    simp only [Finset.insert_subset_iff]
    by_cases h1 : i ∈ Φ.occ x <;> by_cases h2 : J ⊆ Φ.occ x <;> simp [h1, h2]

/-- The depth-weighted occupation `D(x) = Σ_i h_{d(i)} x_i` of a basis state. -/
noncomputable def D (x : n) : ℝ := M.hI h (Φ.occ x)

/-- The exponential moment `Tr (ρ e^{2λ𝖣})`, `λ = 1/4`, Eq. (4.5). -/
noncomputable def expD : ℝ := ∑ x, Real.exp (Φ.D h x / 2) * (ρ x x).re

/-- The projection `P_𝕊` onto the basis states with `D(x) ≤ T`. -/
noncomputable def proj (T : ℝ) : Matrix n n ℂ := diagonal fun x => if Φ.D h x ≤ T then 1 else 0

lemma occI_frame (I : Finset β) :
    M.occI ρ I = ∑ x, if I ⊆ Φ.occ x then (ρ x x).re else 0 := by
  rw [occI, Φ.AH_A_diag, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag, mul_diagonal]
  split_ifs <;> simp

/-- **Eq. (4.10).** -/
theorem expD_le_moment (hρ : ρ = S * Sᴴ) : Φ.expD h ρ ≤ M.moment h ρ := by
  have e : M.moment h ρ = ∑ x, (ρ x x).re *
      ∑ I ∈ Finset.univ.filter (· ⊆ Φ.occ x), Real.exp (M.hI h I / 2) := by
    simp only [moment, Φ.occI_frame, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  rw [e, expD]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (diag_re_nonneg ρ hρ x)
  exact Finset.single_le_sum (f := fun I => Real.exp (M.hI h I / 2))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl⟩)

/-- **Theorem 4.1 (exponential moment to size of support), first part.** For
    `T ≥ 4 log(2/δ) + 2 log Tr (ρ e^{𝖣/2})`, the weight of `ρ` outside `𝕊 = {x : D(x) ≤ T}` is at
    most `δ²/4`. -/
theorem support_bound (hρ : ρ = S * Sᴴ) {δ T : ℝ} (hδ : 0 < δ)
    (hT : 4 * Real.log (2 / δ) + 2 * Real.log (Φ.expD h ρ) ≤ T) :
    ((1 - Φ.proj h T) * ρ).trace.re ≤ δ ^ 2 / 4 := by
  have e : ((1 - Φ.proj h T) * ρ).trace.re = ∑ x, if Φ.D h x ≤ T then 0 else (ρ x x).re := by
    rw [proj, ← diagonal_one, diagonal_sub, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag, diagonal_mul]
    split_ifs <;> simp
  have hm : ∀ x, (if Φ.D h x ≤ T then 0 else (ρ x x).re) ≤
      Real.exp (-T / 2) * (Real.exp (Φ.D h x / 2) * (ρ x x).re) := by
    intro x
    have h0 := diag_re_nonneg ρ hρ x
    split_ifs with hx
    · positivity
    · rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left h0 (Real.one_le_exp ?_)
      have := not_le.mp hx; linarith
  rw [e]
  refine (Finset.sum_le_sum fun x _ => hm x).trans ?_
  rw [← Finset.mul_sum, ← expD]
  have hE : 0 ≤ Φ.expD h ρ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (diag_re_nonneg ρ hρ x)
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have h1 : Real.exp (-T / 2) ≤ Real.exp (-(2 * Real.log (2 / δ)) - Real.log (Φ.expD h ρ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(2 * Real.log (2 / δ)) - Real.log (Φ.expD h ρ)) * Φ.expD h ρ =
        δ ^ 2 / 4 := by
      rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg, ← Real.log_rpow (by positivity),
        Real.exp_log (by positivity), div_mul_cancel₀ _ hpos.ne']
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
      norm_num
    calc Real.exp (-T / 2) * Φ.expD h ρ
        ≤ Real.exp (-(2 * Real.log (2 / δ)) - Real.log (Φ.expD h ρ)) * Φ.expD h ρ :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = δ ^ 2 / 4 := h2

/-- **Lemma B.1 (counting bound).** If `h_d ≥ min(d - 1, τ)`, `|β| e^{-8τ} ≤ 1`, at most `χ`
    residual-bath modes have any given depth, and the enlarged impurity (`2^c` states per
    occupation) together with the depth-one modes has at most `χ` modes, then
    `|{x : D(x) ≤ T}| ≤ e^{8T + 3χ}`. -/
theorem card_le {τ χ T : ℝ} (hτ : 0 ≤ τ) (hn : (Fintype.card β : ℝ) * Real.exp (-(8 * τ)) ≤ 1)
    (hh : ∀ d : ℕ, 1 ≤ d → min ((d : ℝ) - 1) τ ≤ h d) (hχ : 1 ≤ χ)
    (hχ1 : (Φ.c : ℝ) + (Finset.univ.filter (M.depth · = 1)).card ≤ χ)
    (hχd : ∀ d, ((Finset.univ.filter (M.depth · = d)).card : ℝ) ≤ χ) :
    ((Finset.univ.filter fun x => Φ.D h x ≤ T).card : ℝ) ≤ Real.exp (8 * T + 3 * χ) := by
  set g : β → ℝ := fun i => min ((M.depth i : ℝ) - 1) τ with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => le_min (by
    have := M.one_le_depth i; have : (1 : ℝ) ≤ M.depth i := by exact_mod_cast this
    linarith) hτ
  have hgh : ∀ R : Finset β, ∑ i ∈ R, g i ≤ M.hI h R := fun R =>
    Finset.sum_le_sum fun i _ => hh _ (M.one_le_depth i)
  set N : Finset (Finset β) := Finset.univ.filter (M.hI h · ≤ T)
  -- reduce to occupations
  have hc1 : (Finset.univ.filter fun x => Φ.D h x ≤ T).card ≤ N.card * 2 ^ Φ.c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Φ.occ) (t := N)]
    · rw [Finset.card_eq_sum_ones N, Finset.sum_mul, one_mul]
      refine Finset.sum_le_sum fun R _ => le_trans (Finset.card_le_card ?_) (Φ.fiber R)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, N] at hx ⊢
      exact hx
  have hc2 : (N.card : ℝ) ≤ Real.exp (8 * T) * ∏ i, (1 + Real.exp (-(8 * g i))) := by
    rw [Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    have hpos : ∀ R : Finset β, 0 ≤ Real.exp (8 * T) * ∏ i ∈ R, Real.exp (-(8 * g i)) :=
      fun R => by positivity
    refine le_trans (Finset.sum_le_sum fun R hR => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) fun R _ _ => hpos R)
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 := hgh R
    have h2 := (Finset.mem_filter.mp hR).2
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    linarith
  have hs1 : ∀ i, Real.exp (-(8 * g i)) ≤
      Real.exp (-(8 * ((M.depth i : ℝ) - 1))) + Real.exp (-(8 * τ)) := by
    intro i
    rcases le_total ((M.depth i : ℝ) - 1) τ with hle | hle
    · simp only [hg, min_eq_left hle]; linarith [Real.exp_pos (-(8 * τ))]
    · simp only [hg, min_eq_right hle]; linarith [Real.exp_pos (-(8 * ((M.depth i : ℝ) - 1)))]
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ M.depth i = 1),
      Real.exp (-(8 * ((M.depth i : ℝ) - 1))) ≤ χ := by
    set K := Finset.univ.sup M.depth + 1
    set ψ : ℕ → ℝ := fun d => if d = 1 then 0 else Real.exp (-(8 * ((d : ℝ) - 1))) with hψ
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ M.depth i = 1),
        Real.exp (-(8 * ((M.depth i : ℝ) - 1))) = ∑ i, ψ (M.depth i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hψ]
      split_ifs <;> rfl
    rw [e1, ← Finset.sum_fiberwise_of_maps_to' (t := Finset.range K)
      (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hχ0 : 0 ≤ χ := by linarith
    calc ∑ d ∈ Finset.range K, ((Finset.univ.filter (M.depth · = d)).card : ℝ) * ψ d
        ≤ ∑ d ∈ Finset.range K, χ * ((1 / 2 : ℝ) * (1 / 2) ^ d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_succ']
          rcases Nat.lt_or_ge d 2 with hd | hd
          · interval_cases d
            · have : (Finset.univ.filter (M.depth · = 0)).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h => by
                  have := M.one_le_depth i; omega)
              rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity
            · simp only [hψ, ite_true, mul_zero]; positivity
          · have hψd : ψ d = Real.exp (-(8 * ((d : ℝ) - 1))) := by
              simp only [hψ]; rw [ite_eq_right (by omega)]
            rw [hψd]
            exact mul_le_mul (hχd d) (exp_neg_le_half_pow hd) (Real.exp_pos _).le hχ0
      _ = χ * ((1 / 2) * ∑ d ∈ Finset.range K, (1 / 2 : ℝ) ^ d) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ χ * ((1 / 2) * 2) := by
          gcongr
          exact sum_geometric_two_le K
      _ = χ := by ring
  have hc3 : ∏ i, (1 + Real.exp (-(8 * g i))) ≤
      2 ^ (Finset.univ.filter (M.depth · = 1)).card * Real.exp (χ + 1) := by
    have hf : ∀ i ∈ (Finset.univ : Finset β), 1 + Real.exp (-(8 * g i)) ≤
        if M.depth i = 1 then 2 else Real.exp (Real.exp (-(8 * g i))) := by
      intro i _
      split_ifs with hd
      · have : g i = 0 := by simp only [hg, hd, Nat.cast_one, sub_self, min_eq_left hτ]
        rw [this]; norm_num
      · linarith [Real.add_one_le_exp (Real.exp (-(8 * g i)))]
    refine (Finset.prod_le_prod₀ (fun i _ => by positivity) hf).trans ?_
    rw [Finset.prod_ite, Finset.prod_const, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hcard : ((Finset.univ.filter (fun i => ¬ M.depth i = 1)).card : ℝ) *
        Real.exp (-(8 * τ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (Real.exp_pos _).le) hn
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ M.depth i = 1), Real.exp (-(8 * g i))
        ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ M.depth i = 1),
            (Real.exp (-(8 * ((M.depth i : ℝ) - 1))) + Real.exp (-(8 * τ))) :=
          Finset.sum_le_sum fun i _ => hs1 i
      _ = ∑ i ∈ Finset.univ.filter (fun i => ¬ M.depth i = 1),
            Real.exp (-(8 * ((M.depth i : ℝ) - 1))) +
          ((Finset.univ.filter (fun i => ¬ M.depth i = 1)).card : ℝ) * Real.exp (-(8 * τ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ χ + 1 := add_le_add hs2 hcard
  have hk : (2 : ℝ) ^ (Φ.c + (Finset.univ.filter (M.depth · = 1)).card) ≤ Real.exp χ := by
    calc (2 : ℝ) ^ (Φ.c + (Finset.univ.filter (M.depth · = 1)).card)
        ≤ Real.exp 1 ^ (Φ.c + (Finset.univ.filter (M.depth · = 1)).card) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp ((Φ.c + (Finset.univ.filter (M.depth · = 1)).card : ℕ) : ℝ) :=
          Real.exp_one_pow _
      _ ≤ Real.exp χ := Real.exp_le_exp.mpr (by push_cast; exact hχ1)
  calc ((Finset.univ.filter fun x => Φ.D h x ≤ T).card : ℝ) ≤ (N.card : ℝ) * 2 ^ Φ.c := by
        exact_mod_cast hc1
    _ ≤ Real.exp (8 * T) * (2 ^ (Finset.univ.filter (M.depth · = 1)).card *
          Real.exp (χ + 1)) * 2 ^ Φ.c := by
        gcongr
        exact hc2.trans (mul_le_mul_of_nonneg_left hc3 (Real.exp_pos _).le)
    _ = Real.exp (8 * T) * Real.exp (χ + 1) *
          2 ^ (Φ.c + (Finset.univ.filter (M.depth · = 1)).card) := by
        rw [pow_add]; ring
    _ ≤ Real.exp (8 * T) * Real.exp (χ + 1) * Real.exp χ := by gcongr
    _ = Real.exp (8 * T + 2 * χ + 1) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Frame

end DepthModel

end ImpurityComplexity.Jiang
