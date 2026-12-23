import ImpurityComplexity.DMFTFullSys

/-!
# Coupling a system to one more copy

`Sys.couple S A g` couples the system `S` through its operators `a_α` to a second system `A` by
`g (2m)⁻¹ ∑_α (a_α† b_α + b_α† a_α)`, where `b_α` are the operators of `A` with the parity string of
`S`. To second order in `g` the correlators of `S` change by
`(g/2m)² ∫ K_A(y) ⟨X a†a(y)⟩ dy` with the Green's function `K_A` of `A`, with a remainder
`O(g³)` that is uniform in the insertions `X` (`couple_step`). The systems `A` have no anomalous
correlators `⟨b b⟩` (`NoAnom`); `Sys.dbl` halves the Green's function of any system and removes its
anomalous correlators.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator

open private heat_kron_sum trace_heat_pos_re from ImpurityComplexity.DMFTUnconditional

variable {n b : Type*} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]

/-! ### Norms of Kronecker products -/

lemma norm_kron_one (X : Matrix n n ℂ) : ‖X ⊗ₖ (1 : Matrix b b ℂ)‖ ≤ ‖X‖ := by
  let φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n × b) (n × b) ℂ :=
    { toFun := fun X => X ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun X Y => add_kronecker _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, smul_kronecker,
        one_kronecker_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker,
          conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

lemma norm_one_kron (X : Matrix b b ℂ) : ‖(1 : Matrix n n ℂ) ⊗ₖ X‖ ≤ ‖X‖ := by
  let φ : Matrix b b ℂ →⋆ₐ[ℂ] Matrix (n × b) (n × b) ℂ :=
    { toFun := fun X => 1 ⊗ₖ X
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun X Y => kronecker_add _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul,
        one_kronecker_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker,
          conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

lemma norm_kron {X : Matrix n n ℂ} {Z : Matrix b b ℂ} (hX : ‖X‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) :
    ‖X ⊗ₖ Z‖ ≤ 1 := by
  have e : X ⊗ₖ Z = (X ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Z) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_kron_one X).trans hX)
    ((norm_one_kron Z).trans hZ) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

/-! ### Lists of insertions -/

lemma inv_even_left : ∀ (l X : List (Ins n)), (∀ x ∈ l, x.odd = false) → inv (l ++ X) = inv X
  | [], _, _ => rfl
  | x :: l, X, h => by
    have h0 : (l ++ X).countP (fun y => x.odd && y.odd && !decide (x.le y)) = 0 := by
      rw [List.countP_eq_zero]; intro y _; simp [h x (by simp)]
    rw [List.cons_append, inv, h0, zero_add, inv_even_left l X fun y hy => h y (by simp [hy])]

lemma inv_even_last (l : List (Ins n)) (x : Ins n) (h : x.odd = false) :
    inv (l ++ [x]) = inv l := by
  rw [inv_append_one, List.countP_eq_zero.mpr, add_zero]
  intro y _; simp [h]

/-- The ordered trace without its sign does not see which insertions are marked odd. -/
lemma utr_flag (C : Contour) (H : Matrix n n ℂ) (L : List (ℝ × Matrix n n ℂ × Bool × Bool))
    (h : L.Pairwise fun x y => x.1 ≠ y.1) :
    utr C H (L.map fun x => ⟨x.1, x.2.1, x.2.2.1⟩) =
      utr C H (L.map fun x => ⟨x.1, x.2.1, x.2.2.2⟩) := by
  obtain ⟨s, hp, hs⟩ := exists_sorted (L.map fun x => (⟨x.1, x.2.1, x.2.1, x.2.2.1⟩ : DI n n))
    (List.pairwise_map.mpr h)
  classical
  let r : ℝ × Matrix n n ℂ × Bool × Bool → ℝ × Matrix n n ℂ × Bool × Bool → Prop :=
    fun x y => y.1 ≤ x.1
  have : Std.Total r := ⟨fun x y => _root_.le_total y.1 x.1⟩
  have : IsTrans _ r := ⟨fun _ _ _ h1 h2 => _root_.le_trans h2 h1⟩
  have hp : L.Perm (L.insertionSort r) := (List.perm_insertionSort r L).symm
  have hs : (L.insertionSort r).Pairwise fun x y => y.1 < x.1 :=
    ((List.pairwise_insertionSort r L).and (hp.pairwise h fun h => h.symm)).imp
      fun h => lt_of_le_of_ne h.1 h.2.symm
  rw [utr, utr, tsort_eq (hp.map _) (List.pairwise_map.mpr hs),
    tsort_eq (hp.map _) (List.pairwise_map.mpr hs), prodH, prodH, List.map_map, List.map_map]
  rfl

/-- Insertions of the identity can be removed. -/
lemma utr_ones (C : Contour) (H : Matrix n n ℂ) (tl : List (Ins n)) :
    ∀ (os : List (ℝ × Bool)) (l : List (Ins n)),
      Dis (l ++ os.map (fun o => (⟨o.1, 1, o.2⟩ : Ins n)) ++ tl) →
      utr C H (l ++ os.map (fun o => (⟨o.1, 1, o.2⟩ : Ins n)) ++ tl) = utr C H (l ++ tl)
  | [], l, _ => by simp
  | o :: os, l, h => by
    have hp : (l ++ (o :: os).map (fun o => (⟨o.1, 1, o.2⟩ : Ins n)) ++ tl).Perm
        ((l ++ os.map (fun o => (⟨o.1, 1, o.2⟩ : Ins n)) ++ tl) ++ [⟨o.1, 1, o.2⟩]) := by
      rw [List.map_cons, List.append_assoc, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left l ?_
      rw [List.cons_append]
      exact (List.perm_append_singleton _ _).symm.trans (by rw [List.append_assoc])
    have h' := h.perm hp
    rw [Dis, List.pairwise_append] at h'
    rw [utr_perm C H hp, utr_one C H _ o.1 o.2 fun y hy => h'.2.2 y hy ⟨o.1, 1, o.2⟩ (by simp),
      utr_ones C H tl os l h'.1]

/-- A product with an odd number of odd insertions has trace zero. -/
lemma utr_odd {P H : Matrix n n ℂ} (C : Contour) (hPP : P * P = 1) (hPH : P * H = H * P)
    {l : List (Ins n)} (hl : ∀ y ∈ l, Graded P y) (ho : nodd l = 1) : utr C H l = 0 := by
  have h1 := P_prodH C hPH (tsort l) fun y hy => hl y (mem_tsort.1 hy)
  rw [nodd_tsort, ho, pow_one, neg_one_smul] at h1
  have h2 : (heat H C.β * prodH C H (tsort l)).trace =
      -(heat H C.β * prodH C H (tsort l)).trace := by
    calc (heat H C.β * prodH C H (tsort l)).trace
        = (P * (P * (heat H C.β * prodH C H (tsort l)))).trace := by
          rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
      _ = (P * (heat H C.β * prodH C H (tsort l)) * P).trace := by
          rw [Matrix.trace_mul_comm]
      _ = -(heat H C.β * prodH C H (tsort l)).trace := by
          rw [← Matrix.mul_assoc P, commute_heat hPH, Matrix.mul_assoc _ P, h1, Matrix.mul_neg,
            Matrix.neg_mul, trace_neg, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one]
  rw [utr]
  linear_combination h2 / 2

namespace Sys

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ}

/-- The anomalous correlators `⟨T_C a_α a_α'⟩` and `⟨T_C a_α† a_α'†⟩` vanish. -/
def NoAnom (A : Sys k m) : Prop := ∀ (α α' : Fin m) (τ τ' : ℝ), τ ≠ τ' →
  (∀ x ∈ A.E, x.t ≠ τ) → (∀ x ∈ A.E, x.t ≠ τ') →
    utr Cl.toContour A.H (A.E ++ [⟨τ, A.a α, false⟩, ⟨τ', A.a α', false⟩]) = 0 ∧
    utr Cl.toContour A.H (A.E ++ [⟨τ, (A.a α)ᴴ, false⟩, ⟨τ', (A.a α')ᴴ, false⟩]) = 0

variable (S A : Sys k m)

/-- `a_α† b_α`. -/
def cB1 (α : Fin m) : Matrix (S.N × A.N) (S.N × A.N) ℂ := ((S.a α)ᴴ * S.P) ⊗ₖ A.a α

/-- `b_α† a_α`. -/
def cB2 (α : Fin m) : Matrix (S.N × A.N) (S.N × A.N) ℂ := (S.P * S.a α) ⊗ₖ (A.a α)ᴴ

/-- The coupling, normalized to a contraction. -/
def cB : Matrix (S.N × A.N) (S.N × A.N) ℂ :=
  (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ α, (cB1 S A α + cB2 S A α)

/-- The two systems without coupling. -/
def cH : Matrix (S.N × A.N) (S.N × A.N) ℂ :=
  S.H ⊗ₖ (1 : Matrix A.N A.N ℂ) + (1 : Matrix S.N S.N ℂ) ⊗ₖ A.H

lemma cB1_conj (α : Fin m) : (cB1 S A α)ᴴ = cB2 S A α := by
  rw [cB1, cB2, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
    S.P_herm.eq]

lemma cB_herm : (cB S A).IsHermitian := by
  rw [cB, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sum, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [conjTranspose_add, cB1_conj, ← cB1_conj, conjTranspose_conjTranspose, add_comm]

lemma cH_herm : (cH S A).IsHermitian := by
  rw [cH, Matrix.IsHermitian, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one, S.H_herm.eq, A.H_herm.eq]

lemma norm_P_le : ‖S.P‖ ≤ 1 := norm_of_unit (by rw [S.P_herm.eq, S.P_sq])

lemma norm_mul_one {N : Type*} [Fintype N] [DecidableEq N] {X Y : Matrix N N ℂ} (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hX hY (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

lemma norm_aH (α : Fin m) : ‖(S.a α)ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]; exact S.a_norm α

lemma norm_cB : ‖cB S A‖ ≤ 1 := by
  have h1 : ∀ α, ‖cB1 S A α + cB2 S A α‖ ≤ 2 := fun α => by
    have a1 : ‖cB1 S A α‖ ≤ 1 := norm_kron (norm_mul_one (S.norm_aH α) S.norm_P_le) (A.a_norm α)
    have a2 : ‖cB2 S A α‖ ≤ 1 := norm_kron (norm_mul_one S.norm_P_le (S.a_norm α)) (A.norm_aH α)
    linarith [norm_add_le (cB1 S A α) (cB2 S A α)]
  have h2 : ‖∑ α, (cB1 S A α + cB2 S A α)‖ ≤ 2 * m := by
    refine (norm_sum_le_of_le _ fun α _ => h1 α).trans ?_
    simp [mul_comm]
  rw [cB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have hm : (0 : ℝ) < 2 * m := by positivity
    rw [inv_mul_le_iff₀ hm, mul_one]
    exact h2

lemma cB_P : (S.P ⊗ₖ A.P) * cB S A = cB S A * (S.P ⊗ₖ A.P) := by
  have h1 : ∀ α, (S.P ⊗ₖ A.P) * cB1 S A α = cB1 S A α * (S.P ⊗ₖ A.P) := fun α => by
    rw [cB1, ← mul_kronecker_mul, ← mul_kronecker_mul, A.Pa, ← Matrix.mul_assoc, S.PaH,
      Matrix.neg_mul]
    ext i j; simp
  have h2 : ∀ α, (S.P ⊗ₖ A.P) * cB2 S A α = cB2 S A α * (S.P ⊗ₖ A.P) := fun α => by
    rw [cB2, ← mul_kronecker_mul, ← mul_kronecker_mul, A.PaH, Matrix.mul_assoc S.P (S.a α) S.P,
      ← neg_eq_iff_eq_neg.mpr (S.Pa α), Matrix.mul_neg]
    ext i j; simp
  rw [cB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]

/-- **The system `S` coupled to `A`** with strength `g`. -/
def couple (g : ℝ) : Sys k m where
  N := S.N × A.N
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := Hl (cH S A) (cB S A) g
  P := S.P ⊗ₖ A.P
  V i := S.V i ⊗ₖ A.V i
  a α := S.a α ⊗ₖ (1 : Matrix A.N A.N ℂ)
  H_herm := isHermitian_hl _ _ (cH_herm S A) (cB_herm S A) g
  P_herm := by rw [Matrix.IsHermitian, conjTranspose_kronecker, S.P_herm.eq, A.P_herm.eq]
  P_sq := by rw [← mul_kronecker_mul, S.P_sq, A.P_sq, one_kronecker_one]
  PH := by
    rw [Hl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, cB_P, cH,
      Matrix.mul_add, Matrix.add_mul]
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, S.PH, A.PH]
  V_unit i := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, S.V_unit, A.V_unit, one_kronecker_one]
  PV i := by rw [← mul_kronecker_mul, ← mul_kronecker_mul, S.PV, A.PV]
  a_norm α := (norm_kron_one _).trans (S.a_norm α)
  Pa α := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, S.Pa, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp

/-- An insertion of `S` in the coupled system. -/
def up (x : Ins S.N) : Ins (S.N × A.N) := ⟨x.t, x.op ⊗ₖ (1 : Matrix A.N A.N ℂ), x.odd⟩

/-! ### Correlators of the decoupled systems -/

/-- The kicks of both systems. -/
def dE : List (DI S.N A.N) := List.ofFn fun j => ⟨k.τ j,
  if k.adj j then (S.V (k.idx j))ᴴ else S.V (k.idx j),
  if k.adj j then (A.V (k.idx j))ᴴ else A.V (k.idx j), false⟩

/-- The kicks of the coupled system. -/
def cE : List (Ins (S.N × A.N)) := (dE S A).map DI.kr

lemma couple_E (g : ℝ) : (couple S A g).E = cE S A := by
  rw [cE, dE, E, kickList, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply, DI.kr, couple]
  split_ifs
  · rw [conjTranspose_kronecker]
  · rfl

lemma dE_fst : (dE S A).map DI.fst = S.E := by rw [dE, E, kickList, List.map_ofFn]; rfl

lemma dE_snd : (dE S A).map DI.snd = A.E := by rw [dE, E, kickList, List.map_ofFn]; rfl

/-- Insertions of `S`. -/
def dX (X : List (Ins S.N)) : List (DI S.N A.N) := X.map fun x => ⟨x.t, x.op, 1, x.odd⟩

lemma dX_kr (X : List (Ins S.N)) : (dX S A X).map DI.kr = X.map (up S A) := by
  rw [dX, List.map_map]; rfl

lemma dX_fst (X : List (Ins S.N)) : (dX S A X).map DI.fst = X := by
  rw [dX, List.map_map]
  exact List.map_id X

lemma dX_snd (X : List (Ins S.N)) : (dX S A X).map DI.snd =
    (X.map fun x => (x.t, x.odd)).map fun o => (⟨o.1, 1, o.2⟩ : Ins A.N) := by
  rw [dX, List.map_map, List.map_map]; rfl

/-- The points of the kicks are the same for both systems. -/
lemma E_time {τ : ℝ} (h : ∀ x ∈ S.E, x.t ≠ τ) : ∀ x ∈ A.E, x.t ≠ τ := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact h ⟨k.τ j, _, false⟩ (List.mem_ofFn.mpr ⟨j, rfl⟩)

lemma cE_time {τ : ℝ} (h : ∀ x ∈ S.E, x.t ≠ τ) : ∀ x ∈ cE S A, x.t ≠ τ := by
  rw [← couple_E S A 0]
  exact E_time S (couple S A 0) h

/-- **Factorization with further even insertions** `A_i ⊗ C_i`. -/
lemma ctr_cH (X : List (Ins S.N)) (tl : List (DI S.N A.N)) (htl : ∀ x ∈ tl, x.odd = false)
    (hd : Dis (S.E ++ X ++ tl.map DI.fst)) :
    ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ tl.map DI.kr) =
      (-1) ^ inv X * (utr Cl.toContour S.H (S.E ++ X ++ tl.map DI.fst) *
        utr Cl.toContour A.H (A.E ++ tl.map DI.snd)) := by
  set L := dE S A ++ dX S A X ++ tl
  have h1 : L.map DI.kr = cE S A ++ X.map (up S A) ++ tl.map DI.kr := by
    simp only [L, List.map_append, ← dX_kr, cE]
  have h2 : L.map DI.fst = S.E ++ X ++ tl.map DI.fst := by
    simp only [L, List.map_append, dE_fst, dX_fst]
  have h3 : L.map DI.snd = A.E ++ (X.map fun x => (x.t, x.odd)).map
      (fun o => (⟨o.1, 1, o.2⟩ : Ins A.N)) ++ tl.map DI.snd := by
    simp only [L, List.map_append, dE_snd, dX_snd]
  have hL : L.Pairwise fun x y => x.t ≠ y.t := by
    have h := hd; rw [← h2, Dis, List.pairwise_map] at h; exact h
  have hL3 : Dis (L.map DI.snd) := List.pairwise_map.mpr hL
  have hinv : inv (L.map DI.kr) = inv X := by
    have hdk : Dis (L.map DI.kr) := List.pairwise_map.mpr hL
    rw [inv_map_congr DI.kr DI.fst (fun _ => rfl) (fun _ => rfl) L hdk, h2, List.append_assoc,
      inv_even_left S.E _ S.E_even]
    clear * - htl
    induction tl using List.reverseRecOn with
    | nil => simp
    | append_singleton tl x ih =>
      rw [List.map_append, ← List.append_assoc, List.map_singleton, inv_even_last _ _
        (htl x (by simp)), ih fun y hy => htl y (by simp [hy])]
  rw [← h1, ctr_eq_utr, hinv, cH, utr_kron Cl.toContour S.H A.H L hL, h2, h3,
    utr_ones Cl.toContour A.H _ _ _ (by rw [← h3]; exact hL3)]

lemma utr_AE : utr Cl.toContour A.H A.E = A.Z := by
  have h := A.ctr_E
  rw [ctr_eq_utr, show inv A.E = 0 by
    have := inv_even_left A.E [] A.E_even; simpa [inv] using this, pow_zero, one_mul] at h
  exact h

/-- Without coupling the second system only contributes its partition function. -/
lemma ctr_cH_zero (X : List (Ins S.N)) (hd : Dis (S.E ++ X)) :
    ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A)) = A.Z * S.cor X := by
  have h := ctr_cH S A X [] (by simp) (by simpa using hd)
  simp only [List.map_nil, List.append_nil] at h
  rw [h, utr_AE, cor, ctr_eq_utr, inv_even_left S.E X S.E_even]
  ring

/-- The first order in the coupling vanishes by parity. -/
lemma ctr_cH_one (X : List (Ins S.N)) {τ : ℝ} (hd : Dis (S.E ++ X))
    (hτ : ∀ x ∈ S.E ++ X, x.t ≠ τ) :
    ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ [⟨τ, cB S A, false⟩]) = 0 := by
  have hτ' : ∀ y ∈ cE S A ++ X.map (up S A), y.t ≠ τ := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact cE_time S A (fun x hx => hτ x (List.mem_append_left _ hx)) y hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hτ x (List.mem_append_right _ hx)
  have key : ∀ (B : Matrix S.N S.N ℂ) (D : Matrix A.N A.N ℂ), A.P * D = -(D * A.P) →
      ctr Cl.toContour (cH S A) (cE S A ++ X.map (up S A) ++ [⟨τ, B ⊗ₖ D, false⟩]) = 0 := by
    intro B D hD
    have h := ctr_cH S A X [⟨τ, B, D, false⟩] (by simp) (by
      rw [Dis, List.pairwise_append]
      exact ⟨hd, by simp, fun x hx y hy => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy; exact hτ x hx⟩)
    have hA : ∀ x ∈ A.E, x.t ≠ τ := E_time S A fun x hx => hτ x (List.mem_append_left _ hx)
    have hz : utr Cl.toContour A.H (A.E ++ [⟨τ, D, false⟩]) = 0 := by
      have hf := utr_flag Cl.toContour A.H
        (A.E.map (fun x => (x.t, x.op, x.odd, x.odd)) ++ [(τ, D, false, true)]) (by
          rw [List.pairwise_append]
          refine ⟨List.pairwise_map.mpr A.E_dis, by simp, fun x hx y hy => ?_⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_singleton] at hy; subst hy
          exact hA w hw)
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at hf
      have e : ∀ l : List (Ins A.N), l.map ((fun x : ℝ × Matrix A.N A.N ℂ × Bool × Bool =>
          (⟨x.1, x.2.1, x.2.2.1⟩ : Ins A.N)) ∘ fun x => (x.t, x.op, x.odd, x.odd)) = l :=
        fun l => List.map_id l
      have e' : ∀ l : List (Ins A.N), l.map ((fun x : ℝ × Matrix A.N A.N ℂ × Bool × Bool =>
          (⟨x.1, x.2.1, x.2.2.2⟩ : Ins A.N)) ∘ fun x => (x.t, x.op, x.odd, x.odd)) = l :=
        fun l => List.map_id l
      rw [e, e'] at hf
      rw [hf]
      refine utr_odd Cl.toContour A.P_sq A.PH (fun y hy => ?_) ?_
      · rcases List.mem_append.mp hy with hy | hy
        · exact A.E_graded y hy
        · rw [List.mem_singleton] at hy; subst hy
          simp only [Graded, ite_true, neg_one_smul]; exact hD
      · rw [nodd_append, show nodd A.E = 0 by
          rw [nodd, List.countP_eq_zero]; intro x hx; simp [A.E_even x hx]]
        simp [nodd]
    change ctr Cl.toContour (cH S A) (_ ++ [(⟨τ, B ⊗ₖ D, false⟩ : Ins (S.N × A.N))]) = _ at h
    rw [h]
    change _ * (_ * utr Cl.toContour A.H (A.E ++ [(⟨τ, D, false⟩ : Ins A.N)])) = _
    rw [hz, mul_zero, mul_zero]
  rw [cB, ctr_smul_last _ _ _ _ _ _ _ hτ', ctr_sum_last _ _ _ _ _ _ _ hτ', Finset.sum_eq_zero,
    mul_zero]
  intro α _
  rw [ctr_add_last _ _ _ _ _ _ _ hτ', cB1, cB2, key _ _ (A.Pa α), key _ _ (A.PaH α), add_zero]

end Sys

end

end ImpurityComplexity.Hyb
