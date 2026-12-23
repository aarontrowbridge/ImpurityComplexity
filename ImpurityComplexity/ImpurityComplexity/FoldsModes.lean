import ImpurityComplexity.FoldsProduct

/-!
# The thermofield modes on several folds

`FF`, `FFd` are the modes of the bath on `P + 1` folds: `FFd` acts on one fold, `FF` also on the
others, with the order of the folds on the contour. They are canonical, `FFd` is annihilated by the
trace and `FF` annihilates the ring of folds closed by the thermal state of the bath.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace Thermofield Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

section anti
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℕ} {Q : Matrix κ κ ℂ} (hQ : Q * Q = 1)
include hQ

/-- Odd operators on different folds anticommute. -/
lemma dr_anti {k k' : Fin p} (h : k ≠ k') {X Y : Matrix κ κ ℂ} (hX : Q * X = -(X * Q))
    (hY : Q * Y = -(Y * Q)) : dr Q true k X * dr Q true k' Y + dr Q true k' Y * dr Q true k X = 0 := by
  have hX' : Q * X = sg true • (X * Q) := by simp [sg, hX]
  have hY' : Q * Y = sg true • (Y * Q) := by simp [sg, hY]
  rcases lt_or_gt_of_ne h with h | h
  · rw [dr_swap_lt hQ h true true hX']; simp [sg]
  · rw [dr_swap_lt hQ h true true hY']; simp [sg]

lemma dr_same (k : Fin p) (X Y : Matrix κ κ ℂ) :
    dr Q true k X * dr Q true k Y + dr Q true k Y * dr Q true k X =
      dr Q false k (X * Y + Y * X) := by
  rw [dr_mul _ _ hQ, dr_mul _ _ hQ, dr_add]; rfl

end anti

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ) {P : ℕ}

/-- Super-parity of one fold. -/
abbrev SQ (m L : ℕ) : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ := sp (PP m L)

lemma SQ_sq : SQ m L * SQ m L = 1 := sp_sq PP_isParity

/-- The partner of a mode. -/
def pt (a : Two L) : Two L := toLex (ofLex a).swap

@[simp] lemma pt_pt (a : Two L) : pt (pt a) = a := by simp [pt]
lemma pt_eq {a b : Two L} : pt a = b ↔ a = pt b :=
  ⟨fun h => by rw [← h, pt_pt], fun h => by rw [h, pt_pt]⟩

/-- Weight of the left action in a mode. -/
noncomputable def wt (a : Two L) : ℂ :=
  Sum.elim (fun p => 1 - (bathOf D).ν β p) (fun p => (bathOf D).ν β p) (ofLex a)

/-- The bath operator in a mode. -/
noncomputable def Xm (a : Two L) : Matrix (Occ m L) (Occ m L) ℂ :=
  Sum.elim (fun p => D.c p) (fun p => (D.c p)ᴴ) (ofLex a)

lemma wt_pt (a : Two L) : wt D β a + wt D β (pt a) = 1 := by
  rcases h : ofLex a with p | p <;> simp [wt, pt, h]

lemma F_one (a : Two L) :
    (setup D β).F a = cmb (PP m L) (wt D β a) (1 - wt D β a) (Xm D a) := by
  show (bathOf D).F β (ofLex a) = _
  rcases h : ofLex a with p | p
  · simp only [wt, Xm, h, Sum.elim_inl, sub_sub_cancel]; rfl
  · simp only [wt, Xm, h, Sum.elim_inr]; rfl

lemma Fd_one (a : Two L) :
    (setup D β).Fd (pt a) = cmb (PP m L) 1 (-1) (Xm D a) := by
  show (bathOf D).Fd (ofLex (pt a)) = _
  rcases h : ofLex a with p | p <;> simp only [pt, Xm, h] <;> rfl

lemma Xm_odd (a : Two L) : PP m L * Xm D a = -(Xm D a * PP m L) := by
  rcases h : ofLex a with p | p
  · simp only [Xm, h]; exact (bathOf D).odd p
  · simp only [Xm, h]; exact (bathOf D).oddH p

/-- Order of the folds. -/
noncomputable def WW (j k : Fin (P + 1)) (a : Two L) : ℂ :=
  if k < j then wt D β a else if j < k then wt D β a - 1 else 0

lemma WW_anti (j k : Fin (P + 1)) (a : Two L) : WW D β k j (pt a) + WW D β j k a = 0 := by
  have h := wt_pt D β a
  unfold WW
  rcases lt_trichotomy j k with h1 | h1 | h1
  · simp only [h1, not_lt.mpr h1.le, ite_true, ite_false]; linear_combination h
  · subst h1; simp
  · simp only [h1, not_lt.mpr h1.le, ite_true, ite_false]; linear_combination h

/-- One-fold modes, dressed. -/
noncomputable def f1 (j : Fin (P + 1)) (a : Two L) := dr (SQ m L) true j ((setup D β).F a)
/-- Their creators. -/
noncomputable def fd1 (j : Fin (P + 1)) (a : Two L) := dr (SQ m L) true j ((setup D β).Fd a)

lemma f1_fd1 (j k : Fin (P + 1)) (a b : Two L) :
    f1 D β j a * fd1 D β k b + fd1 D β k b * f1 D β j a = if j = k ∧ a = b then 1 else 0 := by
  by_cases h : j = k
  · subst h
    rw [f1, fd1, dr_same SQ_sq, (setup D β).F_car]
    by_cases h2 : a = b
    · simp [h2, dr_one]
    · simp [h2, dr_zero]
  · rw [f1, fd1, dr_anti SQ_sq h ((setup D β).F_odd a) ((setup D β).Fd_odd b)]; simp [h]

lemma f1_f1 (j k : Fin (P + 1)) (a b : Two L) :
    f1 D β j a * f1 D β k b + f1 D β k b * f1 D β j a = 0 := by
  by_cases h : j = k
  · subst h; rw [f1, f1, dr_same SQ_sq, (setup D β).F_F, dr_zero]
  · exact dr_anti SQ_sq h ((setup D β).F_odd a) ((setup D β).F_odd b)

lemma fd1_fd1 (j k : Fin (P + 1)) (a b : Two L) :
    fd1 D β j a * fd1 D β k b + fd1 D β k b * fd1 D β j a = 0 := by
  by_cases h : j = k
  · subst h; rw [fd1, fd1, dr_same SQ_sq, (setup D β).Fd_Fd, dr_zero]
  · exact dr_anti SQ_sq h ((setup D β).Fd_odd a) ((setup D β).Fd_odd b)

/-- The modes on all folds. -/
noncomputable def FF (j : Fin (P + 1)) (a : Two L) :=
  f1 D β j a + ∑ k, WW D β j k a • fd1 D β k (pt a)

theorem FF_car (j k : Fin (P + 1)) (a b : Two L) :
    FF D β j a * fd1 D β k b + fd1 D β k b * FF D β j a = if j = k ∧ a = b then 1 else 0 := by
  rw [← f1_fd1 D β j k a b, FF, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have h : ∑ l, WW D β j l a • fd1 D β l (pt a) * fd1 D β k b +
      ∑ l, fd1 D β k b * WW D β j l a • fd1 D β l (pt a) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, fd1_fd1, smul_zero]
  calc _ = f1 D β j a * fd1 D β k b + fd1 D β k b * f1 D β j a +
        (∑ l, WW D β j l a • fd1 D β l (pt a) * fd1 D β k b +
          ∑ l, fd1 D β k b * WW D β j l a • fd1 D β l (pt a)) := by abel
    _ = _ := by rw [h, add_zero]

theorem FF_FF (j k : Fin (P + 1)) (a b : Two L) :
    FF D β j a * FF D β k b + FF D β k b * FF D β j a = 0 := by
  have e1 : ∑ l, WW D β k l b • (FF D β j a * fd1 D β l (pt b) + fd1 D β l (pt b) * FF D β j a) =
      if a = pt b then (WW D β k j b) • 1 else 0 := by
    simp only [FF_car]
    by_cases h : a = pt b
    · simp [h]
    · simp [h]
  have e2 : f1 D β k b * FF D β j a + FF D β j a * f1 D β k b =
      if a = pt b then (WW D β j k a) • 1 else 0 := by
    have : f1 D β k b * FF D β j a + FF D β j a * f1 D β k b =
        (f1 D β k b * f1 D β j a + f1 D β j a * f1 D β k b) +
        ∑ l, WW D β j l a • (f1 D β k b * fd1 D β l (pt a) + fd1 D β l (pt a) * f1 D β k b) := by
      simp only [FF, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
        mul_smul_comm, smul_add, Finset.sum_add_distrib]
      abel
    rw [this, f1_f1, zero_add]
    simp only [f1_fd1]
    by_cases h : a = pt b
    · have h' : b = pt a := pt_eq.mp h.symm
      simp [h]
    · have h' : b ≠ pt a := fun h2 => h (pt_eq.mp h2.symm)
      simp [h, h']
  have e3 : FF D β j a * FF D β k b + FF D β k b * FF D β j a =
      (f1 D β k b * FF D β j a + FF D β j a * f1 D β k b) +
      ∑ l, WW D β k l b • (FF D β j a * fd1 D β l (pt b) + fd1 D β l (pt b) * FF D β j a) := by
    conv_lhs => rw [show FF D β k b = f1 D β k b + ∑ l, WW D β k l b • fd1 D β l (pt b) from rfl]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, Finset.sum_add_distrib]
    abel
  rw [e3, e1, e2]
  by_cases h : a = pt b
  · subst h
    have := WW_anti D β k j b
    simp only [ite_true, ← add_smul, this, zero_smul]
  · simp [h]

/-! ## The ring of folds -/

/-- The ring closed by the thermal state of the bath. -/
noncomputable def cF (P : ℕ) : (Fin (P + 1) → Occ m L × Occ m L) → ℂ :=
  gg (1 ⊗ₖ ρb D β) fun _ => 1

variable {n : Type*} [Fintype n] [DecidableEq n] {Pi : Matrix n n ℂ} (hP : IsParity Pi)

/-- Left factors of a dressed operator. -/
def lf (Pi X : Matrix n n ℂ) (o : Bool) (k j : Fin (P + 1)) : Matrix n n ℂ :=
  if j = k then X else if j < k ∧ o = true then Pi else 1

lemma dc_lf (o : Bool) (k : Fin (P + 1)) (X Y : Matrix n n ℂ) :
    dc (sp Pi) o k (sl X * sr Y) = fun j => sl (lf Pi X o k j) * sr (lf Pi Y o k j) := by
  funext j
  by_cases h : j = k
  · simp [dc, lf, h]
  · by_cases h2 : j < k ∧ o = true
    · simp only [dc, lf, h, h2, ite_true, ite_false]; exact sp_eq Pi
    · simp only [dc, lf, h, h2, ite_false, sl_one, sr_one, mul_one]

lemma dr_gg (o : Bool) (k : Fin (P + 1)) (X Y Z : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) :
    dr (sp Pi) o k (sl X * sr Y) *ᵥ gg Z R =
      gg (lf Pi X o k 0 * Z * lf Pi Y o k (Fin.last P))
        fun j => lf Pi X o k j.succ * R j * lf Pi Y o k j.castSucc := by
  rw [dr, dc_lf]; exact Pr_gg _ _ _ _

include hP in
/-- The right side of a fold is the left side of the next one. -/
lemma slide (k : Fin P) (X Z : Matrix n n ℂ) :
    dr (sp Pi) true k.castSucc (tw Pi X) *ᵥ gg Z (fun _ => 1) =
      dr (sp Pi) true k.succ (sl X) *ᵥ gg Z fun _ => 1 := by
  have e1 : tw Pi X = sl Pi * sr (X * Pi) := by rw [tw, sp_eq, mul_assoc, sr_mul]
  have e2 : sl X = sl X * sr (1 : Matrix n n ℂ) := by rw [sr_one, mul_one]
  rw [e1, e2, dr_gg, dr_gg]
  congr 1
  · have h1 : lf Pi Pi true k.castSucc 0 = Pi := by
      unfold lf
      by_cases h : (0 : Fin (P + 1)) = k.castSucc
      · simp [← h]
      · have : (0 : Fin (P + 1)) < k.castSucc := Fin.pos_iff_ne_zero.mpr (Ne.symm h)
        simp [this]
    have h2 : lf Pi X true k.succ 0 = Pi := by simp [lf, (Fin.succ_ne_zero k).symm]
    have h3 : lf Pi (X * Pi) true k.castSucc (Fin.last P) = 1 := by
      simp [lf, (Fin.castSucc_lt_last k).ne', (Fin.castSucc_lt_last k).le]
    have h4 : lf Pi (1 : Matrix n n ℂ) true k.succ (Fin.last P) = 1 := by
      unfold lf
      have : ¬ Fin.last P < k.succ := not_lt.mpr (Fin.le_last _)
      simp [this]
    rw [h1, h2, h3, h4]
  · funext i
    rcases lt_trichotomy i k with h | h | h
    · have a1 : i.succ < k.succ := Fin.succ_lt_succ_iff.mpr h
      have a2 : i.castSucc < k.succ := (Fin.castSucc_lt_succ (i := i)).trans a1
      have a3 : i.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
      have a4 : i.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr h
      have a5 : lf Pi Pi true k.castSucc i.succ = Pi := by
        unfold lf; rcases a4.eq_or_lt with h5 | h5 <;> simp [h5]
      rw [a5]
      simp [lf, a1, a2, a3, a1.ne, a2.ne, a3.ne, hP.sq]
    · subst h
      have a1 : i.castSucc < i.succ := Fin.castSucc_lt_succ
      simp [lf, a1, a1.ne, a1.ne', a1.le, not_lt.mpr a1.le]
    · have a1 : k.succ < i.succ := Fin.succ_lt_succ_iff.mpr h
      have a3 : k.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
      have a2 : k.castSucc < i.succ := a3.trans Fin.castSucc_lt_succ
      have a4 : k.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr h
      have a5 : lf Pi (1 : Matrix n n ℂ) true k.succ i.castSucc = 1 := by
        unfold lf; simp [not_lt.mpr a4]
      rw [a5]
      simp [lf, a1.ne', a2.ne', a3.ne', not_lt.mpr a1.le, not_lt.mpr a2.le, not_lt.mpr a3.le]

include hP in
/-- The ring closes with the opposite sign. -/
lemma slide_last (X Z : Matrix n n ℂ) :
    dr (sp Pi) true (Fin.last P) (tw Pi X) *ᵥ gg Z (fun _ => 1) =
      gg (Pi * (Z * X) * Pi) fun _ => 1 := by
  have e1 : tw Pi X = sl Pi * sr (X * Pi) := by rw [tw, sp_eq, mul_assoc, sr_mul]
  have a : ∀ j : Fin (P + 1), lf Pi Pi true (Fin.last P) j = Pi := by
    intro j; unfold lf
    rcases (Fin.le_last j).eq_or_lt with h | h <;> simp [h]
  rw [e1, dr_gg]
  congr 1
  · rw [a]; simp [lf, Matrix.mul_assoc]
  · funext i
    rw [a]
    have := Fin.castSucc_lt_last i
    simp [lf, this, this.ne, hP.sq]

lemma slide_zero (X Z : Matrix n n ℂ) :
    dr (sp Pi) true (0 : Fin (P + 1)) (sl X) *ᵥ gg Z (fun _ => 1) = gg (X * Z) fun _ => 1 := by
  have e2 : sl X = sl X * sr (1 : Matrix n n ℂ) := by rw [sr_one, mul_one]
  rw [e2, dr_gg]
  congr 1
  · by_cases h : Fin.last P = 0 <;> simp [lf, h]
  · funext i
    by_cases h : i.castSucc = 0 <;> simp [lf, h]

lemma telescope {E : Type*} [AddCommGroup E] [Module ℂ E] (U : ℕ → E) (w : ℂ) (j : ℕ) :
    ∀ N, j < N → w • U j + (1 - w) • U (j + 1) + ∑ k ∈ Finset.range N,
      (if k < j then w else if j < k then w - 1 else 0) • (U k - U (k + 1)) =
      w • U 0 + (1 - w) • U N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h : ∑ k ∈ Finset.range j, (if k < j then w else if j < k then w - 1 else 0) •
        (U k - U (k + 1)) = w • (U 0 - U j) := by
      rw [← Finset.sum_range_sub' U, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
    rw [Finset.sum_range_succ, h]
    simp only [lt_irrefl, ite_false, zero_smul]; module
  | succ N hN ih =>
    have hN' : j < N := hN
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp only [not_lt.mpr hN'.le, hN', ite_true, ite_false]; module

lemma gg_smul (c : ℂ) (Y : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) :
    gg (c • Y) R = c • gg Y R := by
  funext q; simp [gg, mul_assoc]
lemma gg_add (Y Y' : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) :
    gg (Y + Y') R = gg Y R + gg Y' R := by
  funext q; simp [gg, add_mul]
lemma gg_zero (R : Fin P → Matrix n n ℂ) : gg (0 : Matrix n n ℂ) R = 0 := by
  funext q; simp [gg]

theorem FF_c (j : Fin (P + 1)) (a : Two L) : FF D β j a *ᵥ cF D β P = 0 := by
  set X := Xm D a with hX
  set w := wt D β a with hw
  set ρ : Matrix (Occ m L) (Occ m L) ℂ := 1 ⊗ₖ ρb D β with hρ
  let U : ℕ → (Fin (P + 1) → Occ m L × Occ m L) → ℂ := fun i =>
    if h : i < P + 1 then dr (SQ m L) true ⟨i, h⟩ (sl X) *ᵥ cF D β P
    else dr (SQ m L) true (Fin.last P) (tw (PP m L) X) *ᵥ cF D β P
  have hu : ∀ k : Fin (P + 1), dr (SQ m L) true k (sl X) *ᵥ cF D β P = U k := by
    intro k; simp only [U, k.isLt, dite_true]
  have hv : ∀ k : Fin (P + 1), dr (SQ m L) true k (tw (PP m L) X) *ᵥ cF D β P = U (k + 1) := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [U, Fin.val_last, lt_irrefl, dite_false]
    · have h : (i.castSucc : ℕ) + 1 < P + 1 := by simp
      simp only [U, h, dite_true]
      exact slide PP_isParity i X ρ
  have e1 : f1 D β j a *ᵥ cF D β P = w • U j + (1 - w) • U (j + 1) := by
    rw [f1, F_one, cmb, dr_add, dr_smul, dr_smul, add_mulVec, smul_mulVec, smul_mulVec, hu, hv]
  have e2 : ∀ k, fd1 D β k (pt a) *ᵥ cF D β P = U k - U (k + 1) := by
    intro k
    rw [fd1, Fd_one, cmb, dr_add, dr_smul, dr_smul, add_mulVec, smul_mulVec, smul_mulVec, hu, hv]
    module
  have e3 : FF D β j a *ᵥ cF D β P = w • U j + (1 - w) • U (j + 1) +
      ∑ k ∈ Finset.range (P + 1),
        (if k < (j : ℕ) then w else if (j : ℕ) < k then w - 1 else 0) • (U k - U (k + 1)) := by
    rw [FF, add_mulVec, e1, Matrix.sum_mulVec, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mulVec, e2]; rfl
  rw [e3, telescope U w j _ j.isLt]
  have h0 : U 0 = gg (X * ρ) fun _ => 1 := by
    have := (hu 0).symm
    exact this.trans (slide_zero X ρ)
  have h1 : U (P + 1) = gg (PP m L * (ρ * X) * PP m L) fun _ => 1 := by
    simp only [U, lt_irrefl, dite_false]
    exact slide_last PP_isParity X ρ
  have h2 : w • (X * ρ) + (1 - w) • (PP m L * (ρ * X) * PP m L) = 0 := by
    refine vc_inj ?_
    have h3 : (setup D β).F a *ᵥ vc ρ = 0 := (setup D β).F_c a
    rw [F_one, cmb, add_mulVec, smul_mulVec, smul_mulVec, sl_vc, tw_vc] at h3
    exact h3
  rw [h0, h1, ← gg_smul, ← gg_smul, ← gg_add, h2, gg_zero]

end ImpurityComplexity.Folds
