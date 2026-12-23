import ImpurityComplexity.FoldsContour

/-!
# The physical generator on several folds

`pgenF_real`: in real time every fold evolves with its own `-i[H, ·]`. `pgenF_imag`: on a ring of
folds the imaginary-time generator is the one-fold generator `Y ↦ -HY + Y H_b` of the closing link.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace Thermofield Exchange DiscreteModel ComplexConjugate Sectorial
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ) {P : ℕ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## Couplings -/

lemma wt_inl (p : Fin L) : wt D β (toLex (.inl p)) = 1 - (bathOf D).ν β p := rfl
lemma wt_inr (p : Fin L) : wt D β (toLex (.inr p)) = (bathOf D).ν β p := rfl

lemma y_lt (re : Bool) (q : Fin 4) (α : Fin m) (b : Two L) :
    (physFam D).y β re (lt q) α b =
      -((wt D β (pt b) - 1) * (physFam D).fv (Fam.ty q) α 1 0 0 (pt b)) := by
  have r0 : ∀ p, conj ((bathOf D).ν β p) = (bathOf D).ν β p := fun p => Complex.conj_ofReal _
  have g0 : ∀ p, gu β 0 (D.ε p) = (bathOf D).ν β p := fun p => (nu_eq D β p).symm
  have g1 : ∀ p, gu β β (D.ε p) = 1 - (bathOf D).ν β p := fun p => (one_sub_nu D β p).symm
  obtain ⟨b, rfl⟩ := toLex.surjective b
  rcases b with p | p <;> fin_cases q <;>
    simp [lt, pt, Fam.y, Fam.fv, Fam.ty, physFam, wt_inl, wt_inr, g0, g1, r0] <;> ring

lemma y_rt (q : Fin 4) (α : Fin m) (b : Two L) :
    (physFam D).y β true (rt q) α b =
      -(wt D β (pt b) * (physFam D).fv (Fam.ty q) α 1 0 0 (pt b)) := by
  have r0 : ∀ p, conj ((bathOf D).ν β p) = (bathOf D).ν β p := fun p => Complex.conj_ofReal _
  have g0 : ∀ p, gu β 0 (D.ε p) = (bathOf D).ν β p := fun p => (nu_eq D β p).symm
  have g1 : ∀ p, gu β β (D.ε p) = 1 - (bathOf D).ν β p := fun p => (one_sub_nu D β p).symm
  obtain ⟨b, rfl⟩ := toLex.surjective b
  rcases b with p | p <;> fin_cases q <;>
    simp [rt, pt, Fam.y, Fam.fv, Fam.ty, physFam, wt_inl, wt_inr, g0, g1, r0] <;> ring

/-- The involution of the modes. -/
def ptE : Two L ≃ Two L := ⟨pt, pt, pt_pt, pt_pt⟩

/-- The modes of all folds add up to the bath operator of one fold. -/
lemma plinF_eq (re : Bool) (k : Fin (P + 1)) (q : Fin 4) (α : Fin m) (h : re = true ∨ k = 0) :
    plin (setupF D β P) (fx (physFam D) k (Fam.ty q) α 1 0 0) (fy (physFam D) β re k q α) =
      dr (SQ m L) true k (plin (setup D β) ((physFam D).fv (Fam.ty q) α 1 0 0)
        ((physFam D).y β re q α)) := by
  set x := (physFam D).fv (Fam.ty q) α 1 0 0 with hx
  have hy : ∀ j b, (physFam D).y β re (kk j k q) α b =
      (if j = k then (physFam D).y β re q α b else 0) - WW D β k j (pt b) * x (pt b) := by
    intro j b
    rcases lt_trichotomy j k with h1 | h1 | h1
    · have h2 : re = true := h.resolve_right fun h0 => by subst h0; simp at h1
      subst h2
      rw [kk, WW]; simp only [h1, h1.ne, ite_true, ite_false]
      rw [y_rt]; ring
    · subst h1; rw [kk, WW]; simp
    · rw [kk, WW]; simp only [h1, h1.ne', not_lt.mpr h1.le, ite_true, ite_false]
      rw [y_lt]; ring
  have e1 : ∑ v, fx (physFam D) k (Fam.ty q) α 1 0 0 v • (setupF D β P).F v =
      ∑ a, x a • FF D β k a := by
    rw [sum_lex, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun a _ => ?_
      show (if k = k then x a else 0) • FF D β k a = _
      simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun a _ => ?_
      show (if i = k then x a else 0) • FF D β i a = _
      simp [hi]
    · simp
  have e2 : ∑ v, fy (physFam D) β re k q α v • (setupF D β P).Fd v =
      ∑ j, ∑ b, (physFam D).y β re (kk j k q) α b • fd1 D β j b := sum_lex _
  have e3 : ∑ a, x a • ∑ j, WW D β k j a • fd1 D β j (pt a) =
      ∑ j, ∑ b, (WW D β k j (pt b) * x (pt b)) • fd1 D β j b := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (ptE (L := L)).sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    show (x (pt b) * WW D β k j (pt b)) • fd1 D β j (pt (pt b)) = _
    rw [pt_pt, mul_comm]
  have e4 : ∑ j, ∑ b, (if j = k then (physFam D).y β re q α b else 0) • fd1 D β j b =
      ∑ b, (physFam D).y β re q α b • fd1 D β k b := by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
  rw [plin, e1, e2]
  simp only [hy, sub_smul, Finset.sum_sub_distrib, FF, smul_add, Finset.sum_add_distrib]
  rw [e3, e4, plin, dr_add, dr_sum, dr_sum]
  simp only [dr_smul]
  show _ = ∑ a, x a • f1 D β k a + ∑ b, (physFam D).y β re q α b • fd1 D β k b
  abel

/-! ## Free evolution -/

lemma zero_of_neg {E : Type*} [AddCommGroup E] [Module ℂ E] {T : E} (h : T = -T) : T = 0 := by
  have h2 : (2 : ℂ) • T = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Terms that are antisymmetric under the exchange of two anticommuting operators cancel. -/
lemma anti_sum {ι κ R : Type*} [Fintype ι] [Fintype κ] [Ring R] [Algebra ℂ R] (ψ : ι → κ → R)
    (w : ι → ι → κ → ℂ) (z : κ → ℂ) (e : κ ≃ κ) (he : ∀ a, e (e a) = a)
    (hψ : ∀ j k a b, ψ j a * ψ k b + ψ k b * ψ j a = 0)
    (hw : ∀ j k a, w k j (e a) + w j k a = 0) (hz : ∀ a, z (e a) = -z a) :
    ∑ j, ∑ a, ∑ k, (z a * w j k a) • (ψ j a * ψ k (e a)) = 0 := by
  refine zero_of_neg ?_
  have s1 : ∀ j, ∑ a, ∑ k, (z a * w j k a) • (ψ j a * ψ k (e a)) =
      ∑ k, ∑ b, (z (e b) * w j k (e b)) • (ψ j (e b) * ψ k b) := by
    intro j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun b _ => by rw [he]
  have s2 : ∀ j k b, (z (e b) * w j k (e b)) • (ψ j (e b) * ψ k b) =
      -((z b * w k j b) • (ψ k b * ψ j (e b))) := by
    intro j k b
    have a1 : ψ j (e b) * ψ k b = -(ψ k b * ψ j (e b)) := eq_neg_of_add_eq_zero_left (hψ _ _ _ _)
    have a2 : w j k (e b) = -w k j b := eq_neg_of_add_eq_zero_left (hw k j b)
    rw [a1, a2, hz, smul_neg, neg_mul_neg]
  calc _ = ∑ j, ∑ k, ∑ b, -((z b * w k j b) • (ψ k b * ψ j (e b))) :=
        Finset.sum_congr rfl fun j _ => (s1 j).trans
          (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => s2 j k b)
    _ = ∑ k, ∑ j, ∑ b, -((z b * w k j b) • (ψ k b * ψ j (e b))) := Finset.sum_comm
    _ = ∑ k, ∑ b, ∑ j, -((z b * w k j b) • (ψ k b * ψ j (e b))) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by simp only [Finset.sum_neg_distrib]

lemma expand_mode {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℂ R] (z : ℂ) (φ x : R) (w : ι → ℂ)
    (y : ι → R) : z • (φ * (x + ∑ k, w k • y k)) = z • (φ * x) + ∑ k, (z * w k) • (φ * y k) := by
  simp only [mul_add, smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]

lemma pfreeF_eq {z : Two L → ℂ} (hz : ∀ a, z (pt a) = -z a) :
    pfree (setupF D β P) (fun v => z (ofLex v).2) =
      ∑ j, dr (SQ m L) false j (pfree (setup D β) z) := by
  have e0 : pfree (setupF D β P) (fun v => z (ofLex v).2) =
      ∑ j, ∑ a, z a • (fd1 D β j a * FF D β j a) := sum_lex _
  have e1 : ∀ j : Fin (P + 1), dr (SQ m L) false j (pfree (setup D β) z) =
      ∑ a, z a • (fd1 D β j a * f1 D β j a) := by
    intro j
    rw [pfree, dr_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dr_smul, fd1, f1, dr_mul _ _ SQ_sq, Bool.xor_self]
  have e2 : ∑ j : Fin (P + 1), ∑ a, ∑ k, (z a * WW D β j k a) • (fd1 D β j a * fd1 D β k (pt a)) = 0 :=
    anti_sum (fd1 D β) (WW D β) z ptE pt_pt (fun j k a b => fd1_fd1 D β j k a b)
      (fun j k a => WW_anti D β j k a) hz
  rw [e0]
  have e3 : ∀ (j : Fin (P + 1)) (a : Two L), z a • (fd1 D β j a * FF D β j a) =
      z a • (fd1 D β j a * f1 D β j a) +
        ∑ k, (z a * WW D β j k a) • (fd1 D β j a * fd1 D β k (pt a)) := by
    exact fun j a => expand_mode _ _ _ _ _
  simp only [e3, Finset.sum_add_distrib, e2, add_zero, e1]

lemma z_pt (re : Bool) (a : Two L) : (physFam D).z re (pt a) = -(physFam D).z re a := by
  obtain ⟨a, rfl⟩ := toLex.surjective a
  rcases a with p | p <;> cases re <;> simp [pt, Fam.z, physFam]

/-! ## The generator -/

/-- The part of the one-fold generator that contains the impurity. -/
noncomputable def cg (re : Bool) (s : Step m) : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ :=
  (piece D β G' re s).L + ∑ c, (piece D β G' re s).D c *
    plin (setup D β) ((piece D β G' re s).x c) ((piece D β G' re s).y c)

lemma pgenF_eq (re : Bool) (s : FStep m P) : pgen (pieceF D β G' re s) =
    ∑ j, dr (SQ m L) false j (pfree (setup D β) ((physFam D).z re)) +
      ∑ j : Fin (P + 1), (if re = true ∨ j = 0 then (1 : ℂ) else 0) •
        dr (SQ m L) false j (cg D β G' re s.toStep) := by
  have h1 : pfree (setupF D β P) (pieceF D β G' re s).z =
      ∑ j, dr (SQ m L) false j (pfree (setup D β) ((physFam D).z re)) :=
    pfreeF_eq D β (z_pt D re)
  have h2 : ∑ c, (pieceF D β G' re s).D c * plin (setupF D β P) ((pieceF D β G' re s).x c)
      ((pieceF D β G' re s).y c) = ∑ j : Fin (P + 1), (if re = true ∨ j = 0 then (1 : ℂ) else 0) •
        dr (SQ m L) false j (∑ c, (piece D β G' re s.toStep).D c * plin (setup D β)
          ((piece D β G' re s.toStep).x c) ((piece D β G' re s.toStep).y c)) := by
    let g : Fin (P + 1) × Fin (4 * m) → Matrix (Fin (P + 1) → Occ m L × Occ m L) _ ℂ := fun c =>
      (clF s.lam re c.1 (dec c.2) • dr (SQ m L) true c.1
        (Eop L (dd (dec c.2).2 (dag (dec c.2).1)) (lft (dec c.2).1) true)) *
      plin (setupF D β P) (fx (physFam D) c.1 (Fam.ty (dec c.2).1) (dec c.2).2 1 0 0)
        (fy (physFam D) β re c.1 (dec c.2).1 (dec c.2).2)
    have e : ∑ c, (pieceF D β G' re s).D c * plin (setupF D β P) ((pieceF D β G' re s).x c)
        ((pieceF D β G' re s).y c) = ∑ c, g c :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    rw [e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dr_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hv : re = true ∨ j = 0
    · simp only [g, clF, hv, ite_true, one_mul, one_smul]
      rw [plinF_eq D β re j _ _ hv, ← dr_smul, dr_mul _ _ SQ_sq]; rfl
    · simp only [g, clF, hv, ite_false, zero_mul, zero_smul]
  rw [pgen, h1, h2]
  have h3 : (pieceF D β G' re s).L = ∑ j : Fin (P + 1), (if re = true ∨ j = 0 then (1 : ℂ) else 0) •
      dr (SQ m L) false j (piece D β G' re s.toStep).L := rfl
  rw [h3]
  simp only [cg, dr_add, smul_add, Finset.sum_add_distrib]
  abel

lemma pgen_cg (re : Bool) (s : Step m) : pgen (piece D β G' re s) =
    pfree (setup D β) ((physFam D).z re) + cg D β G' re s := by
  have : (piece D β G' re s).z = (physFam D).z re := rfl
  rw [pgen, cg, this]; abel

/-- **In real time every fold evolves on its own.** -/
theorem pgenF_real (s : FStep m P) : pgen (pieceF D β G' true s) =
    ∑ j, dr (SQ m L) false j (pgen (piece D β G' true s.toStep)) := by
  rw [pgenF_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pgen_cg, dr_add]; simp

/-! ## The ring in imaginary time -/

section ringflow
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A ring as a function of the closing link. -/
def Gl (P : ℕ) : Matrix (Fin (P + 1) → n × n) (n × n) ℂ := fun q x =>
  (1 : Matrix n n ℂ) (q 0).1 x.1 * (1 : Matrix n n ℂ) x.2 (q (Fin.last P)).2 *
    ∏ k : Fin P, (1 : Matrix n n ℂ) (q k.succ).1 (q k.castSucc).2

lemma Gl_vc (Y : Matrix n n ℂ) : Gl P *ᵥ vc Y = gg Y fun _ => 1 := by
  funext q
  have h : (Gl P *ᵥ vc Y) q = ∑ x : n × n, (1 : Matrix n n ℂ) (q 0).1 x.1 *
      (1 : Matrix n n ℂ) x.2 (q (Fin.last P)).2 *
      (∏ k : Fin P, (1 : Matrix n n ℂ) (q k.succ).1 (q k.castSucc).2) * Y x.1 x.2 := rfl
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single (q 0).1 (fun x _ hx => by simp [hx.symm])
    (by simp), Finset.sum_eq_single (q (Fin.last P)).2 (fun x _ hx => by simp [hx]) (by simp)]
  simp only [Matrix.one_apply_eq, one_mul]
  exact mul_comm _ _

variable (Pi : Matrix n n ℂ)

lemma lf_even (X : Matrix n n ℂ) (k j : Fin (P + 1)) :
    lf Pi X false k j = if j = k then X else 1 := by simp [lf]

lemma even_slide (k : Fin P) (X Z : Matrix n n ℂ) :
    dr (sp Pi) false k.castSucc (sr X) *ᵥ gg Z (fun _ => 1) =
      dr (sp Pi) false k.succ (sl X) *ᵥ gg Z fun _ => 1 := by
  have e1 : sr X = sl (1 : Matrix n n ℂ) * sr X := by rw [sl_one, one_mul]
  have e2 : sl X = sl X * sr (1 : Matrix n n ℂ) := by rw [sr_one, mul_one]
  rw [e1, e2, dr_gg, dr_gg]
  simp only [lf_even]
  congr 1
  · simp [(Fin.succ_ne_zero k).symm, (Fin.castSucc_lt_last k).ne']
  · funext i
    by_cases h : i = k <;> simp [h]

lemma even_last (X Z : Matrix n n ℂ) :
    dr (sp Pi) false (Fin.last P) (sr X) *ᵥ gg Z (fun _ => 1) = gg (Z * X) fun _ => 1 := by
  have e1 : sr X = sl (1 : Matrix n n ℂ) * sr X := by rw [sl_one, one_mul]
  rw [e1, dr_gg]
  simp only [lf_even]
  congr 1
  · simp
  · funext i
    simp [(Fin.castSucc_lt_last i).ne]

lemma even_zero (o : Bool) (X Z : Matrix n n ℂ) :
    dr (sp Pi) o (0 : Fin (P + 1)) (sl X) *ᵥ gg Z (fun _ => 1) = gg (X * Z) fun _ => 1 := by
  cases o
  · have e2 : sl X = sl X * sr (1 : Matrix n n ℂ) := by rw [sr_one, mul_one]
    rw [e2, dr_gg]
    simp only [lf_even]
    congr 1
    · simp
    · funext i; simp
  · exact slide_zero X Z

lemma gg_sum_smul (c : ℂ) (Y : Matrix n n ℂ) (R : Fin P → Matrix n n ℂ) :
    c • gg Y R = gg (c • Y) R := (gg_smul c Y R).symm

end ringflow

/-- **On a ring the imaginary-time generator acts on the closing link.** -/
theorem pgenF_imag (s : FStep m P) : pgen (pieceF D β G' false s) * Gl P =
    Gl P * pgen (piece D β G' false s.toStep) := by
  refine op_ext fun Y => ?_
  have e1 : pgen (piece D β G' false s.toStep) *ᵥ vc Y =
      vc (-(HW D s.h s.lam * Y) + Y * D.Hbath) := by
    rw [pgen_imag, add_mulVec, neg_mulVec, sl_vc, sr_vc]; rfl
  rw [← mulVec_mulVec, ← mulVec_mulVec, Gl_vc, e1, Gl_vc]
  set H := HW D s.h s.lam with hH
  set v : (Fin (P + 1) → Occ m L × Occ m L) → ℂ := gg Y fun _ => 1 with hv
  have h0 : pfree (setup D β) ((physFam D).z false) = -sl D.Hbath + sr D.Hbath := by
    rw [pfree_imag]; abel
  have h1 : cg D β G' false s.toStep = -sl H + sl D.Hbath := by
    have a1 := pgen_cg D β G' false s.toStep
    rw [pgen_imag, h0] at a1
    calc _ = (-sl D.Hbath + sr D.Hbath + cg D β G' false s.toStep) +
          (sl D.Hbath - sr D.Hbath) := by abel
      _ = _ := by rw [← a1]; abel
  let a : Fin (P + 1) → (Fin (P + 1) → Occ m L × Occ m L) → ℂ :=
    fun j => dr (SQ m L) false j (sl D.Hbath) *ᵥ v
  let b : Fin (P + 1) → (Fin (P + 1) → Occ m L × Occ m L) → ℂ :=
    fun j => dr (SQ m L) false j (sr D.Hbath) *ᵥ v
  have h2 : (∑ j, dr (SQ m L) false j (pfree (setup D β) ((physFam D).z false))) *ᵥ v =
      ∑ j, (-a j + b j) := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h0, dr_add, dr_neg, add_mulVec, neg_mulVec]
  have h3 : (∑ j : Fin (P + 1), (if false = true ∨ j = 0 then (1 : ℂ) else 0) •
      dr (SQ m L) false j (cg D β G' false s.toStep)) *ᵥ v = -gg (H * Y) (fun _ => 1) + a 0 := by
    rw [Matrix.sum_mulVec, Finset.sum_eq_single (0 : Fin (P + 1))
      (fun j _ hj => by simp [hj]) (by simp)]
    rw [h1, dr_add, dr_neg]
    simp only [or_true, ite_true, one_smul]
    rw [add_mulVec, neg_mulVec]
    congr 2
    exact even_zero _ false _ _
  rw [pgenF_eq, add_mulVec, h2, h3, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Fin.sum_univ_succ a, Fin.sum_univ_castSucc b]
  have h4 : ∑ i : Fin P, b i.castSucc = ∑ i : Fin P, a i.succ :=
    Finset.sum_congr rfl fun i _ => even_slide _ i _ _
  have h5 : b (Fin.last P) = gg (Y * D.Hbath) fun _ => 1 := even_last _ _ _
  have h6 : gg (-(H * Y) + Y * D.Hbath) (fun _ : Fin P => 1) =
      -gg (H * Y) (fun _ => 1) + gg (Y * D.Hbath) fun _ => 1 := by
    rw [gg_add]; congr 1
    have := gg_smul (-1) (H * Y) fun _ : Fin P => (1 : Matrix (Occ m L) (Occ m L) ℂ)
    simpa using this
  rw [h4, h5, h6]
  abel

end ImpurityComplexity.Folds
