import ImpurityComplexity.BathAlgebra
import ImpurityComplexity.KernelFamily

/-!
# The contour of the impurity model

`piece` is a segment of the contour: Hamiltonian evolution of the density matrix in real time, or
the preparation of the thermal state in imaginary time. `pgen_real`, `pgen_imag` identify the
generator with `-i[H, ·]` and `Y ↦ -HY + Y H_b`.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The physical bath as a family of modes. -/
def physFam : Fam (Fin L) m := ⟨fun p => D.ε p, D.V, fun α p => conj (D.V α p)⟩

/-- The hybridization with driven couplings `lam`. -/
noncomputable def HD (lam : Fin m → ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  ∑ α, (lam α • ((d α)ᴴ * D.B α) + conj (lam α) • ((D.B α)ᴴ * d α))

/-- The Hamiltonian with impurity part `h` and couplings `lam`. -/
noncomputable def HW (h : IOp m) (lam : Fin m → ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  imp h + HD D lam + D.Hbath

/-- Without drive the hybridization is `Hhyb`. -/
lemma HD_one : HD D (fun _ => 1) = D.Hhyb := by simp [HD, DiscreteModel.Hhyb]

/-- Prefactors of the four couplings. -/
noncomputable def co (re : Bool) (k : Fin 4) : ℂ := match k with
  | 0 => if re then -Complex.I else -1
  | 1 => if re then Complex.I else 1
  | 2 => if re then Complex.I else 0
  | 3 => if re then -Complex.I else 0

lemma norm_co (re : Bool) (k : Fin 4) : ‖co re k‖ ≤ 1 := by
  cases re <;> fin_cases k <;> simp [co]

/-- Whether the impurity operator of a coupling is `d†`. -/
def dag (k : Fin 4) : Bool := match k with | 0 => true | 1 => false | 2 => true | 3 => false
/-- Whether a coupling acts from the left. -/
def lft (k : Fin 4) : Bool := match k with | 0 => true | 1 => true | 2 => false | 3 => false

/-- Prefactor of a coupling, with the drive. -/
noncomputable def cl (lam : Fin m → ℂ) (re : Bool) (q : Fin 4 × Fin m) : ℂ :=
  co re q.1 * if dag q.1 then lam q.2 else conj (lam q.2)

lemma norm_cl {lam : Fin m → ℂ} (h : ∀ α, ‖lam α‖ ≤ 1) (re : Bool) (q : Fin 4 × Fin m) :
    ‖cl lam re q‖ ≤ 1 := by
  rw [cl, norm_mul]
  refine (mul_le_mul (norm_co _ _) ?_ (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  split_ifs
  · exact h _
  · rw [Complex.norm_conj]; exact h _

/-- The coupling labelled by `c`. -/
def dec (c : Fin (4 * m)) : Fin 4 × Fin m := finProdFinEquiv.symm c

/-- A segment: impurity Hamiltonian `h`, couplings `lam`, duration `t`, then the operator `A` of
    parity `o`. -/
structure Step (m : ℕ) where
  h : IOp m
  lam : Fin m → ℂ
  t : ℝ
  A : IOp m
  left : Bool
  o : Bool
  h_even : pp m * h = h * pp m
  lam_le : ∀ α, ‖lam α‖ ≤ 1
  t_nonneg : 0 ≤ t
  A_par : pp m * A = sg o • (A * pp m)

/-- The impurity part of the generator, for left and right multiplications `l`, `r`. -/
def lgen {k : Type*} [Fintype k] [DecidableEq k] (re : Bool) (h : Matrix k k ℂ) :
    Matrix (k × k) (k × k) ℂ :=
  if re then (-Complex.I) • (sl h - sr h) else -sl h

lemma lgen_eop (P : IOp m) (re : Bool) (h : IOp m) : lgen re h =
    (if re then -Complex.I else -1) • eop P h true false +
      (if re then Complex.I else 0) • eop P h false false := by
  cases re <;> simp [lgen, eop, sub_eq_add_neg]

lemma lgen_Eop (re : Bool) (h : IOp m) : lgen re (imp h : Matrix (Occ m L) (Occ m L) ℂ) =
    (if re then -Complex.I else -1) • Eop L h true false +
      (if re then Complex.I else 0) • Eop L h false false := by
  cases re <;> simp [lgen, Eop, eop, sub_eq_add_neg]

lemma even_sg {h : IOp m} (H : pp m * h = h * pp m) : pp m * h = sg false • (h * pp m) := by
  rw [H]; simp [sg]

lemma F_even {h : IOp m} (H : pp m * h = h * pp m) (k : Two L) (left : Bool) :
    (setup D β).F k * Eop L h left false = Eop L h left false * (setup D β).F k := by
  rw [F_Eop D β (even_sg H)]; simp [sg]
lemma even_Fd {h : IOp m} (H : pp m * h = h * pp m) (k : Two L) (left : Bool) :
    Eop L h left false * (setup D β).Fd k = (setup D β).Fd k * Eop L h left false := by
  rw [Eop_Fd D β (even_sg H)]; simp [sg]
lemma Q_even {h : IOp m} (H : pp m * h = h * pp m) (left : Bool) :
    (setup D β).Q * Eop L h left false = Eop L h left false * (setup D β).Q := by
  rw [Q_Eop D β (even_sg H)]; simp [sg]
lemma q_even {h : IOp m} (H : pp m * h = h * pp m) (left : Bool) :
    (setup D β).q * eo h left false = eo h left false * (setup D β).q := by
  rw [q_eo D β (even_sg H)]; simp [sg]

/-- A segment of the contour. -/
noncomputable def piece (re : Bool) (s : Step m) : Piece' (setup D β) (Lex (J ⊕ J)) where
  L := lgen re (imp s.h)
  l := lgen re s.h
  z := (physFam D).z re
  z' := G'.z re
  C := 4 * m
  D c := cl s.lam re (dec c) • Eop L (dd (dec c).2 (dag (dec c).1)) (lft (dec c).1) true
  d c := cl s.lam re (dec c) • eo (dd (dec c).2 (dag (dec c).1)) (lft (dec c).1) true
  x c := (physFam D).fv (Fam.ty (dec c).1) (dec c).2 1 0 0
  y c := (physFam D).y β re (dec c).1 (dec c).2
  x' c := G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0
  y' c := G'.y β re (dec c).1 (dec c).2
  t := s.t
  X := Eop L s.A s.left s.o
  e := eo s.A s.left s.o
  σ := sg s.o
  t_nonneg := s.t_nonneg
  σ_sq := sg_sq _
  L_J := by
    show _ * Jb D β = Jb D β * _
    rw [lgen_Eop, lgen_eop (pp m), Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Eop_J, Eop_J]; rfl
  D_J c := by
    show _ * Jb D β = Jb D β * _
    rw [Matrix.smul_mul, Matrix.mul_smul, Eop_J]
  X_J := Eop_J D β _ _ _
  F_L k := by
    rw [lgen_Eop, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      F_even D β s.h_even, F_even D β s.h_even]
  L_Fd k := by
    rw [lgen_Eop, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      even_Fd D β s.h_even, even_Fd D β s.h_even]
  Q_L := by
    rw [lgen_Eop, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      Q_even D β s.h_even, Q_even D β s.h_even]
  F_D c k := by
    rw [mul_smul_comm, F_Eop D β (dd_odd _ _), smul_mul_assoc]; simp [sg]
  D_Fd c k := by
    rw [smul_mul_assoc, Eop_Fd D β (dd_odd _ _), mul_smul_comm]; simp [sg]
  Q_D c := by
    rw [mul_smul_comm, Q_Eop D β (dd_odd _ _), smul_mul_assoc]; simp [sg]
  F_X k := F_Eop D β s.A_par k _
  X_Fd k := Eop_Fd D β s.A_par k _
  Q_X := Q_Eop D β s.A_par _
  q_l := by
    rw [lgen_eop (pp m), mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc]
    have := q_even D β s.h_even
    rw [show eop (pp m) s.h true false = eo s.h true false from rfl,
      show eop (pp m) s.h false false = eo s.h false false from rfl, this, this]
  q_d c := by
    rw [mul_smul_comm, q_eo D β (dd_odd _ _), smul_mul_assoc]; simp [sg]
  q_e := q_eo D β s.A_par _
  norm_D c := by
    rw [norm_smul]
    exact (mul_le_mul (norm_cl s.lam_le _ _) (norm_Eop_dd _ _ _) (norm_nonneg _) zero_le_one).trans
      (one_mul 1).le

/-! ## The physical generator -/

lemma sum_two {E : Type*} [AddCommMonoid E] (f : Two L → E) :
    ∑ k, f k = ∑ p, f (toLex (.inl p)) + ∑ p, f (toLex (.inr p)) :=
  Fintype.sum_sum_type (fun k : Fin L ⊕ Fin L => f (toLex k))

lemma BH_eq (α : Fin m) : (D.B α)ᴴ = ∑ p, conj (D.V α p) • (D.c p)ᴴ := by
  rw [B, conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ => conjTranspose_smul _ _

/-- The bath operator of a coupling. -/
noncomputable def bop (k : Fin 4) (α : Fin m) : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ :=
  match k with
  | 0 => sl (D.B α)
  | 1 => sl (D.B α)ᴴ
  | 2 => tw (PP m L) (D.B α)
  | 3 => tw (PP m L) (D.B α)ᴴ

lemma tw_add (P X Y : Matrix (Occ m L) (Occ m L) ℂ) : tw P (X + Y) = tw P X + tw P Y := by
  rw [tw, sr_add, mul_add]; rfl
lemma tw_smul (P X : Matrix (Occ m L) (Occ m L) ℂ) (a : ℂ) : tw P (a • X) = a • tw P X := by
  rw [tw, sr_smul, mul_smul_comm]; rfl
lemma tw_sum {ι : Type*} (s : Finset ι) (P : Matrix (Occ m L) (Occ m L) ℂ)
    (X : ι → Matrix (Occ m L) (Occ m L) ℂ) : tw P (∑ i ∈ s, X i) = ∑ i ∈ s, tw P (X i) := by
  rw [tw, sr_sum, Finset.mul_sum]; rfl

/-- The modes add up to the bath operator. -/
lemma plin_eq (re : Bool) (k : Fin 4) (α : Fin m) (h : re = true ∨ lft k = true) :
    plin (setup D β) ((physFam D).fv (Fam.ty k) α 1 0 0) ((physFam D).y β re k α) = bop D k α := by
  have hF : ∀ p, (setup D β).F (toLex (.inl p)) = (bathOf D).f β p := fun _ => rfl
  have hG : ∀ p, (setup D β).F (toLex (.inr p)) = (bathOf D).g β p := fun _ => rfl
  have hFd : ∀ p, (setup D β).Fd (toLex (.inl p)) = (bathOf D).fd p := fun _ => rfl
  have hGd : ∀ p, (setup D β).Fd (toLex (.inr p)) = (bathOf D).gd p := fun _ => rfl
  have g0 : ∀ p, gu β 0 (D.ε p) = (bathOf D).ν β p := fun p => (nu_eq D β p).symm
  have g1 : ∀ p, gu β β (D.ε p) = 1 - (bathOf D).ν β p := fun p => (one_sub_nu D β p).symm
  have r0 : ∀ p, conj ((bathOf D).ν β p) = (bathOf D).ν β p := fun p => Complex.conj_ofReal _
  have s1 : ∀ p, sl (D.c p) = _ := (bathOf D).sl_c β
  have s2 : ∀ p, sl (D.c p)ᴴ = _ := (bathOf D).sl_cH β
  have s3 : ∀ p, tw (PP m L) (D.c p) = _ := (bathOf D).tw_c β
  have s4 : ∀ p, tw (PP m L) (D.c p)ᴴ = _ := (bathOf D).tw_cH β
  simp only [plin, sum_two, hF, hG, hFd, hGd]
  fin_cases k
  · show _ = sl (D.B α)
    simp only [B, sl_sum, sl_smul, s1, Fam.fv, Fam.y, Fam.ty, ofLex_toLex, Sum.elim_inl,
      Sum.elim_inr, physFam, ite_true, g0, map_mul, Complex.conj_conj, r0, smul_add, smul_smul,
      Finset.sum_add_distrib]
    simp
  · show _ = sl (D.B α)ᴴ
    simp only [BH_eq, sl_sum, sl_smul, s2, Fam.fv, Fam.y, Fam.ty, ofLex_toLex, Sum.elim_inl,
      Sum.elim_inr, physFam, g1, smul_add, smul_smul, Finset.sum_add_distrib]
    simp
  · obtain rfl : re = true := h.resolve_right (by simp [lft])
    show _ = tw _ (D.B α)
    simp only [B, tw_sum, tw_smul, s3, Fam.fv, Fam.y, Fam.ty, ofLex_toLex, Sum.elim_inl,
      Sum.elim_inr, physFam, ite_true, g1, map_mul, map_sub, map_one, Complex.conj_conj, r0,
      smul_sub, smul_smul, Finset.sum_sub_distrib, neg_smul, Finset.sum_neg_distrib]
    simp [sub_eq_add_neg]
  · obtain rfl : re = true := h.resolve_right (by simp [lft])
    show _ = tw _ (D.B α)ᴴ
    simp only [BH_eq, tw_sum, tw_smul, s4, Fam.fv, Fam.y, Fam.ty, ofLex_toLex, Sum.elim_inl,
      Sum.elim_inr, physFam, ite_true, g0, smul_sub, smul_smul, Finset.sum_sub_distrib, neg_smul,
      Finset.sum_neg_distrib]
    simp [sub_eq_add_neg]

lemma pfree_real : pfree (setup D β) ((physFam D).z true) =
    (-Complex.I) • (sl D.Hbath - sr D.Hbath) := by
  have h := (bathOf D).sl_sub_sr_Hb PP_isParity β
  have e : (bathOf D).Hb = D.Hbath := rfl
  rw [e] at h
  rw [h, pfree, sum_two, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (-Complex.I * (D.ε p : ℂ)) • ((bathOf D).fd p * (bathOf D).f β p) +
    conj (-Complex.I * (D.ε p : ℂ)) • ((bathOf D).gd p * (bathOf D).g β p) =
    (-Complex.I) • ((D.ε p : ℂ) • ((bathOf D).fd p * (bathOf D).f β p -
      (bathOf D).gd p * (bathOf D).g β p))
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  module

lemma pfree_imag : pfree (setup D β) ((physFam D).z false) = -(sl D.Hbath - sr D.Hbath) := by
  have h := (bathOf D).sl_sub_sr_Hb PP_isParity β
  have e : (bathOf D).Hb = D.Hbath := rfl
  rw [e] at h
  rw [h, pfree, sum_two, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (-(D.ε p : ℂ)) • ((bathOf D).fd p * (bathOf D).f β p) +
    conj (D.ε p : ℂ) • ((bathOf D).gd p * (bathOf D).g β p) =
    -((D.ε p : ℂ) • ((bathOf D).fd p * (bathOf D).f β p - (bathOf D).gd p * (bathOf D).g β p))
  simp only [Complex.conj_ofReal]
  module

lemma dH_eq (α : Fin m) : (d α : Matrix (Occ m L) (Occ m L) ℂ)ᴴ = imp (jw α)ᴴ := imp_conj _

lemma B_dd (α : Fin m) (b : Bool) : D.B α * imp (dd α b) = -(imp (dd α b) * D.B α) := by
  rw [D.B_eq, bath_imp (dd_odd α b)]; simp [sg]
lemma BH_dd (α : Fin m) (b : Bool) : (D.B α)ᴴ * imp (dd α b) = -(imp (dd α b) * (D.B α)ᴴ) := by
  rw [D.B_eq, conjTranspose_kronecker, parity_conj, bath_imp (dd_odd α b)]; simp [sg]

lemma PP_dd (α : Fin m) (b : Bool) : PP m L * imp (dd α b) = -(imp (dd α b) * PP m L) := by
  rw [PP_imp (dd_odd α b)]; simp [sg]

/-- The couplings of an orbital are the hybridization acting from the left and right. -/
lemma coup_left (α : Fin m) (a b : ℂ) :
    sl (a • ((d α)ᴴ * D.B α) + b • ((D.B α)ᴴ * d α)) =
      a • (Eop L (dd α true) true true * bop D 0 α) -
        b • (Eop L (dd α false) true true * bop D 1 α) := by
  have h : (D.B α)ᴴ * d α = -(imp (dd α false) * (D.B α)ᴴ) := BH_dd D α false
  rw [h, sl_add, sl_smul, sl_smul, sl_neg, ← sl_mul, ← sl_mul, dH_eq, sub_eq_add_neg, smul_neg]; rfl

lemma coup_right (α : Fin m) (a b : ℂ) :
    sr (a • ((d α)ᴴ * D.B α) + b • ((D.B α)ᴴ * d α)) =
      a • (Eop L (dd α true) false true * bop D 2 α) -
        b • (Eop L (dd α false) false true * bop D 3 α) := by
  have h1 := tw_tw PP_isParity (PP_dd (L := L) α true) (D.B α)
  have h2 := tw_tw PP_isParity (PP_dd (L := L) α false) (D.B α)ᴴ
  have e1 : Eop L (dd α true) false true * bop D 2 α = -sr (D.B α * imp (dd α true)) := h1
  have e2 : Eop L (dd α false) false true * bop D 3 α = -sr ((D.B α)ᴴ * imp (dd α false)) := h2
  rw [e1, e2, B_dd, sr_neg, neg_neg, sr_add, sr_smul, sr_smul, dH_eq, smul_neg, sub_neg_eq_add]; rfl

lemma sum_dec {E : Type*} [AddCommMonoid E] (f : Fin 4 × Fin m → E) :
    ∑ c : Fin (4 * m), f (dec c) = ∑ α, f (0, α) + ∑ α, f (1, α) + ∑ α, f (2, α) + ∑ α, f (3, α) := by
  have h1 : ∑ c : Fin (4 * m), f (dec c) = ∑ q : Fin 4 × Fin m, f q :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [h1, Fintype.sum_prod_type]
  exact Fin.sum_univ_four _

/-- Sum of a coupling over the orbitals, with weights `a`. -/
noncomputable def cs (k : Fin 4) (a : Fin m → ℂ) : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ :=
  ∑ α, a α • (Eop L (dd α (dag k)) (lft k) true * bop D k α)

lemma couplings_eq (re : Bool) (s : Step m) :
    ∑ c, (piece D β G' re s).D c * plin (setup D β) ((piece D β G' re s).x c)
      ((piece D β G' re s).y c) = co re 0 • cs D 0 s.lam + co re 1 • cs D 1 (fun α => conj (s.lam α)) +
        co re 2 • cs D 2 s.lam + co re 3 • cs D 3 (fun α => conj (s.lam α)) := by
  have h1 := sum_dec fun q : Fin 4 × Fin m =>
    cl s.lam re q • (Eop L (dd q.2 (dag q.1)) (lft q.1) true * bop D q.1 q.2)
  have h2 : ∀ k : Fin 4, ∀ a : Fin m → ℂ, (∀ α, cl s.lam re (k, α) = co re k * a α) →
      ∑ α, cl s.lam re (k, α) • (Eop L (dd α (dag k)) (lft k) true * bop D k α) =
        co re k • cs D k a := by
    intro k a ha
    rw [cs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [ha, mul_smul]
  rw [h2 0 s.lam fun _ => rfl, h2 1 (fun α => conj (s.lam α)) fun _ => rfl, h2 2 s.lam fun _ => rfl,
    h2 3 (fun α => conj (s.lam α)) fun _ => rfl] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun c _ => ?_
  show (cl s.lam re (dec c) • Eop L _ _ true) *
    plin _ ((physFam D).fv _ _ 1 0 0) ((physFam D).y β re _ _) = _
  rw [smul_mul_assoc]
  by_cases h : re = true ∨ lft (dec c).1 = true
  · rw [plin_eq D β re _ _ h]
  · have : cl s.lam re (dec c) = 0 := by
      push Not at h
      obtain ⟨h1, h2⟩ := h
      rw [cl]
      cases re
      · generalize (dec c).1 = k at h2
        fin_cases k <;> simp [lft, co] at h2 ⊢
      · simp at h1
    rw [this, zero_smul, zero_smul]

lemma sl_HD (lam : Fin m → ℂ) :
    sl (HD D lam) = cs D 0 lam - cs D 1 fun α => conj (lam α) := by
  rw [HD, sl_sum, Finset.sum_congr rfl fun α _ => coup_left D α _ _, Finset.sum_sub_distrib]; rfl

lemma sr_HD (lam : Fin m → ℂ) :
    sr (HD D lam) = cs D 2 lam - cs D 3 fun α => conj (lam α) := by
  rw [HD, sr_sum, Finset.sum_congr rfl fun α _ => coup_right D α _ _, Finset.sum_sub_distrib]; rfl

/-- **In real time the generator is `-i[H, ·]`.** -/
theorem pgen_real (s : Step m) :
    pgen (piece D β G' true s) = (-Complex.I) • (sl (HW D s.h s.lam) - sr (HW D s.h s.lam)) := by
  rw [pgen, couplings_eq]
  show (-Complex.I) • (sl (imp s.h) - sr (imp s.h)) + pfree (setup D β) ((physFam D).z true) +
    ((-Complex.I) • cs D 0 _ + Complex.I • cs D 1 _ + Complex.I • cs D 2 _ +
      (-Complex.I) • cs D 3 _) = _
  rw [pfree_real, HW, sl_add, sl_add, sr_add, sr_add, sl_HD, sr_HD]
  generalize cs D 0 _ = a0, cs D 1 _ = a1, cs D 2 _ = a2, cs D 3 _ = a3, sl (imp s.h) = b0,
    sr (imp s.h) = b1, sl D.Hbath = b2, sr D.Hbath = b3
  module

/-- **In imaginary time it is `Y ↦ -H Y + Y H_b`.** -/
theorem pgen_imag (s : Step m) :
    pgen (piece D β G' false s) = -sl (HW D s.h s.lam) + sr D.Hbath := by
  rw [pgen, couplings_eq]
  show -sl (imp s.h) + pfree (setup D β) ((physFam D).z false) +
    ((-1 : ℂ) • cs D 0 _ + (1 : ℂ) • cs D 1 _ + (0 : ℂ) • cs D 2 _ + (0 : ℂ) • cs D 3 _) = _
  rw [pfree_imag, HW, sl_add, sl_add, sl_HD]
  generalize cs D 0 _ = a0, cs D 1 _ = a1, cs D 2 _ = a2, cs D 3 _ = a3, sl (imp s.h) = b0,
    sl D.Hbath = b2, sr D.Hbath = b3
  module

end ImpurityComplexity.Exchange
