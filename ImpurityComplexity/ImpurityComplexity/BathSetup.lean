import ImpurityComplexity.Exchange
import ImpurityComplexity.Thermofield
import ImpurityComplexity.ThermalFactor
import ImpurityComplexity.ThermalContour

/-!
# The discrete impurity model as a system with thermofield modes

`setup D β` is the `Setup` of `Exchange` for the impurity model `D` at inverse temperature `β`: the
operators act on density matrices of impurity and bath, the physical modes are the thermofield modes
of the bath, and the small system consists of the density matrices of the impurity.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial
open scoped Kronecker Matrix.Norms.L2Operator

section general
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma vc_surj (v : n × n → ℂ) : ∃ Y : Matrix n n ℂ, vc Y = v := ⟨fun i j => v (i, j), rfl⟩

lemma vc_inj {X Y : Matrix n n ℂ} (h : vc X = vc Y) : X = Y := by
  ext i j; exact congrFun h (i, j)

lemma sp_vc (P Y : Matrix n n ℂ) : sp P *ᵥ vc Y = vc (P * Y * P) := by
  rw [sp_eq, ← mulVec_mulVec, sr_vc, sl_vc, Matrix.mul_assoc]

lemma tw_vc (P X Y : Matrix n n ℂ) : tw P X *ᵥ vc Y = vc (P * (Y * X) * P) := by
  rw [tw, ← mulVec_mulVec, sr_vc, sp_vc]

lemma trace_vc (Y : Matrix n n ℂ) : vc (1 : Matrix n n ℂ) ⬝ᵥ vc Y = Y.trace := by
  simp only [dotProduct, vc, Fintype.sum_prod_type, trace, diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]; simp

/-- A row vector vanishes if it vanishes on all matrices. -/
lemma vecMul_eq_zero {k : Type*} [Fintype k] {A : Matrix k (n × n) ℂ} {r : k → ℂ}
    (h : ∀ Y : Matrix n n ℂ, r ⬝ᵥ (A *ᵥ vc Y) = 0) : r ᵥ* A = 0 := by
  classical
  funext p
  obtain ⟨Y, hY⟩ := vc_surj (Pi.single p (1 : ℂ))
  have := h Y
  rw [hY, dotProduct_mulVec] at this
  simpa using this

/-- Two operators agree if they agree on all matrices. -/
lemma op_ext {k : Type*} [Fintype k] {A B : Matrix k (n × n) ℂ}
    (h : ∀ Y : Matrix n n ℂ, A *ᵥ vc Y = B *ᵥ vc Y) : A = B := by
  classical
  ext i p
  obtain ⟨Y, hY⟩ := vc_surj (Pi.single p (1 : ℂ))
  have := congrFun (h Y) i
  rw [hY] at this
  simpa using this

lemma norm_sl_le (X : Matrix n n ℂ) : ‖sl X‖ ≤ ‖X‖ := by
  let φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n × n) (n × n) ℂ :=
    { toFun := sl
      map_one' := sl_one
      map_mul' := fun X Y => (sl_mul X Y).symm
      map_zero' := sl_zero
      map_add' := sl_add
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, sl_smul, sl_one,
        Algebra.algebraMap_eq_smul_one]
      map_star' := fun X => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, sl, sl, conjTranspose_kronecker,
          conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

lemma norm_sr_le (X : Matrix n n ℂ) : ‖sr X‖ ≤ ‖Xᵀ‖ := by
  let φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n × n) (n × n) ℂ :=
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
  exact NonUnitalStarAlgHom.norm_apply_le φ Xᵀ

end general

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ)

/-- Parity of impurity and bath. -/
def PP (m L : ℕ) : Matrix (Occ m L) (Occ m L) ℂ := parity (Fin m) ⊗ₖ parity (Fin L)

lemma PP_sq : PP m L * PP m L = 1 := by
  rw [PP, ← mul_kronecker_mul, parity_sq, parity_sq, one_kronecker_one]

lemma PP_isParity : IsParity (PP m L) := ⟨PP_sq⟩

lemma jwH_parity {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) :
    (jw p)ᴴ * parity κ = -(parity κ * (jw p)ᴴ) := by
  have := congrArg conjTranspose (jw_parity p)
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, parity_conj] at this
  rw [this, neg_neg]

lemma c₀_parity (p : Fin L) : D.c₀ p * parity (Fin L) = -(parity (Fin L) * D.c₀ p) := by
  unfold DiscreteModel.c₀; split_ifs
  · exact jw_parity p
  · exact jwH_parity p

lemma c₀H_parity (p : Fin L) : (D.c₀ p)ᴴ * parity (Fin L) = -(parity (Fin L) * (D.c₀ p)ᴴ) := by
  unfold DiscreteModel.c₀; split_ifs
  · exact jwH_parity p
  · rw [conjTranspose_conjTranspose]; exact jw_parity p

lemma cH_eq (p : Fin L) : (D.c p)ᴴ = parity (Fin m) ⊗ₖ (D.c₀ p)ᴴ := by
  rw [DiscreteModel.c, conjTranspose_kronecker, parity_conj]

/-- The bath of the model. -/
noncomputable def bathOf : Bath (PP m L) (Fin L) where
  c := D.c
  ε := D.ε
  odd p := by
    rw [DiscreteModel.c, PP, ← mul_kronecker_mul, ← mul_kronecker_mul, c₀_parity, kron_neg', neg_neg]
  oddH p := by
    rw [cH_eq, PP, ← mul_kronecker_mul, ← mul_kronecker_mul, c₀H_parity, kron_neg', neg_neg]
  cc p q := by
    rw [DiscreteModel.c, DiscreteModel.c, ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add]
    by_cases h : p = q
    · subst h; rw [D.c₀_sq, add_zero, kronecker_zero]
    · rw [D.c₀_anticomm p q h, neg_add_cancel, kronecker_zero]
  car p q := by
    rw [cH_eq, DiscreteModel.c, ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, D.c₀_car,
      parity_sq]
    split_ifs
    · exact one_kronecker_one
    · exact kronecker_zero _

/-- Energy of a bath state. -/
noncomputable def eB (S : Finset (Fin L)) : ℝ := D.en S + D.eb

/-- Partition function of the bath. -/
noncomputable def Zb : ℝ := ∑ S : Finset (Fin L), Real.exp (-β * eB D S)

lemma Zb_pos : 0 < Zb D β := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The function `e^{-zH_b}` on the full space. -/
noncomputable def hb (z : ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  1 ⊗ₖ diagonal fun S => Complex.exp (-z * eB D S)

lemma Hbath_diag : D.Hbath = 1 ⊗ₖ diagonal fun S => (eB D S : ℂ) := by
  rw [D.Hbath_eq]
  have : (D.eb : ℂ) • (1 : Matrix (Occ m L) (Occ m L) ℂ) =
      (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ diagonal fun _ => (D.eb : ℂ) := by
    rw [← one_kronecker_one, ← kronecker_smul]
    congr 1
    rw [← diagonal_one, ← diagonal_smul]; congr 1; funext S; simp
  rw [this, ← kronecker_add, diagonal_add]
  congr 2; funext S; simp [eB]

lemma heat_Hbath (z : ℂ) : heat D.Hbath z = hb D z := by
  rw [heat, Hbath_diag, hb]
  have h1 : z • -((1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ
      diagonal fun S => (eB D S : ℂ)) =
      diagonal fun p : Occ m L => -z * (eB D p.2 : ℂ) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [diagonal_apply_ne _ hpq]
  rw [h1, Matrix.exp_diagonal, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1; funext p
  rw [one_mul, Complex.exp_eq_exp_ℂ]
  exact Pi.coe_exp _ _

/-- The thermal state of the bath, on the bath. -/
noncomputable def ρb : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  diagonal fun S => ((Zb D β : ℂ))⁻¹ * Complex.exp (-(β : ℂ) * eB D S)

lemma ρb_eq : (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ ρb D β =
    ((Zb D β : ℂ))⁻¹ • hb D β := by
  rw [hb, ← kronecker_smul]; congr 1
  rw [ρb, ← diagonal_smul]; rfl

lemma trace_ρb : (ρb D β).trace = 1 := by
  rw [ρb, trace_diagonal, ← Finset.mul_sum]
  have h : ∑ S : Finset (Fin L), Complex.exp (-(β : ℂ) * eB D S) = (Zb D β : ℂ) := by
    rw [Zb]; push_cast; rfl
  rw [h, inv_mul_cancel₀]
  exact_mod_cast (Zb_pos D β).ne'

/-- `c_p` lowers the bath energy by `ε_p`. -/
lemma c_heat (p : Fin L) : D.c p * D.Hbath = (D.Hbath + (D.ε p : ℂ) • 1) * D.c p := by
  have h := fun q => (bathOf D).car p q
  have h2 := fun q => (bathOf D).cc p q
  simp only [DiscreteModel.Hbath, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, one_mul]
  have h3 : ∀ q, D.c p * ((D.c q)ᴴ * D.c q) =
      (D.c q)ᴴ * D.c q * D.c p + if p = q then D.c q else 0 := by
    intro q
    have h4 : D.c p * (D.c q)ᴴ = (if p = q then 1 else 0) - (D.c q)ᴴ * D.c p :=
      eq_sub_of_add_eq (h q)
    have h5 : D.c p * D.c q = -(D.c q * D.c p) := eq_neg_of_add_eq_zero_left (h2 q)
    rw [← mul_assoc, h4, sub_mul, mul_assoc, h5, mul_neg, sub_neg_eq_add, ← mul_assoc, add_comm]
    split_ifs <;> simp
  simp only [h3, smul_add, Finset.sum_add_distrib]
  simp

lemma cH_heat (p : Fin L) : D.Hbath * (D.c p)ᴴ = (D.c p)ᴴ * (D.Hbath + (D.ε p : ℂ) • 1) := by
  have hH : D.Hbathᴴ = D.Hbath := by
    rw [Hbath_diag, conjTranspose_kronecker, conjTranspose_one, diagonal_conjTranspose]
    congr 2
  have := congrArg conjTranspose (c_heat D p)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_add, hH, conjTranspose_smul,
    conjTranspose_one] at this
  simpa using this

lemma c_hb (p : Fin L) (z : ℂ) :
    hb D z * D.c p = Complex.exp (z * D.ε p) • (D.c p * hb D z) := by
  have h1 : SemiconjBy (D.c p) (z • -D.Hbath) (z • -D.Hbath + (-(z * D.ε p)) • 1) := by
    show D.c p * (z • -D.Hbath) = (z • -D.Hbath + (-(z * D.ε p)) • 1) * D.c p
    rw [mul_smul_comm, mul_neg, c_heat]
    simp only [add_mul, smul_mul_assoc, neg_mul, one_mul, smul_neg, smul_add, smul_smul, neg_smul]
    abel
  have h2 : D.c p * exp (z • -D.Hbath) = exp (z • -D.Hbath + (-(z * D.ε p)) • 1) * D.c p :=
    semiconj_exp h1
  rw [exp_add_smul_one, smul_mul_assoc] at h2
  rw [← heat_Hbath, heat, h2, smul_smul, ← Complex.exp_add]; simp

lemma cH_hb (p : Fin L) (z : ℂ) :
    hb D z * (D.c p)ᴴ = Complex.exp (-(z * D.ε p)) • ((D.c p)ᴴ * hb D z) := by
  have h1 : SemiconjBy (D.c p)ᴴ (z • -D.Hbath + (-(z * D.ε p)) • 1) (z • -D.Hbath) := by
    show (D.c p)ᴴ * (z • -D.Hbath + (-(z * D.ε p)) • 1) = (z • -D.Hbath) * (D.c p)ᴴ
    rw [smul_mul_assoc, neg_mul, cH_heat]
    simp only [mul_add, mul_smul_comm, mul_neg, mul_one, smul_neg, smul_add, smul_smul, neg_smul]
    abel
  have h2 : (D.c p)ᴴ * exp (z • -D.Hbath + (-(z * D.ε p)) • 1) = exp (z • -D.Hbath) * (D.c p)ᴴ :=
    semiconj_exp h1
  rw [exp_add_smul_one, mul_smul_comm] at h2
  rw [← heat_Hbath, heat, h2]

lemma PP_hb (z : ℂ) : PP m L * hb D z = hb D z * PP m L := by
  rw [PP, hb, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [parity, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext S; ring

lemma hb_flip (z : ℂ) {X : Matrix (Occ m L) (Occ m L) ℂ} (hX : PP m L * X = -(X * PP m L)) :
    PP m L * (hb D z * X) * PP m L = -(hb D z * X) := by
  rw [← Matrix.mul_assoc, PP_hb, Matrix.mul_assoc (hb D z), hX, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_assoc X, PP_sq, Matrix.mul_one]

lemma one_add_ne (x : ℝ) : (1 : ℂ) + Complex.exp (β * x) ≠ 0 := by
  have : (0 : ℝ) < 1 + Real.exp (β * x) := by positivity
  exact_mod_cast this.ne'

lemma cmb_smul_vc (u v k : ℂ) (X Y : Matrix (Occ m L) (Occ m L) ℂ) :
    cmb (PP m L) u v X *ᵥ vc (k • Y) = k • vc (u • (X * Y) + v • (PP m L * (Y * X) * PP m L)) := by
  have h : vc (k • Y) = k • vc Y := rfl
  rw [h, mulVec_smul, cmb, add_mulVec, smul_mulVec, smul_mulVec, sl_vc, tw_vc]; rfl

lemma vc_zero' : vc (0 : Matrix (Occ m L) (Occ m L) ℂ) = 0 := rfl

/-- Occupations through the thermal factors. -/
lemma nu_eq (p : Fin L) : (bathOf D).ν β p = gu β 0 (D.ε p) := by
  rw [Bath.ν, gu]; push_cast; simp [bathOf]

lemma one_sub_nu (p : Fin L) : 1 - (bathOf D).ν β p = gu β β (D.ε p) := by
  rw [Bath.ν, gu]
  have h : (1 : ℂ) + Complex.exp (β * D.ε p) ≠ 0 := by
    have : (0 : ℝ) < 1 + Real.exp (β * D.ε p) := by positivity
    exact_mod_cast this.ne'
  push_cast
  show 1 - (1 + Complex.exp (β * D.ε p))⁻¹ = _
  field_simp; ring

/-- `Y ↦ Y ⊗ ρ_b`. -/
noncomputable def Jb : Matrix (Occ m L × Occ m L) (Finset (Fin m) × Finset (Fin m)) ℂ :=
  fun p q => (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) p.1.1 q.1 *
    (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) p.2.1 q.2 * ρb D β p.1.2 p.2.2

lemma Jb_vc (Y : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) :
    Jb D β *ᵥ vc Y = vc (Y ⊗ₖ ρb D β) := by
  funext ⟨⟨i, s⟩, ⟨j, t⟩⟩
  have h : (Jb D β *ᵥ vc Y) ((i, s), (j, t)) = ∑ q : Finset (Fin m) × Finset (Fin m),
    (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) i q.1 *
    (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) j q.2 * ρb D β s t * Y q.1 q.2 := rfl
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp),
    Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm]) (by simp)]
  show _ = Y i j * ρb D β s t
  simp [mul_comm]

/-- The bath modes, ordered. -/
abbrev Two (L : ℕ) := Lex (Fin L ⊕ Fin L)

lemma parity_ρb : parity (Fin L) * ρb D β * parity (Fin L) = ρb D β := by
  rw [ρb, parity, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext S
  have : ((-1 : ℂ) ^ S.card) * (-1) ^ S.card = 1 := by rw [← mul_pow]; simp
  linear_combination ((Zb D β : ℂ)⁻¹ * Complex.exp (-(β : ℂ) * eB D S)) * this

/-- The model with thermofield modes. -/
noncomputable def setup : Setup (Occ m L × Occ m L) (Finset (Fin m) × Finset (Fin m)) (Two L) where
  Q := sp (PP m L)
  Q_sq := sp_sq PP_isParity
  F k := (bathOf D).F β (ofLex k)
  Fd k := (bathOf D).Fd (ofLex k)
  F_car k k' := by
    rw [(bathOf D).F_car PP_isParity β]; simp
  F_F k k' := (bathOf D).F_F PP_isParity β _ _
  Fd_Fd k k' := (bathOf D).Fd_Fd PP_isParity _ _
  F_odd k := (bathOf D).F_odd PP_isParity β _
  Fd_odd k := (bathOf D).Fd_odd PP_isParity _
  r := vc 1
  c := vc (1 ⊗ₖ ρb D β)
  r_Fd k := by
    refine vecMul_eq_zero fun Y => ?_
    have h : ∀ X : Matrix (Occ m L) (Occ m L) ℂ, vc 1 ⬝ᵥ (cmb (PP m L) 1 (-1) X *ᵥ vc Y) = 0 := by
      intro X
      rw [cmb, add_mulVec, smul_mulVec, smul_mulVec, sl_vc, tw_vc, dotProduct_add,
        dotProduct_smul, dotProduct_smul, trace_vc, trace_vc, trace_mul_comm (PP m L * _),
        ← Matrix.mul_assoc, PP_sq, Matrix.one_mul, trace_mul_comm Y]
      simp
    rcases ofLex k with p | p <;> exact h _
  F_c k := by
    rw [ρb_eq]
    rcases h : ofLex k with p | p
    · show cmb (PP m L) (1 - (bathOf D).ν β p) ((bathOf D).ν β p) (D.c p) *ᵥ _ = 0
      have h1 : (1 - (bathOf D).ν β p) • (D.c p * hb D β) +
          (bathOf D).ν β p • (PP m L * (hb D β * D.c p) * PP m L) = 0 := by
        rw [hb_flip D _ (show PP m L * D.c p = -(D.c p * PP m L) from (bathOf D).odd p), one_sub_nu, nu_eq, c_hb, smul_neg,
          smul_smul, ← sub_eq_add_neg, ← sub_smul]
        convert zero_smul ℂ _ using 2
        simp only [gu]; simp; ring
      rw [cmb_smul_vc, h1, vc_zero', smul_zero]
    · show cmb (PP m L) ((bathOf D).ν β p) (1 - (bathOf D).ν β p) (D.c p)ᴴ *ᵥ _ = 0
      have h1 : (bathOf D).ν β p • ((D.c p)ᴴ * hb D β) +
          (1 - (bathOf D).ν β p) • (PP m L * (hb D β * (D.c p)ᴴ) * PP m L) = 0 := by
        rw [hb_flip D _ (show PP m L * (D.c p)ᴴ = -((D.c p)ᴴ * PP m L) from (bathOf D).oddH p), one_sub_nu, nu_eq, cH_hb,
          smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
        convert zero_smul ℂ _ using 2
        have h3 := Complex.exp_ne_zero ((β : ℂ) * D.ε p)
        rw [Complex.exp_neg]
        simp only [gu]; field_simp; simp
      rw [cmb_smul_vc, h1, vc_zero', smul_zero]
  J := Jb D β
  q := sp (parity (Fin m))
  q_sq := sp_sq ⟨parity_sq⟩
  Q_J := by
    refine op_ext fun Y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, Jb_vc, sp_vc, sp_vc, Jb_vc, PP, ← mul_kronecker_mul,
      ← mul_kronecker_mul, parity_ρb]
  c₀ := vc 1
  c_eq := (Jb_vc D β 1).symm

end ImpurityComplexity.Exchange
