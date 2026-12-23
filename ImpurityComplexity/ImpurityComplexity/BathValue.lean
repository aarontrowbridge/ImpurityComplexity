import ImpurityComplexity.BathKernel

/-!
# The system contour is a thermal correlator

`contour_value` identifies the contour without added modes with the trace of the evolved thermal
state, and `sys_bound` bounds every word of the system by the partition function.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords DiscreteModel Thermofield
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

section general
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma sl_exp (X : Matrix n n ℂ) : exp (sl X) = sl (exp X) := by
  let φ : Matrix n n ℂ →ₐ[ℂ] Matrix (n × n) (n × n) ℂ :=
    { toFun := sl
      map_one' := sl_one
      map_mul' := fun X Y => (sl_mul X Y).symm
      map_zero' := sl_zero
      map_add' := sl_add
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, sl_smul, sl_one,
        Algebra.algebraMap_eq_smul_one] }
  have h : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact (map_exp_of_mem_ball (𝕂 := ℂ) φ h X (by simp [expSeries_radius_eq_top])).symm

lemma sr_exp (X : Matrix n n ℂ) : exp (sr X) = sr (exp X) := by
  let φ : Matrix n n ℂ →ₐ[ℂ] Matrix (n × n) (n × n) ℂ :=
    { toFun := fun X => 1 ⊗ₖ X
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun X Y => kronecker_add _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul,
        one_kronecker_one, Algebra.algebraMap_eq_smul_one] }
  have h : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have h1 := map_exp_of_mem_ball (𝕂 := ℂ) φ h Xᵀ (by simp [expSeries_radius_eq_top])
  rw [Matrix.exp_transpose] at h1
  exact h1.symm

lemma exp_sl_sr_vc (X Y Z : Matrix n n ℂ) :
    exp (sl X + sr Y) *ᵥ vc Z = vc (exp X * Z * exp Y) := by
  have h : Commute (sl X) (sr Y) := (sl_sr X Y).symm
  rw [exp_add_commute h, sl_exp, sr_exp, ← mulVec_mulVec, sr_vc, sl_vc, Matrix.mul_assoc]

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

lemma ext_e2 (t : ℂ) (X V : Matrix n n ℂ) :
    exp (t • ext κ X) * ext κ V = ext κ (exp (t • X) * V) := by
  rw [← ext_smul, ← ext_exp, ← ext_mul]
lemma ext_e3 (t : ℂ) (Y X V : Matrix n n ℂ) :
    ext κ Y * exp (t • ext κ X) * ext κ V = ext κ (Y * exp (t • X) * V) := by
  rw [← ext_smul, ← ext_exp, ← ext_mul, ← ext_mul]
lemma ext_e1 (t : ℂ) (Y X : Matrix n n ℂ) :
    ext κ Y * exp (t • ext κ X) * 1 = ext κ (Y * exp (t • X)) := by
  rw [mul_one, ← ext_smul, ← ext_exp, ← ext_mul]
lemma ext_m1 (Y V : Matrix n n ℂ) : ext κ Y * ext κ V * 1 = ext κ (Y * V) := by
  rw [mul_one, ← ext_mul]

end general

variable {m L : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The external operator of a step acting on a density matrix. -/
def act (s : Step m) (Y : Matrix (Occ m L) (Occ m L) ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  if s.left then imp s.A * Y else if s.o then PP m L * (Y * imp s.A) * PP m L else Y * imp s.A

lemma Eop_vc (s : Step m) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    Eop L s.A s.left s.o *ᵥ vc Y = vc (act s Y) := by
  unfold Eop eop act
  split_ifs
  · exact sl_vc _ _
  · exact tw_vc _ _ _
  · exact sr_vc _ _

/-- The state after the steps `l`, latest first: evolve, then act. -/
noncomputable def state (l : List (Step m)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  l.foldr (fun s Y => act s (exp ((-(Complex.I * s.t)) • HW D s.h s.lam) * Y *
    exp ((Complex.I * s.t) • HW D s.h s.lam))) ρ

/-- The thermal weight relative to the bath. -/
noncomputable def thermal (β : ℝ) (h : IOp m) : Matrix (Occ m L) (Occ m L) ℂ :=
  ((Zb D β : ℂ))⁻¹ • heat (HW D h fun _ => 1) β

lemma evol_real (s : Step m) (t : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    exp ((t : ℂ) • pgen (piece D β G' true s)) *ᵥ vc Y =
      vc (exp ((-(Complex.I * t)) • HW D s.h s.lam) * Y * exp ((Complex.I * t) • HW D s.h s.lam)) := by
  rw [pgen_real]
  have : (t : ℂ) • (-Complex.I) • (sl (HW D s.h s.lam) - sr (HW D s.h s.lam)) =
      sl ((-(Complex.I * t)) • HW D s.h s.lam) + sr ((Complex.I * t) • HW D s.h s.lam) := by
    rw [sl_smul, sr_smul]; module
  rw [this, exp_sl_sr_vc]

lemma evol_imag (s : Step m) (t : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    exp ((t : ℂ) • pgen (piece D β G' false s)) *ᵥ vc Y =
      vc (heat (HW D s.h s.lam) t * Y * hb D (-t)) := by
  rw [pgen_imag]
  have : (t : ℂ) • (-sl (HW D s.h s.lam) + sr D.Hbath) =
      sl ((t : ℂ) • -HW D s.h s.lam) + sr ((-t : ℂ) • -D.Hbath) := by
    rw [sl_smul, sr_smul, sl_neg, sr_neg]; module
  rw [this, exp_sl_sr_vc, ← heat_Hbath]; rfl

lemma hb_add (z w : ℂ) : hb D z * hb D w = hb D (z + w) := by
  rw [← heat_Hbath, ← heat_Hbath, ← heat_Hbath, heat_add]
lemma hb_zero : hb D 0 = 1 := by rw [← heat_Hbath, heat_zero]

lemma prep_value (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) :
    (Eop L (1 : IOp m) true false * exp ((β : ℂ) • pgen (piece D β G' false (prep h H hβ)))) *ᵥ
      (setup D β).c = vc (thermal D β h) := by
  have hc : (setup D β).c = vc (((Zb D β : ℂ))⁻¹ • hb D β) := congrArg vc (ρb_eq D β)
  have h1 : Eop L (1 : IOp m) true false = (1 : Matrix (Occ m L × Occ m L) _ ℂ) := by
    show sl (imp 1) = 1
    rw [imp, one_kronecker_one, sl_one]
  rw [h1, Matrix.one_mul, hc, evol_imag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hb_add,
    add_neg_cancel, hb_zero, Matrix.mul_one]; rfl

/-- Contour without added modes on density matrices. -/
lemma bare_state (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (Step m)) :
    ∃ U, bareC ((contour D G' l h H hβ).map segA) = ext _ U ∧
      U *ᵥ (setup D β).c = vc (state D l (thermal D β h)) := by
  induction l with
  | nil =>
    refine ⟨Eop L (1 : IOp m) true false *
      exp ((β : ℂ) • pgen (piece D β G' false (prep h H hβ))), ?_, prep_value D G' h H hβ⟩
    exact ext_e1 _ _ _
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨Eop L s.A s.left s.o * exp ((s.t : ℂ) • pgen (piece D β G' true s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) * bareC ((contour D G' l h H hβ).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · rw [← mulVec_mulVec, h2, ← mulVec_mulVec, evol_real, Eop_vc]; rfl

/-- **The contour without added modes is a correlator of the thermal state.** -/
theorem contour_value (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (Step m)) :
    (MA (setup D β) (Lex (J ⊕ J))).φ (bareC ((contour D G' l h H hβ).map segA)) =
      (state D l (thermal D β h)).trace := by
  obtain ⟨U, h1, h2⟩ := bare_state D G' h H hβ l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2]
  exact trace_vc _

/-! ## The bound on the system -/

/-- States during the preparation. -/
def ImSt (H₀ : Matrix (Occ m L) (Occ m L) ℂ) (β τ : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∃ (A : Matrix (Occ m L) (Occ m L) ℂ) (l : List (ℝ × Matrix (Occ m L) (Occ m L) ℂ)), ‖A‖ ≤ 1 ∧
    (∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) ∧ (l.map Prod.fst).sum = τ ∧
    Y = A * word H₀ l * ((Zb D β : ℂ)⁻¹ • hb D (β - τ))

/-- States during the evolution. -/
def ReSt (H₀ : Matrix (Occ m L) (Occ m L) ℂ) (β : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∃ (A A' : Matrix (Occ m L) (Occ m L) ℂ) (l : List (ℝ × Matrix (Occ m L) (Occ m L) ℂ)), ‖A‖ ≤ 1 ∧
    ‖A'‖ ≤ 1 ∧ (∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) ∧ (l.map Prod.fst).sum = β ∧
    Y = (Zb D β : ℂ)⁻¹ • (A * word H₀ l * A')

variable {D}
variable {H₀ : Matrix (Occ m L) (Occ m L) ℂ}

lemma ReSt.trace_le (hH : H₀.IsHermitian) (hβ : 0 < β) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (h : ReSt D H₀ β Y) : ‖Y.trace‖ ≤ (Zb D β)⁻¹ * (heat H₀ β).trace.re := by
  obtain ⟨A, A', l, hA, hA', hl, hs, rfl⟩ := h
  have hne : l ≠ [] := by rintro rfl; simp at hs; linarith
  rw [trace_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Zb_pos D β).le,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Zb_pos D β).le)
  have := thermal_correlator_le H₀ hH l hne hl (A' * A)
    ((norm_mul_le _ _).trans ((mul_le_mul hA' hA (norm_nonneg _) zero_le_one).trans (one_mul 1).le))
  rwa [hs] at this

lemma mul_contr {A B : Matrix (Occ m L) (Occ m L) ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

lemma ReSt.sandwich {Y B B' : Matrix (Occ m L) (Occ m L) ℂ} (h : ReSt D H₀ β Y) (hB : ‖B‖ ≤ 1)
    (hB' : ‖B'‖ ≤ 1) : ReSt D H₀ β (B * Y * B') := by
  obtain ⟨A, A', l, hA, hA', hl, hs, rfl⟩ := h
  refine ⟨B * A, A' * B', l, mul_contr hB hA, mul_contr hA' hB', hl, hs, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

lemma ImSt.left {τ : ℝ} {Y B : Matrix (Occ m L) (Occ m L) ℂ} (h : ImSt D H₀ β τ Y) (hB : ‖B‖ ≤ 1) :
    ImSt D H₀ β τ (B * Y) := by
  obtain ⟨A, l, hA, hl, hs, rfl⟩ := h
  exact ⟨B * A, l, mul_contr hB hA, hl, hs, by simp only [Matrix.mul_assoc]⟩

lemma ImSt.evolve {τ u : ℝ} (hu : 0 ≤ u) {Y : Matrix (Occ m L) (Occ m L) ℂ} (h : ImSt D H₀ β τ Y) :
    ImSt D H₀ β (τ + u) (heat H₀ u * Y * hb D (-u)) := by
  obtain ⟨A, l, hA, hl, hs, rfl⟩ := h
  refine ⟨1, (u, A) :: l, norm_one_matrix_le, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hu, hA⟩
    · exact hl p hp
  · rw [List.map_cons, List.sum_cons, hs, add_comm]
  · have e : word H₀ ((u, A) :: l) = heat H₀ u * A * word H₀ l := by simp [word]
    have e2 : ((β : ℂ) - ((τ + u : ℝ) : ℂ)) = (β - τ) + -u := by push_cast; ring
    rw [e, e2, ← hb_add, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]

lemma ImSt.done {Y : Matrix (Occ m L) (Occ m L) ℂ} (h : ImSt D H₀ β β Y) : ReSt D H₀ β Y := by
  obtain ⟨A, l, hA, hl, hs, rfl⟩ := h
  refine ⟨A, 1, l, hA, norm_one_matrix_le, hl, hs, ?_⟩
  rw [sub_self, hb_zero, Matrix.mul_smul]

lemma norm_smul_contr {a : ℂ} {A : Matrix (Occ m L) (Occ m L) ℂ} (ha : ‖a‖ ≤ 1) (hA : ‖A‖ ≤ 1) :
    ‖a • A‖ ≤ 1 := by
  rw [norm_smul]
  exact (mul_le_mul ha hA (norm_nonneg _) zero_le_one).trans (one_mul 1).le

lemma norm_impdd (α : Fin m) (b : Bool) : ‖(imp (dd α b) : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 :=
  (norm_imp_le _).trans (norm_dd α b)

lemma norm_PP : ‖PP m L‖ ≤ 1 := norm_le_one_of_unitary (by rw [PP_conj, PP_sq])

variable (D)

lemma herm_HW {h : IOp m} (hh : h.IsHermitian) (lam : Fin m → ℂ) : (HW D h lam).IsHermitian := by
  have h1 : (imp h : Matrix (Occ m L) (Occ m L) ℂ)ᴴ = imp h := by rw [imp_conj, hh.eq]
  have h2 : D.Hbathᴴ = D.Hbath := by
    rw [Hbath_diag, conjTranspose_kronecker, conjTranspose_one, diagonal_conjTranspose]
    congr 2
  have h3 : (HD D lam)ᴴ = HD D lam := by
    rw [HD, conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
    simp
  show (HW D h lam)ᴴ = HW D h lam
  rw [HW, conjTranspose_add, conjTranspose_add, h1, h2, h3]

lemma norm_unit {H : Matrix (Occ m L) (Occ m L) ℂ} (hH : H.IsHermitian) (r : ℝ) :
    ‖exp ((Complex.I * r) • H)‖ ≤ 1 := by
  refine norm_le_one_of_unitary ?_
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  have : star (Complex.I * (r : ℂ)) = -(Complex.I * r) := by simp
  rw [this, ← exp_add_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
  simp

/-- Words of a real segment preserve the class of states. -/
lemma piece_real {s : Step m} (hs : s.h.IsHermitian) {t : ℝ}
    {U : Big (Occ m L × Occ m L) (Two L) (Lex (J ⊕ J))}
    (h : Piece (segA (piece D β G' true s)) t U) : ∃ V, U = ext _ V ∧
      ∀ Y, ReSt D H₀ β Y → ∃ Y', V *ᵥ vc Y = vc Y' ∧ ReSt D H₀ β Y' := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, fun Y hY => ⟨Y, by rw [one_mulVec], hY⟩⟩
  | @prop t τ U _ _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (piece D β G' true s)) * V, ?_, fun Y hY => ?_⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      refine ⟨_, by rw [← mulVec_mulVec, h1, evol_real], h2.sandwich ?_ (norm_unit (herm_HW D hs _) τ)⟩
      have := norm_unit (herm_HW D hs s.lam) (-τ)
      push_cast at this
      rwa [mul_neg] at this
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨(piece D β G' true s).D c * V, ?_, fun Y hY => ?_⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      have hco := norm_cl s.lam_le true (dec c)
      have hd := norm_impdd (L := L) (dec c).2 (dag (dec c).1)
      by_cases hl : lft (dec c).1 = true
      · refine ⟨(cl s.lam true (dec c) • imp (dd (dec c).2 (dag (dec c).1))) * Y' * 1, ?_,
          h2.sandwich (norm_smul_contr hco hd) norm_one_matrix_le⟩
        rw [← mulVec_mulVec, h1]
        show (cl s.lam true (dec c) • Eop L _ (lft (dec c).1) true) *ᵥ _ = _
        rw [hl, smul_mulVec]
        show _ • (sl _ *ᵥ _) = _
        rw [sl_vc, Matrix.mul_one, Matrix.smul_mul]; rfl
      · refine ⟨(cl s.lam true (dec c) • PP m L) * Y' * (imp (dd (dec c).2 (dag (dec c).1)) * PP m L), ?_,
          h2.sandwich (norm_smul_contr hco norm_PP) (mul_contr hd norm_PP)⟩
        rw [← mulVec_mulVec, h1]
        show (cl s.lam true (dec c) • Eop L _ (lft (dec c).1) true) *ᵥ _ = _
        rw [Bool.not_eq_true] at hl
        rw [hl, smul_mulVec]
        show _ • (tw _ _ *ᵥ _) = _
        rw [tw_vc, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]; rfl

/-- Words of the preparation. -/
lemma piece_imag (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β) {t : ℝ}
    {U : Big (Occ m L × Occ m L) (Two L) (Lex (J ⊕ J))}
    (h : Piece (segA (piece D β G' false (prep h₀ H hβ))) t U) : ∃ V, U = ext _ V ∧
      ∃ Y, V *ᵥ (setup D β).c = vc Y ∧ ImSt D (HW D h₀ fun _ => 1) β t Y := by
  induction h with
  | nil =>
    refine ⟨1, ext_one.symm, _, ?_, 1, [], norm_one_matrix_le, by simp, by simp, rfl⟩
    rw [one_mulVec]
    refine (congrArg vc (ρb_eq D β)).trans ?_
    simp [word]
  | @prop t τ U hτ _ ih =>
    obtain ⟨V, rfl, Y, h1, h2⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (piece D β G' false (prep h₀ H hβ))) * V, ?_, _, ?_, h2.evolve hτ⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · rw [← mulVec_mulVec, h1, evol_imag]; rfl
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, Y, h1, h2⟩ := ih
    have hco := norm_cl (lam := fun _ : Fin m => (1 : ℂ)) (by simp) false (dec c)
    have hd := norm_impdd (L := L) (dec c).2 (dag (dec c).1)
    refine ⟨(piece D β G' false (prep h₀ H hβ)).D c * V, ?_,
      (cl (fun _ => 1) false (dec c) • imp (dd (dec c).2 (dag (dec c).1))) * Y, ?_,
      h2.left (norm_smul_contr hco hd)⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · rw [← mulVec_mulVec, h1]
      show (cl (fun _ => 1) false (dec c) • Eop L _ (lft (dec c).1) true) *ᵥ _ = _
      by_cases hl : lft (dec c).1 = true
      · rw [hl, smul_mulVec]
        show _ • (sl _ *ᵥ _) = _
        rw [sl_vc, Matrix.smul_mul]; rfl
      · have : cl (fun _ : Fin m => (1 : ℂ)) false (dec c) = 0 := by
          rw [cl]
          generalize (dec c).1 = k at hl
          fin_cases k <;> simp [lft, co] at hl ⊢
        rw [this, zero_smul, zero_smul, zero_mulVec, Matrix.zero_mul]; rfl

lemma act_ReSt {s : Step m} (hA : ‖s.A‖ ≤ 1) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (h : ReSt D H₀ β Y) : ReSt D H₀ β (act s Y) := by
  have hA' : ‖(imp s.A : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := (norm_imp_le _).trans hA
  unfold act
  split_ifs
  · have := h.sandwich hA' norm_one_matrix_le
    rwa [Matrix.mul_one] at this
  · have := h.sandwich norm_PP (mul_contr hA' norm_PP)
    simpa only [Matrix.mul_assoc] using this
  · have := h.sandwich norm_one_matrix_le hA'
    rwa [Matrix.one_mul] at this

/-- **Every word of the system is bounded by the partition function.** -/
theorem sys_bound {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (Step m)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contour D G' l h₀ H hβ.le).map segA) Y →
      ‖(MA (setup D β) (Lex (J ⊕ J))).φ Y‖ ≤ (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contour D G' l h₀ H hβ.le).map segA) Y → ∃ V, Y = ext _ V ∧
      ∃ Z, V *ᵥ (setup D β).c = vc Z ∧ ReSt D (HW D h₀ fun _ => 1) β Z := by
    induction l with
    | nil =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        cases hY'
        obtain ⟨V, rfl, Z, h1, h2⟩ := piece_imag D G' h₀ H hβ.le hU
        refine ⟨Eop L (1 : IOp m) true false * V, ?_, Z, ?_, h2.done⟩
        · exact ext_m1 _ _
        · rw [← mulVec_mulVec, h1]
          show sl (imp 1) *ᵥ _ = _
          rw [imp, one_kronecker_one, sl_one, one_mulVec]
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, Z, h1, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ := piece_real D G' (H₀ := HW D h₀ fun _ => 1) (hl s List.mem_cons_self).1 hU
        obtain ⟨Z', h4, h5⟩ := h3 Z h2
        refine ⟨Eop L s.A s.left s.o * V * V', ?_, act s Z', ?_,
          act_ReSt D (hl s List.mem_cons_self).2 h5⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, h1, ← mulVec_mulVec, h4, Eop_vc]
  intro Y hY
  obtain ⟨V, rfl, Z, h1, h2⟩ := key Y hY
  have e : (MA (setup D β) (Lex (J ⊕ J))).φ (ext _ V) = Z.trace := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply, h1]
    exact trace_vc _
  rw [e]
  exact h2.trace_le (herm_HW D hh _) hβ

end ImpurityComplexity.Exchange
