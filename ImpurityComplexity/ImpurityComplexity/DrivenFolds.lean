import ImpurityComplexity.DrivenExchange
import ImpurityComplexity.Folds

/-!
# Several folds with steps that carry their own bath

On a `GStep` the bath levels `e`, the couplings `V` of the bath and the frequencies `w` and
couplings `a`, `b` of the auxiliary modes take their own values; occupations and thermal factors
stay those of `s = 0`. `foldsG`: on `P + 1` folds the auxiliary correlator equals the
contour-ordered one up to `4 η W²` if the two-time kernels agree up to `η` (`GClose`).
`folds_levels` (moving levels) and `GClose.of_couplings` (moving couplings) are the two cases of
Section 3.5; `thermofield_folds`: with the bath's own modes the exchange is exact.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} (D : DiscreteModel m L) {β : ℝ}
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## Steps with their own bath -/

/-- The couplings of a step: `V` of the bath levels, `a` and `b` of the auxiliary modes. -/
structure Cpl (m L : ℕ) (J : Type*) where
  V : Fin m → Fin L → ℂ
  a : Fin m → J → ℂ
  b : Fin m → J → ℂ

/-- A real-time segment on all folds with bath levels `e`, auxiliary frequencies `w` and
    couplings `cp`, then an operator on fold `fold`. -/
structure GStep (m L P : ℕ) (J : Type*) extends FStep m P where
  e : Fin L → ℝ
  w : J → ℂ
  cp : Cpl m L J

/-- The couplings at `s = 0`. -/
def base : Cpl m L J := ⟨D.V, G'.a, G'.b⟩

/-- The model with couplings `V`. -/
def withV (V : Fin m → Fin L → ℂ) : DiscreteModel m L := { D with V := V }

/-- The auxiliary modes with couplings `a`, `b`. -/
def _root_.ImpurityComplexity.Exchange.Fam.cpl {I : Type*} (G : Fam I m) (a b : Fin m → I → ℂ) :
    Fam I m :=
  { G with a := a, b := b }

/-- The step on one fold. -/
def GStep.toD (s : GStep m L P J) : DStep m L J := ⟨⟨s.toStep, s.e⟩, s.w⟩

/-- **The Hamiltonian of a step**: impurity `h`, couplings `λ_α V_{αp}`, levels `e`. -/
noncomputable def HG (s : GStep m L P J) : Matrix (Occ m L) (Occ m L) ℂ :=
  HL (withV D s.cp.V) s.e s.h s.lam

lemma herm_HG {s : GStep m L P J} (hs : s.h.IsHermitian) : (HG D s).IsHermitian :=
  herm_HL _ _ hs _

/-- A real-time segment on all folds: the bath has the couplings of the step and the frequencies
    `e`, the auxiliary modes the couplings and frequencies of the step; the occupations and
    thermal factors are those of `s = 0`. -/
noncomputable def pieceG (s : GStep m L P J) :
    Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J))) :=
  { (pieceF (withV D s.cp.V) β (G'.cpl s.cp.a s.cp.b) true s.toFStep :
      Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) with
    z := fz ((physFam D).tune fun p => (s.e p : ℂ)) P true
    z' := fz (G'.tune s.w) P true }

lemma z_pt_tune (e : Fin L → ℝ) (a : Two L) :
    ((physFam D).tune fun p => (e p : ℂ)).z true (pt a) =
      -((physFam D).tune fun p => (e p : ℂ)).z true a := by
  obtain ⟨a, rfl⟩ := toLex.surjective a
  rcases a with p | p <;> simp [pt, Fam.z, Fam.tune]

/-- **In real time every fold evolves with `-i[H(s), ·]`**, with the levels and couplings of the
    step. -/
theorem pgenG_real (s : GStep m L P J) : pgen (pieceG D G' (β := β) s) =
    ∑ j, dr (SQ m L) false j ((-Complex.I) • (sl (HG D s) - sr (HG D s))) := by
  set D' := withV D s.cp.V
  set G'' := G'.cpl s.cp.a s.cp.b
  set z := ((physFam D).tune fun p => (s.e p : ℂ)).z true
  have k1 : pgen (pieceG D G' (β := β) s) = pfree (setupF D β P) (pieceG D G' (β := β) s).z +
      (pgen (pieceF D' β G'' true s.toFStep) -
        pfree (setupF D' β P) (pieceF D' β G'' true s.toFStep).z) := by
    show (pieceF D' β G'' true s.toFStep).L + pfree (setupF D β P) (pieceG D G' (β := β) s).z +
      ∑ c, (pieceF D' β G'' true s.toFStep).D c * plin (setupF D' β P)
        ((pieceF D' β G'' true s.toFStep).x c) ((pieceF D' β G'' true s.toFStep).y c) = _
    rw [pgen]; abel
  have k2 : pgen (pieceD D' β G'' s.toD) = pfree (setup D' β) z +
      (pgen (piece D' β G'' true s.toStep) -
        pfree (setup D' β) (piece D' β G'' true s.toStep).z) := by
    show (piece D' β G'' true s.toStep).L + pfree (setup D' β) z +
      ∑ c, (piece D' β G'' true s.toStep).D c * plin (setup D' β)
        ((piece D' β G'' true s.toStep).x c) ((piece D' β G'' true s.toStep).y c) = _
    rw [pgen]; abel
  have h1 : pfree (setupF D β P) (pieceG D G' (β := β) s).z =
      ∑ j, dr (SQ m L) false j (pfree (setup D' β) z) := pfreeF_eq D β (z_pt_tune D s.e)
  have h2 : pfree (setupF D' β P) (pieceF D' β G'' true s.toFStep).z =
      ∑ j, dr (SQ m L) false j (pfree (setup D' β) ((physFam D').z true)) :=
    pfreeF_eq D' β (z_pt D' true)
  have h4 : (-Complex.I) • (sl (HG D s) - sr (HG D s)) = pgen (pieceD D' β G'' s.toD) :=
    (pgen_realD D' β G'' s.toD).symm
  rw [k1, h1, h2, pgenF_real, h4, k2]
  simp only [dr_add, dr_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rfl

lemma evol_realG (s : GStep m L P J) (t : ℝ) :
    exp ((t : ℂ) • pgen (pieceG D G' (β := β) s)) =
      Pr fun _ => sl (exp ((-(Complex.I * t)) • HG D s)) * sr (exp ((Complex.I * t) • HG D s)) := by
  rw [pgenG_real, Finset.smul_sum]
  simp only [← dr_smul]
  rw [exp_sum_dr]
  congr 1; funext j
  refine op_ext fun Y => ?_
  have : (t : ℂ) • (-Complex.I) • (sl (HG D s) - sr (HG D s)) =
      sl ((-(Complex.I * t)) • HG D s) + sr ((Complex.I * t) • HG D s) := by
    rw [sl_smul, sr_smul]; module
  rw [this, exp_sl_sr_vc, ← mulVec_mulVec, sr_vc, sl_vc, Matrix.mul_assoc]

/-! ## The value of the contour -/

/-- The contour: real-time segments, latest first, after the preparation in the thermal state of
    `H(0)`. -/
noncomputable def contourG (l : List (GStep m L P J)) (h : IOp m) (H : pp m * h = h * pp m)
    (hβ : 0 ≤ β) : List (Piece' (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) :=
  l.map (pieceG D G' (β := β)) ++ [pieceF D β G' false (prepF h H hβ)]

/-- Forward propagator of a step. -/
noncomputable def ufG (s : GStep m L P J) : Matrix (Occ m L) (Occ m L) ℂ :=
  exp ((-(Complex.I * s.t)) • HG D s)
/-- Backward propagator of a step. -/
noncomputable def ubG (s : GStep m L P J) : Matrix (Occ m L) (Occ m L) ℂ :=
  exp ((Complex.I * s.t) • HG D s)

/-- The forward branch of fold `k`, latest operators to the left. -/
noncomputable def fwdG : List (GStep m L P J) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | s :: l, k => (if s.fold = k ∧ s.left = true then imp s.A else 1) * (ufG D s * fwdG l k)
/-- The backward branch of fold `k`, latest operators to the right. -/
noncomputable def bwdG : List (GStep m L P J) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | s :: l, k => (bwdG l k * ubG D s) * (if s.fold = k ∧ s.left = false then imp s.A else 1)

/-- **The contour word** `B_P A_P ⋯ B_1 A_1 B_0 A_0` of the steps with their own baths. -/
noncomputable def CwG (l : List (GStep m L P J)) : Matrix (Occ m L) (Occ m L) ℂ :=
  oP (P + 1) fun k => bwdG D l k * fwdG D l k

/-- **The contour-ordered correlator** of the steps `l` in the thermal state of `H(0)`. -/
noncomputable def corrG (β : ℝ) (h₀ : IOp m) (l : List (GStep m L P J)) : ℂ :=
  (CwG D l * heat (HW D h₀ fun _ => 1) β).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-- The sign of the permutation of the odd operators. -/
def sgnG (l : List (GStep m L P J)) : ℂ := sgnF (l.map (·.toFStep))

lemma CwG_nil : CwG D ([] : List (GStep m L P J)) = 1 := by
  have : (fun k => bwdG D ([] : List (GStep m L P J)) k * fwdG D ([] : List (GStep m L P J)) k) =
      fun _ => 1 := by
    funext k; simp [fwdG, bwdG]
  rw [CwG, this, oP_one]

lemma PP_Hlev (e : Fin L → ℝ) : PP m L * Hlev D e = Hlev D e * PP m L := by
  rw [Hlev, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact odd_mul ((bathOf D).oddH p) ((bathOf D).odd p)

lemma PP_HG (s : GStep m L P J) : PP m L * HG D s = HG D s * PP m L := by
  have e1 : HG D s = HW (withV D s.cp.V) s.h s.lam - (withV D s.cp.V).Hbath + Hlev D s.e := by
    rw [HG, HL, HW]; abel
  rw [e1, mul_add, add_mul, mul_sub, sub_mul, PP_HW _ s.h_even, PP_Hbath, PP_Hlev]

lemma PP_expHG (s : GStep m L P J) (z : ℂ) :
    PP m L * exp (z • HG D s) = exp (z • HG D s) * PP m L :=
  by
  have h1 : Commute (PP m L) (HG D s) := PP_HG D s
  exact (h1.smul_right z).exp_right

/-- The operator of the branches at fold `k`. -/
noncomputable def MkG (l : List (GStep m L P J)) (k : Fin (P + 1)) :
    Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ :=
  sl (Pe m L (cov (l.map (·.toFStep)) k) * fwdG D l k) *
    sr (bwdG D l k * Pe m L (cov (l.map (·.toFStep)) k))

/-- One step extends the branches. -/
lemma MkG_cons (s : GStep m L P J) (l : List (GStep m L P J)) (k : Fin (P + 1)) :
    dc (SQ m L) s.o s.fold (Eop L s.A s.left s.o) k * (sl (ufG D s) * sr (ubG D s) *
      MkG D l k) = (if k = s.fold then (if s.o then sg (cov (l.map (·.toFStep)) s.fold) else 1)
        else 1) • MkG D (s :: l) k := by
  have h1 : ∀ b, ufG D s * Pe m L b = Pe m L b * ufG D s := fun b =>
    (Pe_comm (PP_expHG D s _) b).symm
  have h2 : ∀ b, Pe m L b * ubG D s = ubG D s * Pe m L b := fun b =>
    Pe_comm (PP_expHG D s _) b
  have hcv : ∀ k, cov ((s :: l).map (·.toFStep)) k = cov (s.toFStep :: l.map (·.toFStep)) k :=
    fun _ => rfl
  rw [Eop_two, dc_lf, MkG, two_mul_two, two_mul_two, MkG, fwdG, bwdG, hcv]
  set b := cov (l.map (·.toFStep)) k with hb
  set X := fwdG D l k
  set Y := bwdG D l k
  set u := ufG D s
  set w := ubG D s
  have e1 : u * (Pe m L b * X) = Pe m L b * (u * X) := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have e2 : Y * Pe m L b * w = Y * w * Pe m L b := by
    rw [Matrix.mul_assoc, h2, Matrix.mul_assoc]
  rw [e1, e2]
  by_cases hk : k = s.fold
  · subst hk
    have hc : cov (s.toFStep :: l.map (·.toFStep)) s.fold = xor b (s.o && !s.left) := by
      simp [cov, hb]
    rw [hc]
    simp only [lf, ite_true, true_and]
    cases hl : s.left
    · cases ho : s.o
      · simp only [aE, bE, hl, ho, Bool.false_eq_true, ite_false, ite_true, Bool.false_and,
          Bool.xor_false, one_smul, Matrix.one_mul]
        have hA := s.A_par
        rw [ho] at hA
        have := Pe_imp (L := L) hA b
        simp only [Bool.false_eq_true, ite_false, one_smul] at this
        rw [Matrix.mul_assoc (Y * w), ← this, ← Matrix.mul_assoc (Y * w)]
      · simp only [aE, bE, hl, ho, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
          Bool.and_self, Bool.xor_true, Matrix.one_mul]
        have hA := s.A_par
        rw [ho] at hA
        have := Pe_imp (L := L) hA b
        simp only [ite_true] at this
        have hs := sg_sq b
        have h3 : Pe m L b * imp s.A = sg b • (imp s.A * Pe m L b) := by
          rw [this, smul_smul, hs, one_smul]
        have h4 : Y * w * Pe m L b * (imp s.A * PP m L) =
            sg b • (Y * w * imp s.A * Pe m L !b) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (Y * w), h3, Matrix.mul_smul, Matrix.smul_mul,
            ← Pe_PP]
          simp only [Matrix.mul_assoc]
        rw [h4, ← Matrix.mul_assoc, PP_Pe, sr_smul, mul_smul_comm]
    · simp only [aE, bE, hl, ite_true, Bool.not_true, Bool.and_false, Bool.xor_false,
        Bool.true_eq_false, ite_false, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Pe_imp s.A_par, Matrix.smul_mul, sl_smul, smul_mul_assoc,
        Matrix.mul_assoc]
  · have hk' : ¬ s.fold = k := fun h => hk h.symm
    have hc : cov (s.toFStep :: l.map (·.toFStep)) k = xor b (s.o && decide (k < s.fold)) := by
      simp [cov, hb, hk]
    rw [hc]
    simp only [lf, hk, hk', ite_false, false_and, Matrix.one_mul, Matrix.mul_one, one_smul]
    by_cases h3 : k < s.fold
    · cases ho : s.o
      · simp
      · simp only [h3, and_self, ite_true, decide_true, Bool.and_self, Bool.xor_true]
        rw [← Matrix.mul_assoc, PP_Pe, Matrix.mul_assoc, Pe_PP]
    · cases ho : s.o <;> simp [h3]

/-- The contour without added modes on the ring. -/
lemma bare_stateG (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (GStep m L P J)) :
    ∃ U, bareC ((contourG D G' l h H hβ).map segA) = ext _ U ∧
      U *ᵥ (setupF D β P).c = sgnG l • (Pr (MkG D l) *ᵥ gg (thermal D β h) fun _ => 1) := by
  induction l with
  | nil =>
    refine ⟨dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) *
      exp ((β : ℂ) • pgen (pieceF D β G' false (prepF h H hβ))), ext_e1 _ _ _, ?_⟩
    have : MkG D ([] : List (GStep m L P J)) = fun _ => 1 := by
      funext k; simp [MkG, cov, fwdG, bwdG, Pe, sl_one, sr_one]
    rw [prepF_value, this, Pr_one, one_mulVec, sgnG, List.map_nil, sgnF, one_smul]
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) *
      exp ((s.t : ℂ) • pgen (pieceG D G' (β := β) s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) * bareC ((contourG D G' l h H hβ).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · have e : dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) *
          (exp ((s.t : ℂ) • pgen (pieceG D G' (β := β) s)) * Pr (MkG D l)) =
          (if s.o then sg (cov (l.map (·.toFStep)) s.fold) else 1) • Pr (MkG D (s :: l)) := by
        have e1 : (if s.o then sg (cov (l.map (·.toFStep)) s.fold) else 1) = ∏ k : Fin (P + 1),
            if k = s.fold then (if s.o then sg (cov (l.map (·.toFStep)) s.fold) else 1)
              else 1 := by simp
        rw [evol_realG, dr, Pr_mul, Pr_mul, e1, ← Pr_smul]
        congr 1; funext k
        exact MkG_cons D s l k
      rw [← Matrix.mul_assoc] at e
      rw [← mulVec_mulVec, h2, mulVec_smul, mulVec_mulVec, e,
        smul_mulVec, smul_smul, sgnG, sgnG, List.map_cons, sgnF, mul_comm]

/-- **The contour without added modes is a contour-ordered correlator of the thermal state.** -/
theorem contourG_value (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β)
    (l : List (GStep m L P J)) :
    (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (bareC ((contourG D G' l h H hβ).map segA)) = sgnG l * (CwG D l * thermal D β h).trace := by
  obtain ⟨U, h1, h2⟩ := bare_stateG D G' h H hβ l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2, dotProduct_smul, smul_eq_mul]
  congr 1
  set c := cov (l.map (·.toFStep))
  have e : Pr (MkG D l) *ᵥ gg (thermal D β h) (fun _ => 1) = gg (Pe m L (c 0) * fwdG D l 0 *
      thermal D β h * (bwdG D l (Fin.last P) * Pe m L (c (Fin.last P))))
      fun k => Pe m L (c k.succ) * fwdG D l k.succ * 1 *
        (bwdG D l k.castSucc * Pe m L (c k.castSucc)) := Pr_gg _ _ _ _
  rw [e]
  refine (rr_gg _ _ _).trans ?_
  simp only [Matrix.mul_one]
  have r := oP_regroup P (fun k => Pe m L (c k) * fwdG D l k) fun k => bwdG D l k * Pe m L (c k)
  have r2 : (fun k => bwdG D l k * Pe m L (c k) * (Pe m L (c k) * fwdG D l k)) =
      fun k => bwdG D l k * fwdG D l k := by
    funext k
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Pe m L _), Pe_sq, Matrix.one_mul]
  rw [r2] at r
  rw [CwG, r]
  exact trace_cycle4 _ _ _ _

/-- Words of a real segment preserve the class of states. -/
lemma piece_realG {s : GStep m L P J} (hs : s.h.IsHermitian) {H₀ : Matrix (Occ m L) (Occ m L) ℂ}
    {t : ℝ} {U : Big (Fin (P + 1) → Occ m L × Occ m L) (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J)))}
    (h : Piece (segA (pieceG D G' (β := β) s)) t U) : ∃ V, U = ext _ V ∧
      ∀ Ψ, RF D H₀ β Ψ → RF D H₀ β (V *ᵥ Ψ) := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, fun Ψ hΨ => by rwa [one_mulVec]⟩
  | @prop t τ U _ _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (pieceG D G' (β := β) s)) * V, ?_, fun Ψ hΨ => ?_⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · rw [← mulVec_mulVec, evol_realG]
      have := norm_unit (herm_HG D hs) (-τ)
      push_cast at this
      rw [mul_neg] at this
      exact (hV Ψ hΨ).pr (fun _ => this) fun _ => norm_unit (herm_HG D hs) τ
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨(pieceG D G' (β := β) s).D c * V, ?_, fun Ψ hΨ => ?_⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · rw [← mulVec_mulVec]
      show RF D H₀ β ((clF s.lam true (decF c).1 _ • dr (SQ m L) true (decF c).1 _) *ᵥ _)
      rw [smul_mulVec]
      exact ((hV Ψ hΨ).op (norm_dd _ _) _ _ _ _).smul (norm_clF s.lam_le _ _ _)

/-- **Every word of the system is bounded by the partition function of `H(0)`.** -/
theorem sys_boundG {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (GStep m L P J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourG D G' l h₀ H hβ.le).map segA) Y →
      ‖(MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ Y‖ ≤
        (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contourG D G' l h₀ H hβ.le).map segA) Y → ∃ V, Y = ext _ V ∧
      RF D (HW D h₀ fun _ => 1) β (V *ᵥ (setupF D β P).c) := by
    induction l with
    | nil =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        cases hY'
        obtain ⟨V, rfl, Z, h1, h2⟩ := piece_imagF D G' h₀ H hβ.le hU
        refine ⟨dr (SQ m L) false (0 : Fin (P + 1)) (Eop L (1 : IOp m) true false) * V,
          ext_m1 _ _, ?_⟩
        rw [dr_one_imp, Matrix.one_mul, h1]
        exact ⟨1, Z, fun _ => 1, by simp, h2.done, fun _ => norm_one_matrix_le, (one_smul _ _).symm⟩
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ := piece_realG D G' (H₀ := HW D h₀ fun _ => 1)
          (hl s List.mem_cons_self).1 hU
        refine ⟨dr (SQ m L) s.o s.fold (Eop L s.A s.left s.o) * V * V', ?_, ?_⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, ← mulVec_mulVec]
          exact (h3 _ h2).op (hl s List.mem_cons_self).2 _ _ _ _
  intro Y hY
  obtain ⟨V, rfl, h1⟩ := key Y hY
  have e : (MA (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ (ext _ V) =
      rr (Occ m L) (P + 1) ⬝ᵥ (V *ᵥ (setupF D β P).c) := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply]; rfl
  rw [e]
  exact h1.trace_le (herm_HW D hh _) hβ

/-! ## The kernel along the contour -/

variable (β)

/-- The kernels of the auxiliary modes and of the bath agree up to `η` for a later coupling `c`
    and an earlier coupling `c'`, at the phases `θ` and `θ'`:
    `‖∑ a_c b_c' g_u(w(0)) e^{-iθ'} - ∑ V_c conj V_c' g_u(ε(0)) e^{-iθ}‖ ≤ η`. -/
def KPair (c c' : Cpl m L J) (θ : Fin L → ℂ) (θ' : J → ℂ) (η : ℝ) : Prop :=
  ∀ α α' u, 0 ≤ u → u ≤ β → ‖(G'.cpl c.a c'.b).KD β α α' θ' u -
    ((physFam D).cpl c.V fun α p => conj (c'.V α p)).KD β α α' θ u‖ ≤ η

/-- Duration of the steps `l`. -/
def durG (l : List (GStep m L P J)) : ℝ := dur (l.map (·.toD))

/-- `c` are the couplings at time `s` of the steps `l` (latest first); at `s = 0` also those of
    the imaginary leg, and at a switching time those of both steps. -/
def Covers : List (GStep m L P J) → Cpl m L J → ℝ → Prop
  | [], c, s => c = base D G' ∧ s = 0
  | d :: r, c, s => (c = d.cp ∧ durG r ≤ s ∧ s ≤ durG r + d.t) ∨ Covers r c s

/-- Phases of the bath levels. -/
noncomputable def phEG (l : List (GStep m L P J)) (s : ℝ) : Fin L → ℂ := phE (l.map (·.toD)) s
/-- Phases of the auxiliary modes. -/
noncomputable def phWG (l : List (GStep m L P J)) (s : ℝ) : J → ℂ := phW (l.map (·.toD)) s

/-- **The kernels agree up to `η`** for any two times `s' ≤ s` of the steps `l` and the couplings
    at these times, with the phases accumulated between them. -/
def GClose (η : ℝ) (l : List (GStep m L P J)) : Prop :=
  ∀ s s' c c', s' ≤ s → Covers D G' l c s → Covers D G' l c' s' →
    KPair D β G' c c' (phEG l s - phEG l s') (phWG l s - phWG l s') η

variable {D G' β}

lemma durG_cons (d : GStep m L P J) (r : List (GStep m L P J)) : durG (d :: r) = d.t + durG r :=
  dur_cons _ _

lemma durG_nonneg (l : List (GStep m L P J)) : 0 ≤ durG l := dur_nonneg _

lemma Covers.le : ∀ {l : List (GStep m L P J)} {c : Cpl m L J} {s : ℝ}, Covers D G' l c s →
    0 ≤ s ∧ s ≤ durG l
  | [], _, _, h => by obtain ⟨-, rfl⟩ := h; simp [durG, dur]
  | d :: r, _, _, h => by
    rw [durG_cons]
    have := durG_nonneg r
    rcases h with ⟨-, h1, h2⟩ | h
    · exact ⟨by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := h.le; exact ⟨h1, by linarith [d.t_nonneg]⟩

lemma covers_base : ∀ l : List (GStep m L P J), Covers D G' l (base D G') 0
  | [] => ⟨rfl, rfl⟩
  | _ :: r => Or.inr (covers_base r)

lemma GClose.tail {η : ℝ} {d : GStep m L P J} {r : List (GStep m L P J)}
    (hc : GClose D β G' η (d :: r)) : GClose D β G' η r := by
  intro s s' c c' h1 h2 h3
  have hs := h2.le.2
  have hK := hc s s' c c' h1 (Or.inr h2) (Or.inr h3)
  simp only [phEG, phWG, phE, phW, List.map_cons] at hK ⊢
  rwa [phase_of_le _ _ _ hs, phase_of_le _ _ _ hs, phase_of_le _ _ _ (h1.trans hs),
    phase_of_le _ _ _ (h1.trans hs)] at hK

/-! ### Vectors on the folds -/

section one
variable {I : Type*} [Fintype I] (G : Fam I m)

/-- Evolved amplitude with phases `θ`, emitted on fold `k`. -/
noncomputable def fxp (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (θ : I → ℂ) (τ : ℝ) :
    Lex (Fin (P + 1) × Lex (I ⊕ I)) → ℂ :=
  fun v => if (ofLex v).1 = k then G.fvp t α σ θ τ (ofLex v).2 else 0

lemma fxp_real (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (θ w' : I → ℂ) (τ u : ℝ)
    (v : Lex (Fin (P + 1) × Lex (I ⊕ I))) :
    fxp G k t α σ θ τ v * Complex.exp (u * (G.tune w').z true (ofLex v).2) =
      fxp G k t α σ (θ + (u : ℂ) • w') τ v := by
  have := congrFun (G.fvp_real t α σ θ w' τ u) (ofLex v).2
  by_cases h : (ofLex v).1 = k
  · simp only [fxp, h, ite_true]; exact this
  · simp [fxp, h]

lemma fxp_imag (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (θ : I → ℂ) (τ u : ℝ)
    (v : Lex (Fin (P + 1) × Lex (I ⊕ I))) :
    fxp G k t α σ θ τ v * Complex.exp (u * G.z false (ofLex v).2) = fxp G k t α σ θ (τ + u) v := by
  have := congrFun (G.fvp_imag t α σ θ τ u) (ofLex v).2
  by_cases h : (ofLex v).1 = k
  · simp only [fxp, h, ite_true]; exact this
  · simp [fxp, h]

lemma fxp_smul (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ' σ : ℂ) (θ : I → ℂ) (τ : ℝ)
    (v : Lex (Fin (P + 1) × Lex (I ⊕ I))) :
    σ' * fxp G k t α σ θ τ v = fxp G k t α (σ' * σ) θ τ v := by
  have := congrFun (G.fvp_smul t α σ' σ θ τ) (ofLex v).2
  by_cases h : (ofLex v).1 = k
  · simp only [fxp, h, ite_true]; exact this
  · simp [fxp, h]

lemma fx_fxp (k : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) :
    fx G k t α σ 0 0 = fxp G k t α σ 0 0 := by
  funext v; simp only [fx, fxp, Fam.fv_zero]

lemma pair_foldp {G₂ : Fam I m} (re t : Bool) (α α' : Fin m) (σ : ℂ) (θ : I → ℂ) (τ : ℝ)
    (j k : Fin (P + 1)) (q : Fin 4) :
    ∑ v, fxp G j t α σ θ τ v * fy G₂ β re k q α' v =
      ∑ a, G.fvp t α σ θ τ a * G₂.y β re (kk j k q) α' a := by
  rw [sum_lex, Finset.sum_eq_single j]
  · simp [fxp, fy]
  · intro i _ hi; simp [fxp, hi]
  · simp

end one

variable (D G')

/-- An evolved vector emitted on fold `j` by a coupling `c`, on the copy of the bath and the
    auxiliary modes. -/
noncomputable def vG (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ) (c : Cpl m L J)
    (θ : Fin L → ℂ) (θ' : J → ℂ) (τ : ℝ) :
    All (TwoF P L) (Lex (Fin (P + 1) × Lex (J ⊕ J))) → ℂ :=
  el (fxp ((physFam D).cpl c.V c.V) j t α σ θ τ) (fxp (G'.cpl c.a c.b) j t α σ θ' τ)

lemma flow_vG_real (s : GStep m L P J) (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (c : Cpl m L J) (θ : Fin L → ℂ) (θ' : J → ℂ) (τ u : ℝ) :
    flow (segA (pieceG D G' (β := β) s)) (vG D G' j t α σ c θ θ' τ) u =
      vG D G' j t α σ c (θ + (u : ℂ) • fun p => (s.e p : ℂ)) (θ' + (u : ℂ) • s.w) τ := by
  funext k
  rcases h : ofLex k with i | i
  · have := fxp_real ((physFam D).cpl c.V c.V) j t α σ θ (fun p => (s.e p : ℂ)) τ u i
    have e : flow (segA (pieceG D G' (β := β) s)) (vG D G' j t α σ c θ θ' τ) u k =
        fxp ((physFam D).cpl c.V c.V) j t α σ θ τ i *
          Complex.exp (u * (((physFam D).cpl c.V c.V).tune fun p => (s.e p : ℂ)).z true
            (ofLex i).2) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e, this]; simp [vG, el, h]
  · have := fxp_real (G'.cpl c.a c.b) j t α σ θ' s.w τ u i
    have e : flow (segA (pieceG D G' (β := β) s)) (vG D G' j t α σ c θ θ' τ) u k =
        fxp (G'.cpl c.a c.b) j t α σ θ' τ i *
          Complex.exp (u * ((G'.cpl c.a c.b).tune s.w).z true (ofLex i).2) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e, this]; simp [vG, el, h]

lemma flow_vG_imag (p : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (c : Cpl m L J) (θ : Fin L → ℂ) (θ' : J → ℂ) (τ u : ℝ) :
    flow (segA (pieceF D β G' false p)) (vG D G' j t α σ c θ θ' τ) u =
      vG D G' j t α σ c θ θ' (τ + u) := by
  funext k
  rcases h : ofLex k with i | i
  · have := fxp_imag ((physFam D).cpl c.V c.V) j t α σ θ τ u i
    have e : flow (segA (pieceF D β G' false p)) (vG D G' j t α σ c θ θ' τ) u k =
        fxp ((physFam D).cpl c.V c.V) j t α σ θ τ i *
          Complex.exp (u * ((physFam D).cpl c.V c.V).z false (ofLex i).2) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e, this]; simp [vG, el, h]
  · have := fxp_imag (G'.cpl c.a c.b) j t α σ θ' τ u i
    have e : flow (segA (pieceF D β G' false p)) (vG D G' j t α σ c θ θ' τ) u k =
        fxp (G'.cpl c.a c.b) j t α σ θ' τ i *
          Complex.exp (u * (G'.cpl c.a c.b).z false (ofLex i).2) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e, this]; simp [vG, el, h]

lemma smul_vG (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ' σ : ℂ) (c : Cpl m L J)
    (θ : Fin L → ℂ) (θ' : J → ℂ) (τ : ℝ) :
    σ' • vG D G' j t α σ c θ θ' τ = vG D G' j t α (σ' * σ) c θ θ' τ := by
  funext k
  rcases h : ofLex k with i | i
  · have := fxp_smul ((physFam D).cpl c.V c.V) j t α σ' σ θ τ i
    simpa [vG, el, h] using this
  · have := fxp_smul (G'.cpl c.a c.b) j t α σ' σ θ' τ i
    simpa [vG, el, h] using this

lemma pair_vG (re t : Bool) (j : Fin (P + 1)) (α : Fin m) {σ : ℂ} (hσ : ‖σ‖ = 1)
    {c c' : Cpl m L J} {θ : Fin L → ℂ} {θ' : J → ℂ} {η τ : ℝ} (hK : KPair D β G' c c' θ θ' η)
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hτβ : τ ≤ β) (hre : re = true → τ = 0) (k : Fin (P + 1))
    (q : Fin 4) (α' : Fin m) :
    ‖pair (vG D G' j t α σ c θ θ' τ)
      (el (-fy ((physFam D).cpl c'.V fun α p => conj (c'.V α p)) β re k q α')
        (fy (G'.cpl c'.a c'.b) β re k q α'))‖ ≤ η := by
  have h := Fam.pair_closeP β hK hη re t α α' hσ hτ hτβ hre (kk j k q)
  rw [← pair_foldp, ← pair_foldp] at h
  convert h using 2
  rw [pair, sum_all, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show fxp _ j t α σ θ τ i * -(fy _ β re k q α' i) = _
  rw [mul_neg]; rfl

lemma start_vG (s : GStep m L P J) (c : Fin (segA (pieceG D G' (β := β) s)).C) (u : ℝ) :
    flow (segA (pieceG D G' (β := β) s)) ((segA (pieceG D G' (β := β) s)).α c) u =
      vG D G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 s.cp
        ((u : ℂ) • fun p => (s.e p : ℂ)) ((u : ℂ) • s.w) 0 := by
  have e : (segA (pieceG D G' (β := β) s)).α c =
      vG D G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 s.cp 0 0 0 := by
    show el (fx _ _ _ _ 1 0 0) (fx _ _ _ _ 1 0 0) = el (fxp _ _ _ _ 1 0 0) (fxp _ _ _ _ 1 0 0)
    rw [fx_fxp, fx_fxp]; rfl
  rw [e, flow_vG_real, zero_add, zero_add]

lemma start_vG_imag (p : FStep m P) (c : Fin (segA (pieceF D β G' false p)).C) (u : ℝ) :
    flow (segA (pieceF D β G' false p)) ((segA (pieceF D β G' false p)).α c) u =
      vG D G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 (base D G') 0 0 u := by
  have e : (segA (pieceF D β G' false p)).α c =
      vG D G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 (base D G') 0 0 0 := by
    show el (fx _ _ _ _ 1 0 0) (fx _ _ _ _ 1 0 0) = el (fxp _ _ _ _ 1 0 0) (fxp _ _ _ _ 1 0 0)
    rw [fx_fxp, fx_fxp]; rfl
  rw [e, flow_vG_imag, zero_add]

lemma pair_vG_real (s : GStep m L P J) (t : Bool) (j : Fin (P + 1)) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {c : Cpl m L J} {θ : Fin L → ℂ} {θ' : J → ℂ} {η : ℝ}
    (hK : KPair D β G' c s.cp θ θ' η) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (c' : Fin (segA (pieceG D G' (β := β) s)).C) :
    ‖pair (vG D G' j t α σ c θ θ' 0) ((segA (pieceG D G' (β := β) s)).β c')‖ ≤ η :=
  pair_vG D G' true t j α hσ hK hη le_rfl hβ (fun _ => rfl) _ _ _

lemma pair_vG_imag (p : FStep m P) (t : Bool) (j : Fin (P + 1)) (α : Fin m) {σ : ℂ}
    (hσ : ‖σ‖ = 1) {c : Cpl m L J} {θ : Fin L → ℂ} {θ' : J → ℂ} {η τ : ℝ}
    (hK : KPair D β G' c (base D G') θ θ' η) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hτβ : τ ≤ β)
    (c' : Fin (segA (pieceF D β G' false p)).C) :
    ‖pair (vG D G' j t α σ c θ θ' τ) ((segA (pieceF D β G' false p)).β c')‖ ≤ η :=
  pair_vG D G' false t j α hσ hK hη hτ hτβ (by simp) _ _ _

section kernel
variable (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m)

lemma into_contourG {η : ℝ} (hη : 0 ≤ η) : ∀ (r : List (GStep m L P J)) (j : Fin (P + 1))
    (t : Bool) (α : Fin m) (σ : ℂ) (c : Cpl m L J) (θ : Fin L → ℂ) (θ' : J → ℂ), ‖σ‖ = 1 →
    (∀ s c', Covers D G' r c' s →
      KPair D β G' c c' (θ + phEG r (durG r) - phEG r s) (θ' + phWG r (durG r) - phWG r s) η) →
    Into η (vG D G' j t α σ c θ θ' 0) ((contourG D G' r h H hβ).map segA)
  | [], j, t, α, σ, c, θ, θ', hσ, hK => by
    have hK0 : KPair D β G' c (base D G') θ θ' η := by
      simpa [phEG, phWG, phE, phW, phase] using hK 0 (base D G') ⟨rfl, rfl⟩
    refine ⟨fun c' u hu => ?_, trivial⟩
    rw [smul_vG, flow_vG_imag, zero_add]
    exact pair_vG_imag D G' _ t j α (by rw [norm_mul, hσ, mul_one]; exact norm_sg _) hK0 hη
      hu.1 hu.2 c'
  | d :: r, j, t, α, σ, c, θ, θ', hσ, hK => by
    have ht := d.t_nonneg
    have hr := durG_nonneg r
    have hσ' : ‖(segA (pieceG D G' (β := β) d)).σ * σ‖ = 1 := by
      rw [norm_mul, hσ, mul_one]; exact norm_sg _
    refine ⟨fun c' u hu => ?_, ?_⟩
    · have hu2 : u ≤ d.t := hu.2
      have hu1 : 0 ≤ u := hu.1
      rw [smul_vG, flow_vG_real]
      have hK1 := hK (durG r + (d.t - u)) d.cp (Or.inl ⟨rfl, by linarith, by linarith⟩)
      simp only [phEG, phWG, phE, phW, durG, List.map_cons] at hK1
      erw [phase_back _ d.toD _ hu.1 hu2, phase_back _ d.toD _ hu.1 hu2] at hK1
      exact pair_vG_real D G' d t j α hσ' hK1 hη hβ c'
    · rw [smul_vG, flow_vG_real]
      refine into_contourG hη r j t α _ c _ _ hσ' fun s c' hc' => ?_
      have hs := hc'.le.2
      have hK1 := hK s c' (Or.inr hc')
      simp only [phEG, phWG, phE, phW, durG, List.map_cons] at hK1 ⊢
      rwa [phase_rest _ d.toD _ hs, phase_rest _ d.toD _ hs] at hK1

/-- **The added modes generate a small kernel along the contour of the steps.** -/
theorem kb_contourG {η : ℝ} (hη : 0 ≤ η) : ∀ (l : List (GStep m L P J)), GClose D β G' η l →
    KB η ((contourG D G' l h H hβ).map segA)
  | [], hc => by
    have hK0 : KPair D β G' (base D G') (base D G') 0 0 η := by
      simpa only [sub_self] using hc 0 0 _ _ le_rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    refine ⟨fun c u hu => ⟨fun c' => ?_, trivial⟩, trivial⟩
    rw [start_vG_imag]
    exact pair_vG_imag D G' _ _ _ _ (by simp) hK0 hη hu.1 hu.2 c'
  | d :: r, hc => by
    have ht := d.t_nonneg
    have hr := durG_nonneg r
    refine ⟨fun c u hu => ?_, kb_contourG hη r hc.tail⟩
    have hu2 : u ≤ d.t := hu.2
    rw [start_vG]
    refine ⟨fun c' => ?_, ?_⟩
    · have hK1 := hc (durG r + u) (durG r) d.cp d.cp (by linarith [hu.1])
        (Or.inl ⟨rfl, by linarith [hu.1], by linarith⟩) (Or.inl ⟨rfl, le_rfl, by linarith⟩)
      simp only [phEG, phWG, phE, phW, durG, List.map_cons] at hK1
      rw [phase_step _ d.toD _ hu.1 hu2, phase_step _ d.toD _ hu.1 hu2] at hK1
      exact pair_vG_real D G' d _ _ _ (by simp) hK1 hη hβ c'
    · refine into_contourG D G' hβ H hη r _ _ _ 1 _ _ _ (by simp) fun s c' hc' => ?_
      have hs := hc'.le.2
      have hK1 := hc (durG r + u) s d.cp c' (by linarith [hu.1])
        (Or.inl ⟨rfl, by linarith [hu.1], by linarith⟩) (Or.inr hc')
      simp only [phEG, phWG, phE, phW, durG, List.map_cons] at hK1 ⊢
      rwa [phase_from _ d.toD _ hu.1 hu2 hs, phase_from _ d.toD _ hu.1 hu2 hs] at hK1

lemma Wt_contourG (l : List (GStep m L P J)) :
    Wt ((contourG D G' l h H hβ).map segA) = 4 * m * (P + 1) * (durG l + β) := by
  have h4 : (((P + 1) * (4 * m) : ℕ) : ℝ) = 4 * m * (P + 1) := by push_cast; ring
  induction l with
  | nil =>
    show (((P + 1) * (4 * m) : ℕ) : ℝ) * β + 0 = 4 * m * (P + 1) * (durG [] + β)
    rw [h4]; simp [durG, dur]
  | cons p l ih =>
    show (((P + 1) * (4 * m) : ℕ) : ℝ) * p.t + Wt ((contourG D G' l h H hβ).map segA) = _
    rw [ih, h4, durG_cons]; ring

end kernel

/-! ## The auxiliary model -/

/-- Generator of the impurity copies and auxiliary modes on a real step: frequencies `w`,
    couplings `a` and `b`, thermal factors at the frequencies of `G'`. -/
noncomputable def auxGenG (β : ℝ) (P : ℕ) (h : IOp m) (lam : Fin m → ℂ) (w : J → ℂ)
    (a b : Fin m → J → ℂ) : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  ext _ (LF P (sp (pp m)) true (lgen true h)) +
    ∑ k, fz (G'.tune w) P true k • (efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k) +
    ∑ c : Fin ((P + 1) * (4 * m)), ext _ (clF lam true (decF c).1 (dec (decF c).2) •
        dr (sp (pp m)) true (decF c).1
          (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)) *
      (∑ k, fx (G'.cpl a b) (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0 k •
          ef (Pr fun _ => sp (pp m)) k +
        ∑ k, fy (G'.cpl a b) β true (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 k •
          efd (Pr fun _ => sp (pp m)) k)

/-- Evolution along the contour: steps, latest first, after the preparation on the first fold. -/
noncomputable def auxProdG (β : ℝ) (h₀ : IOp m) (l : List (GStep m L P J)) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  l.foldr (fun s Y => ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
      exp ((s.t : ℂ) • auxGenG G' β P s.h s.lam s.w s.cp.a s.cp.b) * Y)
    (ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false)) *
      exp ((β : ℂ) • auxGenF G' P β false h₀ fun _ => 1) * 1)

/-- The unnormalized auxiliary value. -/
noncomputable def auxValG (β : ℝ) (h₀ : IOp m) (l : List (GStep m L P J)) : ℂ :=
  fn (vac _ (rr (Finset (Fin m)) (P + 1))) (vac _ (gg (1 : IOp m) fun _ => 1)) (auxProdG G' β h₀ l)

/-- **The auxiliary correlator**, with the sign that restores contour order. -/
noncomputable def auxCorrG (β : ℝ) (h₀ : IOp m) (l : List (GStep m L P J)) : ℂ :=
  sgnG l * (auxValG G' β h₀ l / auxValF G' β h₀ ([] : List (FStep m P)))

lemma small_eq_auxG (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (GStep m L P J)) : (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (full ((contourG D G' l h₀ H hβ).map segS)) = auxValG G' β h₀ l := by
  have e : full ((contourG D G' l h₀ H hβ).map segS) = auxProdG G' β h₀ l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have : full ((contourG D G' (s :: l) h₀ H hβ).map segS) =
        ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
          exp ((s.t : ℂ) • auxGenG G' β P s.h s.lam s.w s.cp.a s.cp.b) *
          full ((contourG D G' l h₀ H hβ).map segS) := rfl
      rw [this, ih]; rfl
  rw [e, auxValG]
  show fn (vac _ (rr (Occ m L) (P + 1) ᵥ* JF D β P)) _ _ = _
  rw [rr_JF]; rfl

lemma auxValG_nil (h₀ : IOp m) :
    auxValG G' β h₀ ([] : List (GStep m L P J)) = auxValF G' β h₀ ([] : List (FStep m P)) := rfl

/-- **Theorem 1 for steps with their own baths, `P + 1` folds.** If on every step the bath has
    its own levels and couplings and the auxiliary modes their own frequencies and couplings, and
    the two-time kernels of bath and auxiliary modes agree up to `η` for all pairs of times
    (`GClose`), the auxiliary correlator equals the contour-ordered one up to `4 η W²`,
    `W = 4 m (P + 1) (T + β)`. -/
theorem foldsG {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (GStep m L P J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : durG l ≤ T) (hη : 0 ≤ η) (hc : GClose D β G' η l)
    (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ l - corrG D β h₀ l‖ ≤ 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have main : ∀ l' : List (GStep m L P J), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      durG l' ≤ T → GClose D β G' η l' →
      ‖auxValG G' β h₀ l' - sgnG l' * (CwG D l' * thermal D β h₀).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) := by
    intro l' hl' hT' hc'
    have h0 := durG_nonneg l'
    have h1 := exchange (contourG D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_boundG D G' H hh hβ l' hl') (kb_contourG D G' hβ.le H hη l' hc')
    rw [contourG_value, small_eq_auxG] at h1
    refine h1.trans ?_
    rw [Wt_contourG]
    have : (4 * m * (P + 1) * (durG l' + β)) ^ 2 ≤ W ^ 2 := by
      rw [hW]; gcongr
    gcongr
  have e : ∀ l' : List (GStep m L P J), (CwG D l' * thermal D β h₀).trace =
      ((Zb D β : ℂ))⁻¹ * (CwG D l' * heat (HW D h₀ fun _ => 1) β).trace := by
    intro l'; rw [thermal, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : CwG D ([] : List (GStep m L P J)) = 1 := CwG_nil D
  have e0 : (CwG D ([] : List (GStep m L P J)) * thermal D β h₀).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, him, hZ]; push_cast; rfl
  have hcorr : corrG D β h₀ l = (CwG D l * thermal D β h₀).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrG, hC0, Matrix.one_mul, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  have hle : ‖sgnG l * (CwG D l * thermal D β h₀).trace‖ ≤ Z := by
    rw [← contourG_value D G' h₀ H hβ.le l]
    exact sys_boundG D G' H hh hβ l hl _ (bare_sysWord _)
  have hc0 : GClose D β G' η ([] : List (GStep m L P J)) := by
    intro s s' c c' h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := h3
    have := hc 0 0 _ _ le_rfl (covers_base l) (covers_base l)
    simpa only [sub_self] using this
  obtain ⟨k1, k2⟩ := ratio_stability (N := sgnG l * (CwG D l * thermal D β h₀).trace)
    (N_tilde := auxValG G' β h₀ l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZpos
    (by positivity : 0 ≤ η * W ^ 2) hsmall
    (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
      exact (div_le_one hZpos).mpr hle)
    (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact main l hl hT hc)
    (by
      have h1 := main [] (by simp) (by simpa [durG, dur] using (durG_nonneg l).trans hT) hc0
      rw [e0, auxValG_nil] at h1
      have h2 : sgnG ([] : List (GStep m L P J)) = 1 := rfl
      rw [h2, one_mul] at h1
      rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]
      exact h1)
  refine ⟨k1, ?_⟩
  have e1 : auxCorrG G' β h₀ l - corrG D β h₀ l = sgnG l * (auxValG G' β h₀ l /
      auxValF G' β h₀ ([] : List (FStep m P)) -
        sgnG l * (CwG D l * thermal D β h₀).trace / (Z : ℂ)) := by
    rw [auxCorrG, hcorr]
    exact sign_out (sgnF_sq _) _ _ _
  rw [e1, norm_mul, sgnG, norm_sgnF, one_mul]
  exact k2

/-! ## Sufficient conditions for the kernel -/

lemma Covers.mem : ∀ {l : List (GStep m L P J)} {c : Cpl m L J} {s : ℝ}, Covers D G' l c s →
    c = base D G' ∨ ∃ d ∈ l, c = d.cp
  | [], _, _, h => Or.inl h.1
  | d :: r, _, _, h => by
    rcases h with ⟨rfl, -⟩ | h
    · exact Or.inr ⟨d, List.mem_cons_self, rfl⟩
    · rcases h.mem with h | ⟨d', hd', rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', rfl⟩

/-- **Moving levels, fixed couplings.** If the couplings of all steps are those of `s = 0`, the
    condition `GClose` is the closeness `DClose` of the driven kernels of one fold. -/
theorem GClose.of_levels {η : ℝ} {l : List (GStep m L P J)} (hl : ∀ d ∈ l, d.cp = base D G')
    (hc : DClose D β G' η (l.map (·.toD))) : GClose D β G' η l := by
  intro s s' c c' h1 h2 h3
  have e : ∀ {c : Cpl m L J} {s : ℝ}, Covers D G' l c s → c = base D G' := fun h => by
    rcases h.mem with h | ⟨d, hd, rfl⟩
    · exact h
    · exact hl d hd
  obtain rfl := e h2
  obtain rfl := e h3
  exact hc s s' h3.le.1 h1 h2.le.2

lemma phase_const {I : Type*} (f : DStep m L J → I → ℂ) (v : I → ℂ) :
    ∀ r : List (DStep m L J), (∀ d ∈ r, f d = v) → ∀ s, 0 ≤ s → s ≤ dur r →
      phase f r s = (s : ℂ) • v
  | [], _, s, h1, h2 => by
    have : s = 0 := le_antisymm (by simpa [dur] using h2) h1
    subst this; simp [phase]
  | d :: r, hr, s, h1, h2 => by
    have hd := hr d List.mem_cons_self
    have hr' : ∀ d ∈ r, f d = v := fun d hd => hr d (List.mem_cons_of_mem _ hd)
    rw [dur_cons] at h2
    have h0 := dur_nonneg r
    by_cases hs : s ≤ dur r
    · rw [phase_of_le f d r hs, phase_const f v r hr' s h1 hs]
    · rw [not_le] at hs
      have e1 : min (max (s - dur r) 0) d.t = s - dur r := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      simp only [phase]
      rw [phase_top f r hs.le, phase_const f v r hr' _ h0 le_rfl, e1, hd]
      push_cast
      rw [← add_smul]; congr 1; ring

/-- **Fixed levels, moving couplings.** If levels and frequencies are those of `s = 0` on every
    step, `GClose` holds when the undriven kernels agree up to `η` for any two couplings of the
    steps. -/
theorem GClose.of_couplings {η : ℝ} {l : List (GStep m L P J)}
    (hl : ∀ d ∈ l, d.e = D.ε ∧ d.w = G'.w)
    (hc : ∀ c c' : Cpl m L J, (c = base D G' ∨ ∃ d ∈ l, c = d.cp) →
      (c' = base D G' ∨ ∃ d ∈ l, c' = d.cp) → ∀ s, 0 ≤ s → s ≤ durG l →
        KPair D β G' c c' ((s : ℂ) • fun p => (D.ε p : ℂ)) ((s : ℂ) • G'.w) η) :
    GClose D β G' η l := by
  intro s s' c c' h1 h2 h3
  have hE : ∀ x, 0 ≤ x → x ≤ durG l → phEG l x = (x : ℂ) • fun p => (D.ε p : ℂ) := by
    intro x hx1 hx2
    refine phase_const _ _ _ (fun d hd => ?_) x hx1 hx2
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    show (fun p => (d'.e p : ℂ)) = _
    rw [(hl d' hd').1]
  have hW : ∀ x, 0 ≤ x → x ≤ durG l → phWG l x = (x : ℂ) • G'.w := by
    intro x hx1 hx2
    refine phase_const _ _ _ (fun d hd => ?_) x hx1 hx2
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact (hl d' hd').2
  obtain ⟨a1, a2⟩ := h2.le
  obtain ⟨a3, a4⟩ := h3.le
  rw [hE s a1 a2, hE s' a3 a4, hW s a1 a2, hW s' a3 a4, ← sub_smul, ← sub_smul]
  have := hc c c' h2.mem h3.mem (s - s') (by linarith) (by linarith)
  push_cast at this
  exact this

/-- **Moving levels on `P + 1` folds.** If the couplings stay those of `s = 0` and the driven
    kernels of the auxiliary modes and of the bath agree up to `η` between any two times
    (`DClose`), the auxiliary correlator equals the contour-ordered one up to `4 η W²`,
    `W = 4 m (P + 1) (T + β)`. -/
theorem folds_levels {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (GStep m L P J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hb : ∀ s ∈ l, s.cp = base D G') {T η : ℝ} (hT : durG l ≤ T) (hη : 0 ≤ η)
    (hc : DClose D β G' η (l.map (·.toD)))
    (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ l - corrG D β h₀ l‖ ≤ 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) :=
  foldsG D G' H hh hβ l hl hT hη (GClose.of_levels D G' hb hc) hsmall

/-- **A discrete bath with moving levels and couplings is exactly its own thermofield bath** on
    `P + 1` folds: the auxiliary modes are the bath levels, with the frequencies and couplings of
    the steps. -/
theorem thermofield_folds {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 < β) (l : List (GStep m L P (Fin L))) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hs : ∀ s ∈ l, (s.w = fun p => (s.e p : ℂ)) ∧ s.cp.a = s.cp.V ∧
      s.cp.b = fun α p => conj (s.cp.V α p)) :
    auxValF (physFam D) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      auxCorrG (physFam D) β h₀ l = corrG D β h₀ l := by
  have hc : GClose D β (physFam D) 0 l := by
    intro s s' c c' _ h2 h3
    have hw : phWG l s - phWG l s' = phEG l s - phEG l s' := by
      have e : ∀ x, phWG l x = phEG l x := fun x =>
        phase_congr _ _ (fun d hd => by
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
          exact (hs d' hd').1) x
      rw [e, e]
    have ha : c.a = c.V := by
      rcases h2.mem with rfl | ⟨d, hd, rfl⟩
      · rfl
      · exact (hs d hd).2.1
    have hb : c'.b = fun α p => conj (c'.V α p) := by
      rcases h3.mem with rfl | ⟨d, hd, rfl⟩
      · rfl
      · exact (hs d hd).2.2
    intro α α' u _ _
    rw [hw, ha, hb, sub_self, norm_zero]
  have h := foldsG D (physFam D) H hh hβ l hl le_rfl le_rfl hc (by simp)
  rw [zero_mul, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

end ImpurityComplexity.Folds
