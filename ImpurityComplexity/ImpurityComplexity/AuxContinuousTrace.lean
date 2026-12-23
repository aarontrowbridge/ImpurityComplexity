import ImpurityComplexity.ModesSparseContour

/-!
# The final functional of the auxiliary model is conserved in real time

`vL_auxGenF`: `⟨⟨1,0| G_R(s) = 0` for the real-time generator on any number of folds, for arbitrary
complex frequencies and couplings of the auxiliary modes, Hamiltonians and drives. So evolution
without external operators does not change the value (`auxValF_idle`): the denominator is conserved
in real time. `auxValF_phys`: for the modes of a discrete bath the auxiliary value is the
contour-ordered trace over impurity and bath, without error.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

/-! ## Row vectors -/

section rows
variable {a : Type*} [Fintype a] [DecidableEq a] {κ : Type*} [Fintype κ] [LinearOrder κ]

lemma vac_ext (r : a → ℂ) (X : Matrix a a ℂ) : vac κ r ᵥ* ext κ X = vac κ (r ᵥ* X) := by
  have h1 : vac κ r ᵥ* ext κ X = ext κ Xᵀ *ᵥ vac κ r := by
    rw [← mulVec_transpose, ext, ext]
    congr 1
    ext ⟨i, j⟩ ⟨k, l⟩
    show X k i * (1 : Matrix (Finset κ) (Finset κ) ℂ) l j =
      X k i * (1 : Matrix (Finset κ) (Finset κ) ℂ) j l
    rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
  rw [h1, ext_vac, mulVec_transpose]

lemma vac_zero : vac κ (0 : a → ℂ) = 0 := by funext p; simp [vac]

/-- A row vector annihilated by a matrix is fixed by its exponential. -/
lemma vecMul_exp_fix {r : a → ℂ} {G : Matrix a a ℂ} (h : r ᵥ* G = 0) : r ᵥ* exp G = r := by
  have h1 : (0 : Matrix Unit Unit ℂ) * replicateRow Unit r = replicateRow Unit r * G := by
    rw [Matrix.zero_mul]
    ext i j
    exact (congrFun h j).symm
  have h2 := exp_intertwine h1
  rw [exp_zero, Matrix.one_mul] at h2
  funext j
  exact (congrFun (congrFun h2 ()) j).symm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under the trace an operator acts from the left as from the right, with or without the twist by
    the parity. -/
lemma vc_eop {Q : Matrix n n ℂ} (hQ : Q * Q = 1) (X : Matrix n n ℂ) (o : Bool) :
    vc (1 : Matrix n n ℂ) ᵥ* eop Q X true o = vc 1 ᵥ* eop Q X false o := by
  rw [← sub_eq_zero, ← vecMul_sub]
  refine vecMul_eq_zero fun Y => ?_
  rw [sub_mulVec, dotProduct_sub, sub_eq_zero]
  have h1 : eop Q X true o = sl X := by simp [eop]
  rw [h1, sl_vc, trace_vc]
  cases o
  · have h2 : eop Q X false false = sr X := by simp [eop]
    rw [h2, sr_vc, trace_vc, trace_mul_comm]
  · have h2 : eop Q X false true = tw Q X := by simp [eop]
    rw [h2, tw_vc, trace_vc, trace_mul_comm (Q * _), ← Matrix.mul_assoc, hQ, Matrix.one_mul,
      trace_mul_comm]

lemma rr_eop {Q : Matrix n n ℂ} (hQ : Q * Q = 1) (X : Matrix n n ℂ) {p : ℕ} (o : Bool)
    (k : Fin p) : rr n p ᵥ* dr (sp Q) o k (eop Q X true o) =
      rr n p ᵥ* dr (sp Q) o k (eop Q X false o) := by
  rw [rr, dr, dr, Pv_Pr, Pv_Pr]
  congr 1
  funext j
  by_cases h : j = k
  · simp only [dc, h, ite_true]; exact vc_eop hQ X o
  · simp only [dc, h, ite_false]

end rows

/-! ## The real-time generator -/

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

lemma pp_sq : pp m * pp m = 1 := (pp_isParity (m := m)).sq

/-- The impurity part preserves the trace. -/
lemma rr_LF (h : IOp m) :
    rr (Finset (Fin m)) (P + 1) ᵥ* LF P (sp (pp m)) true (lgen true h) = 0 := by
  rw [LF, vecMul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [lgen_eop (pp m), dr_add, dr_smul, dr_smul, vecMul_smul, vecMul_add, vecMul_smul, vecMul_smul,
    rr_eop pp_sq h false j]
  simp

lemma sum_decF (f : Fin (P + 1) → Fin 4 → Fin m → (AuxIxF m P J → ℂ)) :
    ∑ c : Fin ((P + 1) * (4 * m)), f (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 =
      ∑ j, ∑ α, ∑ q, f j q α := by
  have e1 := (finProdFinEquiv (m := P + 1) (n := 4 * m)).symm.sum_comp
    fun p : Fin (P + 1) × Fin (4 * m) => f p.1 (dec p.2).1 (dec p.2).2
  refine e1.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 := (finProdFinEquiv (m := 4) (n := m)).symm.sum_comp
    fun p : Fin 4 × Fin m => f j p.1 p.2
  refine e2.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **`⟨⟨1,0| G_R = 0`** (Proposition `prop:auxiliary`): the trace over the folds with empty
    auxiliary modes annihilates the real-time generator, for arbitrary complex frequencies and
    couplings `G'` of the modes, every `h` and every `lam`. -/
theorem vL_auxGenF (G' : Fam J m) (β : ℝ) (h : IOp m) (lam : Fin m → ℂ) :
    vL m P J ᵥ* auxGenF G' P β true h lam = 0 := by
  have hv : vL m P J = vac _ (rr (Finset (Fin m)) (P + 1)) := rfl
  rw [hv, auxGenF, vecMul_add, vecMul_add, vac_ext, rr_LF, vac_zero, zero_add]
  have h1 : vac _ (rr (Finset (Fin m)) (P + 1)) ᵥ* (∑ k, fz G' P true k •
      (efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)) = 0 := by
    rw [vecMul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [vecMul_smul, ← vecMul_vecMul, vac_efd, zero_vecMul, smul_zero]
  rw [h1, zero_add, vecMul_sum]
  let g : Fin (P + 1) → Fin 4 → Fin m → (AuxIxF m P J → ℂ) := fun j q α =>
    clF lam true j (q, α) • (vac _ (rr (Finset (Fin m)) (P + 1) ᵥ*
      dr (sp (pp m)) true j (eo (dd α (dag q)) (lft q) true)) ᵥ*
        ∑ k, fx G' j (Fam.ty q) α 1 0 0 k • ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k)
  have h2 : ∀ c : Fin ((P + 1) * (4 * m)),
      vac _ (rr (Finset (Fin m)) (P + 1)) ᵥ* (ext _ (clF lam true (decF c).1 (dec (decF c).2) •
        dr (sp (pp m)) true (decF c).1
          (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)) *
        (∑ k, fx G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0 k •
            ef (Pr fun _ => sp (pp m)) k +
          ∑ k, fy G' β true (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 k •
            efd (Pr fun _ => sp (pp m)) k)) =
        g (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 := by
    intro c
    rw [← vecMul_vecMul, vac_ext, vecMul_smul]
    have e1 : ∀ (s : ℂ) (r : (Fin (P + 1) → IS m) → ℂ),
        vac (Mode P J) (s • r) = s • vac (Mode P J) r := by
      intro s r; funext x; simp only [vac, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [e1, smul_vecMul, vecMul_add]
    have e2 : ∀ (r : (Fin (P + 1) → IS m) → ℂ) (y : Mode P J → ℂ),
        vac (Mode P J) r ᵥ* (∑ k, y k • efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k) = 0 := by
      intro r y
      rw [vecMul_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [vecMul_smul, vac_efd, smul_zero]
    rw [e2, add_zero]
  rw [Finset.sum_congr rfl fun c _ => h2 c, sum_decF g]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun α _ => ?_
  have e : ∀ X : IOp m, rr (Finset (Fin m)) (P + 1) ᵥ* dr (sp (pp m)) true j (eo X true true) =
      rr (Finset (Fin m)) (P + 1) ᵥ* dr (sp (pp m)) true j (eo X false true) := fun X =>
    rr_eop pp_sq X true j
  have l0 : g j 0 α + g j 2 α = 0 := by
    have c1 : clF lam true j (0, α) = -clF lam true j (2, α) := by simp [clF, cl, co, dag]
    show clF lam true j (0, α) • (vac _ (_ ᵥ* dr _ true j (eo (dd α true) true true)) ᵥ* _) +
      clF lam true j (2, α) • (vac _ (_ ᵥ* dr _ true j (eo (dd α true) false true)) ᵥ* _) = 0
    rw [e, c1, neg_smul]
    exact neg_add_cancel _
  have l1 : g j 1 α + g j 3 α = 0 := by
    have c1 : clF lam true j (1, α) = -clF lam true j (3, α) := by simp [clF, cl, co, dag]
    show clF lam true j (1, α) • (vac _ (_ ᵥ* dr _ true j (eo (dd α false) true true)) ᵥ* _) +
      clF lam true j (3, α) • (vac _ (_ ᵥ* dr _ true j (eo (dd α false) false true)) ᵥ* _) = 0
    rw [e, c1, neg_smul]
    exact neg_add_cancel _
  rw [Fin.sum_univ_four]
  calc g j 0 α + g j 1 α + g j 2 α + g j 3 α = (g j 0 α + g j 2 α) + (g j 1 α + g j 3 α) := by abel
    _ = 0 := by rw [l0, l1, add_zero]

/-- The final functional is fixed by the real-time evolution. -/
theorem vL_exp (G' : Fam J m) (β : ℝ) (h : IOp m) (lam : Fin m → ℂ) (t : ℂ) :
    vL m P J ᵥ* exp (t • auxGenF G' P β true h lam) = vL m P J :=
  vecMul_exp_fix (by rw [vecMul_smul, vL_auxGenF, smul_zero])

lemma eo_one (left : Bool) : eo (1 : IOp m) left false = 1 := by
  cases left
  · show sr (1 : IOp m) = 1
    exact sr_one
  · exact sl_one

/-- **The denominator is conserved in real time**: steps without external operators do not change
    the value. -/
theorem auxValF_idle (G' : Fam J m) (β : ℝ) (h₀ : IOp m) (l : List (FStep m P))
    (hl : ∀ s ∈ l, s.A = 1 ∧ s.o = false) :
    auxValF G' β h₀ l = auxValF G' β h₀ ([] : List (FStep m P)) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := hl s List.mem_cons_self
    have e : (ext (Mode P J) (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) :
        Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) = 1 := by
      rw [h1, h2, eo_one, dr_one]; exact ext_one
    have e2 : auxProdF G' β h₀ (s :: l) =
        exp ((s.t : ℂ) • auxGenF G' P β true s.h s.lam) * auxProdF G' β h₀ l := by
      show ext _ _ * exp _ * auxProdF G' β h₀ l = _
      rw [e, one_mul]
    rw [← ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'), auxValF, auxValF, e2, fn_apply,
      fn_apply, ← mulVec_mulVec, dotProduct_mulVec]
    have := vL_exp (P := P) G' β s.h s.lam (s.t : ℂ)
    exact congrArg (fun r => r ⬝ᵥ _) this

/-! ## A physical bath -/

/-- **For the modes of a discrete bath the auxiliary value is exact**: it is the contour-ordered
    trace of impurity and bath in the thermal state, relative to the partition function of the bath,
    with the sign that relates the folded order to the order on the contour. -/
theorem auxValF_phys (D : DiscreteModel m L) {β : ℝ} (hβ : 0 < β) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (l : List (FStep m P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    auxValF (physFam D) β h₀ l = sgnF l * (Cw D l * thermal D β h₀).trace := by
  have hb := Zb_pos D β
  obtain ⟨hPpos, -⟩ := partition_pos (herm_HW D hh fun _ => 1) hβ.le
  have hZpos : 0 < (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re :=
    mul_pos (inv_pos.mpr hb) hPpos
  have hc : Fam.Close (physFam D) (physFam D) β (l.map fun s => s.t).sum 0 := by
    intro α α' s u _ _ _ _; simp
  have h1 := exchange_sharp (contourF D (physFam D) l h₀ H hβ.le)
    (wcontourF D (physFam D) l h₀ H hβ.le) hZpos.le le_rfl
    (trimOf_wcontourF D (physFam D) l h₀ H hβ.le) (sys_boundF D (physFam D) H hh hβ l hl)
    (wkb_contourF D (physFam D) hc le_rfl hβ.le H l le_rfl)
  rw [contourF_value, small_eq_auxF, zero_mul, Real.exp_zero, sub_self, mul_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

end ImpurityComplexity.Folds
