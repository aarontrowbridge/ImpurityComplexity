import ImpurityComplexity.DMFTMultiZero
import ImpurityComplexity.DMFTMultiContour

/-!
# Driven impurities on a contour with several folds

`Drive.mPhi` is the hybridization functional of an impurity driven on `P + 1` folds of real time
`T`. With the propagators `u(Re z(x))` it is a functional on the one-fold contour of length
`(P + 1) T` (`mPhi_eq`): both branches of that contour are at the same physical time `Re z(x)`. The
kernel of a bath with driven couplings on several folds becomes the kernel of a bath on one fold
whose couplings carry the direction `±1` of the fold and the phase `e^{-iω(Re z(x) - x)}` of the
level (`folds_db`). So the results for one fold apply.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {P m : ℕ}

lemma Tp (hT : 0 < T) (P : ℕ) : 0 < ((P : ℝ) + 1) * T := by positivity

/-- An impurity on the contour with `P + 1` folds. -/
abbrev ImpM (hT : 0 < T) (hβ : 0 ≤ β) (P m : ℕ) := Sys (Kicks.none (multi T β P hT hβ)) m

/-- The impurity on the one-fold contour of length `(P + 1) T`. -/
def Sys.fold (S : ImpM hT hβ P m) : Imp (Tp hT P) hβ m where
  N := S.N
  ft := S.ft
  de := S.de
  ne := S.ne
  H := S.H
  P := S.P
  V i := Fin.elim0 i
  a := S.a
  H_herm := S.H_herm
  P_herm := S.P_herm
  P_sq := S.P_sq
  PH := S.PH
  V_unit i := Fin.elim0 i
  PV i := Fin.elim0 i
  a_norm := S.a_norm
  Pa := S.Pa

/-- The correlator depends only on the operators for which the insertions stand. -/
lemma tctr_congr {n : Type*} [Fintype n] [DecidableEq n] (C C' : Contour) (hb : C.β = C'.β)
    {w w' : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ}
    (h : ∀ t A, heis H (C.z t) ((w t)ᴴ * A * w t) = heis H (C'.z t) ((w' t)ᴴ * A * w' t))
    (L : List (Ins n)) : tctr C w H L = tctr C' w' H L := by
  have h1 : prodH C H ((tsort L).map (tw w)) = prodH C' H ((tsort L).map (tw w')) := by
    rw [prodH, prodH, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun y _ => h y.t y.op)
  rw [tctr, tctr, h1, hb]

namespace Drive

variable {S : ImpM hT hβ P m} (D : Drive S)

/-- **The correlators of the driven impurity on `P + 1` folds**, from the thermal state of its
    Hamiltonian at time `0`: an insertion `A` at the point `z` stands for
    `e^{τH} u(x)† A u(x) e^{-τH}` with `x = Re z` and `τ = -Im z` (`twist_drivenOp`), in contour
    order. -/
def mcor (L : List (Ins S.N)) : ℂ :=
  tctr (multi T β P hT hβ).toContour (fun t => D.W ((multi T β P hT hβ).z t).re) S.H L

/-- **The hybridization functional on `P + 1` folds** for a kernel `K` on labels,
    `∑ₙ (1/n!) ∫ ∏ K(y_j) ⟨T_C X ∏ a†a(y_j)⟩`. -/
def mPhi (K : Lab m → ℂ) (X : List (Ins S.N)) : ℂ :=
  phyb D.mcor (nu2 (multi T β P hT hβ) m) S.blk K X

/-- The propagators at the physical time of the fold. -/
def fold : Drive S.fold where
  u x := D.u (mz T β P x).re
  u0 := by
    change D.u (mz T β P 0).re = 1
    rw [mz_re_neg hT le_rfl]; exact D.u0
  unit x := D.unit _
  cont := D.cont.comp (Complex.continuous_re.comp (mz_cont T β P))
  par x := D.par _

lemma heis_fold (t : ℝ) (A : Matrix S.N S.N ℂ) :
    heis S.H (mz T β P t) ((drvW S.H D.u (mz T β P t).re)ᴴ * A * drvW S.H D.u (mz T β P t).re) =
      heis S.H (kz ((P + 1) * T) β t)
        ((drvW S.H (fun x => D.u (mz T β P x).re) (kz ((P + 1) * T) β t).re)ᴴ * A *
          drvW S.H (fun x => D.u (mz T β P x).re) (kz ((P + 1) * T) β t).re) := by
  rw [twist_drivenOp S.H_herm, twist_drivenOp S.H_herm, drivenOp, drivenOp, mz_im_fold,
    mz_re_fold hT]

/-- **Several folds are one fold with the drive `u(Re z(x))`**, for the correlators. -/
lemma mcor_eq (L : List (Ins S.N)) : D.mcor L = tctr (kel (Tp hT P) hβ).toContour
    (fun t => drvW S.H (fun x => D.u (mz T β P x).re) (kz ((P + 1) * T) β t).re) S.H L :=
  tctr_congr (multi T β P hT hβ).toContour (kel (Tp hT P) hβ).toContour rfl
    (fun t A => D.heis_fold t A) L

/-- **Several folds are one fold with the drive `u(Re z(x))`**, for the functional. -/
theorem mPhi_eq (K : Lab m → ℂ) (X : List (Ins S.N)) : D.mPhi K X = D.fold.Phi K X := by
  have h : D.mcor = D.fold.cor := funext fun L => (D.mcor_eq L).trans rfl
  rw [mPhi, h]
  rfl

/-- **Propagators for every continuous parity-even Hamiltonian** `H(x)` on `[0, T]`, for an impurity
    on any number of folds. -/
theorem exists_of_hamiltonian_folds (S : ImpM hT hβ P m) (Hs : ℝ → Matrix S.N S.N ℂ)
    (hc : ContinuousOn Hs (Set.Icc 0 T)) (hH : ∀ x ∈ Set.Icc 0 T, (Hs x).IsHermitian)
    (hP : ∀ x ∈ Set.Icc 0 T, S.P * Hs x = Hs x * S.P) :
    ∃ D : Drive S, ∀ x ∈ Set.Icc 0 T,
      HasDerivWithinAt D.u ((-I) • (Hs x * D.u x)) (Set.Icc 0 T) x := by
  let S₁ : Imp hT hβ m := {
    N := S.N, ft := S.ft, de := S.de, ne := S.ne, H := S.H, P := S.P, V := fun i => Fin.elim0 i
    a := S.a, H_herm := S.H_herm, P_herm := S.P_herm, P_sq := S.P_sq, PH := S.PH
    V_unit := fun i => Fin.elim0 i, PV := fun i => Fin.elim0 i, a_norm := S.a_norm, Pa := S.Pa }
  obtain ⟨D₁, h₁⟩ := Drive.exists_of_hamiltonian S₁ Hs hc hH hP
  exact ⟨⟨D₁.u, D₁.u0, D₁.unit, D₁.cont, D₁.par⟩, h₁⟩

end Drive

/-! ### The kernels -/

/-- The kernel of a discrete bath with levels `ω_p` and amplitudes `V_αp` on a contour,
    `-ż ż' ∑_p V_αp V̄_α'p e^{-iω_p(z - z')} (θ(z, z') - n(ω_p))`. -/
def bathKer (Cl : Closed) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) *
    ∑ p, V y.1.2 p * conj (V y.2.2 p) * level Cl (y.1.1, y.2.1) (ω p)

/-- **Driven couplings along `P + 1` folds**: `λ_α(Re z)` on the real branches, `l0` on the
    imaginary leg. -/
def CouplingDrive.folds (Λ : CouplingDrive m) (T β : ℝ) (P : ℕ) (α : Fin m) (s : ℝ) : ℂ :=
  if 0 < s ∧ s < 2 * ((P + 1) * T) then Λ.l α (mz T β P s).re else Λ.l0 α

lemma CouplingDrive.folds_le (Λ : CouplingDrive m) (T β : ℝ) (P : ℕ) (α : Fin m) (s : ℝ) :
    ‖Λ.folds T β P α s‖ ≤ 1 := by
  unfold CouplingDrive.folds; split_ifs; exacts [Λ.le _ _, Λ.le0 _]

lemma CouplingDrive.measurable_folds (Λ : CouplingDrive m) (T β : ℝ) (P : ℕ) (α : Fin m) :
    Measurable (Λ.folds T β P α) :=
  Measurable.ite (p := fun s => 0 < s ∧ s < 2 * ((P + 1) * T)) measurableSet_Ioo
    ((Λ.cont α).measurable.comp (Complex.continuous_re.comp (mz_cont T β P)).measurable)
    measurable_const

/-- The direction of the fold relative to the one-fold contour. -/
def rdir (T : ℝ) (P : ℕ) (s : ℝ) : ℝ :=
  if s < 2 * ((P + 1) * T) then (if s < (P + 1) * T then sgn T P s else -sgn T P s) else 1

/-- The difference of the physical times. -/
def dt (T β : ℝ) (P : ℕ) (s : ℝ) : ℝ := (mz T β P s).re - (kz ((P + 1) * T) β s).re

lemma rdir_kdz (hT : 0 < T) {s : ℝ} (h0 : 0 ≤ s) :
    (rdir T P s : ℂ) * kdz ((P + 1) * T) s = kdz T (loc T P s) := by
  have hT' := Tp hT P
  rw [rdir]
  by_cases h : s < 2 * ((P + 1) * T)
  · rw [ite_eq_left h, kdz_loc hT h0 h, kdz]
    by_cases h1 : s < (P + 1) * T
    · rw [ite_eq_left h1, ite_eq_left h1, mul_one]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h]; push_cast; ring
  · rw [ite_eq_right h, kdz_loc_imag hT (not_lt.mp h), kdz, ite_eq_right (by linarith),
      ite_eq_right h, Complex.ofReal_one, one_mul]

lemma mz_split (s : ℝ) : mz T β P s = kz ((P + 1) * T) β s + (dt T β P s : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, Complex.ofReal_re, dt]; ring
  · rw [Complex.add_im, Complex.ofReal_im, add_zero, mz_im_fold]

/-- The coupling of a level of energy `ω` on the one-fold contour. -/
def fcpl (Λ : CouplingDrive m) (T β : ℝ) (P : ℕ) (ω : ℝ) (α : Fin m) (s : ℝ) : ℂ :=
  Λ.folds T β P α s * rdir T P s * exp (-(I * (ω * dt T β P s : ℝ)))

/-- **A level on several folds is a level on one fold** with other couplings. -/
lemma level_folds (Λ : CouplingDrive m) (ω : ℝ) (v : Fin m → ℂ) {y : Lab m} (h1 : 0 ≤ y.1.1)
    (h2 : 0 ≤ y.2.1) : cpl (fcpl Λ T β P ω) (lvK (kel (Tp hT P) hβ) ω v) y =
      cpl (Λ.folds T β P) (lvK (multi T β P hT hβ) ω v) y := by
  have e1 : (multi T β P hT hβ).dz y.1.1 =
      (rdir T P y.1.1 : ℂ) * (kel (Tp hT P) hβ).dz y.1.1 := (rdir_kdz hT h1).symm
  have e2 : (multi T β P hT hβ).dz y.2.1 =
      (rdir T P y.2.1 : ℂ) * (kel (Tp hT P) hβ).dz y.2.1 := (rdir_kdz hT h2).symm
  have e3 : level (multi T β P hT hβ) (y.1.1, y.2.1) ω =
      exp (-(I * (ω * dt T β P y.1.1 : ℝ))) * exp (I * (ω * dt T β P y.2.1 : ℝ)) *
        level (kel (Tp hT P) hβ) (y.1.1, y.2.1) ω := by
    have z1 : (multi T β P hT hβ).z y.1.1 = (kel (Tp hT P) hβ).z y.1.1 + (dt T β P y.1.1 : ℂ) :=
      mz_split _
    have z2 : (multi T β P hT hβ).z y.2.1 = (kel (Tp hT P) hβ).z y.2.1 + (dt T β P y.2.1 : ℂ) :=
      mz_split _
    rw [level, level, z1, z2, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have e4 : conj (exp (-(I * (ω * dt T β P y.2.1 : ℝ)))) = exp (I * (ω * dt T β P y.2.1 : ℝ)) := by
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  simp only [cpl, lvK, fcpl, map_mul, Complex.conj_ofReal, e1, e2, e3, e4]
  ring

/-- The continuous couplings that approximate `fcpl`. -/
def fcplN (Λ : CouplingDrive m) (T : ℝ) (P : ℕ) (ω : ℝ) (n : ℕ) : CouplingDrive m where
  l α x := Λ.l α (mz T 0 P x).re * (sgnN T P n x : ℂ) *
    exp (-(I * (ω * ((mz T 0 P x).re - x) : ℝ)))
  l0 := Λ.l0
  cont α := by
    have h := Complex.continuous_re.comp (mz_cont T 0 P)
    have h1 : Continuous fun x : ℝ => ω * ((mz T 0 P x).re - x) :=
      continuous_const.mul (h.sub continuous_id)
    exact (((Λ.cont α).comp h).mul (Complex.continuous_ofReal.comp (continuous_sgnN n))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp h1)).neg)
  le α x := by
    have h : ‖exp (-(I * (ω * ((mz T 0 P x).re - x) : ℝ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (Λ.le _ _) (abs_sgnN_le n x) (abs_nonneg _) zero_le_one).trans
      (mul_one 1).le
  le0 := Λ.le0

lemma mz_re_beta (t : ℝ) : (mz T 0 P t).re = (mz T β P t).re := by rw [mz_re, mz_re]

lemma fcplN_tendsto (hT : 0 < T) (Λ : CouplingDrive m) (ω : ℝ) {s : ℝ} (h0 : 0 < s)
    (hg : ∀ k : ℕ, s ≠ k * T) (α : Fin m) :
    Tendsto (fun n => (fcplN Λ T P ω n).along ((P + 1) * T) β α s) atTop
      (𝓝 (fcpl Λ T β P ω α s)) := by
  have hT' := Tp hT P
  by_cases h : s < 2 * ((P + 1) * T)
  · set x := (kz ((P + 1) * T) β s).re with hx
    have hne : s ≠ (P + 1) * T := by have := hg (P + 1); push_cast at this; exact this
    have hxs : (s < (P + 1) * T ∧ x = s) ∨ ((P + 1) * T < s ∧ x = 2 * ((P + 1) * T) - s) := by
      rw [hx, kz_re]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · left
        refine ⟨h1, ?_⟩
        rw [min_eq_left (by linarith), max_eq_right h0.le]
      · right
        refine ⟨h1, ?_⟩
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hs : Tendsto (fun n => sgnN T P n x) atTop (𝓝 (rdir T P s)) := by
      rw [rdir, ite_eq_left h]
      rcases hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, h2]
        exact sgnN_tendsto hT h0 h hg
      · rw [ite_eq_right (by linarith), h2, ← sgn_symm hT h0 h hg]
        refine sgnN_tendsto hT (by linarith) (by linarith) fun k hk => ?_
        have hk1 : (k : ℝ) < ((2 * (P + 1) : ℕ) : ℝ) := by
          push_cast
          refine lt_of_mul_lt_mul_right ?_ hT.le
          linarith
        have hk2 : k ≤ 2 * (P + 1) := by exact_mod_cast hk1.le
        refine hg (2 * (P + 1) - k) ?_
        rw [Nat.cast_sub hk2]
        push_cast
        linarith
    have e1 : (mz T 0 P x).re = (mz T β P s).re := by rw [mz_re_beta (β := β), hx, mz_re_fold hT]
    have e2 : ∀ n, (fcplN Λ T P ω n).along ((P + 1) * T) β α s =
        Λ.l α (mz T β P s).re * (sgnN T P n x : ℂ) *
          exp (-(I * (ω * dt T β P s : ℝ))) := by
      intro n
      rw [CouplingDrive.along, ite_eq_left ⟨h0, h⟩]
      change Λ.l α (mz T 0 P x).re * (sgnN T P n x : ℂ) *
        exp (-(I * (ω * ((mz T 0 P x).re - x) : ℝ))) = _
      rw [e1]; rfl
    simp only [e2]
    rw [fcpl, CouplingDrive.folds, ite_eq_left ⟨h0, h⟩]
    exact (((Complex.continuous_ofReal.tendsto _).comp hs).const_mul _).mul_const _
  · have hn : ¬ (0 < s ∧ s < 2 * ((P + 1) * T)) := fun h' => h h'.2
    have e2 : ∀ n, (fcplN Λ T P ω n).along ((P + 1) * T) β α s = Λ.l0 α := fun n => by
      rw [CouplingDrive.along, ite_eq_right hn]; rfl
    have e3 : dt T β P s = 0 := by
      rw [dt, ← mz_re_fold hT, kz_re, max_eq_left ((min_le_right _ _).trans (by linarith)),
        mz_re_neg hT le_rfl, sub_zero]
    simp only [e2]
    rw [fcpl, CouplingDrive.folds, ite_eq_right hn, rdir, ite_eq_right h, e3]
    simp

lemma lvK_facts (Cl : Closed) (ω : ℝ) (v : Fin m → ℂ) :
    Integrable (lvK Cl ω v) (nu2 Cl m) := by
  obtain ⟨K', h1, h2⟩ := StatK.level (Cl := Cl) ω v (Kicks.none Cl)
  exact h1.integrable.congr h2

lemma bathKer_eq (Cl : Closed) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    bathKer Cl ω V = ∑ p, lvK Cl (ω p) fun α => V α p := by
  funext y
  rw [Finset.sum_apply, bathKer, Finset.mul_sum]
  rfl

lemma integrable_bathKer (Cl : Closed) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    Integrable (bathKer Cl ω V) (nu2 Cl m) := by
  rw [bathKer_eq]; exact integrable_finsetSum' _ fun p _ => lvK_facts Cl _ _

/-- **The kernel of a discrete bath with driven couplings on several folds** is the kernel of a
    driven bath on the one-fold contour of length `(P + 1) T`. -/
theorem folds_db (Λ : CouplingDrive m) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    DB (Tp hT P) hβ (cpl (Λ.folds T β P) (bathKer (multi T β P hT hβ) ω V)) := by
  have hae : ∀ᵐ s ∂cm (kel (Tp hT P) hβ), 0 < s ∧ ∀ k : ℕ, s ≠ k * T := by
    have h1 : ∀ᵐ s ∂cm (kel (Tp hT P) hβ), ∀ k : ℕ, s ≠ k * T := by
      refine ae_all_iff.mpr fun k => ?_
      rw [cm]
      exact ae_restrict_of_ae (by rw [ae_iff]; simp)
    have h2 : ∀ᵐ s ∂cm (kel (Tp hT P) hβ), 0 < s := by
      rw [cm]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hs.1
    filter_upwards [h1, h2] with s a b using ⟨b, a⟩
  have h1 : ∀ p, Integrable (cpl (fcpl Λ T β P (ω p)) (lvK (kel (Tp hT P) hβ) (ω p)
      fun α => V α p)) (nu2 (kel (Tp hT P) hβ) m) ∧
      DB (Tp hT P) hβ (cpl (fcpl Λ T β P (ω p)) (lvK (kel (Tp hT P) hβ) (ω p) fun α => V α p)) :=
    fun p => DB.couple_lim (hT := Tp hT P) (hβ := hβ) (fcplN Λ T P (ω p))
      (hae.mono fun s hs α => fcplN_tendsto hT Λ (ω p) hs.1 hs.2 α) (lvK_facts _ _ _)
        (StatK.level (ω p) _).db
  refine (DB.sum Finset.univ h1).2.congr ?_
  have h2 : ∀ᵐ x ∂nu1 (kel (Tp hT P) hβ) m, 0 < x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hae.mono fun s hs => hs.1)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,
    Measure.quasiMeasurePreserving_snd.ae h2] with y a b
  rw [Finset.sum_apply, bathKer_eq]
  simp only [cpl, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => level_folds (hT := hT) (hβ := hβ) Λ (ω p) _ a.le b.le

end

end ImpurityComplexity.Hyb
