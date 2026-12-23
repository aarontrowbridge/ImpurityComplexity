import ImpurityComplexity.DMFTRuntimeKernel
import ImpurityComplexity.DMFTFullDrive

/-!
# Two operators at arbitrary points of the contour

For two points `t' ≤ t` of the one-fold contour, `legsF` and `legsI` are the steps on the fold and
the pieces of the imaginary leg between them, in one of six arrangements `Arr`. `legs_value`: the
correlator with these pieces is `Tr (e^{-βH} X(z) Y(z')) / Z`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Hyb
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ}

/-- Arrangements of two points `t' ≤ t`: both on the forward branch; `t` on the backward branch, at
    a later (`bf`) or earlier (`fb`) physical time than `t'` on the forward branch; both on the
    backward branch; `t` on the imaginary leg; both on the imaginary leg. -/
inductive Arr | ff | bf | fb | bb | ir | ii

/-- The points of an arrangement. -/
def Arr.Ok (T β : ℝ) : Arr → ℝ → ℝ → Prop
  | .ff, t, t' => 0 ≤ t' ∧ t' ≤ t ∧ t ≤ T
  | .bf, t, t' => 0 ≤ t' ∧ t' ≤ 2 * T - t ∧ T ≤ t ∧ t ≤ 2 * T
  | .fb, t, t' => 2 * T - t ≤ t' ∧ t' ≤ T ∧ T ≤ t ∧ t ≤ 2 * T
  | .bb, t, t' => T ≤ t' ∧ t' ≤ t ∧ t ≤ 2 * T
  | .ir, t, t' => 0 ≤ t' ∧ t' ≤ 2 * T ∧ 2 * T ≤ t ∧ t ≤ 2 * T + β
  | .ii, t, t' => 2 * T ≤ t' ∧ t' ≤ t ∧ t ≤ 2 * T + β

/-- Every pair of points has an arrangement. -/
lemma Arr.exists_ok {T β t t' : ℝ} (h0 : 0 ≤ t') (h1 : t' ≤ t) (h2 : t ≤ 2 * T + β) :
    ∃ a : Arr, a.Ok T β t t' := by
  rcases le_total t T with h | h
  · exact ⟨.ff, h0, h1, h⟩
  rcases le_total t (2 * T) with h' | h'
  · rcases le_total t' T with h3 | h3
    · rcases le_total t' (2 * T - t) with h4 | h4
      · exact ⟨.bf, h0, h4, h, h'⟩
      · exact ⟨.fb, h4, h3, h, h'⟩
    · exact ⟨.bb, h3, h1, h'⟩
  · rcases le_total t' (2 * T) with h3 | h3
    · exact ⟨.ir, h0, h3, h', h2⟩
    · exact ⟨.ii, h3, h1, h2⟩

variable (h : IOp m) (H : pp m * h = h * pp m)

/-- A step of duration `s` with the constant Hamiltonian `h`, then an odd operator. -/
def mkF (s : ℝ) (A : IOp m) (hA : pp m * A = sg true • (A * pp m)) (left : Bool) : FStep m 0 where
  h := h
  lam := fun _ => 1
  t := max 0 s
  A := A
  left := left
  o := true
  h_even := H
  lam_le := by simp
  t_nonneg := le_max_left _ _
  A_par := hA
  fold := 0

/-- A piece of the imaginary leg, then an operator. -/
def mkI (s : ℝ) (A : IOp m) (o : Bool) (hA : pp m * A = sg o • (A * pp m)) : ILeg m :=
  ⟨max 0 s, A, o, le_max_left _ _, hA⟩

lemma one_par : pp m * (1 : IOp m) = sg false • (1 * pp m) := by simp [sg]

variable (T β : ℝ) (X Y : IOp m) (hX : pp m * X = sg true • (X * pp m))
  (hY : pp m * Y = sg true • (Y * pp m))

/-- The steps on the fold, latest physical time first. -/
noncomputable def legsF (a : Arr) (t t' : ℝ) : List (FStep m 0) :=
  match a with
  | .ff => [mkF h H (t - t') X hX true, mkF h H t' Y hY true]
  | .bf => [mkF h H (2 * T - t - t') X hX false, mkF h H t' Y hY true]
  | .fb => [mkF h H (t' - (2 * T - t)) Y hY true, mkF h H (2 * T - t) X hX false]
  | .bb => [mkF h H (t - t') Y hY false, mkF h H (2 * T - t) X hX false]
  | .ir => [mkF h H (kz T β t').re Y hY true]
  | .ii => []

/-- The pieces of the imaginary leg. -/
noncomputable def legsI (a : Arr) (t t' : ℝ) : List (ILeg m) :=
  match a with
  | .ir => [mkI (β - (t - 2 * T)) 1 false one_par, mkI (t - 2 * T) X true hX]
  | .ii => [mkI (β - (t - 2 * T)) 1 false one_par, mkI (t - t') X true hX,
      mkI (t' - 2 * T) Y true hY]
  | _ => [mkI β 1 false one_par]

variable (D : DiscreteModel m L)

lemma uf_heat (s : ℝ) (hs : 0 ≤ s) (A : IOp m) (hA : pp m * A = sg true • (A * pp m))
    (left : Bool) : uf D (mkF h H s A hA left).toStep =
      heat (HW D h fun _ => 1) (Complex.I * s) := by
  show exp ((-(Complex.I * ((max 0 s : ℝ) : ℂ))) • HW D h fun _ => 1) = _
  rw [max_eq_right hs, heat, smul_neg, neg_smul]

lemma ub_heat (s : ℝ) (hs : 0 ≤ s) (A : IOp m) (hA : pp m * A = sg true • (A * pp m))
    (left : Bool) : ub D (mkF h H s A hA left).toStep =
      heat (HW D h fun _ => 1) (-(Complex.I * s)) := by
  show exp ((Complex.I * ((max 0 s : ℝ) : ℂ)) • HW D h fun _ => 1) = _
  rw [max_eq_right hs, heat, smul_neg, neg_smul, neg_neg]

lemma imp_one' : (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := one_kronecker_one

/-- Traces of two operators with four factors reduce to a normal form. -/
lemma tr_norm {n : Type*} [Fintype n] [DecidableEq n] (G X Y : Matrix n n ℂ) (a b c d : ℂ) :
    (heat G a * X * heat G b * Y * heat G c * heat G d).trace =
      (heat G (c + d + a) * X * (heat G b * Y)).trace := by
  rw [heat_add, heat_add]
  have : heat G a * X * heat G b * Y * heat G c * heat G d =
      (heat G a * X * heat G b * Y) * (heat G c * heat G d) := by simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The exact value in normal form. -/
lemma target_norm {n : Type*} [Fintype n] [DecidableEq n] (G X Y : Matrix n n ℂ) (z z' : ℂ)
    (β : ℝ) : (heat G β * (heis G z X * heis G z' Y)).trace =
      (heat G (β - Complex.I * (z - z')) * X * (heat G (Complex.I * (z - z')) * Y)).trace := by
  have e1 : heat G β * (heis G z X * heis G z' Y) = heat G (β + -(Complex.I * z)) * X *
      heat G (Complex.I * z + -(Complex.I * z')) * Y * heat G (Complex.I * z') * heat G 0 := by
    simp only [heis, heat_add, heat_zero, Matrix.mul_assoc, Matrix.mul_one]
  rw [e1, tr_norm]
  congr 5
  · ring_nf
  · ring_nf

/-- The word of two steps. -/
lemma cw_two {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (A B : IOp m)
    (hA : pp m * A = sg true • (A * pp m)) (hB : pp m * B = sg true • (B * pp m))
    (lA lB : Bool) : Cw D [mkF h H s A hA lA, mkF h H s' B hB lB] =
      heat (HW D h fun _ => 1) (-(Complex.I * s')) * (if lB = false then imp B else 1) *
        heat (HW D h fun _ => 1) (-(Complex.I * s)) * (if lA = false then imp A else 1) *
      ((if lA = true then imp A else 1) * (heat (HW D h fun _ => 1) (Complex.I * s) *
        ((if lB = true then imp B else 1) * heat (HW D h fun _ => 1) (Complex.I * s')))) := by
  show 1 * (1 * ub D (mkF h H s' B hB lB).toStep *
      (if (0 : Fin 1) = 0 ∧ lB = false then imp B else 1) *
      ub D (mkF h H s A hA lA).toStep * (if (0 : Fin 1) = 0 ∧ lA = false then imp A else 1) *
    ((if (0 : Fin 1) = 0 ∧ lA = true then imp A else 1) * (uf D (mkF h H s A hA lA).toStep *
      ((if (0 : Fin 1) = 0 ∧ lB = true then imp B else 1) *
        (uf D (mkF h H s' B hB lB).toStep * 1))))) = _
  rw [uf_heat h H D s hs, uf_heat h H D s' hs', ub_heat h H D s hs, ub_heat h H D s' hs']
  simp only [true_and, Matrix.one_mul, Matrix.mul_one]

/-- The word of one step. -/
lemma cw_one {s : ℝ} (hs : 0 ≤ s) (A : IOp m) (hA : pp m * A = sg true • (A * pp m)) :
    Cw D [mkF h H s A hA true] = heat (HW D h fun _ => 1) (-(Complex.I * s)) *
      (imp A * heat (HW D h fun _ => 1) (Complex.I * s)) := by
  show 1 * (1 * ub D (mkF h H s A hA true).toStep *
      (if (0 : Fin 1) = 0 ∧ true = false then imp A else 1) *
    ((if (0 : Fin 1) = 0 ∧ true = true then imp A else 1) *
      (uf D (mkF h H s A hA true).toStep * 1))) = _
  rw [uf_heat h H D s hs, ub_heat h H D s hs]
  simp

lemma wleg_idle' (hβ : 0 ≤ β) :
    Wleg D h [mkI β (1 : IOp m) false one_par] = heat (HW D h fun _ => 1) β := by
  show imp 1 * (heat _ (((max 0 β : ℝ)) : ℂ) * 1) = _
  rw [imp_one', Matrix.one_mul, Matrix.mul_one, max_eq_right hβ]

section algebra
variable {n : Type*} [Fintype n] [DecidableEq n] (G X Y : Matrix n n ℂ)

lemma alg_one (p q r w b : ℂ) : (heat G p * 1 * heat G q * 1 *
    (X * (heat G r * (Y * heat G w))) * heat G b).trace =
      (heat G (w + b + (p + q)) * X * (heat G r * Y)).trace := by
  rw [← tr_norm]
  simp only [heat_add, Matrix.mul_assoc, Matrix.one_mul]

lemma alg_two (p q r w b : ℂ) : (heat G p * X * heat G q * 1 *
    (Y * (heat G r * (1 * heat G w))) * heat G b).trace =
      (heat G (r + w + b + p) * X * (heat G q * Y)).trace := by
  rw [← tr_norm]
  simp only [heat_add, Matrix.mul_assoc, Matrix.one_mul]

lemma alg_swap (a b : ℂ) : (heat G a * X * (heat G b * Y)).trace =
    (heat G b * Y * (heat G a * X)).trace := trace_mul_comm _ _

end algebra

lemma kz_leg {T β t : ℝ} (h1 : 2 * T ≤ t) (h2 : t ≤ 2 * T + β) :
    kz T β t = -(Complex.I * ((t - 2 * T : ℝ) : ℂ)) := by
  have e1 : max 0 (min t (2 * T - t)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [kz, e1, max_eq_right (by linarith), min_eq_right (by linarith)]
  simp

lemma congr_form {n : Type*} [Fintype n] [DecidableEq n] (G X Y : Matrix n n ℂ) {a b a' b' : ℂ}
    (ha : a = a') (hb : b = b') :
    (heat G a * X * (heat G b * Y)).trace = (heat G a' * X * (heat G b' * Y)).trace := by
  rw [ha, hb]

/-- The exact trace in normal form. -/
noncomputable def LegT (T β t t' : ℝ) : ℂ :=
  (heat (HW D h fun _ => 1) (β - Complex.I * (kz T β t - kz T β t')) * imp X *
    (heat (HW D h fun _ => 1) (Complex.I * (kz T β t - kz T β t')) * imp Y)).trace

lemma legsI_ff (t t' : ℝ) : legsI T β X Y hX hY .ff t t' = [mkI β 1 false one_par] := rfl
lemma legsI_bf (t t' : ℝ) : legsI T β X Y hX hY .bf t t' = [mkI β 1 false one_par] := rfl
lemma legsI_fb (t t' : ℝ) : legsI T β X Y hX hY .fb t t' = [mkI β 1 false one_par] := rfl
lemma legsI_bb (t t' : ℝ) : legsI T β X Y hX hY .bb t t' = [mkI β 1 false one_par] := rfl

lemma legs_ff {T β : ℝ} (hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .ff t t') :
    (Cw D (legsF h H T β X Y hX hY .ff t t') *
      Wleg D h (legsI T β X Y hX hY .ff t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3⟩ := ha
  rw [kz_fwd hβ (h1.trans h2) h3, kz_fwd hβ h1 (h2.trans h3), legsI_ff, legsF,
    wleg_idle' h β D hβ,
    cw_two h H D (sub_nonneg.mpr h2) h1]
  refine (alg_one _ _ _ _ _ _ _ _).trans ?_
  exact congr_form _ _ _ (by push_cast; ring) (by push_cast; ring)

lemma legs_bf {T β : ℝ} (hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .bf t t') :
    (Cw D (legsF h H T β X Y hX hY .bf t t') *
      Wleg D h (legsI T β X Y hX hY .bf t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have z1 : kz T β t = ((2 * T - t : ℝ) : ℂ) := by
    have := kz_bwd (T := T) hβ (s := 2 * T - t) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  rw [z1, kz_fwd hβ h1 (by linarith), legsI_bf, legsF,
    wleg_idle' h β D hβ,
    cw_two h H D (by linarith) h1]
  refine (congrArg trace ?_).trans
    ((alg_one (HW D h fun _ => 1) (imp X) (imp Y) (-(Complex.I * t'))
    (-(Complex.I * ((2 * T - t - t' : ℝ) : ℂ))) (Complex.I * ((2 * T - t - t' : ℝ) : ℂ))
    (Complex.I * t') β).trans ?_)
  · simp [Matrix.mul_assoc]
  · exact congr_form _ _ _ (by push_cast; ring) (by push_cast; ring)

lemma legs_fb {T β : ℝ} (hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .fb t t') :
    (Cw D (legsF h H T β X Y hX hY .fb t t') *
      Wleg D h (legsI T β X Y hX hY .fb t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have z1 : kz T β t = ((2 * T - t : ℝ) : ℂ) := by
    have := kz_bwd (T := T) hβ (s := 2 * T - t) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  rw [z1, kz_fwd hβ (by linarith) h2, legsI_fb, legsF,
    wleg_idle' h β D hβ,
    cw_two h H D (by linarith) (by linarith)]
  refine (alg_two _ _ _ _ _ _ _ _).trans ?_
  exact congr_form _ _ _ (by push_cast; ring) (by push_cast; ring)

lemma legs_bb {T β : ℝ} (hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .bb t t') :
    (Cw D (legsF h H T β X Y hX hY .bb t t') *
      Wleg D h (legsI T β X Y hX hY .bb t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3⟩ := ha
  have z1 : kz T β t = ((2 * T - t : ℝ) : ℂ) := by
    have := kz_bwd (T := T) hβ (s := 2 * T - t) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  have z2 : kz T β t' = ((2 * T - t' : ℝ) : ℂ) := by
    have := kz_bwd (T := T) hβ (s := 2 * T - t') (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  rw [z1, z2, legsI_bb, legsF,
    wleg_idle' h β D hβ, cw_two h H D (by linarith) (by linarith)]
  refine (congrArg trace ?_).trans
    ((alg_two (HW D h fun _ => 1) (imp X) (imp Y) (-(Complex.I * ((2 * T - t : ℝ) : ℂ)))
    (-(Complex.I * ((t - t' : ℝ) : ℂ))) (Complex.I * ((t - t' : ℝ) : ℂ))
    (Complex.I * ((2 * T - t : ℝ) : ℂ)) β).trans ?_)
  · simp [Matrix.mul_assoc]
  · exact congr_form _ _ _ (by push_cast; ring) (by push_cast; ring)

lemma legs_ir {T β : ℝ} (hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .ir t t') :
    (Cw D (legsF h H T β X Y hX hY .ir t t') *
      Wleg D h (legsI T β X Y hX hY .ir t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have z2 : kz T β t' = ((kz T β t').re : ℂ) := Drive.kz_mid hβ h2
  have h5 : 0 ≤ (kz T β t').re := by rw [kz_re]; exact le_max_left _ _
  obtain ⟨x, hx⟩ : ∃ x, x = (kz T β t').re := ⟨_, rfl⟩
  rw [kz_leg h3 h4, z2, legsI, legsF, ← hx, cw_one h H D (hx ▸ h5), alg_swap]
  have e1 : Wleg D h [mkI (β - (t - 2 * T)) 1 false one_par, mkI (t - 2 * T) X true hX] =
      heat (HW D h fun _ => 1) ((β - (t - 2 * T) : ℝ) : ℂ) *
        (imp X * heat (HW D h fun _ => 1) ((t - 2 * T : ℝ) : ℂ)) := by
    show imp 1 * (heat _ ((max 0 (β - (t - 2 * T)) : ℝ) : ℂ) *
      (imp X * (heat _ ((max 0 (t - 2 * T) : ℝ) : ℂ) * 1))) = _
    rw [imp_one', Matrix.one_mul, Matrix.mul_one, max_eq_right (by linarith),
      max_eq_right (by linarith)]
  rw [e1]
  refine (congrArg trace ?_).trans
    ((tr_norm (HW D h fun _ => 1) (imp Y) (imp X) (-(Complex.I * x))
    (Complex.I * x + ((β - (t - 2 * T) : ℝ) : ℂ)) ((t - 2 * T : ℝ) : ℂ) 0).trans ?_)
  · simp only [heat_add, heat_zero, Matrix.mul_assoc, Matrix.mul_one]
  · exact congr_form _ _ _ (by push_cast; ring_nf; simp only [Complex.I_sq]; ring)
        (by push_cast; ring_nf; simp only [Complex.I_sq]; ring)

lemma legs_ii {T β : ℝ} (_hβ : 0 ≤ β) {t t' : ℝ} (ha : Arr.Ok T β .ii t t') :
    (Cw D (legsF h H T β X Y hX hY .ii t t') *
      Wleg D h (legsI T β X Y hX hY .ii t t')).trace =
      LegT h X Y D T β t t' := by
  rw [LegT]
  obtain ⟨h1, h2, h3⟩ := ha
  rw [kz_leg (h1.trans h2) h3, kz_leg h1 (h2.trans h3), legsI, legsF, Cw_nil,
    Matrix.one_mul]
  have e1 : Wleg D h [mkI (β - (t - 2 * T)) 1 false one_par, mkI (t - t') X true hX,
      mkI (t' - 2 * T) Y true hY] = heat (HW D h fun _ => 1) ((β - (t - 2 * T) : ℝ) : ℂ) *
        (imp X * (heat (HW D h fun _ => 1) ((t - t' : ℝ) : ℂ) *
          (imp Y * heat (HW D h fun _ => 1) ((t' - 2 * T : ℝ) : ℂ)))) := by
    show imp 1 * (heat _ ((max 0 (β - (t - 2 * T)) : ℝ) : ℂ) *
      (imp X * (heat _ ((max 0 (t - t') : ℝ) : ℂ) *
        (imp Y * (heat _ ((max 0 (t' - 2 * T) : ℝ) : ℂ) * 1))))) = _
    rw [imp_one', Matrix.one_mul, Matrix.mul_one, max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
  rw [e1]
  refine (congrArg trace ?_).trans
    ((tr_norm (HW D h fun _ => 1) (imp X) (imp Y) ((β - (t - 2 * T) : ℝ) : ℂ)
    ((t - t' : ℝ) : ℂ) ((t' - 2 * T : ℝ) : ℂ) 0).trans ?_)
  · simp only [heat_zero, Matrix.mul_assoc, Matrix.mul_one]
  · exact congr_form _ _ _ (by push_cast; ring_nf; simp only [Complex.I_sq]; ring)
        (by push_cast; ring_nf; simp only [Complex.I_sq]; ring)

/-- **The correlator of an arrangement** is `Tr (e^{-βH} X(z) Y(z'))/Z`. -/
theorem legs_value {T β : ℝ} (hβ : 0 ≤ β) (a : Arr) {t t' : ℝ} (ha : a.Ok T β t t') :
    corrI D β h (legsI T β X Y hX hY a t t') (legsF h H T β X Y hX hY a t t') =
      thermalAvg (HW D h fun _ => 1) β (heis (HW D h fun _ => 1) (kz T β t) (imp X) *
        heis (HW D h fun _ => 1) (kz T β t') (imp Y)) := by
  rw [corrI, thermalAvg, target_norm]
  refine congrArg (· / _) (Eq.trans ?_ (rfl : LegT h X Y D T β t t' = _))
  cases a with
  | ff => exact legs_ff h H X Y hX hY D hβ ha
  | bf => exact legs_bf h H X Y hX hY D hβ ha
  | fb => exact legs_fb h H X Y hX hY D hβ ha
  | bb => exact legs_bb h H X Y hX hY D hβ ha
  | ir => exact legs_ir h H X Y hX hY D hβ ha
  | ii => exact legs_ii h H X Y hX hY D hβ ha

end ImpurityComplexity.Folds
