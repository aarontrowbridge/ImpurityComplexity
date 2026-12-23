import ImpurityComplexity.QuenchSetup
import ImpurityComplexity.BathContour

/-!
# The contour of a quench

`n` channels couple the impurity to the bath, channel `c` through `∑ f c p b_p` and an odd impurity
operator `O c` that may change from step to step. `qgen`: a step generates `-i[H, ·]`. `kb_contour`:
auxiliary modes that reproduce the kernels `∑_p f_c(p) f̄_c'(p) e^{-iω_p s}` up to `η` generate a
kernel bounded by `η` along the contour.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {i : Type*} [Fintype i] [DecidableEq i] {L n : ℕ} {P : Matrix i i ℂ}

/-- A step: impurity Hamiltonian `h`, coupling operators `O c`, bath energies switched on or off,
    duration `t`, then the operator `A` from the left or right. -/
structure QStep (P : Matrix i i ℂ) (n : ℕ) where
  h : Matrix i i ℂ
  O : Fin n → Matrix i i ℂ
  on : Bool
  t : ℝ
  A : Matrix i i ℂ
  left : Bool
  o : Bool
  h_even : HasPar P h false
  O_odd : ∀ c, HasPar P (O c) true
  O_le : ∀ c, ‖O c‖ ≤ 1
  t_nonneg : 0 ≤ t
  A_par : HasPar P A o

/-- The part of the duration in which the bath evolves. -/
def QStep.dur (s : QStep P n) : ℝ := if s.on then s.t else 0

lemma QStep.dur_nonneg (s : QStep P n) : 0 ≤ s.dur := by
  unfold dur; split_ifs
  · exact s.t_nonneg
  · exact le_rfl

section fam
variable {I : Type*} [Fintype I] (G : Fam I n)

/-- The kernel at zero temperature. -/
noncomputable def K0 (c c' : Fin n) (s : ℝ) : ℂ :=
  ∑ j, G.a c j * G.b c' j * Complex.exp (-Complex.I * G.w j * s)

/-- Energies of the modes in a step. -/
noncomputable def z0 (on : Bool) : Lex (I ⊕ I) → ℂ := if on then G.z true else 0

/-- Creation amplitudes of the four couplings. -/
noncomputable def y0 (k : Fin 4) (c : Fin n) : Lex (I ⊕ I) → ℂ := fun q => Sum.elim
  (fun j => match k with | 0 => 0 | 1 => G.b c j | 2 => 0 | 3 => 0)
  (fun j => match k with | 0 => 0 | 1 => 0 | 2 => -conj (G.b c j) | 3 => 0) (ofLex q)

lemma pair0 (t : Bool) (c c' : Fin n) (σ : ℂ) (s : ℝ) (k : Fin 4) :
    ∑ q, G.fv t c σ s 0 q * y0 G k c' q = match t, k with
      | true, 0 => 0
      | true, 1 => σ * K0 G c c' s
      | true, 2 => 0
      | true, 3 => 0
      | false, 0 => 0
      | false, 1 => 0
      | false, 2 => -(σ * conj (K0 G c c' s))
      | false, 3 => 0 := by
  have hs : ∀ h : Lex (I ⊕ I) → ℂ, ∑ q, h q = ∑ j, h (toLex (.inl j)) + ∑ j, h (toLex (.inr j)) :=
    fun h => Fintype.sum_sum_type (fun q : I ⊕ I => h (toLex q))
  rw [hs]
  cases t <;> fin_cases k <;> simp [Fam.fv, y0, K0]
  all_goals
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Kernels that differ by at most `η` up to time `T`. -/
def Close0 {I' : Type*} [Fintype I'] (G : Fam I n) (G' : Fam I' n) (T η : ℝ) : Prop :=
  ∀ c c' s, 0 ≤ s → s ≤ T → ‖K0 G' c c' s - K0 G c c' s‖ ≤ η

lemma pair0_close {I' : Type*} [Fintype I'] {G : Fam I n} {G' : Fam I' n} {T η : ℝ}
    (h : Close0 G G' T η) (hη : 0 ≤ η) (t : Bool) (c c' : Fin n) {σ : ℂ} (hσ : ‖σ‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (k : Fin 4) :
    ‖-(∑ q, G.fv t c σ s 0 q * y0 G k c' q) + ∑ q, G'.fv t c σ s 0 q * y0 G' k c' q‖ ≤ η := by
  rw [pair0, pair0]
  have h1 := h c c' s hs hsT
  cases t <;> fin_cases k <;> simp only [] <;> try simpa using hη
  · show ‖- -(σ * conj (K0 G c c' s)) + -(σ * conj (K0 G' c c' s))‖ ≤ η
    have : - -(σ * conj (K0 G c c' s)) + -(σ * conj (K0 G' c c' s)) =
      -(σ * conj (K0 G' c c' s - K0 G c c' s)) := by rw [map_sub]; ring
    rw [this, norm_neg, norm_mul, hσ, one_mul, Complex.norm_conj]; exact h1
  · show ‖-(σ * K0 G c c' s) + σ * K0 G' c c' s‖ ≤ η
    have : -(σ * K0 G c c' s) + σ * K0 G' c c' s = σ * (K0 G' c c' s - K0 G c c' s) := by ring
    rw [this, norm_mul, hσ, one_mul]; exact h1

lemma fv_flow0 (on t : Bool) (c : Fin n) (σ : ℂ) (s u : ℝ) :
    (fun k => G.fv t c σ s 0 k * Complex.exp (u * z0 G on k)) =
      G.fv t c σ (s + if on then u else 0) 0 := by
  cases on
  · funext k; simp [z0]
  · have := G.fv_flow true t c σ s 0 u
    simpa [z0] using this

end fam

variable (hP : Par P) (σ₀ : Matrix i i ℂ) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J n)

/-- The physical modes. -/
def qFam : Fam (Fin L) n := ⟨fun p => e p, f, fun c p => conj (f c p)⟩

/-- The impurity operator of a coupling: `O†` with `b`, `O` with `b†`. -/
def opk (O : Fin n → Matrix i i ℂ) (q : Fin 4 × Fin n) : Matrix i i ℂ :=
  if dag q.1 then (O q.2)ᴴ else O q.2

include hP in
lemma opk_odd (s : QStep P n) (q : Fin 4 × Fin n) : HasPar P (opk s.O q) true := by
  unfold opk; split_ifs
  · exact (s.O_odd _).H hP
  · exact s.O_odd _

lemma opk_le (s : QStep P n) (q : Fin 4 × Fin n) : ‖opk s.O q‖ ≤ 1 := by
  unfold opk; split_ifs
  · rw [l2_opNorm_conjTranspose]; exact s.O_le _
  · exact s.O_le _

/-- The impurity part of the generator on the full system. -/
lemma lgen_Aop (h : Matrix i i ℂ) : lgen true (ext (Fin L) h) =
    (-Complex.I) • Aop P L h true false + Complex.I • Aop P L h false false := by
  simp [lgen, Aop, eop, sub_eq_add_neg]
lemma lgen_ao (h : Matrix i i ℂ) : lgen true h =
    (-Complex.I) • ao P h true false + Complex.I • ao P h false false := by
  simp [lgen, ao, eop, sub_eq_add_neg]

lemma sg_false_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (x : E) : sg false • x = x := by
  simp [sg]

/-- A segment of the contour. -/
noncomputable def qpiece (s : QStep P n) : Piece' (qsetup hP L σ₀) (Lex (J ⊕ J)) where
  L := lgen true (ext (Fin L) s.h)
  l := lgen true s.h
  z := z0 (qFam e f) s.on
  z' := z0 G' s.on
  C := 4 * n
  D c := co true (dec c).1 • Aop P L (opk s.O (dec c)) (lft (dec c).1) true
  d c := co true (dec c).1 • ao P (opk s.O (dec c)) (lft (dec c).1) true
  x c := (qFam e f).fv (Fam.ty (dec c).1) (dec c).2 1 0 0
  y c := y0 (qFam e f) (dec c).1 (dec c).2
  x' c := G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0
  y' c := y0 G' (dec c).1 (dec c).2
  t := s.t
  X := Aop P L s.A s.left s.o
  e := ao P s.A s.left s.o
  σ := sg s.o
  t_nonneg := s.t_nonneg
  σ_sq := sg_sq _
  L_J := by
    show _ * Jq i L = Jq i L * _
    rw [lgen_Aop (P := P), lgen_ao (P := P), Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Aop_J hP, Aop_J hP]
  D_J c := by
    show _ * Jq i L = Jq i L * _
    rw [Matrix.smul_mul, Matrix.mul_smul, Aop_J hP]
  X_J := Aop_J hP _ _ _
  F_L k := by
    rw [lgen_Aop (P := P), mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, F_Aop hP s.h_even, F_Aop hP s.h_even, sg_false_smul, sg_false_smul]
  L_Fd k := by
    rw [lgen_Aop (P := P), mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, Aop_Fd hP s.h_even, Aop_Fd hP s.h_even, sg_false_smul, sg_false_smul]
  Q_L := by
    rw [lgen_Aop (P := P), mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, Q_Aop hP s.h_even, Q_Aop hP s.h_even, sg_false_smul, sg_false_smul]
  F_D c k := by
    rw [mul_smul_comm, F_Aop hP (opk_odd hP s _), smul_mul_assoc]; simp [sg]
  D_Fd c k := by
    rw [smul_mul_assoc, Aop_Fd hP (opk_odd hP s _), mul_smul_comm]; simp [sg]
  Q_D c := by
    rw [mul_smul_comm, Q_Aop hP (opk_odd hP s _), smul_mul_assoc]; simp [sg]
  F_X k := F_Aop hP s.A_par _ k _
  X_Fd k := Aop_Fd hP s.A_par _ k _
  Q_X := Q_Aop hP s.A_par _ _
  q_l := by
    rw [lgen_ao (P := P), mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, q_ao hP s.h_even, q_ao hP s.h_even, sg_false_smul, sg_false_smul]
  q_d c := by
    rw [mul_smul_comm, q_ao hP (opk_odd hP s _), smul_mul_assoc]; simp [sg]
  q_e := q_ao hP s.A_par _ _
  norm_D c := by
    rw [norm_smul]
    exact (mul_le_mul (norm_co _ _) (norm_Aop hP (opk_le s _) _ _) (norm_nonneg _)
      zero_le_one).trans (one_mul 1).le

/-! ## The generator -/

/-- The bath operator of a channel. -/
noncomputable def bf (P : Matrix i i ℂ) (f : Fin n → Fin L → ℂ) (c : Fin n) :
    Matrix (St i L) (St i L) ℂ := ∑ p, f c p • ef P p

/-- Energy of the bath. -/
noncomputable def Hq (P : Matrix i i ℂ) (e : Fin L → ℝ) : Matrix (St i L) (St i L) ℂ :=
  ∑ p, (e p : ℂ) • ((ef P p)ᴴ * ef P p)

/-- The Hamiltonian of a step. -/
noncomputable def HS (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (s : QStep P n) :
    Matrix (St i L) (St i L) ℂ :=
  ext (Fin L) s.h + ∑ c, ((ext (Fin L) (s.O c))ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) (s.O c)) +
    if s.on then Hq P e else 0

lemma bfH (c : Fin n) : (bf P f c)ᴴ = ∑ p, conj (f c p) • (ef P p)ᴴ := by
  rw [bf, conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ => conjTranspose_smul _ _

/-- The bath operator of a coupling, from the left or the right. -/
noncomputable def bopq (P : Matrix i i ℂ) (f : Fin n → Fin L → ℂ) (k : Fin 4) (c : Fin n) :
    Matrix (St i L × St i L) (St i L × St i L) ℂ :=
  match k with
  | 0 => sl (bf P f c)
  | 1 => sl (bf P f c)ᴴ
  | 2 => tw (TP P L) (bf P f c)
  | 3 => tw (TP P L) (bf P f c)ᴴ

lemma tw_smul' {n : Type*} [Fintype n] [DecidableEq n] (P X : Matrix n n ℂ) (a : ℂ) :
    tw P (a • X) = a • tw P X := by
  rw [tw, sr_smul, mul_smul_comm]; rfl
lemma tw_sum' {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} (s : Finset ι) (P : Matrix n n ℂ)
    (X : ι → Matrix n n ℂ) : tw P (∑ i ∈ s, X i) = ∑ i ∈ s, tw P (X i) := by
  rw [tw, sr_sum, Finset.mul_sum]; rfl

lemma plin_q (k : Fin 4) (c : Fin n) :
    plin (qsetup hP L σ₀) ((qFam e f).fv (Fam.ty k) c 1 0 0) (y0 (qFam e f) k c) =
      bopq P f k c := by
  have hF : ∀ p, (qsetup hP L σ₀).F (toLex (.inl p)) = sl (ef P p) := fun p =>
    (sl_cmb (P := TP P L) _).symm
  have hG : ∀ p, (qsetup hP L σ₀).F (toLex (.inr p)) = tw (TP P L) (ef P p)ᴴ := fun p =>
    (tw_cmb _).symm
  have hFd : ∀ p, (qsetup hP L σ₀).Fd (toLex (.inl p)) =
      sl (ef P p)ᴴ - tw (TP P L) (ef P p)ᴴ := fun p => by
    show cmb _ _ _ _ = _; rw [cmb]; module
  have hGd : ∀ p, (qsetup hP L σ₀).Fd (toLex (.inr p)) = sl (ef P p) - tw (TP P L) (ef P p) :=
    fun p => by show cmb _ _ _ _ = _; rw [cmb]; module
  simp only [plin, sum_two, hF, hG, hFd, hGd]
  fin_cases k
  · show _ = sl (bf P f c)
    simp [bf, sl_sum, sl_smul, Fam.fv, y0, Fam.ty, qFam]
  · show _ = sl (bf P f c)ᴴ
    rw [bfH]
    simp only [sl_sum, sl_smul, Fam.fv, y0, Fam.ty, qFam, ofLex_toLex, Sum.elim_inl, Sum.elim_inr]
    simp [smul_sub]
  · show _ = tw _ (bf P f c)
    simp only [bf, tw_sum', tw_smul', Fam.fv, y0, Fam.ty, qFam, ofLex_toLex, Sum.elim_inl,
      Sum.elim_inr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [smul_sub]
  · show _ = tw _ (bf P f c)ᴴ
    rw [bfH]
    simp [tw_sum', tw_smul', Fam.fv, y0, Fam.ty, qFam]

lemma pfree_q (on : Bool) : pfree (qsetup hP L σ₀) (z0 (qFam e f) on) =
    (-Complex.I) • (sl (if on then Hq P e else 0) - sr (if on then Hq P e else 0)) := by
  cases on
  · simp [z0, pfree, sl_zero, sr_zero]
  simp only [ite_true]
  have hT := TP_isParity (L := L) hP
  have key : ∀ p, sl ((ef P p)ᴴ * ef P p) - sr ((ef P p)ᴴ * ef P p) =
      cmb (TP P L) 1 (-1) (ef P p)ᴴ * cmb (TP P L) 1 0 (ef P p) -
        cmb (TP P L) 1 (-1) (ef P p) * cmb (TP P L) 0 1 (ef P p)ᴴ := by
    intro p
    have h1 := tw_tw hT (TP_ef hP p) (ef P p)ᴴ
    have h2 := sl_tw hT (TP_ef hP p) (Y := (ef P p)ᴴ)
    have h3 : sr ((ef P p)ᴴ * ef P p) = -(tw (TP P L) (ef P p) * tw (TP P L) (ef P p)ᴴ) := by
      rw [h1, neg_neg]
    rw [h3, ← sl_mul]
    simp only [cmb, one_smul, zero_smul, add_zero, zero_add, neg_smul, add_mul, neg_mul, h2]
    abel
  rw [Hq, sl_sum, sr_sum, ← Finset.sum_sub_distrib, pfree, sum_two, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sl_smul, sr_smul, ← smul_sub, key]
  show (-Complex.I * (e p : ℂ)) • (cmb _ _ _ _ * cmb _ _ _ _) +
    conj (-Complex.I * (e p : ℂ)) • (cmb _ _ _ _ * cmb _ _ _ _) = _
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  module

lemma bf_odd {A : Matrix i i ℂ} (hA : HasPar P A true) (c : Fin n) :
    bf P f c * ext (Fin L) A = -(ext (Fin L) A * bf P f c) := by
  rw [bf, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, b_ext hA, mul_smul_comm, ← smul_neg]; simp [sg]

lemma bfH_odd (hP : Par P) {A : Matrix i i ℂ} (hA : HasPar P A true) (c : Fin n) :
    (bf P f c)ᴴ * ext (Fin L) A = -(ext (Fin L) A * (bf P f c)ᴴ) := by
  rw [bfH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_mul_assoc, bH_ext hP hA, mul_smul_comm, ← smul_neg]; simp [sg]

lemma TP_odd {A : Matrix i i ℂ} (hA : HasPar P A true) :
    TP P L * ext (Fin L) A = -(ext (Fin L) A * TP P L) := by
  rw [TP_ext hA]; simp [sg]

include hP in
/-- One channel from the left and from the right. -/
lemma channel (s : QStep P n) (c : Fin n) (A : Matrix i i ℂ) (hA : A = s.O c) :
    sl ((ext (Fin L) A)ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) A) =
      Aop P L Aᴴ true true * bopq P f 0 c - Aop P L A true true * bopq P f 1 c ∧
    sr ((ext (Fin L) A)ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) A) =
      Aop P L Aᴴ false true * bopq P f 2 c - Aop P L A false true * bopq P f 3 c := by
  subst hA
  have o1 := s.O_odd c
  have o2 := o1.H hP
  have hT := TP_isParity (L := L) hP
  constructor
  · rw [bfH_odd f hP o1, sl_add, sl_neg, ← sl_mul, ← sl_mul, ext_H, ← sub_eq_add_neg]; rfl
  · have h1 := tw_tw hT (TP_odd (L := L) o2) (bf P f c)
    have h2 := tw_tw hT (TP_odd (L := L) o1) (bf P f c)ᴴ
    have e1 : Aop P L (s.O c)ᴴ false true * bopq P f 2 c = -sr (bf P f c * ext (Fin L) (s.O c)ᴴ) := h1
    have e2 : Aop P L (s.O c) false true * bopq P f 3 c = -sr ((bf P f c)ᴴ * ext (Fin L) (s.O c)) := h2
    rw [e1, e2, bf_odd f o2, sr_neg, neg_neg, sr_add, ext_H, sub_neg_eq_add]

/-- **A step generates `-i[H, ·]`.** -/
theorem qgen (s : QStep P n) : pgen (qpiece hP σ₀ e f G' s) =
    (-Complex.I) • (sl (HS e f s) - sr (HS e f s)) := by
  have h1 : ∑ c, (qpiece hP σ₀ e f G' s).D c * plin (qsetup hP L σ₀) ((qpiece hP σ₀ e f G' s).x c)
      ((qpiece hP σ₀ e f G' s).y c) = ∑ c : Fin (4 * n), co true (dec c).1 •
        (Aop P L (opk s.O (dec c)) (lft (dec c).1) true * bopq P f (dec c).1 (dec c).2) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    show (co true (dec c).1 • Aop P L _ _ true) * plin _ ((qFam e f).fv _ _ 1 0 0) (y0 (qFam e f) _ _) = _
    rw [plin_q, smul_mul_assoc]
  have h2 := sum_dec fun q : Fin 4 × Fin n =>
    co true q.1 • (Aop P L (opk s.O q) (lft q.1) true * bopq P f q.1 q.2)
  rw [pgen, h1, h2]
  show lgen true (ext (Fin L) s.h) + pfree _ (z0 (qFam e f) s.on) + _ = _
  rw [pfree_q, HS, sl_add, sl_add, sr_add, sr_add, sl_sum, sr_sum,
    Finset.sum_congr rfl fun c _ => (channel hP f s c _ rfl).1,
    Finset.sum_congr rfl fun c _ => (channel hP f s c _ rfl).2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have h3 : ∀ (k : Fin 4) (O : Fin n → Matrix i i ℂ), ∑ c, co true k • (Aop P L (O c) (lft k) true *
      bopq P f k c) = co true k • ∑ c, Aop P L (O c) (lft k) true * bopq P f k c := fun k O =>
    Finset.smul_sum.symm
  have h4 := h3 0 fun c => (s.O c)ᴴ
  have h5 := h3 1 fun c => s.O c
  have h6 := h3 2 fun c => (s.O c)ᴴ
  have h7 := h3 3 fun c => s.O c
  have h8 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h4 h5) h6) h7
  refine (congrArg (fun X => lgen true (ext (Fin L) s.h) + (-Complex.I) •
    (sl (if s.on then Hq P e else 0) - sr (if s.on then Hq P e else 0)) + X) h8).trans ?_
  show (-Complex.I) • (sl (ext (Fin L) s.h) - sr (ext (Fin L) s.h)) + _ +
    ((-Complex.I) • ∑ c, Aop P L (s.O c)ᴴ true true * bopq P f 0 c +
      Complex.I • ∑ c, Aop P L (s.O c) true true * bopq P f 1 c +
      Complex.I • ∑ c, Aop P L (s.O c)ᴴ false true * bopq P f 2 c +
      (-Complex.I) • ∑ c, Aop P L (s.O c) false true * bopq P f 3 c) = _
  generalize ∑ c, Aop P L (s.O c)ᴴ true true * bopq P f 0 c = a0,
    ∑ c, Aop P L (s.O c) true true * bopq P f 1 c = a1,
    ∑ c, Aop P L (s.O c)ᴴ false true * bopq P f 2 c = a2,
    ∑ c, Aop P L (s.O c) false true * bopq P f 3 c = a3, sl (ext (Fin L) s.h) = b0, sr (ext (Fin L) s.h) = b1,
    sl (if s.on then Hq P e else 0) = b2, sr (if s.on then Hq P e else 0) = b3
  module

/-! ## The kernel along the contour -/

/-- An evolved vector on the physical copy and the auxiliary modes. -/
noncomputable def vq (t : Bool) (c : Fin n) (σ : ℂ) (s : ℝ) : All (Two L) (Lex (J ⊕ J)) → ℂ :=
  el ((qFam e f).fv t c σ s 0) (G'.fv t c σ s 0)

lemma flow_vq (p : QStep P n) (t : Bool) (c : Fin n) (σ : ℂ) (s u : ℝ) :
    flow (segA (qpiece hP σ₀ e f G' p)) (vq e f G' t c σ s) u =
      vq e f G' t c σ (s + if p.on then u else 0) := by
  have h1 := fv_flow0 (qFam e f) p.on t c σ s u
  have h2 := fv_flow0 G' p.on t c σ s u
  funext k
  rcases h : ofLex k with j | j
  · have := congrFun h1 j
    have e1 : flow (segA (qpiece hP σ₀ e f G' p)) (vq e f G' t c σ s) u k =
      (qFam e f).fv t c σ s 0 j * Complex.exp (u * z0 (qFam e f) p.on j) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e1]; refine this.trans ?_
    simp [vq, el, h]
  · have := congrFun h2 j
    have e1 : flow (segA (qpiece hP σ₀ e f G' p)) (vq e f G' t c σ s) u k =
      G'.fv t c σ s 0 j * Complex.exp (u * z0 G' p.on j) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e1]; refine this.trans ?_
    simp [vq, el, h]

lemma smul_vq (t : Bool) (c : Fin n) (σ' σ : ℂ) (s : ℝ) :
    σ' • vq e f G' t c σ s = vq e f G' t c (σ' * σ) s := by
  funext k
  rcases h : ofLex k with j | j
  · have := congrFun ((qFam e f).fv_smul t c σ' σ s 0) j
    simpa [vq, el, h] using this
  · have := congrFun (G'.fv_smul t c σ' σ s 0) j
    simpa [vq, el, h] using this

variable {T η : ℝ} (hc : Close0 (qFam e f) G' T η) (hη : 0 ≤ η)
include hc hη

lemma pair_vq (p : QStep P n) (t : Bool) (c : Fin n) {σ : ℂ} (hσ : ‖σ‖ = 1) {s : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (c' : Fin (segA (qpiece hP σ₀ e f G' p)).C) :
    ‖pair (vq e f G' t c σ s) ((segA (qpiece hP σ₀ e f G' p)).β c')‖ ≤ η := by
  have h := pair0_close hc hη t c (dec c').2 hσ hs hsT (dec c').1
  convert h using 2
  rw [pair, sum_all, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show (qFam e f).fv t c σ s 0 j * -(y0 (qFam e f) _ _ j) = _
  rw [mul_neg]

omit hc hη in
lemma if_le (p : QStep P n) {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ p.t) :
    0 ≤ (if p.on then u else 0) ∧ (if p.on then u else 0) ≤ p.dur := by
  unfold QStep.dur; split_ifs
  · exact ⟨hu, hut⟩
  · exact ⟨le_rfl, le_rfl⟩

omit hc hη in
lemma dur_sum_nonneg (l : List (QStep P n)) : 0 ≤ (l.map QStep.dur).sum := List.sum_nonneg (by
  intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.dur_nonneg)

lemma into_q (l : List (QStep P n)) : ∀ (t : Bool) (c : Fin n) (σ : ℂ) (s : ℝ), ‖σ‖ = 1 → 0 ≤ s →
    s + (l.map QStep.dur).sum ≤ T →
    Into η (vq e f G' t c σ s) ((l.map (qpiece hP σ₀ e f G')).map segA) := by
  induction l with
  | nil => intro t c σ s _ _ _; trivial
  | cons p l ih =>
    intro t c σ s hσ hs hT
    rw [List.map_cons, List.sum_cons] at hT
    have hl := dur_sum_nonneg l
    have hσ' : ‖(segA (qpiece hP σ₀ e f G' p)).σ * σ‖ = 1 := by
      rw [norm_mul, hσ, mul_one]; exact norm_sg _
    refine ⟨fun c' u hu => ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := if_le p hu.1 hu.2
      rw [smul_vq, flow_vq]
      exact pair_vq hP σ₀ e f G' hc hη _ t c hσ' (add_nonneg hs a1) (by linarith) c'
    · rw [smul_vq, flow_vq]
      refine ih t c _ _ hσ' (add_nonneg hs (if_le p p.t_nonneg le_rfl).1) ?_
      show s + p.dur + _ ≤ T
      linarith

omit hc hη in
lemma flow_start_q (p : QStep P n) (c : Fin (segA (qpiece hP σ₀ e f G' p)).C) (u : ℝ) :
    flow (segA (qpiece hP σ₀ e f G' p)) ((segA (qpiece hP σ₀ e f G' p)).α c) u =
      vq e f G' (Fam.ty (dec c).1) (dec c).2 1 (if p.on then u else 0) := by
  have := flow_vq hP σ₀ e f G' p (Fam.ty (dec c).1) (dec c).2 1 0 u
  refine Eq.trans this ?_
  rw [zero_add]

/-- **The added modes generate a small kernel.** -/
theorem kb_q (l : List (QStep P n)) (hT : (l.map QStep.dur).sum ≤ T) :
    KB η ((l.map (qpiece hP σ₀ e f G')).map segA) := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hT
    have hl := dur_sum_nonneg l
    refine ⟨fun c u hu => ?_, ih (by linarith [p.dur_nonneg])⟩
    obtain ⟨a1, a2⟩ := if_le p hu.1 hu.2
    refine ⟨fun c' => ?_, ?_⟩
    · rw [flow_start_q]
      exact pair_vq hP σ₀ e f G' hc hη _ _ _ (by simp) a1 (by linarith) c'
    · rw [flow_start_q]
      exact into_q hP σ₀ e f G' hc hη l _ _ _ _ (by simp) a1 (by linarith)

omit hc hη in
/-- The length of the contour. -/
lemma Wt_q (l : List (QStep P n)) : Wt ((l.map (qpiece hP σ₀ e f G')).map segA) =
    4 * n * (l.map QStep.t).sum := by
  have h4 : ((4 * n : ℕ) : ℝ) = 4 * n := by push_cast; ring
  induction l with
  | nil => show (0 : ℝ) = 4 * n * 0; ring
  | cons p l ih =>
    show ((4 * n : ℕ) : ℝ) * p.t + Wt ((l.map (qpiece hP σ₀ e f G')).map segA) = _
    rw [ih, h4, List.map_cons, List.sum_cons]; ring

end ImpurityComplexity.Quench
