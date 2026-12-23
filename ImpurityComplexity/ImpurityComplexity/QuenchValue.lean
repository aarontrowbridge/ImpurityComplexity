import ImpurityComplexity.QuenchContour
import ImpurityComplexity.OneFold

/-!
# The bath of a quench can be exchanged for auxiliary modes

`quench_exchange`: let auxiliary modes reproduce the zero-temperature kernels up to `η` for times up
to `T`. The correlator of impurity and bath, started from `σ ⊗ |vacuum⟩⟨vacuum|`, then equals the one
of the impurity with the auxiliary modes up to `exp(η (4nT)²) - 1`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

section trace
variable {a : Type*} [Fintype a] [DecidableEq a]

/-- `ρ` pairs with contractions to numbers of modulus at most one. -/
def TrOne (ρ : Matrix a a ℂ) : Prop := ∀ X : Matrix a a ℂ, ‖X‖ ≤ 1 → ‖(X * ρ).trace‖ ≤ 1

/-- Density matrices are normalized. -/
lemma trOne_density {ρ : Matrix a a ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) : TrOne ρ := by
  intro X hX
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  replace hB : ρ = Bᴴ * B := hB
  subst hB
  have e : ∀ Y : Matrix a a ℂ, (B * Y * Bᴴ).trace = ∑ j, star (fun k => star (B j k)) ⬝ᵥ
      (Y *ᵥ fun k => star (B j k)) := by
    intro Y
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have hn : ∑ j, ‖(WithLp.toLp 2 fun k => star (B j k) : EuclideanSpace ℂ a)‖ ^ 2 = 1 := by
    have h2 : (B * 1 * Bᴴ).trace = 1 := by rw [Matrix.mul_one, trace_mul_comm]; exact h1
    rw [e] at h2
    have h3 : ((∑ j, ‖(WithLp.toLp 2 fun k => star (B j k) : EuclideanSpace ℂ a)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h2]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mulVec, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.conj_mul', Complex.mul_conj']
    exact_mod_cast h3
  have h4 : (X * (Bᴴ * B)).trace = (B * X * Bᴴ).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [h4, e, ← hn]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  set b : EuclideanSpace ℂ a := WithLp.toLp 2 fun k => star (B j k)
  have h5 : star (fun k => star (B j k)) ⬝ᵥ (X *ᵥ fun k => star (B j k)) =
      inner ℂ b (WithLp.toLp 2 (X *ᵥ b.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h5, sq]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (l2_opNorm_mulVec X b).trans (mul_le_of_le_one_left (norm_nonneg _) hX)

lemma TrOne.sandwich {ρ A B : Matrix a a ℂ} (h : TrOne ρ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    TrOne (A * ρ * B) := by
  intro X hX
  have e : (X * (A * ρ * B)).trace = (B * X * A * ρ).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e]
  refine h _ ((norm_mul_le _ _).trans ?_)
  have h1 : ‖B * X‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul hB hX (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  exact (mul_le_mul h1 hA (norm_nonneg _) zero_le_one).trans (one_mul 1).le

lemma TrOne.trace_le [Nonempty a] {ρ : Matrix a a ℂ} (h : TrOne ρ) : ‖ρ.trace‖ ≤ 1 := by
  simpa using h 1 (by rw [norm_one])

lemma norm_unitary {H : Matrix a a ℂ} (hH : H.IsHermitian) (r : ℝ) :
    ‖exp ((Complex.I * r) • H)‖ ≤ 1 := by
  refine norm_le_one_of_unitary ?_
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  have : star (Complex.I * (r : ℂ)) = -(Complex.I * r) := by simp
  rw [this, ← exp_add_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
  simp

end trace

variable {i : Type*} [Fintype i] [DecidableEq i] {L n : ℕ} {P : Matrix i i ℂ}

/-- The external operator of a step acting on a density matrix. -/
def qact (s : QStep P n) (Y : Matrix (St i L) (St i L) ℂ) : Matrix (St i L) (St i L) ℂ :=
  if s.left then ext (Fin L) s.A * Y
    else if s.o then TP P L * (Y * ext (Fin L) s.A) * TP P L else Y * ext (Fin L) s.A

lemma Aop_vc (A : Matrix i i ℂ) (left o : Bool) (Y : Matrix (St i L) (St i L) ℂ) :
    Aop P L A left o *ᵥ vc Y = vc (if left then ext (Fin L) A * Y
      else if o then TP P L * (Y * ext (Fin L) A) * TP P L else Y * ext (Fin L) A) := by
  unfold Aop eop
  split_ifs
  · exact sl_vc _ _
  · exact tw_vc _ _ _
  · exact sr_vc _ _

/-- The state after the steps `l`, latest first: evolve, then act. -/
noncomputable def qstate (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (l : List (QStep P n))
    (ρ : Matrix (St i L) (St i L) ℂ) : Matrix (St i L) (St i L) ℂ :=
  l.foldr (fun s Y => qact s (exp ((-(Complex.I * s.t)) • HS e f s) * Y *
    exp ((Complex.I * s.t) • HS e f s))) ρ

/-- **The correlator after a quench**, started from `σ ⊗ |vacuum⟩⟨vacuum|`. -/
noncomputable def qcorr (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (σ : Matrix i i ℂ)
    (l : List (QStep P n)) : ℂ := (qstate e f l (σ ⊗ₖ vacB L)).trace

variable (hP : Par P) (σ₀ : Matrix i i ℂ) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J n)

lemma q_evol (s : QStep P n) (t : ℝ) (Y : Matrix (St i L) (St i L) ℂ) :
    exp ((t : ℂ) • pgen (qpiece hP σ₀ e f G' s)) *ᵥ vc Y =
      vc (exp ((-(Complex.I * t)) • HS e f s) * Y * exp ((Complex.I * t) • HS e f s)) := by
  rw [qgen]
  have : (t : ℂ) • (-Complex.I) • (sl (HS e f s) - sr (HS e f s)) =
      sl ((-(Complex.I * t)) • HS e f s) + sr ((Complex.I * t) • HS e f s) := by
    rw [sl_smul, sr_smul]; module
  rw [this, exp_sl_sr_vc]

lemma q_bare (l : List (QStep P n)) :
    ∃ U, bareC ((l.map (qpiece hP σ₀ e f G')).map segA) = ext _ U ∧
      U *ᵥ (qsetup hP L σ₀).c = vc (qstate e f l (σ₀ ⊗ₖ vacB L)) := by
  induction l with
  | nil => exact ⟨1, ext_one.symm, one_mulVec _⟩
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨Aop P L s.A s.left s.o * exp ((s.t : ℂ) • pgen (qpiece hP σ₀ e f G' s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) *
        bareC ((l.map (qpiece hP σ₀ e f G')).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · rw [← mulVec_mulVec, h2, ← mulVec_mulVec, q_evol, Aop_vc]; rfl

theorem q_value (l : List (QStep P n)) :
    (MA (qsetup hP L σ₀) (Lex (J ⊕ J))).φ (bareC ((l.map (qpiece hP σ₀ e f G')).map segA)) =
      qcorr e f σ₀ l := by
  obtain ⟨U, h1, h2⟩ := q_bare hP σ₀ e f G' l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2]
  exact trace_vc _

lemma ext_herm {h : Matrix i i ℂ} (hh : h.IsHermitian) : (ext (Fin L) h).IsHermitian := by
  show (ext (Fin L) h)ᴴ = _; rw [ext_H, hh.eq]

lemma Hq_herm : (Hq P e).IsHermitian := by
  show (Hq P e)ᴴ = Hq P e
  rw [Hq, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]; simp

lemma HS_herm {s : QStep P n} (hh : s.h.IsHermitian) : (HS e f s).IsHermitian := by
  have h1 : (∑ c, ((ext (Fin L) (s.O c))ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) (s.O c))).IsHermitian := by
    show (_)ᴴ = _
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  unfold HS
  refine ((ext_herm hh).add h1).add ?_
  split_ifs
  · exact Hq_herm e
  · exact isHermitian_zero

include hP in
lemma act_trOne (A : Matrix i i ℂ) (hA : ‖A‖ ≤ 1) (left o : Bool) {Y : Matrix (St i L) (St i L) ℂ}
    (h : TrOne Y) : TrOne (if left then ext (Fin L) A * Y
      else if o then TP P L * (Y * ext (Fin L) A) * TP P L else Y * ext (Fin L) A) := by
  have hA' : ‖ext (Fin L) A‖ ≤ 1 := (norm_ext_le A).trans hA
  have h1 : ‖(1 : Matrix (St i L) (St i L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  have hp := norm_TP (L := L) hP
  split_ifs
  · simpa using h.sandwich hA' h1
  · have h2 : ‖ext (Fin L) A * TP P L‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_mul hA' hp (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
    simpa only [Matrix.mul_assoc] using h.sandwich hp h2
  · simpa using h.sandwich h1 hA'

lemma TrOne.smul {a : Type*} [Fintype a] [DecidableEq a] {ρ : Matrix a a ℂ} (h : TrOne ρ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : TrOne (z • ρ) := by
  intro X hX
  rw [Matrix.mul_smul, trace_smul, norm_smul]
  exact (mul_le_mul hz (h X hX) (norm_nonneg _) zero_le_one).trans (one_mul 1).le

lemma q_piece {s : QStep P n} (hs : s.h.IsHermitian) {t : ℝ}
    {U : Big (St i L × St i L) (Two L) (Lex (J ⊕ J))}
    (h : Piece (segA (qpiece hP σ₀ e f G' s)) t U) : ∃ V, U = ext _ V ∧
      ∀ Y, TrOne Y → ∃ Y', V *ᵥ vc Y = vc Y' ∧ TrOne Y' := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, fun Y hY => ⟨Y, by rw [one_mulVec], hY⟩⟩
  | @prop t τ U _ _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (qpiece hP σ₀ e f G' s)) * V, ?_, fun Y hY => ?_⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      refine ⟨_, by rw [← mulVec_mulVec, h1, q_evol], h2.sandwich ?_
        (norm_unitary (HS_herm e f hs) τ)⟩
      have := norm_unitary (HS_herm e f hs) (-τ)
      push_cast at this
      rwa [mul_neg] at this
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨(qpiece hP σ₀ e f G' s).D c * V, ?_, fun Y hY => ?_⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      refine ⟨_, ?_, (act_trOne hP (opk s.O (dec c)) (opk_le s _) (lft (dec c).1) true h2).smul
        (norm_co true (dec c).1)⟩
      rw [← mulVec_mulVec, h1]
      show (co true (dec c).1 • Aop P L _ _ true) *ᵥ _ = _
      rw [smul_mulVec, Aop_vc]; rfl

/-- Every word of the system is bounded by one. -/
theorem q_sys_bound [Nonempty i] (hσ : TrOne (σ₀ ⊗ₖ vacB L)) (l : List (QStep P n))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((l.map (qpiece hP σ₀ e f G')).map segA) Y →
      ‖(MA (qsetup hP L σ₀) (Lex (J ⊕ J))).φ Y‖ ≤ 1 := by
  have key : ∀ Y, SysWord ((l.map (qpiece hP σ₀ e f G')).map segA) Y → ∃ V, Y = ext _ V ∧
      ∃ Z, V *ᵥ (qsetup hP L σ₀).c = vc Z ∧ TrOne Z := by
    induction l with
    | nil =>
      intro Y hY
      cases hY
      exact ⟨1, ext_one.symm, _, one_mulVec _, hσ⟩
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, Z, h1, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ := q_piece hP σ₀ e f G' (hl s List.mem_cons_self).1 hU
        obtain ⟨Z', h4, h5⟩ := h3 Z h2
        refine ⟨Aop P L s.A s.left s.o * V * V', ?_, _, ?_,
          act_trOne hP s.A (hl s List.mem_cons_self).2 s.left s.o h5⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, h1, ← mulVec_mulVec, h4, Aop_vc]
  intro Y hY
  obtain ⟨V, rfl, Z, h1, h2⟩ := key Y hY
  have e1 : (MA (qsetup hP L σ₀) (Lex (J ⊕ J))).φ (ext _ V) = Z.trace := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply, h1]
    exact trace_vc _
  rw [e1]
  exact h2.trace_le

/-! ## The auxiliary model -/

/-- Basis of impurity density matrices with the auxiliary modes. -/
abbrev QIx (i J : Type*) := (i × i) × Finset (Lex (J ⊕ J))

/-- Generator of impurity and auxiliary modes. -/
noncomputable def qauxGen (P : Matrix i i ℂ) (h : Matrix i i ℂ) (O : Fin n → Matrix i i ℂ) (on : Bool) :
    Matrix (QIx i J) (QIx i J) ℂ :=
  ext _ (lgen true h) + ∑ k, z0 G' on k • (efd (sp P) k * ef (sp P) k) +
    ∑ c : Fin (4 * n), ext _ (co true (dec c).1 • ao P (opk O (dec c)) (lft (dec c).1) true) *
      (∑ k, G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0 k • ef (sp P) k +
        ∑ k, y0 G' (dec c).1 (dec c).2 k • efd (sp P) k)

/-- Evolution along the contour. -/
noncomputable def qauxProd (l : List (QStep P n)) : Matrix (QIx i J) (QIx i J) ℂ :=
  l.foldr (fun s Y => ext _ (ao P s.A s.left s.o) *
    exp ((s.t : ℂ) • qauxGen G' P s.h s.O s.on) * Y) 1

/-- **The auxiliary correlator.** -/
noncomputable def qaux (σ : Matrix i i ℂ) (l : List (QStep P n)) : ℂ :=
  fn (vac _ (vc 1)) (vac _ (vc σ)) (qauxProd G' l)

lemma vc_Jq : vc 1 ᵥ* Jq i L = vc 1 := by
  funext q
  obtain ⟨Y, hY⟩ := vc_surj (Pi.single q (1 : ℂ))
  have h : (vc 1 ᵥ* Jq i L) ⬝ᵥ vc Y = vc 1 ⬝ᵥ vc Y := by
    rw [← dotProduct_mulVec, Jq_vc, trace_vc, trace_vc, trace_kronecker, trace_vacB, mul_one]
  rw [hY] at h
  simpa using h

lemma q_small (l : List (QStep P n)) : (MS (qsetup hP L σ₀) (Lex (J ⊕ J))).φ
    (full ((l.map (qpiece hP σ₀ e f G')).map segS)) = qaux G' σ₀ l := by
  have h : full ((l.map (qpiece hP σ₀ e f G')).map segS) = qauxProd G' l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have : full (((s :: l).map (qpiece hP σ₀ e f G')).map segS) =
        ext _ (ao P s.A s.left s.o) * exp ((s.t : ℂ) • qauxGen G' P s.h s.O s.on) *
          full ((l.map (qpiece hP σ₀ e f G')).map segS) := rfl
      rw [this, ih]; rfl
  rw [h, qaux]
  show fn (vac _ (vc 1 ᵥ* Jq i L)) _ _ = _
  rw [vc_Jq]; rfl

/-- **The bath can be exchanged for auxiliary modes.** -/
theorem quench_exchange [Nonempty i] {σ₀ : Matrix i i ℂ} (hσ : TrOne (σ₀ ⊗ₖ vacB L)) (hP : Par P)
    (l : List (QStep P n))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T T' η : ℝ} (hT : (l.map QStep.dur).sum ≤ T)
    (hT' : (l.map QStep.t).sum ≤ T') (hη : 0 ≤ η) (hc : Close0 (qFam e f) G' T η) :
    ‖qaux G' σ₀ l - qcorr e f σ₀ l‖ ≤ Real.exp (η * (4 * n * T') ^ 2) - 1 := by
  have h1 := exchange (l.map (qpiece hP σ₀ e f G')) zero_le_one hη
    (q_sys_bound hP σ₀ e f G' hσ l hl) (kb_q hP σ₀ e f G' hc hη l hT)
  rw [q_value, q_small, one_mul, Wt_q] at h1
  refine h1.trans ?_
  have h0 : 0 ≤ (l.map QStep.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  gcongr

end ImpurityComplexity.Quench
