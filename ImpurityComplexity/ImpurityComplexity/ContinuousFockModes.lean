import ImpurityComplexity.ContinuousFock
import ImpurityComplexity.GappedModel

/-!
# Finitely many modes in the Fock space

For orthonormal states `u p` of one quantum, `modes u` maps the state with occupied modes `T` to
`creat (u p₁) ⋯ creat (u pₖ) vac`, `T = {p₁ < ⋯ < pₖ}`. It is an isometry (`norm_modes`), and it
turns the matrices `jw p` into the annihilators of the `u p` (`annih_modes`, `creat_modes`). If the
energy `w` is within `η` of a function for which the `u p` are eigenfunctions with eigenvalues
`e p`, then `bathEnergy w` acts on the range of `modes u` as `∑ p ∈ T, e p`, up to `η` times the
number of quanta (`energy_modes`).
-/

namespace ImpurityComplexity.ContFock

set_option linter.unusedSectionVars false

open MeasureTheory ComplexConjugate ContinuousLinearMap ContGap GappedHam Matrix
open scoped InnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {L : ℕ}

/-- The state with quanta in the modes `u p`, `p ∈ T`. -/
noncomputable def mode (u : Fin L → Lp ℂ 2 μ) (T : Finset (Fin L)) : FockSp μ :=
  (T.sort (· ≤ ·)).foldr (fun p ψ => creat (u p) ψ) (vac μ)

variable (u : Fin L → Lp ℂ 2 μ)

lemma mode_empty : mode u ∅ = vac μ := by simp [mode]

lemma mode_insert {q : Fin L} {T : Finset (Fin L)} (h : ∀ x ∈ T, q < x) :
    mode u (insert q T) = creat (u q) (mode u T) := by
  rw [mode, Finset.sort_insert (r := (· ≤ ·)) (fun x hx => (h x hx).le)
    fun hq => lt_irrefl _ (h q hq)]
  rfl

lemma sgn_min {q : Fin L} {T : Finset (Fin L)} (h : ∀ x ∈ T, q ≤ x) : sgn q T = 1 := by
  have : T.filter (· < q) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (h x hx)
  rw [sgn, this]; simp

/-- Removal of the mode `p`. -/
noncomputable def lower (p : Fin L) (T : Finset (Fin L)) : FockSp μ :=
  if p ∈ T then sgn p T • mode u (T.erase p) else 0

/-- Addition of the mode `p`. -/
noncomputable def raise (p : Fin L) (T : Finset (Fin L)) : FockSp μ :=
  if p ∈ T then 0 else sgn p T • mode u (insert p T)

lemma annih_mode (f : Lp ℂ 2 μ) (T : Finset (Fin L)) :
    annih f (mode u T) = ∑ p, ⟪f, u p⟫_ℂ • lower u p T := by
  induction T using Finset.induction_on_min with
  | empty => rw [mode_empty, annih_vac]; simp [lower]
  | insert q T hq ih =>
    have hqT : q ∉ T := fun h => lt_irrefl _ (hq q h)
    rw [mode_insert u hq, annih_creat, ih, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ (fun p => -creat (u q) (⟪f, u p⟫_ℂ • lower u p T))
        (Finset.mem_univ q),
      ← Finset.add_sum_erase _ (fun p => ⟪f, u p⟫_ℂ • lower u p (insert q T))
        (Finset.mem_univ q)]
    have h1 : lower u q T = 0 := ite_eq_right hqT
    have h2 : lower u q (insert q T) = mode u T := by
      rw [lower, ite_eq_left (Finset.mem_insert_self q T), Finset.erase_insert hqT, sgn_min,
        one_smul]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hq x hx).le
    rw [h1, h2, smul_zero, map_zero, neg_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpq := Finset.ne_of_mem_erase hp
    rw [map_smul, ← smul_neg]
    congr 1
    by_cases hpT : p ∈ T
    · have hlt := hq p hpT
      rw [lower, lower, ite_eq_left hpT, ite_eq_left (Finset.mem_insert_of_mem hpT),
        sgn_insert hqT, ite_eq_left hlt, Finset.erase_insert_of_ne hpq.symm,
        mode_insert u fun x hx => hq x (Finset.mem_of_mem_erase hx), map_smul, neg_smul]
    · rw [lower, lower, ite_eq_right hpT, ite_eq_right, map_zero, neg_zero]
      simp [hpq, hpT]

lemma creat_mode (p : Fin L) (T : Finset (Fin L)) : creat (u p) (mode u T) = raise u p T := by
  induction T using Finset.induction_on_min with
  | empty =>
    rw [raise, ite_eq_right (Finset.notMem_empty p), sgn_min (by simp), one_smul,
      mode_insert u (by simp)]
  | insert q T hq ih =>
    have hqT : q ∉ T := fun h => lt_irrefl _ (hq q h)
    rcases lt_trichotomy p q with h | rfl | h
    · have h1 : ∀ x ∈ insert q T, p < x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact h.trans (hq x hx)
      rw [raise, ite_eq_right fun h2 => lt_irrefl _ (h1 p h2), sgn_min fun x hx => (h1 x hx).le,
        one_smul, mode_insert u h1]
    · rw [mode_insert u hq, raise, ite_eq_left (Finset.mem_insert_self p T)]
      have h1 := creat_creat (u p) (u p) (mode u T)
      have h2 : (2 : ℂ) • creat (u p) (creat (u p) (mode u T)) = 0 := by
        rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · rw [mode_insert u hq, creat_creat, ih]
      by_cases hpT : p ∈ T
      · rw [raise, raise, ite_eq_left hpT, ite_eq_left (Finset.mem_insert_of_mem hpT), map_zero,
          neg_zero]
      · rw [raise, raise, ite_eq_right hpT, ite_eq_right (by simp [h.ne', hpT]), sgn_insert hqT,
          ite_eq_left h, map_smul, ← mode_insert u, Finset.insert_comm, neg_smul]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h
        · exact hq x hx

lemma inner_vac : ⟪(vac μ : FockSp μ), vac μ⟫_ℂ = 1 := by
  rw [vac, inner_single, lp.single_apply_self]
  show ⟪((memLp_const (1 : ℂ)).toLp _ : Tup μ 0), (memLp_const (1 : ℂ)).toLp _⟫_ℂ = 1
  rw [inner_toLp, integral_const, Measure.pi_of_empty (fun _ : Fin 0 => μ) default]
  simp

variable {u}

lemma inner_mode (hu : Orthonormal ℂ u) (T T' : Finset (Fin L)) :
    ⟪mode u T, mode u T'⟫_ℂ = if T = T' then 1 else 0 := by
  induction T using Finset.induction_on_min generalizing T' with
  | empty =>
    rw [mode_empty]
    rcases T'.eq_empty_or_nonempty with rfl | h
    · rw [mode_empty, inner_vac, ite_eq_left rfl]
    · rw [ite_eq_right h.ne_empty.symm]
      have h1 : ∀ x ∈ T'.erase (T'.min' h), T'.min' h < x := fun x hx =>
        T'.min'_lt_of_mem_erase_min' h hx
      rw [← Finset.insert_erase (T'.min'_mem h), mode_insert u h1, creat, adjoint_inner_right,
        annih_vac, inner_zero_left]
  | insert q T hq ih =>
    have hqT : q ∉ T := fun h => lt_irrefl _ (hq q h)
    rw [mode_insert u hq, creat, adjoint_inner_left, annih_mode, inner_sum,
      Finset.sum_eq_single q]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 q, lower]
      by_cases h : q ∈ T'
      · rw [ite_eq_left h, inner_smul_right, ih]
        by_cases h2 : T = T'.erase q
        · have h3 : insert q T = T' := by rw [h2, Finset.insert_erase h]
          rw [ite_eq_left h2, ite_eq_left h3, ← h3, sgn_min]
          · simp
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact le_rfl
            · exact (hq x hx).le
        · rw [ite_eq_right h2, ite_eq_right]
          · simp
          · rintro rfl; exact h2 (Finset.erase_insert hqT).symm
      · rw [ite_eq_right h, ite_eq_right]
        · simp
        · rintro rfl; exact h (Finset.mem_insert_self q T)
    · intro p _ hp
      rw [inner_smul_right, hu.2 hp.symm, zero_mul]
    · simp

/-! ## The isometry -/

variable (u) in
/-- The states of the modes `u`. -/
noncomputable def modes : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] FockSp μ :=
  ∑ T, (EuclideanSpace.proj T : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] ℂ).smulRight (mode u T)

lemma modes_apply (φ : EuclideanSpace ℂ (Finset (Fin L))) : modes u φ = ∑ T, φ T • mode u T := by
  rw [modes, sum_apply]; rfl

lemma orthonormal_mode (hu : Orthonormal ℂ u) : Orthonormal ℂ (mode u) :=
  orthonormal_iff_ite.mpr fun T T' => inner_mode hu T T'

lemma norm_modes (hu : Orthonormal ℂ u) (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    ‖modes u φ‖ = ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ((‖modes u φ‖ ^ 2 : ℝ) : ℂ) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (modes u φ)
    rw [modes_apply, (orthonormal_mode hu).inner_sum] at h2
    rw [EuclideanSpace.norm_sq_eq, modes_apply]
    push_cast
    refine h2.symm.trans (Finset.sum_congr rfl fun T _ => ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  exact_mod_cast h1

/-- An operator that acts on the states `mode u T` as a matrix. -/
lemma intertwine {A : FockSp μ →L[ℂ] FockSp μ} {M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ}
    (h : ∀ T, A (mode u T) = ∑ S, M S T • mode u S) (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    A (modes u φ) = modes u (op M φ) := by
  rw [modes_apply, modes_apply, map_sum]
  simp only [map_smul, h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ofLp_toEuclideanCLM, mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun T _ => by rw [mul_comm]

lemma lower_eq (p : Fin L) (T : Finset (Fin L)) : lower u p T = ∑ S, jw p S T • mode u S := by
  rw [lower]
  by_cases h : p ∈ T
  · rw [ite_eq_left h, Finset.sum_eq_single (T.erase p)]
    · rw [jw, ite_eq_left ⟨Finset.notMem_erase p T, (Finset.insert_erase h).symm⟩, sgn_erase h,
        ite_eq_right (lt_irrefl p)]
    · intro S _ hS
      rw [jw, ite_eq_right, zero_smul]
      rintro ⟨h1, rfl⟩
      exact hS (Finset.erase_insert h1).symm
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun S _ => ?_).symm
    rw [jw, ite_eq_right, zero_smul]
    rintro ⟨-, rfl⟩
    exact h (Finset.mem_insert_self p S)

lemma raise_eq (p : Fin L) (T : Finset (Fin L)) :
    raise u p T = ∑ S, (jw p)ᴴ S T • mode u S := by
  rw [raise]
  by_cases h : p ∈ T
  · rw [ite_eq_left h]
    refine (Finset.sum_eq_zero fun S _ => ?_).symm
    rw [jw_conj_apply, ite_eq_right, zero_smul]
    rintro ⟨-, rfl⟩
    exact Finset.notMem_erase p S h
  · rw [ite_eq_right h, Finset.sum_eq_single (insert p T)]
    · rw [jw_conj_apply, ite_eq_left ⟨Finset.mem_insert_self p T, (Finset.erase_insert h).symm⟩,
        sgn_insert h, ite_eq_right (lt_irrefl p)]
    · intro S _ hS
      rw [jw_conj_apply, ite_eq_right, zero_smul]
      rintro ⟨h1, rfl⟩
      exact hS (Finset.insert_erase h1).symm
    · simp

/-- The annihilator of `f` on the modes `u`. -/
theorem annih_modes (f : Lp ℂ 2 μ) (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    annih f (modes u φ) = modes u (op (∑ p, ⟪f, u p⟫_ℂ • jw p) φ) := by
  refine intertwine (fun T => ?_) φ
  rw [annih_mode]
  simp only [lower_eq, Finset.smul_sum, smul_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The creator of `f`, for `f` in the span of the modes `u`. -/
theorem creat_modes {f : Lp ℂ 2 μ} (hf : f = ∑ p, ⟪u p, f⟫_ℂ • u p)
    (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    creat f (modes u φ) = modes u (op (∑ p, ⟪u p, f⟫_ℂ • (jw p)ᴴ) φ) := by
  refine intertwine (fun T => ?_) φ
  conv_lhs => rw [hf]
  rw [creat_sum]
  simp only [creat_mode, raise_eq, Finset.smul_sum, smul_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
  exact Finset.sum_comm

/-! ## The energy -/

/-- States of `k` quanta on which `∑ i, w (x i)` has the value `e`. -/
def HasEnergy (w : X → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) (k : ℕ) (e : ℝ)
    (ψ : FockSp μ) : Prop :=
  (∀ n, n ≠ k → ψ n = 0) ∧ ∀ n, mulSec w hw C hC n (ψ n) = (e : ℂ) • ψ n

section energy
variable {w : X → ℝ} {hw : Measurable w} {C : ℝ} {hC : ∀ x, |w x| ≤ C}

lemma hasEnergy_vac : HasEnergy w hw C hC 0 0 (vac μ) := by
  have h1 : ∀ n, n ≠ 0 → vac μ n = 0 := fun n hn => lp.single_apply_ne _ _ _ hn
  refine ⟨h1, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine Subtype.ext ?_
    rw [coe_mulSec, Complex.ofReal_zero, zero_smul]
    obtain ⟨f, hf, h2⟩ := exists_rep (vac μ 0 : Tup μ 0)
    rw [← h2, mulTup, mulOp_toLp]
    refine (MemLp.toLp_eq_toLp_iff _ MemLp.zero).mpr (.of_forall fun x => ?_)
    simp [wsum]
  · rw [h1 n hn, map_zero, smul_zero]

lemma HasEnergy.creat {k : ℕ} {e ε : ℝ} {ψ : FockSp μ} (h : HasEnergy w hw C hC k e ψ)
    {f : Lp ℂ 2 μ} (hf : mulOne w hw C hC f = (ε : ℂ) • f) :
    HasEnergy w hw C hC (k + 1) (ε + e) (creat f ψ) := by
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact creat_zero f ψ
    | succ n => rw [creat_succ, h.1 n (by omega), map_zero]
  · cases n with
    | zero => rw [creat_zero, map_zero, smul_zero]
    | succ n =>
      rw [creat_succ, mulSec_cr, h.2, hf, cr_smul, map_smul, ← add_smul]
      push_cast; rfl

lemma hasEnergy_mode {e : Fin L → ℝ} (he : ∀ p, mulOne w hw C hC (u p) = (e p : ℂ) • u p)
    (T : Finset (Fin L)) : HasEnergy w hw C hC T.card (∑ p ∈ T, e p) (mode u T) := by
  induction T using Finset.induction_on_min with
  | empty => rw [mode_empty, Finset.card_empty, Finset.sum_empty]; exact hasEnergy_vac
  | insert q T hq ih =>
    have hqT : q ∉ T := fun h => lt_irrefl _ (hq q h)
    rw [mode_insert u hq, Finset.card_insert_of_notMem hqT, Finset.sum_insert hqT]
    exact ih.creat (he q)

lemma modes_component (φ : EuclideanSpace ℂ (Finset (Fin L))) (n : ℕ) :
    modes u φ n = ∑ T, φ T • mode u T n := by
  rw [modes_apply]
  have h := map_sum (lp.evalCLM ℂ (fun n : ℕ => anti μ n) 2 n) (fun T => φ T • mode u T) Finset.univ
  exact h

/-- The number of quanta. -/
def cardM (L : ℕ) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  diagonal fun T => ((T.card : ℝ) : ℂ)

/-- The energy `∑ p ∈ T, e p`. -/
def enM (e : Fin L → ℝ) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  diagonal fun T => ((∑ p ∈ T, e p : ℝ) : ℂ)

lemma op_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (φ : EuclideanSpace ℂ ι) (i : ι) :
    op (diagonal f) φ i = f i * φ i := by rw [ofLp_toEuclideanCLM, mulVec_diagonal]

lemma norm_mulSec_sub_le {w w' : X → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hw' : Measurable w') (hC' : ∀ x, |w' x| ≤ C) {η : ℝ} (hη : ∀ x, |w x - w' x| ≤ η) (n : ℕ)
    (ψ : anti μ n) : ‖mulSec w hw C hC n ψ - mulSec w' hw' C hC' n ψ‖ ≤ η * ‖(n : ℂ) • ψ‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe, Submodule.coe_sub, coe_mulSec, coe_mulSec,
    Submodule.coe_smul, norm_smul, Complex.norm_natCast, ← mul_assoc]
  obtain ⟨f, hf, h1⟩ := exists_rep (ψ : Tup μ n)
  rw [← h1, mulTup, mulTup, mulOp_toLp, mulOp_toLp, ← MemLp.toLp_sub]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [MemLp.coeFn_toLp ((memLp_mul (measurable_wsum hw) (wsum_le hC) hf).sub
    (memLp_mul (measurable_wsum hw') (wsum_le hC') hf)), hf.coeFn_toLp] with x h2 h3
  rw [h2, h3, Pi.sub_apply, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [wsum, wsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hη _).trans ?_)
  simp [mul_comm]

/-- **The energy on the modes.** Let `w'` be within `η` of `w`, and let the `u p` be eigenfunctions
    of `w'` with eigenvalues `e p`. On the range of `modes u` the energy `bathEnergy w` is the
    diagonal matrix `enM e` up to `η` times the number of quanta. -/
theorem energy_modes {w w' : X → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hw' : Measurable w') (hC' : ∀ x, |w' x| ≤ C) {η : ℝ} (hη : ∀ x, |w x - w' x| ≤ η)
    (hη0 : 0 ≤ η) {e : Fin L → ℝ} (he : ∀ p, mulOne w' hw' C hC' (u p) = (e p : ℂ) • u p)
    (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    ∃ h : modes u φ ∈ (bathEnergy μ w hw C hC).domain,
      ‖bathEnergy μ w hw C hC ⟨modes u φ, h⟩ - modes u (op (enM e) φ)‖ ≤
        η * ‖modes u (op (cardM L) φ)‖ := by
  have hE := hasEnergy_mode (hw := hw') (hC := hC') he
  have h1 : ∀ n, mulSec w' hw' C hC' n (modes u φ n) = modes u (op (enM e) φ) n := fun n => by
    rw [modes_component, modes_component, map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_smul, (hE T).2, enM, op_diag, smul_smul, mul_comm]
  have h2 : ∀ n : ℕ, (n : ℂ) • modes u φ n = modes u (op (cardM L) φ) n := fun n => by
    rw [modes_component, modes_component, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [cardM, op_diag, smul_smul]
    by_cases h : n = T.card
    · rw [h]; push_cast; rfl
    · rw [(hE T).1 n h, smul_zero, smul_zero]
  have h3 : ∀ n, ‖mulSec w hw C hC n (modes u φ n) - modes u (op (enM e) φ) n‖ ≤
      η * ‖modes u (op (cardM L) φ) n‖ := fun n => by
    rw [← h1, ← h2]
    exact norm_mulSec_sub_le hw hC hw' hC' hη n _
  have h4 : Summable fun n =>
      ‖mulSec w hw C hC n (modes u φ n) - modes u (op (enM e) φ) n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => by
        have := pow_le_pow_left₀ (norm_nonneg _) (h3 n) 2
        rwa [mul_pow] at this) ((summable_sq _).mul_left (η ^ 2))
  have h5 : modes u φ ∈ (bathEnergy μ w hw C hC).domain := by
    have h6 : (fun n => mulSec w hw C hC n (modes u φ n)) =
        (fun n => mulSec w hw C hC n (modes u φ n) - modes u (op (enM e) φ) n) +
          ⇑(modes u (op (enM e) φ)) := by funext n; exact (sub_add_cancel _ _).symm
    show Memℓp _ 2
    rw [h6]
    exact (memℓp_of h4).add (lp.memℓp _)
  refine ⟨h5, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_fock, norm_sq_fock (modes u (op (cardM L) φ)), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_sq _) ((summable_sq _).mul_left (η ^ 2))
  have := pow_le_pow_left₀ (norm_nonneg _) (h3 n) 2
  rwa [mul_pow] at this

end energy

end ImpurityComplexity.ContFock
