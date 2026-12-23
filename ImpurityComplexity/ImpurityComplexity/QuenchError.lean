import ImpurityComplexity.QuenchLimit
import ImpurityComplexity.QuenchRule
import ImpurityComplexity.QuenchSectorBounds

/-!
# Error of the small auxiliary model after a quench

For a quadrature rule `q` of the bath and a cutoff `k`, `auxQuench` is the correlator of the impurity
with a counter and `m` auxiliary modes per node, on its invariant sector. `aux_error` bounds its
distance to the correlator of every discrete bath close to `Γ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange DiscreteModel Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The auxiliary modes of a rule for the `m + m` channels of the model. -/
noncomputable abbrev ruleQ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) :
    Fam (Lex (Fin q.length × Fin m)) (m + m) := quenchFam Γ q (chan m) (fun _ _ => 1) fun _ _ => 1

/-- The even (`o = false`) or odd part of an impurity operator. -/
noncomputable def part (A : IOp m) (o : Bool) : IOp m :=
  (1 / 2 : ℂ) • (A + sg o • (parity (Fin m) * A * parity (Fin m)))

lemma part_par (A : IOp m) (o : Bool) : HasPar (parity (Fin m)) (part A o) o := by
  have h1 : parity (Fin m) * (parity (Fin m) * A * parity (Fin m)) = A * parity (Fin m) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, parity_sq, Matrix.one_mul]
  have h2 : parity (Fin m) * A * parity (Fin m) * parity (Fin m) = parity (Fin m) * A := by
    rw [Matrix.mul_assoc, parity_sq, Matrix.mul_one]
  have h3 : sg o * sg o = 1 := by cases o <;> simp [sg]
  rw [HasPar, part, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, h1, h2, smul_comm (sg o), smul_add (sg o), smul_smul (sg o), h3, one_smul, add_comm]

lemma part_add (A : IOp m) : part A false + part A true = A := by
  rw [part, part, ← smul_add]
  have : A + sg false • (parity (Fin m) * A * parity (Fin m)) +
      (A + sg true • (parity (Fin m) * A * parity (Fin m))) = (2 : ℂ) • A := by
    simp only [sg]; simp; rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

lemma norm_parity_le : ‖parity (Fin m)‖ ≤ 1 :=
  norm_le_one_of_unitary (by rw [parity_conj, parity_sq])

lemma mul_le_one' {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by nlinarith

lemma norm_part_le {A : IOp m} (hA : ‖A‖ ≤ 1) (o : Bool) : ‖part A o‖ ≤ 1 := by
  have h1 : ‖parity (Fin m) * A * parity (Fin m)‖ ≤ 1 :=
    (norm_mul_le _ _).trans (mul_le_one' ((norm_mul_le _ _).trans
      (mul_le_one' norm_parity_le (norm_nonneg _) hA)) (norm_nonneg _) norm_parity_le)
  have h2 : ‖sg o • (parity (Fin m) * A * parity (Fin m))‖ ≤ 1 := by
    rw [norm_smul]; have : ‖sg o‖ = 1 := by cases o <;> simp [sg]
    rwa [this, one_mul]
  rw [part, norm_smul]
  have := norm_add_le A (sg o • (parity (Fin m) * A * parity (Fin m)))
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [e]; linarith

/-- The contour with two operators, latest first. -/
noncomputable def twoS (h : IOp m) (hh : HasPar (parity (Fin m)) h false) (A B : IOp m) (o o' : Bool)
    {u t' : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t') : List (QStep (parity (Fin m)) (m + m)) :=
  [mstep h hh u hu (part A o) o (part_par A o), mstep h hh t' ht (part B o') o' (part_par B o')]

/-- **The auxiliary correlator after a quench**, on the invariant sector with counters below `k`. -/
noncomputable def auxQuench (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (k : ℕ) (h : IOp m)
    (hh : HasPar (parity (Fin m)) h false) (σ A B : IOp m) {u t' : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t') : ℂ :=
  ∑ o, ∑ o', qsec (· = 0) (ruleQ Γ q) (σ ⊗ₖ zeroK k) (twoS h hh A B o o' hu ht)

lemma quenchCorr_parts (D : DiscreteModel m L) (σ A B : IOp m) (t t' : ℝ) :
    quenchCorr D σ A B t t' = ∑ o, ∑ o', quenchCorr D σ (part A o) (part B o') t t' := by
  have e : ∀ X : IOp m, (imp X : Matrix (Occ m L) (Occ m L) ℂ) =
      imp (part X false) + imp (part X true) := fun X => by
    rw [imp, imp, imp, ← add_kronecker, part_add]
  simp only [quenchCorr, Fintype.sum_bool]
  rw [e A, e B]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
  ring

section
variable {D : DiscreteModel m L} {Λ v : ℝ} {q : List (ℂ × ℂ)} {ε η : ℝ} {σ A B : IOp m} {u t' T : ℝ}

lemma twoS_hyp (h : D.Bounds Δ E Λ v) (hh : HasPar (parity (Fin m)) D.Himp false) (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (o o' : Bool) (hu : 0 ≤ u) (ht : 0 ≤ t') :
    ∀ s ∈ twoS D.Himp hh A B o o' hu ht, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := by
  intro s hs
  simp only [twoS, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  exacts [⟨h.imp_nonneg.1, norm_part_le hA o⟩, ⟨h.imp_nonneg.1, norm_part_le hB o'⟩]

/-- Auxiliary modes that reproduce the kernel of the bath reproduce the correlator. -/
lemma aux_error_plain (h : D.Bounds Δ E Λ v) (hh : HasPar (parity (Fin m)) D.Himp false)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (o o' : Bool)
    (hu : 0 ≤ u) (ht : 0 ≤ t') (hT : t' + u ≤ T) (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (amp1 D)) (ruleQ Γ q) T η) :
    ‖qaux (ruleQ Γ q) σ (twoS D.Himp hh A B o o' hu ht) -
      quenchCorr D σ (part A o) (part B o') (t' + u) t'‖ ≤
        Real.exp (η * (4 * (m + m : ℕ) * T) ^ 2) - 1 := by
  rw [← quenchCorr_eq hh (part_par A o) (part_par B o') hu ht]
  refine quench_exchange (e := fun p => |D.ε p|) (f := amp1 D) (G' := ruleQ Γ q) (trOne_vac hσ hσ1) (par_parity m)
    (twoS D.Himp hh A B o o' hu ht) (twoS_hyp h hh hA hB o o' hu ht) (T := T) (T' := T) ?_ ?_ hη hc
  · simp only [twoS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QStep.dur, mstep,
      ↓reduceIte]; linarith
  · simp only [twoS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mstep]; linarith

/-- **Error of the small auxiliary model**, for operators of definite parity. -/
lemma aux_error (h : D.Bounds Δ E Λ v) (hh : HasPar (parity (Fin m)) D.Himp false)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (o o' : Bool)
    (hu : 0 ≤ u) (ht : 0 ≤ t') (hT : t' + u ≤ T) (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (amp1 D)) (ruleQ Γ q) T η) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ} (hk0 : 0 < k)
    (hk : quenchConst Δ E Λ v * (ellQ v T δ / Real.log (ellQ v T δ)) ≤ k) :
    ‖qsec (· = 0) (ruleQ Γ q) (σ ⊗ₖ zeroK k) (twoS D.Himp hh A B o o' hu ht) -
      quenchCorr D σ (part A o) (part B o') (t' + u) t'‖ ≤
        Real.exp (η * (4 * (m + m : ℕ) * T) ^ 2) - 1 + δ / 4 := by
  have h1 := quench_cutoff hh (part_par A o) (part_par B o') hu ht h hσ hσ1 (norm_part_le hA o)
    (norm_part_le hB o') (T := T) (by linarith) hδ hδ1 hk
  rw [← quenchCorr_eq hh (part_par A o) (part_par B o') hu ht, ← qaux_zero_eq_qsec]
  have hl := twoS_hyp h hh hA hB o o' hu ht
  have h2 := counter_corr (K := k) (par_parity m) (fun p => |D.ε p|) (amp1 D)
    (twoS D.Himp hh A B o o' hu ht) (fun s hs => (hl s hs).1) σ
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have h3 := quench_exchange (e := fun p => |D.ε p|) (f := amp1 D) (G' := ruleQ Γ q)
    (trOne_vac (L := L) (hσ.kronecker (zeroK_psd k))
      (by rw [trace_kronecker, hσ1, trace_zeroK hk0, one_mul])) (cP_par (par_parity m))
    ((twoS D.Himp hh A B o o' hu ht).map (cstep k)) (T := T) (T' := T) (by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      refine ⟨?_, (norm_kron_one_le _).trans (hl r hr).2⟩
      show (r.h ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ = _
      rw [conjTranspose_kronecker, (hl r hr).1, conjTranspose_one]; rfl) (by
      simp only [twoS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QStep.dur, mstep, cstep,
        ↓reduceIte]; linarith) (by
      simp only [twoS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mstep, cstep]
      linarith) hη hc
  rw [h2] at h3
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h1)

end

end ImpurityComplexity.Quench
