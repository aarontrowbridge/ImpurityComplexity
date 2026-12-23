import ImpurityComplexity.QuenchModel
import ImpurityComplexity.TruncationPerturbed

/-!
# The quench Hamiltonian is the Hamiltonian of the discrete model

With the channels `chan m`, a step of a quench evolves with `D.Ham` minus the energy of the filled
bath (`HS_model`). `quench_truncated`: with fewer than `K` quanta the correlator of two impurity
operators is changed by at most `3 τ + 2 v t τ`, where `τ` bounds the weight above the cutoff.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate DiscreteModel GappedHam ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} (D : DiscreteModel m L)

lemma jw_par (α : Fin m) : HasPar (parity (Fin m)) (jw α) true := by
  rw [HasPar, jw_parity]; simp [sg]

lemma par_parity (m : ℕ) : Par (parity (Fin m)) := ⟨parity_sq, parity_conj⟩

lemma chO_odd (c : Fin (m + m)) : HasPar (parity (Fin m)) (chO m c) true := by
  refine Fin.addCases (fun α => ?_) (fun α => ?_) c
  · have h := (jw_par α).H (par_parity m)
    rw [chO, Fin.addCases_left, HasPar, Matrix.mul_neg, h, Matrix.neg_mul, smul_neg]
  · rw [chO, Fin.addCases_right]; exact jw_par α

lemma chO_le (c : Fin (m + m)) : ‖chO m c‖ ≤ 1 := by
  refine Fin.addCases (fun α => ?_) (fun α => ?_) c
  · rw [chO, Fin.addCases_left, norm_neg, l2_opNorm_conjTranspose]; exact norm_jw_le α
  · rw [chO, Fin.addCases_right]; exact norm_jw_le α

/-- Evolve for a time `t`, then act with `A` from the left. -/
noncomputable def mstep (h : IOp m) (hh : HasPar (parity (Fin m)) h false) (t : ℝ) (ht : 0 ≤ t)
    (A : IOp m) (o : Bool) (hA : HasPar (parity (Fin m)) A o) : QStep (parity (Fin m)) (m + m) where
  h := h
  O := chO m
  on := true
  t := t
  A := A
  left := true
  o := o
  h_even := hh
  O_odd := chO_odd
  O_le := chO_le
  t_nonneg := ht
  A_par := hA

/-- The amplitudes of the model. -/
noncomputable abbrev amp1 : Fin (m + m) → Fin L → ℂ := amp D (chan m) fun _ _ => 1

lemma bf_hole (α : Fin m) : bf (parity (Fin m)) (amp1 D) (Fin.castAdd m α) =
    parity (Fin m) ⊗ₖ (D.r₁ α)ᴴ := by
  rw [bf, r₁, conjTranspose_sum]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, ef, kroneckerMap_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [amp, chan, Fin.addCases_left, mul_one, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp [mul_left_comm]

lemma bf_part (α : Fin m) : bf (parity (Fin m)) (amp1 D) (Fin.natAdd m α) =
    parity (Fin m) ⊗ₖ (D.r₂ α)ᴴ := by
  rw [bf, r₂, conjTranspose_sum]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, ef, kroneckerMap_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [amp, chan, Fin.addCases_right, mul_one, ↓reduceIte]
  split_ifs <;> simp [mul_left_comm]

lemma Hq_model : Hq (parity (Fin m)) (fun p => |D.ε p|) = D.Eb := by
  have h : ∀ p, ((|D.ε p| : ℝ) : ℂ) • ((ef (parity (Fin m)) p)ᴴ * ef (parity (Fin m)) p) =
      diagonal fun x : Occ m L => if p ∈ x.2 then ((|D.ε p| : ℝ) : ℂ) else 0 := by
    intro p
    rw [efd_eq (par_parity m), efd, ef, ← mul_kronecker_mul, parity_sq, jw_number, ← diagonal_one,
      diagonal_kronecker_diagonal, ← diagonal_smul]
    congr 1; ext x; by_cases hp : p ∈ x.2 <;> simp [hp]
  rw [Hq]; simp_rw [h]
  rw [Eb]
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy; simp [en, Finset.sum_ite_mem]
  · simp [hxy]

/-- **The Hamiltonian of a step is that of the model**, up to the energy of the filled bath. -/
theorem HS_model (s : QStep (parity (Fin m)) (m + m)) (h1 : s.h = D.Himp) (h2 : s.O = chO m)
    (h3 : s.on = true) : HS (fun p => |D.ε p|) (amp1 D) s + (D.eb : ℂ) • 1 = D.Ham := by
  rw [Ham_eq, HS, h1, h2, h3, ite_eq_left rfl, Hq_model, Fin.sum_univ_add]
  have e1 : ∀ α : Fin m, (ext (Fin L) (chO m (Fin.castAdd m α)))ᴴ *
      bf (parity (Fin m)) (amp1 D) (Fin.castAdd m α) +
      (bf (parity (Fin m)) (amp1 D) (Fin.castAdd m α))ᴴ * ext (Fin L) (chO m (Fin.castAdd m α)) =
      ((jw α)ᴴ * parity (Fin m)) ⊗ₖ D.r₁ α + (((jw α)ᴴ * parity (Fin m)) ⊗ₖ D.r₁ α)ᴴ := by
    intro α
    rw [bf_hole, ext_H, ext_kron, conjTranspose_kronecker, conjTranspose_conjTranspose, parity_conj,
      kron_ext, chO, Fin.addCases_left, conjTranspose_kronecker, conjTranspose_mul, parity_conj,
      conjTranspose_neg, conjTranspose_conjTranspose, Matrix.neg_mul, jw_parity, neg_neg,
      Matrix.mul_neg, jwH_parity, add_comm]
  have e2 : ∀ α : Fin m, (ext (Fin L) (chO m (Fin.natAdd m α)))ᴴ *
      bf (parity (Fin m)) (amp1 D) (Fin.natAdd m α) +
      (bf (parity (Fin m)) (amp1 D) (Fin.natAdd m α))ᴴ * ext (Fin L) (chO m (Fin.natAdd m α)) =
      (parity (Fin m) * jw α) ⊗ₖ D.r₂ α + ((parity (Fin m) * jw α) ⊗ₖ D.r₂ α)ᴴ := by
    intro α
    rw [bf_part, ext_H, ext_kron, conjTranspose_kronecker, conjTranspose_conjTranspose, parity_conj,
      kron_ext, chO, Fin.addCases_right, conjTranspose_kronecker, conjTranspose_mul, parity_conj,
      add_comm]
  simp_rw [e1, e2]
  rw [Vr, conjTranspose_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [conjTranspose_add]
  have e3 : (ext (Fin L) D.Himp : Matrix (Occ m L) (Occ m L) ℂ) = imp D.Himp := rfl
  rw [e3]
  have e4 : ∀ a b c d : Matrix (Occ m L) (Occ m L) ℂ, a + b + (c + d) = a + c + (b + d) := by
    intros; abel
  simp_rw [e4]
  abel

end ImpurityComplexity.Quench
