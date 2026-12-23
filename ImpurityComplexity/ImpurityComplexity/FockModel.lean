import ImpurityComplexity.JordanWigner
import ImpurityComplexity.GibbsStability
import ImpurityComplexity.SpectralProjection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# The discrete impurity model

An impurity with `m` spin-orbitals coupled to `L` bath levels `ε p ≠ 0`, as matrices in the
occupation-number basis. The bath is written in the quasi-particle basis, in which its vacuum is
the ground state. `DiscreteModel.gapped` shows that the model has the structure `GappedHam`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

/-- Basis of the Fock space of impurity and bath. -/
abbrev Occ (m L : ℕ) := Finset (Fin m) × Finset (Fin L)

/-- Data of a discrete impurity model. -/
structure DiscreteModel (m L : ℕ) where
  /-- impurity Hamiltonian, bath levels and hybridization amplitudes -/
  Himp : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ
  ε : Fin L → ℝ
  V : Fin m → Fin L → ℂ

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)

/-- An impurity operator on the full space. -/
def imp (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  X ⊗ₖ (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ)

/-- Impurity annihilators. -/
def d (α : Fin m) : Matrix (Occ m L) (Occ m L) ℂ := imp (jw α)

/-- The bath annihilator `c_p` on the bath factor: `c_p = b_p` for `ε_p > 0` and `c_p = b_p†` for
    `ε_p < 0`. -/
noncomputable def c₀ (p : Fin L) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  if 0 < D.ε p then jw p else (jw p)ᴴ

/-- The bath annihilator `c_p` on the full space. -/
noncomputable def c (p : Fin L) : Matrix (Occ m L) (Occ m L) ℂ := parity (Fin m) ⊗ₖ D.c₀ p

/-- `B_α = Σ_p V_{αp} c_p`. -/
noncomputable def B (α : Fin m) : Matrix (Occ m L) (Occ m L) ℂ := ∑ p, D.V α p • D.c p

/-- The hybridization. -/
noncomputable def Hhyb : Matrix (Occ m L) (Occ m L) ℂ := ∑ α, ((d α)ᴴ * D.B α + (D.B α)ᴴ * d α)

/-- The bath Hamiltonian `Σ_p ε_p c_p† c_p`. -/
noncomputable def Hbath : Matrix (Occ m L) (Occ m L) ℂ := ∑ p, (D.ε p : ℂ) • ((D.c p)ᴴ * D.c p)

/-- The full Hamiltonian. -/
noncomputable def Ham : Matrix (Occ m L) (Occ m L) ℂ := imp D.Himp + D.Hhyb + D.Hbath

/-- Ground energy of the bath. -/
noncomputable def eb : ℝ := ∑ p, if 0 < D.ε p then 0 else D.ε p

/-- Energy of the quasi-particles `S`. -/
noncomputable def en (S : Finset (Fin L)) : ℝ := ∑ p ∈ S, |D.ε p|

lemma c₀_anticomm (p q : Fin L) (h : p ≠ q) : D.c₀ p * D.c₀ q = -(D.c₀ q * D.c₀ p) := by
  have h1 := jw_anticomm p q
  have h2 : (jw p)ᴴ * jw q = -(jw q * (jw p)ᴴ) := by
    have := jw_car p q; rw [ite_eq_right h] at this; exact eq_neg_of_add_eq_zero_left this
  have h3 : (jw q)ᴴ * jw p = -(jw p * (jw q)ᴴ) := by
    have := jw_car q p; rw [ite_eq_right h.symm] at this; exact eq_neg_of_add_eq_zero_left this
  have h4 : (jw p)ᴴ * (jw q)ᴴ = -((jw q)ᴴ * (jw p)ᴴ) := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, jw_anticomm q p, conjTranspose_neg]
  unfold c₀
  split_ifs
  exacts [h1, by rw [h3, neg_neg], h2, h4]

lemma neg_kron {a b : Type*} (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext; simp

lemma jw_sq (p : Fin L) : jw p * jw p = 0 := by
  have h := jw_anticomm p p
  have h2 : (2 : ℂ) • (jw p * jw p) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

lemma c₀_sq (p : Fin L) : D.c₀ p * D.c₀ p = 0 := by
  unfold c₀
  split_ifs
  · exact jw_sq p
  · rw [← conjTranspose_mul, jw_sq, conjTranspose_zero]

lemma c₀_car (p q : Fin L) :
    D.c₀ p * (D.c₀ q)ᴴ + (D.c₀ q)ᴴ * D.c₀ p = if p = q then 1 else 0 := by
  rcases eq_or_ne p q with rfl | h
  · have := jw_car p p
    unfold c₀
    split_ifs with h1 h2 <;> simp_all [add_comm]
  · have a1 := jw_anticomm p q
    have a2 := jw_car p q
    have a3 := jw_car q p
    have a4 : (jw p)ᴴ * (jw q)ᴴ = -((jw q)ᴴ * (jw p)ᴴ) := by
      rw [← conjTranspose_mul, ← conjTranspose_mul, jw_anticomm q p, conjTranspose_neg]
    rw [ite_eq_right h] at a2 ⊢
    rw [ite_eq_right h.symm] at a3
    unfold c₀
    split_ifs
    · rw [add_comm]; exact a3
    · rw [conjTranspose_conjTranspose, a1, neg_add_cancel]
    · rw [a4, neg_add_cancel]
    · rw [conjTranspose_conjTranspose]; exact a2

/-- The operators `Σ_p V_{αp} c_p` on the bath factor. -/
noncomputable def B₀ (α : Fin m) : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ := ∑ p, D.V α p • D.c₀ p

lemma B_eq (α : Fin m) : D.B α = parity (Fin m) ⊗ₖ D.B₀ α := by
  rw [B, B₀]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, c, kroneckerMap_apply, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma B₀_sq (α : Fin m) : D.B₀ α * D.B₀ α = 0 := by
  have h : D.B₀ α * D.B₀ α = -(D.B₀ α * D.B₀ α) := by
    conv_lhs => rw [B₀, Finset.sum_mul_sum, Finset.sum_comm]
    conv_rhs => rw [B₀, Finset.sum_mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, ← smul_neg]
    congr 1
    rcases eq_or_ne p q with rfl | hpq
    · rw [c₀_sq, neg_zero]
    · exact D.c₀_anticomm q p hpq.symm
  have h2 : (2 : ℂ) • (D.B₀ α * D.B₀ α) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

/-- `‖V_α‖²`. -/
noncomputable def vsq (α : Fin m) : ℝ := ∑ p, ‖D.V α p‖ ^ 2

lemma B₀_car (α : Fin m) :
    D.B₀ α * (D.B₀ α)ᴴ + (D.B₀ α)ᴴ * D.B₀ α = (D.vsq α : ℂ) • 1 := by
  rw [B₀, conjTranspose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have h : ∀ p q, D.V α p • D.c₀ p * (D.V α q • D.c₀ q)ᴴ + (D.V α q • D.c₀ q)ᴴ * D.V α p • D.c₀ p =
      if p = q then (D.V α p * star (D.V α q)) • 1 else 0 := by
    intro p q
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star _), ← smul_add,
      c₀_car]
    split_ifs <;> simp
  simp_rw [← Finset.sum_add_distrib, h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, vsq]
  congr 1; push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- The coupling of one spin-orbital is bounded by the norm of its amplitudes. -/
lemma norm_coupling_le (α : Fin m) : ‖(d α)ᴴ * D.B α + (D.B α)ᴴ * d α‖ ≤ √(D.vsq α) := by
  have hv0 : 0 ≤ D.vsq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hv0.eq_or_lt with h0 | h0
  · have hB : D.B α = 0 := by
      rw [B]; refine Finset.sum_eq_zero fun p _ => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm p
        (Finset.mem_univ _)
      have h1 : D.V α p = 0 := by simpa using this
      rw [h1, zero_smul]
    rw [hB, ← h0]; simp
  · set r := √(D.vsq α) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr h0
    have hrr : (r : ℂ) * r = D.vsq α := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    let b : Matrix (Occ m L) (Occ m L) ℂ := (r⁻¹ : ℂ) • D.B α
    have hb : D.B α = (r : ℂ) • b := by simp only [b]; rw [smul_smul, mul_inv_cancel₀ hr', one_smul]
    have key := norm_hybridization_le_one (A := Matrix (Occ m L) (Occ m L) ℂ) (d α) b
      (by rw [d, imp, ← mul_kronecker_mul, jw_sq, zero_kronecker])
      (by
        simp only [b]
        rw [smul_mul_smul_comm, B_eq, ← mul_kronecker_mul, B₀_sq, kronecker_zero, smul_zero])
      (by
        have h := jw_car α α
        rw [ite_eq_left rfl] at h
        rw [star_eq_conjTranspose, d, imp, conjTranspose_kronecker, conjTranspose_one,
          ← mul_kronecker_mul, ← mul_kronecker_mul, ← add_kronecker, one_mul, add_comm, h,
          one_kronecker_one])
      (by
        simp only [b]
        rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, B_eq,
          conjTranspose_kronecker, parity_conj, ← mul_kronecker_mul, ← mul_kronecker_mul, parity_sq,
          mul_comm (star _), ← smul_add, ← kronecker_add, B₀_car, kronecker_smul, one_kronecker_one,
          smul_smul, ← hrr]
        have : star (r⁻¹ : ℂ) = (r⁻¹ : ℂ) := by simp
        rw [this]
        have : (r⁻¹ : ℂ) * (r⁻¹ : ℂ) * ((r : ℂ) * r) = 1 := by field_simp
        rw [this, one_smul])
      (by
        simp only [b]
        rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, B_eq, d, imp, ← mul_kronecker_mul,
          ← mul_kronecker_mul, one_mul, mul_one, jw_parity, neg_kron])
      (by
        simp only [b]
        rw [star_eq_conjTranspose, conjTranspose_smul, mul_smul_comm, smul_mul_assoc, ← smul_neg,
          B_eq, d, imp, conjTranspose_kronecker, parity_conj, ← mul_kronecker_mul,
          ← mul_kronecker_mul, one_mul, mul_one, jw_parity, neg_kron])
    have e : (d α)ᴴ * D.B α + (D.B α)ᴴ * d α = (r : ℂ) • (star (d α) * b + star b * d α) := by
      rw [star_eq_conjTranspose, star_eq_conjTranspose]
      nth_rewrite 1 2 [hb]
      rw [conjTranspose_smul, mul_smul_comm, smul_mul_assoc, smul_add]; simp
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le key

/-- `v = Σ_α ‖V_α‖`. -/
noncomputable def v : ℝ := ∑ α, √(D.vsq α)

lemma norm_Hhyb_le : ‖D.Hhyb‖ ≤ D.v :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => D.norm_coupling_le α)

/-- The bath energy counts quasi-particles. -/
lemma Hbath_eq : D.Hbath =
    (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ (diagonal fun S => (D.en S : ℂ)) +
      (D.eb : ℂ) • 1 := by
  have h : ∀ p, (D.ε p : ℂ) • ((D.c₀ p)ᴴ * D.c₀ p) =
      diagonal (fun S => ((if p ∈ S then |D.ε p| else 0 : ℝ) : ℂ)) +
        ((if 0 < D.ε p then 0 else D.ε p : ℝ) : ℂ) • 1 := by
    intro p
    have hn := jw_number p
    unfold c₀
    split_ifs with h
    · rw [hn, abs_of_pos h]
      ext S T; by_cases hST : S = T
      · subst hST; by_cases hp : p ∈ S <;> simp [hp]
      · simp [hST]
    · have hc := jw_car p p
      rw [ite_eq_left rfl] at hc
      rw [conjTranspose_conjTranspose, eq_sub_of_add_eq' hc, hn, abs_of_nonpos (not_lt.mp h)]
      ext S T; by_cases hST : S = T
      · subst hST; by_cases hp : p ∈ S <;> simp [hp]
      · simp [hST]
  have h1 : ∀ p, (D.ε p : ℂ) • ((D.c p)ᴴ * D.c p) = (1 : Matrix (Finset (Fin m)) _ ℂ) ⊗ₖ
      ((D.ε p : ℂ) • ((D.c₀ p)ᴴ * D.c₀ p)) := by
    intro p
    rw [c, conjTranspose_kronecker, parity_conj, ← mul_kronecker_mul, parity_sq, kronecker_smul]
  rw [Hbath]
  simp_rw [h1, h]
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← one_kronecker_one, eb, en]
  by_cases hT : T = T'
  · subst hT
    simp only [diagonal_apply_eq, Matrix.one_apply_eq, mul_one, Complex.ofReal_sum, mul_add]
    congr 1
    · congr 1
      have h2 : ∀ p, ((if p ∈ T then |D.ε p| else 0 : ℝ) : ℂ) =
          if p ∈ T then ((|D.ε p| : ℝ) : ℂ) else 0 := fun p => by split_ifs <;> simp
      simp [h2, Finset.sum_ite_mem]
    · ring
  · simp [hT]

end DiscreteModel

end ImpurityComplexity
