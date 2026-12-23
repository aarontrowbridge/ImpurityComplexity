import ImpurityComplexity.OrbIsoExists

/-!
# The static Hamiltonian is the compression of the quench Hamiltonian

`static_matrix`: `orbJ Φ` maps the impurity and the ancilla modes into the impurity and the bath, and
the Hamiltonian `HQ D` of the discrete model, restricted to its range, is `statH` with the overlaps
`gram` and the energies `emom` of the orbitals. Also the inner products and the remainder of the
combined orbitals `corb` in terms of `gram`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ : ℕ} {D : DiscreteModel m L} {E : ℝ}

/-! ## The overlaps of the orbitals -/

/-- The amplitudes of the channels as a matrix. -/
noncomputable def gmat (D : DiscreteModel m L) (E : ℝ) (n₀ : ℕ) : Matrix (Fin (Nch m n₀)) (Fin L) ℂ :=
  fun c p => gamp D E n₀ c p

lemma gram_eq : gram D E n₀ = gmat D E n₀ * (gmat D E n₀)ᴴ := by
  ext c c'; simp [gram, gmat, Matrix.mul_apply]

lemma emom_eq : emom D E n₀ =
    gmat D E n₀ * diagonal (fun p => ((|D.ε p| : ℝ) : ℂ)) * (gmat D E n₀)ᴴ := by
  ext c c'
  rw [Matrix.mul_apply, emom]
  simp only [mul_diagonal, gmat, conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma gram_posSemidef : (gram D E n₀).PosSemidef := by
  rw [gram_eq]; exact posSemidef_self_mul_conjTranspose _

lemma emom_posSemidef : (emom D E n₀).PosSemidef := by
  rw [emom_eq]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [posSemidef_diagonal_iff]
  intro p
  exact_mod_cast abs_nonneg (D.ε p)

lemma gram_herm : (gram D E n₀).IsHermitian := gram_posSemidef.isHermitian

lemma emom_herm : (emom D E n₀).IsHermitian := emom_posSemidef.isHermitian

lemma inner_orbV (c c' : Fin (Nch m n₀)) :
    ⟪orbV D E n₀ c, orbV D E n₀ c'⟫_ℂ = gram D E n₀ c c' := by
  rw [PiLp.inner_apply, gram]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [orbV, mul_comm]

lemma corb_apply (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (a : Fin M) (p : Fin L) :
    corb D E U a p = ∑ c, conj (U a c) * conj (gamp D E n₀ c p) := by
  simp [corb, orbV, WithLp.ofLp_sum]

variable {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}

lemma inner_corb_orbV (a : Fin M) (c : Fin (Nch m n₀)) :
    ⟪corb D E U a, orbV D E n₀ c⟫_ℂ = (U * gram D E n₀) a c := by
  rw [corb, sum_inner, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [inner_smul_left, inner_orbV, Complex.conj_conj]

/-- The overlaps of the combined orbitals. -/
lemma corb_inner (a b : Fin M) :
    ⟪corb D E U a, corb D E U b⟫_ℂ = (U * gram D E n₀ * Uᴴ) a b := by
  have h : corb D E U b = ∑ c, conj (U b c) • orbV D E n₀ c := rfl
  rw [h, inner_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inner_smul_right, inner_corb_orbV, conjTranspose_apply, RCLike.star_def, mul_comm]

lemma orthonormal_corb (hU : U * gram D E n₀ * Uᴴ = 1) : Orthonormal ℂ (corb D E U) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [corb_inner, hU, Matrix.one_apply]

/-- The part of an orbital outside the span of the combined orbitals. -/
lemma rest_corb (hU : U * gram D E n₀ * Uᴴ = 1) (c : Fin (Nch m n₀)) :
    ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ^ 2 =
      ((gram D E n₀ - gram D E n₀ * Uᴴ * U * gram D E n₀) c c).re := by
  set G := gram D E n₀ with hG
  set v := orbV D E n₀ c
  set x : Fin M → ℂ := fun a => (U * G) a c with hx
  have he := orthonormal_corb hU
  have h1 : ∀ a, ⟪corb D E U a, v⟫_ℂ = x a := fun a => inner_corb_orbV a c
  simp only [h1]
  set w := ∑ a, x a • corb D E U a with hw
  have h2 : ⟪w, w⟫_ℂ = ∑ a, conj (x a) * x a := by
    rw [hw, he.inner_sum]
  have h3 : ⟪w, v⟫_ℂ = ∑ a, conj (x a) * x a := by
    rw [hw, sum_inner]
    exact Finset.sum_congr rfl fun a _ => by rw [inner_smul_left, h1]
  have h4 : ⟪v, w⟫_ℂ = ∑ a, conj (x a) * x a := by
    rw [← inner_conj_symm, h3, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  have h5 : (G * Uᴴ * U * G) c c = ∑ a, conj (x a) * x a := by
    have h6 : G * Uᴴ = (U * G)ᴴ := by rw [conjTranspose_mul, gram_herm.eq]
    rw [h6, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_apply, RCLike.star_def]
  have h7 : ‖v - w‖ ^ 2 = (⟪v - w, v - w⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h7, inner_sub_left, inner_sub_right, inner_sub_right, h2, h3, h4, Matrix.sub_apply, h5,
    inner_orbV]
  simp [hG]

/-! ## Intertwining with `orbJ` -/

variable {e : Fin M → EuclideanSpace ℂ (Fin L)} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}

lemma orbJ_iso (hΦ : OrbIso e Φ) : (orbJ (m := m) Φ)ᴴ * orbJ Φ = (1 : Matrix (Occ m M) (Occ m M) ℂ) := by
  rw [orbJ, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hΦ.iso,
    one_kronecker_one]

lemma ext_orbJ (X : IOp m) : ext (Fin L) X * orbJ Φ = orbJ Φ * ext (Fin M) X := by
  rw [ext, ext, orbJ, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

lemma ef_orbJ (hΦ : OrbIso e Φ) (P : IOp m) (p : Fin L) :
    ef P p * orbJ Φ = orbJ Φ * ∑ a, e a p • ef P a := by
  have h1 := hΦ.ann (EuclideanSpace.single p 1)
  have h2 := bmode_single (L := L) p
  have h3 : ∀ a, ⟪EuclideanSpace.single p (1 : ℂ), e a⟫_ℂ = e a p := fun a => by
    rw [EuclideanSpace.inner_single_left]; simp
  simp only [h2, h3] at h1
  have h4 : ∀ (Y : Fin M → Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ) (Z : IOp m),
      Z ⊗ₖ ∑ k, Y k = ∑ k, Z ⊗ₖ Y k := fun Y Z => by
    ext x y; simp [Matrix.sum_apply, Finset.mul_sum]
  rw [ef, orbJ, ← mul_kronecker_mul, h1, Matrix.mul_one, Matrix.mul_sum, Matrix.mul_sum, h4]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, kronecker_smul, ef, ← mul_kronecker_mul, Matrix.one_mul]

lemma bf_orbJ (hΦ : OrbIso e Φ) (P : IOp m) {n : ℕ} (f : Fin n → Fin L → ℂ) (c : Fin n) :
    bf P f c * orbJ Φ = orbJ Φ * bf P (fun c a => ∑ p, f c p * e a p) c := by
  simp only [bf, Matrix.sum_mul, Matrix.smul_mul, ef_orbJ hΦ, Matrix.mul_sum, Matrix.mul_smul,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

lemma iso_sandwich {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] {J : Matrix a b ℂ}
    (hJ : Jᴴ * J = 1) {X Y : Matrix a a ℂ} {X' Y' : Matrix b b ℂ} (hX : X * J = J * X')
    (hY : Y * J = J * Y') :
    Jᴴ * (Xᴴ * Y) * J = X'ᴴ * Y' := by
  have h1 : Jᴴ * Xᴴ = X'ᴴ * Jᴴ := by rw [← conjTranspose_mul, hX, conjTranspose_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
    ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]

/-! ## The coefficients -/

lemma corb_eq (a : Fin M) (p : Fin L) : corb D E U a p = conj ((U * gmat D E n₀) a p) := by
  rw [corb_apply, Matrix.mul_apply, map_sum]
  simp [gmat]

lemma amp1_eq (c : Fin (m + m)) (p : Fin L) : amp1 D c p = gamp D E n₀ (ch0 n₀ c) p := by
  simp [amp1, gamp, amp, gch, gφ, chp_ch0]

lemma coef_bf (c : Fin (m + m)) (a : Fin M) :
    ∑ p, amp1 D c p * corb D E U a p = (gram D E n₀ * Uᴴ) (ch0 n₀ c) a := by
  have h : gram D E n₀ * Uᴴ = gmat D E n₀ * (U * gmat D E n₀)ᴴ := by
    rw [gram_eq, conjTranspose_mul, Matrix.mul_assoc]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [amp1_eq (E := E) (n₀ := n₀), corb_eq, conjTranspose_apply, RCLike.star_def]
  rfl

lemma coef_Hq (a b : Fin M) :
    ∑ p, ((|D.ε p| : ℝ) : ℂ) * (conj (corb D E U a p) * corb D E U b p) =
      (U * emom D E n₀ * Uᴴ) a b := by
  have h : U * emom D E n₀ * Uᴴ = (U * gmat D E n₀) * diagonal (fun p => ((|D.ε p| : ℝ) : ℂ)) *
      (U * gmat D E n₀)ᴴ := by
    rw [emom_eq, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_diagonal, corb_eq, corb_eq, Complex.conj_conj, conjTranspose_apply, RCLike.star_def]
  ring

/-! ## The static matrix -/

lemma sandwich_ext (hΦ : OrbIso e Φ) (X : IOp m) :
    (orbJ Φ)ᴴ * ext (Fin L) X * orbJ Φ = ext (Fin M) X := by
  rw [Matrix.mul_assoc, ext_orbJ, ← Matrix.mul_assoc, orbJ_iso hΦ, Matrix.one_mul]

lemma sandwich_Hq (hΦ : OrbIso e Φ) (P : IOp m) (w : Fin L → ℝ) :
    (orbJ Φ)ᴴ * Hq P w * orbJ Φ =
      ∑ a, ∑ b, (∑ p, (w p : ℂ) * (conj (e a p) * e b p)) • ((ef P a)ᴴ * ef P b) := by
  rw [Hq, Matrix.mul_sum, Matrix.sum_mul]
  have h1 : ∀ p, (orbJ Φ)ᴴ * ((w p : ℂ) • ((ef P p)ᴴ * ef P p)) * orbJ Φ =
      ∑ a, ∑ b, ((w p : ℂ) * (conj (e a p) * e b p)) • ((ef P a)ᴴ * ef P b) := fun p => by
    rw [Matrix.mul_smul, Matrix.smul_mul, iso_sandwich (orbJ_iso hΦ) (ef_orbJ hΦ P p) (ef_orbJ hΦ P p),
      conjTranspose_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, RCLike.star_def]
    congr 1; ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_smul]

/-- **The static Hamiltonian.** On the range of `orbJ Φ` the Hamiltonian `HQ D` of the discrete
    model acts as `statH` with the overlaps `gram` and the energies `emom` of the orbitals. -/
theorem static_matrix (hh : HasPar (parity (Fin m)) D.Himp false) (hΦ : OrbIso (corb D E U) Φ) :
    (orbJ Φ)ᴴ * HQ D * orbJ Φ = statH D.Himp U (gram D E n₀) (emom D E n₀) := by
  let s := mstep D.Himp hh 0 le_rfl 1 false (by simp [HasPar, sg])
  have h1 : s.h = D.Himp := rfl
  have h2 : s.O = chO m := rfl
  have h3 : s.on = true := rfl
  have e1 : HQ D = ext (Fin L) D.Himp + ∑ c, ((ext (Fin L) (chO m c))ᴴ *
      bf (parity (Fin m)) (amp1 D) c + (bf (parity (Fin m)) (amp1 D) c)ᴴ * ext (Fin L) (chO m c)) +
      Hq (parity (Fin m)) (fun p => |D.ε p|) := by
    rw [← HS_eq s h1 h2 h3, HS, h1, h2, ite_eq_left h3]
  have e2 : ∀ c, bf (parity (Fin m)) (amp1 D) c * orbJ Φ =
      orbJ Φ * bf (parity (Fin m)) (fun c a => (gram D E n₀ * Uᴴ) (ch0 n₀ c) a) c := fun c => by
    rw [bf_orbJ hΦ]
    simp only [coef_bf]
  clear_value s
  rw [e1, statH, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    sandwich_ext hΦ, sandwich_Hq hΦ, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun c _ => ?_))
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  · rw [Matrix.mul_add, Matrix.add_mul, iso_sandwich (orbJ_iso hΦ) (ext_orbJ _) (e2 c),
      iso_sandwich (orbJ_iso hΦ) (e2 c) (ext_orbJ _)]
  · exact congrArg (· • ((ef (parity (Fin m)) a)ᴴ * ef (parity (Fin m)) b)) (coef_Hq a b)

lemma statH_herm {h : IOp m} (hh : h.IsHermitian) (G : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ)
    {W : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} (hW : W.IsHermitian) :
    (statH h U G W).IsHermitian := by
  have h1 : (U * W * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hW.eq,
      Matrix.mul_assoc]
  set g : Fin (m + m) → Fin M → ℂ := fun c a => (G * Uᴴ) (ch0 n₀ c) a
  set X : Fin (m + m) → Matrix (Occ m M) (Occ m M) ℂ := fun c => ext (Fin M) (chO m c)
  set Y : Fin (m + m) → Matrix (Occ m M) (Occ m M) ℂ := fun c => bf (parity (Fin m)) g c
  set Z : Fin M → Fin M → Matrix (Occ m M) (Occ m M) ℂ := fun a b =>
    (ef (parity (Fin m)) a)ᴴ * ef (parity (Fin m)) b
  have e1 : statH h U G W = ext (Fin M) h + ∑ c, ((X c)ᴴ * Y c + (Y c)ᴴ * X c) +
      ∑ a, ∑ b, (U * W * Uᴴ) a b • Z a b := rfl
  have e2 : ∀ c, ((X c)ᴴ * Y c + (Y c)ᴴ * X c)ᴴ = (X c)ᴴ * Y c + (Y c)ᴴ * X c := fun c => by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, add_comm]
  have e3 : ∀ a b, ((U * W * Uᴴ) a b • Z a b)ᴴ = (U * W * Uᴴ) b a • Z b a := fun a b => by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, ← h1.apply a b]
    simp [Z]
  rw [IsHermitian, e1, conjTranspose_add, conjTranspose_add, ext_H, hh.eq, conjTranspose_sum,
    conjTranspose_sum]
  simp only [e2, conjTranspose_sum, e3]
  rw [Finset.sum_comm (f := fun a b => (U * W * Uᴴ) b a • Z b a)]

/-! ## With fewer than `K` quanta -/

lemma keep_sandwich (hΦ : OrbIso e Φ) (K : ℕ) (X : Matrix (Occ m L) (Occ m L) ℂ) :
    (orbK K Φ)ᴴ * keep K X * orbK K Φ = keep K ((orbJ Φ)ᴴ * X * orbJ Φ) := by
  ext x y
  simp only [keep, orbK, Matrix.mul_apply, Matrix.submatrix_apply, conjTranspose_apply]
  rw [← sum_kept K (fun w => (∑ z, star (orbJ Φ z x.1) * X z w) * orbJ Φ w y.1) ?_]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sum_kept K (fun z => star (orbJ Φ z x.1) * X z w.1) ?_]
    intro z hz
    have : orbJ Φ z x.1 = 0 := by
      by_contra h
      exact hz (orbJ_card hΦ h ▸ x.2)
    simp [this]
  · intro w hw
    have : orbJ Φ w y.1 = 0 := by
      by_contra h
      exact hw (orbJ_card hΦ h ▸ y.2)
    simp [this]

lemma orbK_iso (hΦ : OrbIso e Φ) (K : ℕ) :
    (orbK (m := m) K Φ)ᴴ * orbK K Φ = (1 : Matrix (Kept m M K) (Kept m M K) ℂ) := by
  have h1 := keep_sandwich (m := m) hΦ K 1
  rw [keep, submatrix_one _ Subtype.val_injective, Matrix.mul_one, Matrix.mul_one, orbJ_iso hΦ] at h1
  rw [h1, keep, submatrix_one _ Subtype.val_injective]

/-- `static_matrix` with fewer than `K` quanta. -/
theorem static_matrix_keep (hh : HasPar (parity (Fin m)) D.Himp false) (hΦ : OrbIso (corb D E U) Φ)
    (K : ℕ) : (orbK K Φ)ᴴ * keep K (HQ D) * orbK K Φ =
      keep K (statH D.Himp U (gram D E n₀) (emom D E n₀)) := by
  rw [keep_sandwich hΦ, static_matrix hh hΦ]

end ImpurityComplexity.Quench
