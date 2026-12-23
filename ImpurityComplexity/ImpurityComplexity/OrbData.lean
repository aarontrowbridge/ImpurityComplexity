import ImpurityComplexity.GroundIso
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Orthonormal combinations of few orbitals

`exists_orbData`: for a positive matrix `G` of overlaps the eigenvectors with eigenvalue at least `ϑ`,
divided by the root of the eigenvalue, are rows `U` with `U G Uᴴ = 1`; the remainder is at most `ϑ`.
`OrbData.perturb`: a small change of `G` needs a small change of `U`. `statH_sub_le`: the static
Hamiltonian depends continuously on its coefficients.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L M n₀ N : ℕ}

/-! ## Entries and norms -/

section entries
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- Entries of a product. -/
lemma entry_mul_le {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {x y : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ x)
    (hY : ∀ i j, ‖Y i j‖ ≤ y) (i : a) (j : c) :
    ‖(X * Y) i j‖ ≤ Fintype.card b * (x * y) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
  rw [norm_mul]
  exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ((norm_nonneg _).trans (hX i k))

lemma entry_H_le {X : Matrix a b ℂ} {x : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ x) (i : b) (j : a) :
    ‖Xᴴ i j‖ ≤ x := by
  rw [conjTranspose_apply, norm_star]; exact hX j i

variable [DecidableEq a]

lemma norm_single_le (i j : a) (z : ℂ) : ‖Matrix.single i j z‖ ≤ ‖z‖ := by
  have h : ‖Matrix.single i j z‖ * ‖Matrix.single i j z‖ ≤ ‖z‖ * ‖z‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_single, single_mul_single_same,
      ← diagonal_single, l2_opNorm_diagonal, Pi.norm_single, norm_mul, norm_star]
  exact abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _) |>.2

/-- The operator norm is at most the sum of the entries. -/
lemma norm_le_entries {X : Matrix a a ℂ} {x : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ x) :
    ‖X‖ ≤ (Fintype.card a : ℝ) ^ 2 * x := by
  conv_lhs => rw [matrix_eq_sum_single X]
  refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
    (norm_single_le i j _).trans (hX i j)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- Restriction to some configurations does not increase the norm. -/
lemma norm_submatrix_val_le (p : a → Prop) [DecidablePred p] (X : Matrix a a ℂ) :
    ‖X.submatrix (Subtype.val : {x // p x} → a) (Subtype.val : {x // p x} → a)‖ ≤ ‖X‖ := by
  set J : Matrix a {x // p x} ℂ := (1 : Matrix a a ℂ).submatrix id Subtype.val with hJ
  have h1 : Jᴴ * J = 1 := by
    ext i j
    simp [hJ, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, eq_comm]
  have h2 : ‖J‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self J
    rw [h1] at h
    nlinarith [norm_nonneg J, norm_one_matrix_le (n := {x // p x})]
  have h3 : X.submatrix (Subtype.val : {x // p x} → a) (Subtype.val : {x // p x} → a) =
      Jᴴ * (X * J) := by
    ext i j
    simp [hJ, Matrix.mul_apply, Matrix.one_apply]
  rw [h3]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h2))

end entries

/-- Truncation does not increase the norm. -/
lemma norm_keep_le (K : ℕ) (X : Matrix (Occ m L) (Occ m L) ℂ) : ‖keep K X‖ ≤ ‖X‖ :=
  norm_submatrix_val_le (fun x : Occ m L => x.2.card < K) X

/-! ## Orthonormal combinations -/

/-- **Orthonormal combinations of the orbitals**, at most as many as there are orbitals. -/
theorem exists_orbData {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosSemidef) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ (M : ℕ) (U : Matrix (Fin M) (Fin N) ℂ), M ≤ N ∧ OrbData G U ϑ (1 / √ϑ) := by
  set lam := hG.1.eigenvalues with hlam
  set V : Matrix (Fin N) (Fin N) ℂ := ↑hG.1.eigenvectorUnitary with hV
  have hs : G = V * diagonal (fun i => (lam i : ℂ)) * Vᴴ := hG.1.spectral_theorem
  have hVV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hG.1.eigenvectorUnitary.2
  have hVV' : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hG.1.eigenvectorUnitary.2
  -- the large eigenvalues
  let s := Fintype.card {i // ϑ ≤ lam i}
  let e : Fin s ≃ {i // ϑ ≤ lam i} := (Fintype.equivFin _).symm
  have hpos : ∀ a : Fin s, 0 < lam (e a) := fun a => hϑ.trans_le (e a).2
  let R : Matrix (Fin s) (Fin N) ℂ := fun a i => if (e a).1 = i then ((√(lam i))⁻¹ : ℝ) else 0
  have hR : R * diagonal (fun i => (lam i : ℂ)) * Rᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (e a).1]
    · rw [mul_diagonal, conjTranspose_apply]
      by_cases hab : a = b
      · subst hab
        have h1 : √(lam (e a)) ≠ 0 := (Real.sqrt_pos.mpr (hpos a)).ne'
        have h2 : (√(lam (e a)))⁻¹ * lam (e a) * (√(lam (e a)))⁻¹ = 1 := by
          nth_rewrite 2 [← Real.mul_self_sqrt (hpos a).le]; field_simp
        simp only [R, ite_true, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply_eq]
        exact_mod_cast h2
      · have : (e b).1 ≠ (e a).1 := fun h => hab (e.injective (Subtype.ext h.symm))
        simp [R, this, hab]
    · intro i _ hi
      rw [mul_diagonal]; simp [R, hi.symm]
    · simp
  have hRR : diagonal (fun i => (lam i : ℂ)) * Rᴴ * R * diagonal (fun i => (lam i : ℂ)) =
      diagonal fun i => if ϑ ≤ lam i then (lam i : ℂ) else 0 := by
    ext i j
    rw [mul_diagonal, Matrix.mul_apply, diagonal_apply]
    simp only [diagonal_mul, conjTranspose_apply]
    by_cases hi : ϑ ≤ lam i
    · have h0 : 0 < lam i := hϑ.trans_le hi
      rw [Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
      · have h1 : (e (e.symm ⟨i, hi⟩)).1 = i := by rw [e.apply_symm_apply]
        simp only [R, h1, ite_true, hi]
        by_cases hij : i = j
        · subst hij
          have h2 : lam i * (√(lam i))⁻¹ * (√(lam i))⁻¹ * lam i = lam i := by
            have h3 : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
            nth_rewrite 1 [← Real.mul_self_sqrt h0.le]; field_simp
          simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
          exact_mod_cast h2
        · simp [hij]
      · intro a _ ha
        have : (e a).1 ≠ i := fun h =>
          ha (e.injective (Subtype.ext (by rw [e.apply_symm_apply]; exact h)))
        simp [R, this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro a _
        have : (e a).1 ≠ i := fun h => hi (h ▸ (e a).2)
        simp [R, this]
  have hentry : ∀ i j, ‖V i j‖ ≤ 1 := fun i j =>
    (norm_apply_le_l2_opNorm V i j).trans (norm_le_one_of_unitary hVV)
  refine ⟨s, R * Vᴴ, ?_, ?_, fun c => ?_, fun a c => ?_⟩
  · exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
  · calc R * Vᴴ * G * (R * Vᴴ)ᴴ =
          R * (Vᴴ * V) * diagonal (fun i => (lam i : ℂ)) * (Vᴴ * V) * Rᴴ := by
          conv_lhs => rw [hs]
          rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, Matrix.mul_one, hR]
  · have h1 : G - G * (R * Vᴴ)ᴴ * (R * Vᴴ) * G =
        V * diagonal (fun i => if ϑ ≤ lam i then (0 : ℂ) else lam i) * Vᴴ := by
      have h2 : G * (R * Vᴴ)ᴴ * (R * Vᴴ) * G = V * (diagonal (fun i => (lam i : ℂ)) * (Vᴴ * V) *
          Rᴴ * R * (Vᴴ * V) * diagonal (fun i => (lam i : ℂ))) * Vᴴ := by
        conv_lhs => rw [hs]
        rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [h2, hVV, Matrix.mul_one, Matrix.mul_one, hRR]
      conv_lhs => rw [hs]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext i; split_ifs <;> simp
    have h3 : ((G - G * (R * Vᴴ)ᴴ * (R * Vᴴ) * G) c c).re =
        ∑ i, ‖V c i‖ ^ 2 * (if ϑ ≤ lam i then 0 else lam i) := by
      rw [h1, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_diagonal, conjTranspose_apply, mul_right_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      split_ifs
      · simp
      · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ∑ i, ‖V c i‖ ^ 2 = 1 := by
      have h5 := congrFun (congrFun hVV' c) c
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h5
      have h6 : ∑ i, V c i * Vᴴ i c = ((∑ i, ‖V c i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [h6] at h5; exact_mod_cast h5
    rw [h3]
    calc _ ≤ ∑ i, ‖V c i‖ ^ 2 * ϑ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          split_ifs with h
          · exact hϑ.le
          · exact (not_le.mp h).le
      _ = ϑ := by rw [← Finset.sum_mul, h4, one_mul]
  · have h1 : (R * Vᴴ) a c = ((√(lam (e a)))⁻¹ : ℝ) * star (V c (e a)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e a).1]
      · simp [R]
      · intro i _ hi; simp [R, hi.symm]
      · simp
    rw [h1, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    refine (mul_le_of_le_one_right (by positivity) (hentry _ _)).trans ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr hϑ) (Real.sqrt_le_sqrt (e a).2)

/-- There are at most as many orthonormal combinations as orbitals. -/
lemma OrbData.le {G : Matrix (Fin N) (Fin N) ℂ} {U : Matrix (Fin M) (Fin N) ℂ} {ϑ u : ℝ}
    (h : OrbData G U ϑ u) : M ≤ N := by
  have h1 : (U * (G * Uᴴ)).rank = M := by
    rw [← Matrix.mul_assoc, h.orth, rank_one, Fintype.card_fin]
  rw [← h1]
  exact (rank_mul_le_left _ _).trans (U.rank_le_width)

/-- The inverse root of a matrix near `1`. -/
lemma exists_inv_sqrt {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) {δ : ℝ}
    (h : ‖A - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    ∃ T : Matrix (Fin M) (Fin M) ℂ, Tᴴ = T ∧ T * A * T = 1 ∧ ‖T - 1‖ ≤ δ := by
  have hs : IsSelfAdjoint A := hA
  have hsp : ∀ x ∈ spectrum ℝ A, |x - 1| ≤ δ := by
    intro x hx
    have h1 := norm_apply_le_norm_cfc (fun x : ℝ => x - 1) A hx (by fun_prop) hs
    rw [cfc_sub (fun x : ℝ => x) (fun _ => 1) A, cfc_id' ℝ A, cfc_const_one ℝ A] at h1
    exact h1.trans h
  have hlow : ∀ x ∈ spectrum ℝ A, 1 / 2 ≤ x := fun x hx => by
    have := (abs_le.mp (hsp x hx)).1; linarith
  have hc : ContinuousOn (fun x : ℝ => (√x)⁻¹) (spectrum ℝ A) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx =>
      (Real.sqrt_pos.mpr (by linarith [hlow x hx])).ne'
  refine ⟨cfc (fun x : ℝ => (√x)⁻¹) A, ?_, ?_, ?_⟩
  · exact (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => (√x)⁻¹) A).star_eq
  · have h1 : cfc (fun x : ℝ => (√x)⁻¹) A * A * cfc (fun x : ℝ => (√x)⁻¹) A =
        cfc (fun x : ℝ => (√x)⁻¹ * x * (√x)⁻¹) A := by
      rw [cfc_mul (fun x : ℝ => (√x)⁻¹ * x) (fun x => (√x)⁻¹) A (hc.mul continuousOn_id) hc,
        cfc_mul (fun x : ℝ => (√x)⁻¹) (fun x => x) A hc continuousOn_id, cfc_id' ℝ A]
    rw [h1, ← cfc_const_one ℝ A]
    refine cfc_congr fun x hx => ?_
    have h0 : 0 < x := by linarith [hlow x hx]
    have h2 : √x ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    show (√x)⁻¹ * x * (√x)⁻¹ = 1
    nth_rewrite 2 [← Real.mul_self_sqrt h0.le]; field_simp
  · have h1 : cfc (fun x : ℝ => (√x)⁻¹) A - 1 = cfc (fun x : ℝ => (√x)⁻¹ - 1) A := by
      rw [cfc_sub (fun x : ℝ => (√x)⁻¹) (fun _ => 1) A hc continuousOn_const, cfc_const_one ℝ A]
    rw [h1]
    refine norm_cfc_le ((norm_nonneg _).trans h) fun x hx => ?_
    have h0 := hlow x hx
    have h2 : 0 < √x := Real.sqrt_pos.mpr (by linarith)
    have h3 : √x * √x = x := Real.mul_self_sqrt (by linarith)
    have h4 : 1 / 2 ≤ √x := by nlinarith
    have h5 : (√x)⁻¹ - 1 = (1 - x) / (√x + x) := by
      have : ∀ y : ℝ, 0 < y → y⁻¹ - 1 = (1 - y * y) / (y + y * y) := fun y hy => by
        field_simp; ring
      rw [this _ h2, h3]
    rw [h5, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < √x + x by linarith), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans (hsp x hx)

/-- **A small change of the overlaps needs a small change of the combinations.** -/
theorem OrbData.perturb {G G' : Matrix (Fin N) (Fin N) ℂ} {U : Matrix (Fin M) (Fin N) ℂ}
    {ϑ u γ κ : ℝ} (h : OrbData G U ϑ u) (hG' : G'.IsHermitian) (h1 : ∀ c c', ‖G' c c' - G c c'‖ ≤ κ)
    (h2 : ∀ c c', ‖G c c'‖ ≤ γ) (hu : 1 ≤ u) (hγ : 1 ≤ γ)
    (hκ : 16 * (N : ℝ) ^ 8 * u ^ 4 * γ ^ 2 * κ ≤ min ϑ 1) :
    ∃ U' : Matrix (Fin M) (Fin N) ℂ, U' * G' * U'ᴴ = 1 ∧
      (∀ a c, ‖U' a c - U a c‖ ≤ (N : ℝ) ^ 5 * u ^ 3 * κ) ∧
      ∀ c, ((G' - G' * U'ᴴ * U' * G') c c).re ≤ 2 * ϑ := by
  have hMN := h.le
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    obtain rfl : M = 0 := Nat.le_zero.mp hMN
    exact ⟨U, Subsingleton.elim _ _, fun a => a.elim0, fun c => c.elim0⟩
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (h1 ⟨0, h0⟩ ⟨0, h0⟩)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h0
  have hM : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hκ1 := hκ.trans (min_le_right _ _)
  have hκϑ := hκ.trans (min_le_left _ _)
  have hu0 : 0 < u := by linarith
  have hγ0 : 0 < γ := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  -- monomials in the small quantity
  have mono : ∀ (i j k : ℕ), i ≤ 8 → j ≤ 4 → k ≤ 2 →
      (N : ℝ) ^ i * u ^ j * γ ^ k * κ ≤ (N : ℝ) ^ 8 * u ^ 4 * γ ^ 2 * κ := by
    intro i j k hi hj hk
    have a1 : (N : ℝ) ^ i ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN hi
    have a2 : u ^ j ≤ u ^ 4 := pow_le_pow_right₀ hu hj
    have a3 : γ ^ k ≤ γ ^ 2 := pow_le_pow_right₀ hγ hk
    gcongr
  have hκ2 : κ ≤ 1 := by have := mono 0 0 0 (by norm_num) (by norm_num) (by norm_num); linarith
  -- the overlaps of the old combinations
  set δ : ℝ := (N : ℝ) ^ 4 * u ^ 2 * κ with hδ
  have hδ1 : δ ≤ 1 / 2 := by have := mono 4 2 0 (by norm_num) (by norm_num) (by norm_num); linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hd : ∀ c c', ‖(G' - G) c c'‖ ≤ κ := h1
  have hA : ‖U * G' * Uᴴ - 1‖ ≤ δ := by
    rw [← h.orth, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine (norm_le_entries (entry_mul_le (entry_mul_le h.bound hd) (entry_H_le h.bound))).trans ?_
    simp only [Fintype.card_fin]
    calc (M : ℝ) ^ 2 * (N * (N * (u * κ) * u)) ≤ (N : ℝ) ^ 2 * (N * (N * (u * κ) * u)) := by
          gcongr
      _ = δ := by rw [hδ]; ring
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_inv_sqrt (isHermitian_mul_mul_conjTranspose U hG') hA hδ1
  set d : ℝ := (N : ℝ) ^ 5 * u ^ 3 * κ with hdd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ u := by
    have := mono 5 3 0 (by norm_num) (by norm_num) (by norm_num); linarith
  have hU' : ∀ a c, ‖(T * U - U) a c‖ ≤ d := by
    intro a c
    have e : T * U - U = (T - 1) * U := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [e]
    refine (entry_mul_le (fun i j => (norm_apply_le_l2_opNorm _ i j).trans hT3) h.bound a c).trans ?_
    rw [Fintype.card_fin]
    calc (M : ℝ) * (δ * u) ≤ N * (δ * u) := by gcongr
      _ = d := by rw [hδ, hdd]; ring
  have hUu : ∀ a c, ‖(T * U) a c‖ ≤ 2 * u := fun a c => by
    have e : (T * U) a c = (T * U - U) a c + U a c := by rw [Matrix.sub_apply]; ring
    rw [e]
    exact (norm_add_le_of_le (hU' a c) (h.bound a c)).trans (by linarith)
  refine ⟨T * U, ?_, hU', fun c => ?_⟩
  · calc T * U * G' * (T * U)ᴴ = T * (U * G' * Uᴴ) * T := by
          rw [conjTranspose_mul, hT1]; simp only [Matrix.mul_assoc]
      _ = 1 := hT2
  · have hG'γ : ∀ i j, ‖G' i j‖ ≤ 2 * γ := fun i j => by
      have e : G' i j = (G' - G) i j + G i j := by rw [Matrix.sub_apply]; ring
      rw [e]
      exact (norm_add_le_of_le (hd i j) (h2 i j)).trans (by linarith)
    have hP' : ∀ i j, ‖((T * U)ᴴ * (T * U)) i j‖ ≤ 4 * N * u ^ 2 := fun i j => by
      refine (entry_mul_le (entry_H_le hUu) hUu i j).trans ?_
      rw [Fintype.card_fin]
      calc (M : ℝ) * (2 * u * (2 * u)) ≤ N * (2 * u * (2 * u)) := by gcongr
        _ = _ := by ring
    have hP : ∀ i j, ‖(Uᴴ * U) i j‖ ≤ N * u ^ 2 := fun i j => by
      refine (entry_mul_le (entry_H_le h.bound) h.bound i j).trans ?_
      rw [Fintype.card_fin]
      calc (M : ℝ) * (u * u) ≤ N * (u * u) := by gcongr
        _ = _ := by ring
    have hPd : ∀ i j, ‖((T * U)ᴴ * (T * U) - Uᴴ * U) i j‖ ≤ 3 * N * u * d := fun i j => by
      have e : (T * U)ᴴ * (T * U) - Uᴴ * U = (T * U - U)ᴴ * (T * U) + Uᴴ * (T * U - U) := by
        rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [e, Matrix.add_apply]
      refine (norm_add_le_of_le (entry_mul_le (entry_H_le hU') hUu i j)
        (entry_mul_le (entry_H_le h.bound) hU' i j)).trans ?_
      rw [Fintype.card_fin]
      calc (M : ℝ) * (d * (2 * u)) + M * (u * d) ≤ N * (d * (2 * u)) + N * (u * d) := by gcongr
        _ = _ := by ring
    have e : G' - G' * (T * U)ᴴ * (T * U) * G' = (G - G * Uᴴ * U * G) + ((G' - G) -
        ((G' - G) * ((T * U)ᴴ * (T * U)) * G' + G * ((T * U)ᴴ * (T * U) - Uᴴ * U) * G' +
          G * (Uᴴ * U) * (G' - G))) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have t1 := entry_mul_le (entry_mul_le hd hP') hG'γ c c
    have t2 := entry_mul_le (entry_mul_le h2 hPd) hG'γ c c
    have t3 := entry_mul_le (entry_mul_le h2 hP) hd c c
    rw [Fintype.card_fin] at t1 t2 t3
    have t4 := norm_sub_le_of_le (hd c c) (norm_add_le_of_le (norm_add_le_of_le t1 t2) t3)
    have m1 := mono 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    have m2 := mono 3 2 1 (by norm_num) (by norm_num) (by norm_num)
    have m3 := mono 8 4 2 (by norm_num) (by norm_num) (by norm_num)
    rw [e, Matrix.add_apply, Complex.add_re]
    refine (add_le_add (h.rest c) ((Complex.re_le_norm _).trans t4)).trans ?_
    rw [hdd]
    calc _ = ϑ + ((N : ℝ) ^ 0 * u ^ 0 * γ ^ 0 * κ + 9 * ((N : ℝ) ^ 3 * u ^ 2 * γ ^ 1 * κ) +
          6 * ((N : ℝ) ^ 8 * u ^ 4 * γ ^ 2 * κ)) := by ring
      _ ≤ 2 * ϑ := by linarith

/-! ## The static Hamiltonian -/

/-- **The static Hamiltonian is continuous in its coefficients.** -/
theorem statH_sub_le (h : IOp m) {U U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    {G W G' W' : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} {u γ κ : ℝ} (hu1 : 1 ≤ u)
    (hγ1 : 1 ≤ γ) (hU : ∀ a c, ‖U a c‖ ≤ u) (hU' : ∀ a c, ‖U' a c‖ ≤ u)
    (hG' : ∀ c c', ‖G' c c'‖ ≤ γ) (hW : ∀ c c', ‖W c c'‖ ≤ γ) (hW' : ∀ c c', ‖W' c c'‖ ≤ γ)
    (hκ : 0 ≤ κ) (dU : ∀ a c, ‖U a c - U' a c‖ ≤ κ) (dG : ∀ c c', ‖G c c' - G' c c'‖ ≤ κ)
    (dW : ∀ c c', ‖W c c' - W' c c'‖ ≤ κ) :
    ‖statH h U G W - statH h U' G' W'‖ ≤
      (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) * (u ^ 2 * γ * κ) := by
  have dU' : ∀ a c, ‖(U - U') a c‖ ≤ κ := dU
  have dG' : ∀ c c', ‖(G - G') c c'‖ ≤ κ := dG
  have dW' : ∀ c c', ‖(W - W') c c'‖ ≤ κ := dW
  have hu0 : 0 < u := by linarith
  have hγ0 : 0 < γ := by linarith
  -- the coefficients
  have c1 : ∀ c a, ‖(G * Uᴴ - G' * U'ᴴ) c a‖ ≤ 2 * (Nch m n₀ : ℝ) * (u ^ 2 * γ * κ) := by
    intro c a
    have e : G * Uᴴ - G' * U'ᴴ = (G - G') * Uᴴ + G' * (U - U')ᴴ := by
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, Matrix.add_apply]
    refine (norm_add_le_of_le (entry_mul_le dG' (entry_H_le hU) c a)
      (entry_mul_le hG' (entry_H_le dU') c a)).trans ?_
    rw [Fintype.card_fin]
    have a1 : κ * u ≤ u ^ 2 * γ * κ := by
      calc κ * u = u * 1 * 1 * κ := by ring
        _ ≤ u * u * γ * κ := by gcongr
        _ = _ := by ring
    have a2 : γ * κ ≤ u ^ 2 * γ * κ := by
      calc γ * κ = 1 * γ * κ := by ring
        _ ≤ _ := by gcongr; exact one_le_pow₀ hu1
    calc (Nch m n₀ : ℝ) * (κ * u) + Nch m n₀ * (γ * κ) ≤
        Nch m n₀ * (u ^ 2 * γ * κ) + Nch m n₀ * (u ^ 2 * γ * κ) := by gcongr
      _ = _ := by ring
  have c2 : ∀ a b, ‖(U * W * Uᴴ - U' * W' * U'ᴴ) a b‖ ≤
      3 * (Nch m n₀ : ℝ) ^ 2 * (u ^ 2 * γ * κ) := by
    intro a b
    have e : U * W * Uᴴ - U' * W' * U'ᴴ =
        (U - U') * W * Uᴴ + U' * (W - W') * Uᴴ + U' * W' * (U - U')ᴴ := by
      simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply]
    refine (norm_add_le_of_le (norm_add_le_of_le (entry_mul_le (entry_mul_le dU' hW) (entry_H_le hU) a b)
      (entry_mul_le (entry_mul_le hU' dW') (entry_H_le hU) a b))
      (entry_mul_le (entry_mul_le hU' hW') (entry_H_le dU') a b)).trans ?_
    rw [Fintype.card_fin]
    have a1 : κ * γ * u ≤ u ^ 2 * γ * κ := by
      calc κ * γ * u = u * 1 * γ * κ := by ring
        _ ≤ u * u * γ * κ := by gcongr
        _ = _ := by ring
    have a2 : u * κ * u ≤ u ^ 2 * γ * κ := by
      calc u * κ * u = u ^ 2 * 1 * κ := by ring
        _ ≤ _ := by gcongr
    calc _ = (Nch m n₀ : ℝ) ^ 2 * (κ * γ * u + u * κ * u + κ * γ * u) := by ring
      _ ≤ (Nch m n₀ : ℝ) ^ 2 * (u ^ 2 * γ * κ + u ^ 2 * γ * κ + u ^ 2 * γ * κ) := by gcongr
      _ = _ := by ring
  set P := parity (Fin m) with hP
  -- the difference of the couplings
  have hb : ∀ c, ‖bf P (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c -
      bf P (fun c a => (G' * U'ᴴ) (ch0 n₀ c) a) c‖ ≤
      M * (2 * (Nch m n₀ : ℝ) * (u ^ 2 * γ * κ)) := by
    intro c
    have e : bf P (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c -
        bf P (fun c a => (G' * U'ᴴ) (ch0 n₀ c) a) c =
        ∑ a, (G * Uᴴ - G' * U'ᴴ) (ch0 n₀ c) a • ef P a := by
      rw [bf, bf, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← sub_smul, Matrix.sub_apply]
    rw [e]
    refine (norm_comb_le _ fun a => norm_ef_le norm_parity_le a).trans
      ((Finset.sum_le_sum fun a _ => c1 _ a).trans_eq ?_)
    simp
  have hO : ∀ c, ‖ext (Fin M) (chO m c)‖ ≤ 1 := fun c =>
    (Exchange.norm_ext_le _).trans (chO_le c)
  have e : statH h U G W - statH h U' G' W' =
      ∑ c, ((ext (Fin M) (chO m c))ᴴ * (bf P (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c -
          bf P (fun c a => (G' * U'ᴴ) (ch0 n₀ c) a) c) +
        (bf P (fun c a => (G * Uᴴ) (ch0 n₀ c) a) c -
          bf P (fun c a => (G' * U'ᴴ) (ch0 n₀ c) a) c)ᴴ * ext (Fin M) (chO m c)) +
      ∑ a, ∑ b, (U * W * Uᴴ - U' * W' * U'ᴴ) a b • ((ef P a)ᴴ * ef P b) := by
    have a1 : ∀ a b c d f : Matrix (Occ m M) (Occ m M) ℂ,
        a + b + c - (a + d + f) = (b - d) + (c - f) := by
      intros; abel
    rw [statH, statH, a1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul, Matrix.sub_apply]
  rw [e]
  have s1 : ∀ X Y : Matrix (Occ m M) (Occ m M) ℂ, ‖Y‖ ≤ 1 →
      ‖Yᴴ * X + Xᴴ * Y‖ ≤ 2 * ‖X‖ := by
    intro X Y hY
    refine (norm_add_le _ _).trans ?_
    have b1 : ‖Yᴴ * X‖ ≤ ‖X‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by rwa [l2_opNorm_conjTranspose]))
    have b2 : ‖Xᴴ * Y‖ ≤ ‖X‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose]; exact mul_le_of_le_one_right (norm_nonneg _) hY
    linarith
  have s2 : ∀ a b : Fin M, ‖(ef P a)ᴴ * ef P b‖ ≤ 1 := by
    intro a b
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul (norm_ef_le norm_parity_le a) (norm_ef_le norm_parity_le b) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  refine (norm_add_le_of_le (norm_sum_le_of_le _ fun c _ => (s1 _ _ (hO c)).trans
    (mul_le_mul_of_nonneg_left (hb c) zero_le_two)) (norm_sum_le_of_le _ fun a _ =>
      norm_sum_le_of_le _ fun b _ => ?_)).trans_eq (b := (∑ _c : Fin (m + m),
        2 * ((M : ℝ) * (2 * (Nch m n₀ : ℝ) * (u ^ 2 * γ * κ)))) +
        ∑ _a : Fin M, ∑ _b : Fin M, 3 * (Nch m n₀ : ℝ) ^ 2 * (u ^ 2 * γ * κ)) ?_
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (s2 a b)).trans (c2 a b)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

end ImpurityComplexity.Quench
