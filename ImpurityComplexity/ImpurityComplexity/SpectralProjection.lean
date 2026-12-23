import ImpurityComplexity.GroundSpace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral projections in finite dimension

Every self-adjoint operator on a nonzero finite-dimensional space has a lowest eigenvalue, and for
every threshold a spectral projection. This is what diagonalizing the truncated Hamiltonian returns.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- An eigenbasis with real eigenvalues. -/
lemma exists_eigenbasis {H : F →L[ℂ] F} (hH : star H = H) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F) (l : Fin (Module.finrank ℂ F) → ℝ),
      ∀ i, H (b i) = (l i : ℂ) • b i := by
  have hs : (H : F →ₗ[ℂ] F).IsSymmetric := fun x y => proj_inner hH x y
  exact ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, fun i => hs.apply_eigenvectorBasis rfl i⟩

section
variable {n : ℕ} {H : F →L[ℂ] F} (b : OrthonormalBasis (Fin n) ℂ F) {l : Fin n → ℝ}

lemma coord_H (hH : star H = H) (hb : ∀ i, H (b i) = (l i : ℂ) • b i) (i : Fin n) (ψ : F) :
    ⟪b i, H ψ⟫_ℂ = l i * ⟪b i, ψ⟫_ℂ := by
  rw [← proj_inner hH, hb, inner_smul_left, Complex.conj_ofReal]

lemma form_eq (hH : star H = H) (hb : ∀ i, H (b i) = (l i : ℂ) • b i) (ψ : F) :
    (⟪ψ, H ψ⟫_ℂ).re = ∑ i, l i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord_H b hH hb, ← inner_conj_symm ψ, mul_left_comm, Complex.re_ofReal_mul,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma norm_sq_eq (ψ : F) : ‖ψ‖ ^ 2 = ∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 :=
  (b.sum_sq_norm_inner_right ψ).symm

end

theorem exists_isLowest [Nontrivial F] {H : F →L[ℂ] F} (hH : star H = H) : ∃ l, IsLowest H l := by
  obtain ⟨b, l, hb⟩ := exists_eigenbasis hH
  have hn : 0 < Module.finrank ℂ F := Module.finrank_pos
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ l ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨l i, fun ψ => ?_, b i, b.orthonormal.1 i, ?_⟩
  · rw [form_eq b hH hb, norm_sq_eq b, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ _)) (sq_nonneg _)
  · rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp

theorem exists_isSpectralBelow {H : F →L[ℂ] F} (hH : star H = H) (θ : ℝ) :
    ∃ P, IsSpectralBelow H P θ := by
  classical
  obtain ⟨b, l, hb⟩ := exists_eigenbasis hH
  let P : F →L[ℂ] F := ∑ i, if l i < θ then (innerSL ℂ (b i)).smulRight (b i) else 0
  have hc : ∀ i ψ, ⟪b i, P ψ⟫_ℂ = if l i < θ then ⟪b i, ψ⟫_ℂ else 0 := by
    intro i ψ
    have e : P ψ = ∑ j, (if l j < θ then ⟪b j, ψ⟫_ℂ else 0) • b j := by
      rw [show P ψ = ContinuousLinearMap.apply ℂ F ψ P from rfl, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
    simp
  have hext : ∀ {x y : F}, (∀ i, ⟪b i, x⟫_ℂ = ⟪b i, y⟫_ℂ) → x = y := fun {x y} h =>
    b.repr.injective (by ext i; simpa [b.repr_apply_apply] using h i)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff P P).mpr (fun x y => ?_) |>.symm
    rw [← b.sum_inner_mul_inner (P x) y, ← b.sum_inner_mul_inner x (P y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, ← inner_conj_symm (P x), hc, ← inner_conj_symm x]
    split_ifs <;> simp
  · ext ψ; refine hext fun i => ?_
    show ⟪b i, P (P ψ)⟫_ℂ = _
    rw [hc, hc]; split_ifs <;> rfl
  · ext ψ; refine hext fun i => ?_
    show ⟪b i, H (P ψ)⟫_ℂ = ⟪b i, P (H ψ)⟫_ℂ
    rw [coord_H b hH hb, hc, hc, coord_H b hH hb]; split_ifs <;> simp
  · intro ψ h h0
    rw [form_eq b hH hb, norm_sq_eq b, Finset.mul_sum]
    have hz : ∀ i, ¬ l i < θ → ⟪b i, ψ⟫_ℂ = 0 := fun i hi => by rw [← h, hc, ite_eq_right hi]
    obtain ⟨i, hi⟩ : ∃ i, ⟪b i, ψ⟫_ℂ ≠ 0 := by
      by_contra hh; push Not at hh
      exact h0 (hext fun i => by rw [hh, inner_zero_right])
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · by_cases hj : l j < θ
      · exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)
      · rw [hz j hj]; simp
    · have hi' : l i < θ := by by_contra hh; exact hi (hz i hh)
      have := norm_pos_iff.mpr hi
      exact mul_lt_mul_of_pos_right hi' (by positivity)
  · intro ψ h
    rw [form_eq b hH hb, norm_sq_eq b, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : l j < θ
    · have := hc j ψ
      rw [h, inner_zero_right, ite_eq_left hj] at this
      rw [← this]; simp
    · exact mul_le_mul_of_nonneg_right (not_lt.mp hj) (sq_nonneg _)

/-- The ground space and a positive gap exist. -/
theorem exists_isGround [Nontrivial F] {H : F →L[ℂ] F} (hH : star H = H) :
    ∃ P₀ e₀ g, IsGround H P₀ e₀ g ∧ 0 < g ∧ P₀ ≠ 0 := by
  classical
  obtain ⟨e₀, he⟩ := exists_isLowest hH
  obtain ⟨b, l, hb⟩ := exists_eigenbasis hH
  have hle : ∀ i, e₀ ≤ l i := fun i => by
    have := he.le (b i)
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at this
    simpa using this
  -- a gap below the excited eigenvalues
  obtain ⟨g, hg, hgap⟩ : ∃ g, 0 < g ∧ ∀ i, l i < e₀ + g → l i = e₀ := by
    by_cases h : ∃ i, e₀ < l i
    · obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => e₀ < l i) l
        (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
      refine ⟨l i - e₀, by have := (Finset.mem_filter.mp hi).2; linarith, fun j hj => ?_⟩
      by_contra hne
      have := hm j (by simp [lt_of_le_of_ne (hle j) (Ne.symm hne)])
      linarith
    · push Not at h
      exact ⟨1, one_pos, fun i _ => le_antisymm (h i) (hle i)⟩
  obtain ⟨P, hP⟩ := exists_isSpectralBelow hH (e₀ + g)
  have hPb : ∀ i ψ, l i ≠ e₀ → ⟪b i, P ψ⟫_ℂ = 0 := by
    intro i ψ hi
    have hzero : P (b i) = 0 := by
      by_contra h0
      have h1 : H (P (b i)) = (l i : ℂ) • P (b i) := by rw [app_mul hP.comm (b i),
        show (P * H) (b i) = P (H (b i)) from rfl, hb, map_smul]
      have h2 := hP.below (P (b i)) (app_mul hP.idem _) h0
      rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at h2
      have h3 : (((‖P (b i)‖ : ℂ)) ^ 2).re = ‖P (b i)‖ ^ 2 := by norm_cast
      simp only [Complex.coe_algebraMap] at h2
      rw [h3] at h2
      have h4 : 0 < ‖P (b i)‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
      exact hi (hgap i (lt_of_mul_lt_mul_right h2 h4.le))
    rw [← proj_inner hP.sa, hzero, inner_zero_left]
  refine ⟨P, e₀, g, ⟨hP.sa, hP.idem, fun ψ => ?_, hP.above⟩, hg, ?_⟩
  · refine b.repr.injective ?_
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, coord_H b hH hb, inner_smul_right]
    by_cases hi : l i = e₀
    · rw [hi]
    · rw [hPb i ψ hi]; simp
  · rintro rfl
    obtain ⟨ψ, h1, h2⟩ := he.attained
    have := hP.above ψ rfl
    rw [h1, h2] at this; linarith

end ImpurityComplexity.GappedHam
