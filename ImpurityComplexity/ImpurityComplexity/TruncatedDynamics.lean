import ImpurityComplexity.ExcitationTails

/-!
# Truncated dynamics and the truncated ground space

`J : E' → E` embeds the space with fewer than `K` excitations. The truncated Hamiltonian is
`H_K = J† H J`. `truncation` compares the dynamics, `ground_compare` the ground spaces.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {M : GappedHam E}

/-- The space with fewer than `K` excitations. -/
structure Truncation (Q : M.Cutoff) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] where
  J : F →L[ℂ] E
  iso : adjoint J ∘L J = 1
  range : J ∘L adjoint J = 1 - Q.P

namespace Truncation

variable {Q : M.Cutoff} (T : Truncation Q F)

/-- The truncation `X ↦ J† X J`. -/
noncomputable def cut (X : E →L[ℂ] E) : F →L[ℂ] F := adjoint T.J ∘L X ∘L T.J

/-- The truncated Hamiltonian. -/
noncomputable def HK : F →L[ℂ] F := T.cut M.H

lemma cut_sa {X : E →L[ℂ] E} (h : star X = X) : star (T.cut X) = T.cut X := by
  rw [star_eq_adjoint] at h ⊢
  rw [cut, adjoint_comp, adjoint_comp, adjoint_adjoint, h, comp_assoc]

lemma JJ (ψ : F) : adjoint T.J (T.J ψ) = ψ := congrArg (fun X : F →L[ℂ] F => X ψ) T.iso

lemma JJ' (φ : E) : T.J (adjoint T.J φ) = φ - Q.P φ :=
  congrArg (fun X : E →L[ℂ] E => X φ) T.range

lemma norm_J (ψ : F) : ‖T.J ψ‖ = ‖ψ‖ := by
  have h : ⟪T.J ψ, T.J ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by rw [← adjoint_inner_right, T.JJ]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖T.J ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma norm_Jd (φ : E) : ‖adjoint T.J φ‖ ≤ ‖φ‖ := by
  have h1 : ‖T.J‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun ψ => by rw [T.norm_J, one_mul]
  refine ((adjoint T.J).le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rwa [LinearIsometryEquiv.norm_map]

lemma Jd_P (φ : E) : adjoint T.J (Q.P φ) = 0 := by
  have h := T.JJ (adjoint T.J φ)
  rw [T.JJ', map_sub] at h
  simpa using h

/-- Only the coupling connects the two sides of the cutoff. -/
lemma leak (φ : E) : T.HK (adjoint T.J φ) - adjoint T.J (M.H φ) =
    -adjoint T.J ((M.V + star M.V) (Q.P φ)) := by
  have h1 : T.HK (adjoint T.J φ) = adjoint T.J (M.H (T.J (adjoint T.J φ))) := rfl
  have hi : adjoint T.J (M.Hi (Q.P φ)) = 0 := by
    rw [show M.Hi (Q.P φ) = Q.P (M.Hi φ) from
      congrArg (fun X : E →L[ℂ] E => X φ) Q.comm_i.eq, T.Jd_P]
  have hb : adjoint T.J (M.Hb (Q.P φ)) = 0 := by
    rw [show M.Hb (Q.P φ) = Q.P (M.Hb φ) from
      congrArg (fun X : E →L[ℂ] E => X φ) Q.comm_b.eq, T.Jd_P]
  have h2 : M.H (Q.P φ) = M.Hi (Q.P φ) + M.Hb (Q.P φ) + (M.V + star M.V) (Q.P φ) := rfl
  rw [h1, T.JJ', map_sub, map_sub, h2, map_add, map_add, hi, hb]
  abel

lemma norm_leak_le (φ : E) :
    ‖T.HK (adjoint T.J φ) - adjoint T.J (M.H φ)‖ ≤ M.v * ‖Q.P φ‖ := by
  rw [T.leak, norm_neg]
  exact (T.norm_Jd _).trans ((le_opNorm _ _).trans (by gcongr; exact M.hyb))

lemma HK_sa : star T.HK = T.HK := T.cut_sa M.H_sa

/-- **Lemma 6, truncation.** -/
theorem truncation {χ : E} {τ : ℝ} (h : ∀ s, ‖Q.P (M.U s χ)‖ ≤ τ) (t : ℝ) :
    ‖M.U t χ - T.J (evol T.HK t (adjoint T.J χ))‖ ≤ τ + |t| * (M.v * τ) := by
  let g : ℝ → F := fun s => evol T.HK (-s) (adjoint T.J (M.U s χ))
  let g' : ℝ → F := fun s => evol T.HK (-s)
    (Complex.I • (T.HK (adjoint T.J (M.U s χ)) - adjoint T.J (M.H (M.U s χ))))
  have hg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => evol T.HK (-s))
        (Complex.I • (T.HK * evol T.HK (-s))) s := by
      refine ((hasDerivAt_evol T.HK (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
      rw [neg_one_smul, neg_smul, neg_neg]
    have h2 : HasDerivAt (fun s => adjoint T.J (M.U s χ))
        (adjoint T.J (-Complex.I • M.H (M.U s χ))) s := by
      have := ((adjoint T.J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (((ContinuousLinearMap.apply ℂ E χ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_evol M.H s))
      exact this
    have h3 := ((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      h1).clm_apply h2
    refine h3.congr_deriv ?_
    simp only [g']
    rw [evol_comm]
    show Complex.I • evol T.HK (-s) (T.HK (adjoint T.J (M.U s χ))) +
      evol T.HK (-s) (adjoint T.J (-Complex.I • M.H (M.U s χ))) = _
    simp only [map_smul, map_sub, map_neg, smul_sub, neg_smul]; abel
  have hb : ∀ s, ‖g' s‖ ≤ M.v * τ := by
    intro s
    simp only [g']
    rw [norm_evol_apply T.HK_sa, norm_smul, Complex.norm_I, one_mul]
    exact (T.norm_leak_le _).trans (mul_le_mul_of_nonneg_left (h s) M.v_nonneg)
  have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (fun s _ => (hg s).hasDerivWithinAt) (fun s _ => hb s) (Set.mem_univ 0) (Set.mem_univ t)
  have h0 : g 0 = adjoint T.J χ := by simp [g, evol_zero, U]
  rw [h0, sub_zero, Real.norm_eq_abs] at h1
  have h2 : adjoint T.J (M.U t χ) - evol T.HK t (adjoint T.J χ) =
      evol T.HK t (g t - adjoint T.J χ) := by
    rw [map_sub]; congr 1
    exact (congrArg (fun X : F →L[ℂ] F => X (adjoint T.J (M.U t χ))) (evol_mul_neg T.HK t)).symm
  have h3 : M.U t χ - T.J (evol T.HK t (adjoint T.J χ)) = Q.P (M.U t χ) +
      T.J (adjoint T.J (M.U t χ) - evol T.HK t (adjoint T.J χ)) := by
    rw [map_sub, T.JJ']; abel
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add (h t) ?_)
  rw [T.norm_J, h2, norm_evol_apply T.HK_sa]
  linarith

end Truncation

/-- `P₀` projects onto the ground space of `H`, with energy `e₀` and gap `g`. -/
structure IsGround (H P₀ : E →L[ℂ] E) (e₀ g : ℝ) : Prop where
  sa : star P₀ = P₀
  idem : P₀ * P₀ = P₀
  eig : ∀ ψ, H (P₀ ψ) = (e₀ : ℂ) • P₀ ψ
  gap : ∀ ψ, P₀ ψ = 0 → (e₀ + g) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re

/-- `P` is the spectral projection of `H` for energies below `θ`. -/
structure IsSpectralBelow (H P : E →L[ℂ] E) (θ : ℝ) : Prop where
  sa : star P = P
  idem : P * P = P
  comm : H * P = P * H
  below : ∀ ψ, P ψ = ψ → ψ ≠ 0 → (⟪ψ, H ψ⟫_ℂ).re < θ * ‖ψ‖ ^ 2
  above : ∀ ψ, P ψ = 0 → θ * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re

/-- `λ₁` is the lowest eigenvalue. -/
structure IsLowest (H : E →L[ℂ] E) (l : ℝ) : Prop where
  le : ∀ ψ, l * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re
  attained : ∃ ψ, ‖ψ‖ = 1 ∧ (⟪ψ, H ψ⟫_ℂ).re = l

end ImpurityComplexity.GappedHam
