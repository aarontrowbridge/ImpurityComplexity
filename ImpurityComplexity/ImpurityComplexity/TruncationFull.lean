import ImpurityComplexity.GroundSpace

/-!
# Lemma 6: all three bounds

`truncation_full`: let `Q = 1 - Π_K` and `H̃ = Q (H + W) Q`, where `W` is a self-adjoint change of
the coupling with `‖W‖ ≤ η`. If `e^{-iHs} χ` has at most the weight `τ` above the cutoff for
`0 ≤ s ≤ t`, the truncated dynamics follows the exact one up to `t (η + v τ)` below the cutoff, up
to `τ + t (η + v τ)` on the full space, and up to `2 τ + t (η + v τ)` if the initial vector is not
cut. The operators act on the full space, as in the paper.
-/

namespace ImpurityComplexity.GappedHam

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {M : GappedHam E}

/-- The truncated Hamiltonian `Q (H + W) Q` on the full space, `Q = 1 - Π_K`. -/
noncomputable def Cutoff.cutHam (Q : M.Cutoff) (W : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 - Q.P) * (M.H + W) * (1 - Q.P)

lemma Cutoff.cutHam_sa (Q : M.Cutoff) {W : E →L[ℂ] E} (hW : star W = W) :
    star (Q.cutHam W) = Q.cutHam W := by
  rw [cutHam, star_mul, star_mul, star_sub, star_one, Q.sa, star_add, M.H_sa, hW, mul_assoc]

lemma Cutoff.norm_compl_le (Q : M.Cutoff) (φ : E) : ‖(1 - Q.P) φ‖ ≤ ‖φ‖ := by
  have h1 : star (1 - Q.P) = 1 - Q.P := by rw [star_sub, star_one, Q.sa]
  have h2 : (1 - Q.P) * (1 - Q.P) = 1 - Q.P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Q.idem, sub_self, sub_zero]
  exact norm_proj_le h1 h2 φ

/-- The two generators differ below the cutoff by `W` and by the coupling to the vectors above. -/
lemma Cutoff.cutHam_leak (Q : M.Cutoff) (W : E →L[ℂ] E) (φ : E) :
    Q.cutHam W ((1 - Q.P) φ) - (1 - Q.P) (M.H φ) =
      (1 - Q.P) (W ((1 - Q.P) φ)) - (1 - Q.P) ((M.V + star M.V) (Q.P φ)) := by
  have h2 : (1 - Q.P) * (1 - Q.P) = 1 - Q.P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Q.idem, sub_self, sub_zero]
  have hz : ∀ X : E →L[ℂ] E, Commute X Q.P → (1 - Q.P) * X * Q.P = 0 := fun X hX => by
    rw [mul_assoc, hX.eq, ← mul_assoc, sub_mul, one_mul, Q.idem, sub_self, zero_mul]
  have h3 : (1 - Q.P) * M.H * Q.P = (1 - Q.P) * (M.V + star M.V) * Q.P := by
    rw [show M.H = M.Hi + M.Hb + (M.V + star M.V) from rfl, mul_add, mul_add, add_mul, add_mul,
      hz _ Q.comm_i, hz _ Q.comm_b, zero_add, zero_add]
  have e : Q.cutHam W * (1 - Q.P) - (1 - Q.P) * M.H =
      (1 - Q.P) * W * (1 - Q.P) - (1 - Q.P) * (M.V + star M.V) * Q.P := by
    rw [← h3, cutHam, mul_assoc _ (1 - Q.P) (1 - Q.P), h2]
    noncomm_ring
  exact congrArg (fun X : E →L[ℂ] E => X φ) e

/-- **Lemma 6 (truncation), all three bounds.** The tail is assumed on `[0, t]` only. -/
theorem truncation_full (Q : M.Cutoff) {χ : E} (hχ : ‖χ‖ ≤ 1) {W : E →L[ℂ] E} (hW : star W = W)
    {η τ t : ℝ} (hη : ‖W‖ ≤ η) (ht : 0 ≤ t) (h : ∀ s ∈ Set.Icc 0 t, ‖Q.P (M.U s χ)‖ ≤ τ) :
    ‖(1 - Q.P) (M.U t χ) - evol (Q.cutHam W) t ((1 - Q.P) χ)‖ ≤ t * (η + M.v * τ) ∧
      ‖M.U t χ - evol (Q.cutHam W) t ((1 - Q.P) χ)‖ ≤ τ + t * (η + M.v * τ) ∧
      ‖M.U t χ - evol (Q.cutHam W) t χ‖ ≤ 2 * τ + t * (η + M.v * τ) := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hsa := Q.cutHam_sa hW
  set X := Q.cutHam W with hX
  set q := 1 - Q.P with hq
  let g : ℝ → E := fun s => evol X (-s) (q (M.U s χ))
  let g' : ℝ → E := fun s => evol X (-s) (Complex.I • (X (q (M.U s χ)) - q (M.H (M.U s χ))))
  have hg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => evol X (-s)) (Complex.I • (X * evol X (-s))) s := by
      refine ((hasDerivAt_evol X (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
      rw [neg_one_smul, neg_smul, neg_neg]
    have h2 : HasDerivAt (fun s => q (M.U s χ)) (q (-Complex.I • M.H (M.U s χ))) s :=
      (q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (((ContinuousLinearMap.apply ℂ E χ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_evol M.H s))
    have h3 := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      h1).clm_apply h2
    refine h3.congr_deriv ?_
    simp only [g']
    rw [evol_comm]
    show Complex.I • evol X (-s) (X (q (M.U s χ))) +
      evol X (-s) (q (-Complex.I • M.H (M.U s χ))) = _
    simp only [map_smul, map_sub, map_neg, smul_sub, neg_smul]; abel
  have hb : ∀ s ∈ Set.Icc 0 t, ‖g' s‖ ≤ η + M.v * τ := by
    intro s hs
    simp only [g']
    rw [norm_evol_apply hsa, norm_smul, Complex.norm_I, one_mul, hX, hq, Q.cutHam_leak]
    have a1 : ‖(1 - Q.P) (W ((1 - Q.P) (M.U s χ)))‖ ≤ η := by
      refine (Q.norm_compl_le _).trans ((W.le_opNorm _).trans ?_)
      have := (Q.norm_compl_le (M.U s χ)).trans ((M.norm_U_apply s χ).trans_le hχ)
      calc ‖W‖ * ‖(1 - Q.P) (M.U s χ)‖ ≤ η * 1 := mul_le_mul hη this (norm_nonneg _) h0
        _ = η := mul_one η
    have a2 : ‖(1 - Q.P) ((M.V + star M.V) (Q.P (M.U s χ)))‖ ≤ M.v * τ :=
      (Q.norm_compl_le _).trans ((le_opNorm _ _).trans
        (mul_le_mul M.hyb (h s hs) (norm_nonneg _) M.v_nonneg))
    exact (norm_sub_le _ _).trans (add_le_add a1 a2)
  have h1 := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (fun s _ => (hg s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hg0 : g 0 = q χ := by simp [g, evol_zero, U]
  rw [hg0, sub_zero, Real.norm_of_nonneg ht] at h1
  have b1 : ‖q (M.U t χ) - evol X t (q χ)‖ ≤ t * (η + M.v * τ) := by
    have h2 : q (M.U t χ) - evol X t (q χ) = evol X t (g t - q χ) := by
      rw [map_sub]; congr 1
      exact (congrArg (fun Z : E →L[ℂ] E => Z (q (M.U t χ))) (evol_mul_neg X t)).symm
    rw [h2, norm_evol_apply hsa]; linarith
  have b2 : ‖M.U t χ - evol X t (q χ)‖ ≤ τ + t * (η + M.v * τ) := by
    have e : M.U t χ - evol X t (q χ) = Q.P (M.U t χ) + (q (M.U t χ) - evol X t (q χ)) := by
      have : q (M.U t χ) = M.U t χ - Q.P (M.U t χ) := rfl
      rw [this]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (h t (Set.right_mem_Icc.mpr ht)) b1)
  refine ⟨b1, b2, ?_⟩
  have e : M.U t χ - evol X t χ = (M.U t χ - evol X t (q χ)) - evol X t (Q.P χ) := by
    have : evol X t (q χ) = evol X t χ - evol X t (Q.P χ) := by rw [← map_sub]; rfl
    rw [this]; abel
  have h3 : ‖Q.P χ‖ ≤ τ := by simpa [U, evol_zero] using h 0 (Set.left_mem_Icc.mpr ht)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_evol_apply hsa]; linarith

end ImpurityComplexity.GappedHam
