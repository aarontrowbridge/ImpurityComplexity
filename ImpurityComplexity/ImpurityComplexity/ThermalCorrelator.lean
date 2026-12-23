import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import ImpurityComplexity.ExpLemmas
import Mathlib.Tactic

/-!
# Thermal correlators are bounded by one

For a Hermitian matrix `H`, contractions `B₁, …, Bₘ, C` and imaginary times `uⱼ ≥ 0`,
`|Tr (e^{-u₁H} B₁ ⋯ e^{-uₘH} Bₘ C)| ≤ Tr e^{-(u₁+⋯+uₘ)H}`.

This is the Schatten-Hölder estimate of the contour-stability lemma. The proof moves imaginary time
between neighbouring factors with the three-lines theorem until a single factor is left. Real-time
propagators are contractions, so arbitrary contour-ordered correlators are covered.
-/

namespace ImpurityComplexity

open NormedSpace Complex Complex.HadamardThreeLines

section Abstract

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `e^{-zH}`. -/
noncomputable def heat (H : A) (z : ℂ) : A := exp (z • (-H))

lemma heat_add (H : A) (z w : ℂ) : heat H (z + w) = heat H z * heat H w := by
  rw [heat, add_smul, exp_add_commute (((Commute.refl _).smul_left _).smul_right _)]; rfl

omit [CompleteSpace A] in
lemma heat_zero (H : A) : heat H 0 = 1 := by simp [heat]

lemma differentiable_heat (H : A) : Differentiable ℂ (heat H) := fun z =>
  (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-H) z).differentiableAt

/-- `e^{-u₁H} B₁ ⋯ e^{-uₘH} Bₘ`. -/
noncomputable def word (H : A) (l : List (ℝ × A)) : A :=
  (l.map fun p => heat H (p.1 : ℂ) * p.2).prod

/-- Interpolation argument for a cyclic functional `τ`: a bound for one-factor words implies the
    bound for all words. -/
theorem word_bound (H : A) (τ : A →L[ℂ] ℂ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hU : ∀ y : ℝ, ‖heat H (y * I)‖ ≤ 1) (Z : ℝ → ℝ)
    (hZ : ∀ r : ℝ, 0 ≤ r → ∀ B : A, ‖B‖ ≤ 1 → ‖τ (heat H r * B)‖ ≤ Z r) :
    ∀ (l : List (ℝ × A)), l ≠ [] → (∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) → ∀ C : A, ‖C‖ ≤ 1 →
      ‖τ (word H l * C)‖ ≤ Z (l.map Prod.fst).sum := by
  have hmul : ∀ {x y : A}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy =>
    (norm_mul_le _ _).trans (mul_le_one_real hx (norm_nonneg _) hy)
  intro l
  induction' hn : l.length using Nat.strong_induction_on with n ih generalizing l
  intro hl hp C hC
  match l, hl with
  | [(u, B)], _ =>
    have h := hp (u, B) (by simp)
    simpa [word, mul_assoc] using hZ u h.1 (B * C) (hmul h.2 hC)
  | (u, B) :: (v, B') :: l', _ =>
    obtain ⟨hu, hB⟩ := hp (u, B) (by simp)
    obtain ⟨hv, hB'⟩ := hp (v, B') (by simp)
    simp only at hu hB hv hB'
    have hl' : ∀ p ∈ l', 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1 := fun p h => hp p (by simp [h])
    set s := u + v with hs
    have hs0 : 0 ≤ s := add_nonneg hu hv
    set R := word H l' * C with hR
    set K := Z (s + (l'.map Prod.fst).sum) with hK
    -- the one-parameter family moving imaginary time from the second factor to the first
    let f : ℂ → ℂ := fun z => τ (heat H (z * s) * B * (heat H ((1 - z) * s) * B' * R))
    have hsum : (((u, B) :: (v, B') :: l').map Prod.fst).sum = s + (l'.map Prod.fst).sum := by
      simp [hs, add_assoc]
    have hK0 : ∀ y : ℝ, ‖f (y * I)‖ ≤ K := by
      intro y
      have hs1 : (1 - (y : ℂ) * I) * s = (s : ℂ) + ((-(y * s) : ℝ) : ℂ) * I := by push_cast; ring
      have hs2 : (y : ℂ) * I * s = ((y * s : ℝ) : ℂ) * I := by push_cast; ring
      have hf : f (y * I) = τ (word H ((s, B') :: l') *
          (C * (heat H (((y * s : ℝ) : ℂ) * I) * B * heat H (((-(y * s) : ℝ) : ℂ) * I)))) := by
        have e : heat H ((s : ℂ) + ((-(y * s) : ℝ) : ℂ) * I)
            = heat H (((-(y * s) : ℝ) : ℂ) * I) * heat H s := by rw [add_comm, heat_add]
        simp only [f, hs1, hs2, e, word, List.map_cons, List.prod_cons, hR]
        rw [show heat H (((y * s : ℝ) : ℂ) * I) * B * (heat H (((-(y * s) : ℝ) : ℂ) * I) *
              heat H s * B' * ((l'.map fun p => heat H (p.1 : ℂ) * p.2).prod * C)) =
            (heat H (((y * s : ℝ) : ℂ) * I) * B * heat H (((-(y * s) : ℝ) : ℂ) * I)) *
              (heat H s * B' * (l'.map fun p => heat H (p.1 : ℂ) * p.2).prod * C) by
          simp only [mul_assoc], hτ]
        simp only [mul_assoc]
      rw [hf]
      have := ih ((s, B') :: l').length (by simp [← hn]) ((s, B') :: l') rfl (by simp)
        (by intro p h; rcases List.mem_cons.mp h with rfl | h
            · exact ⟨hs0, hB'⟩
            · exact hl' p h)
        (C * (heat H (((y * s : ℝ) : ℂ) * I) * B * heat H (((-(y * s) : ℝ) : ℂ) * I)))
        (hmul hC (hmul (hmul (hU _) hB) (hU _)))
      simpa [hK] using this
    have hK1 : ∀ y : ℝ, ‖f (1 + y * I)‖ ≤ K := by
      intro y
      have hs1 : (1 - (1 + (y : ℂ) * I)) * s = ((-(y * s) : ℝ) : ℂ) * I := by push_cast; ring
      have hs2 : (1 + (y : ℂ) * I) * s = (s : ℂ) + ((y * s : ℝ) : ℂ) * I := by push_cast; ring
      have hf : f (1 + y * I) = τ (word H ((s, heat H (((y * s : ℝ) : ℂ) * I) * B *
          heat H (((-(y * s) : ℝ) : ℂ) * I) * B') :: l') * C) := by
        simp only [f, hs1, hs2, heat_add, word, List.map_cons, List.prod_cons, hR, mul_assoc]
      rw [hf]
      have := ih ((s, heat H (((y * s : ℝ) : ℂ) * I) * B *
          heat H (((-(y * s) : ℝ) : ℂ) * I) * B') :: l').length (by simp [← hn]) _ rfl (by simp)
        (by intro p h; rcases List.mem_cons.mp h with rfl | h
            · exact ⟨hs0, hmul (hmul (hmul (hU _) hB) (hU _)) hB'⟩
            · exact hl' p h) C hC
      simpa [hK] using this
    have hdiff : Differentiable ℂ f := by
      have h1 : Differentiable ℂ fun z : ℂ => heat H (z * s) :=
        (differentiable_heat H).comp (differentiable_id.mul_const _)
      have h2 : Differentiable ℂ fun z : ℂ => heat H ((1 - z) * s) :=
        (differentiable_heat H).comp ((differentiable_const _ |>.sub differentiable_id).mul_const _)
      exact τ.differentiable.comp
        ((h1.mul_const B).mul ((h2.mul_const B').mul_const R))
    -- boundedness on the closed strip: compactness in the real part, contractions in the other
    have hbdd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
      obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_bound_of_continuousOn
        (f := fun r : ℝ => heat H (r : ℂ))
        ((differentiable_heat H).continuous.comp continuous_ofReal).continuousOn
      have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, hs0⟩)
      have hb : ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → ‖heat H (z * s)‖ ≤ c := by
        intro z hz
        have : z * s = ((z.re * s : ℝ) : ℂ) + ((z.im * s : ℝ) : ℂ) * I := by
          conv_lhs => rw [← re_add_im z]
          push_cast; ring
        rw [this, heat_add]
        refine (norm_mul_le _ _).trans ?_
        have h1 := hc (z.re * s) ⟨mul_nonneg hz.1 hs0, mul_le_of_le_one_left hs0 hz.2⟩
        exact (mul_le_mul h1 (hU _) (norm_nonneg _) hc0).trans (by simp)
      refine ⟨‖τ‖ * (c * ‖B‖ * (c * ‖B'‖ * ‖R‖)), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz' : (1 - z).re ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
        simp only [sub_re, one_re]; exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
      refine (τ.le_opNorm _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      · exact (norm_mul_le _ _).trans (by gcongr; exact hb z hz)
      · refine (norm_mul_le _ _).trans ?_
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr; exact hb _ hz')
    have hK' : 0 ≤ K := (norm_nonneg _).trans (hK0 0)
    have interp : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ‖f x‖ ≤ K := by
      intro x hx
      have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (x : ℂ)) (a := K) (b := K)
        (by simpa [verticalClosedStrip] using hx) hdiff.diffContOnCl hbdd
        (fun z hz => by
          have h0 : z.re = 0 := hz
          have : z = (z.im : ℂ) * I := by conv_lhs => rw [← re_add_im z, h0]; simp
          rw [this]; exact hK0 _)
        (fun z hz => by
          have h0 : z.re = 1 := hz
          have : z = 1 + (z.im : ℂ) * I := by conv_lhs => rw [← re_add_im z, h0]; simp
          rw [this]; exact hK1 _)
      simp only [ofReal_re] at h
      rcases hK'.eq_or_lt with h0 | h0
      · rcases eq_or_ne x 0 with rfl | hx0
        · simpa using hK0 0
        · rw [← h0, Real.zero_rpow hx0, mul_zero] at h; exact h.trans hK'
      · rwa [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one] at h
    rw [hsum]
    have goal_eq : ∀ x : ℝ, x * s = u → (1 - x) * s = v →
        τ (word H ((u, B) :: (v, B') :: l') * C) = f x := by
      intro x h1 h2
      have e1 : (x : ℂ) * s = (u : ℂ) := by exact_mod_cast h1
      have e2 : (1 - (x : ℂ)) * s = (v : ℂ) := by exact_mod_cast h2
      simp only [f, e1, e2, word, List.map_cons, List.prod_cons, hR, mul_assoc]
    rcases hs0.eq_or_lt with h0 | h0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      rw [goal_eq 0 (by simp [hu0]) (by rw [← h0, hv0]; simp)]
      exact interp 0 (by simp)
    · rw [goal_eq (u / s) (div_mul_cancel₀ _ h0.ne') (by field_simp; ring)]
      exact interp _ ⟨by positivity, (div_le_one h0).mpr (by linarith)⟩

end Abstract

section Matrix

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Thermal correlators are bounded by one.** -/
theorem thermal_correlator_le (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (l : List (ℝ × Matrix n n ℂ)) (hl : l ≠ []) (hp : ∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1)
    (C : Matrix n n ℂ) (hC : ‖C‖ ≤ 1) :
    ‖(word H l * C).trace‖ ≤ (heat H ((l.map Prod.fst).sum : ℝ)).trace.re := by
  let τ : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  have hτ : ∀ M, τ M = M.trace := fun _ => rfl
  have hstar : ∀ r : ℝ, (heat H (r : ℂ))ᴴ = heat H r := by
    intro r
    rw [heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]
    simp
  refine word_bound H τ (fun x y => Matrix.trace_mul_comm x y) ?_
    (fun r => (heat H (r : ℂ)).trace.re) ?_ l hl hp C hC
  · intro y
    have h1 : (heat H (y * I))ᴴ * heat H (y * I) = 1 := by
      have : (heat H ((y : ℂ) * I))ᴴ = heat H (-((y : ℂ) * I)) := by
        rw [heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq, heat]
        simp
      rw [this, ← heat_add, neg_add_cancel, heat_zero]
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (heat H ((y : ℂ) * I))
    rw [h1] at h2
    have h3 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
      simp only [conjTranspose_one, mul_one] at h
      nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
    nlinarith [norm_nonneg (heat H ((y : ℂ) * I))]
  · intro r _ B hB
    set S := heat H ((r / 2 : ℝ) : ℂ) with hS
    have hSS : heat H (r : ℂ) = S * S := by
      rw [hS, ← heat_add]; congr 1; push_cast; ring
    have hSh : Sᴴ = S := hstar _
    -- diagonal entries of `S B S` are matrix elements of a contraction
    have hdiag : ∀ i, ‖(S * B * S) i i‖ ≤ ((S * S) i i).re := by
      intro i
      let x : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => S j i)
      let y : EuclideanSpace ℂ n := WithLp.toLp 2 (B *ᵥ fun j => S j i)
      have hSij : ∀ j, S i j = star (S j i) := fun j => by
        conv_lhs => rw [← hSh]
        rfl
      have e1 : (S * B * S) i i = inner ℂ x y := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, x, y, hSij, Matrix.mul_apply, mulVec, Pi.star_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ((S * S) i i).re = ‖x‖ * ‖x‖ := by
        rw [← real_inner_self_eq_norm_mul_norm]
        rw [Matrix.mul_apply]
        simp [x, hSij, EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      have e3 : ‖y‖ ≤ ‖x‖ := (Matrix.l2_opNorm_mulVec B x).trans
        (mul_le_of_le_one_left (norm_nonneg _) hB)
      rw [e1, e2]
      exact (norm_inner_le_norm _ _).trans (by gcongr)
    have : τ (heat H (r : ℂ) * B) = (S * B * S).trace := by
      rw [hτ, hSS, Matrix.mul_assoc, Matrix.trace_mul_comm]
    show _ ≤ (heat H (r : ℂ)).trace.re
    rw [this, hSS, Matrix.trace, Matrix.trace, Complex.re_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hdiag i)

end Matrix

end ImpurityComplexity
