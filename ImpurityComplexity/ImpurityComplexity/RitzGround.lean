import ImpurityComplexity.GroundIso
import ImpurityComplexity.QuenchCutoff

/-!
# The ground space from a trial space

A trial space `I : G → F` inside the space with fewer than `K` excitations contains the truncated
ground states up to `θ`, and `S` is the truncated Hamiltonian on it up to `ζ`. The low-energy
projection of `S` then gives the exact ground-state correlator (`Trial.compare`).
`ritz_discrete` states this for a discrete bath and matrices.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {M : GappedHam E} {Q : M.Cutoff} {T : Truncation Q F} {P₀ : E →L[ℂ] E} {e₀ g : ℝ}

section Isometry

variable {I : G →L[ℂ] F} (hI : adjoint I ∘L I = 1)
include hI

lemma iso_app (u : G) : adjoint I (I u) = u := congrArg (fun X : G →L[ℂ] G => X u) hI

lemma iso_norm (u : G) : ‖I u‖ = ‖u‖ := by
  have h : ⟪I u, I u⟫_ℂ = ⟪u, u⟫_ℂ := by rw [← adjoint_inner_right, iso_app hI]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖I u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma iso_adjoint_le (x : F) : ‖adjoint I x‖ ≤ ‖x‖ := by
  have h1 : ‖I‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by rw [iso_norm hI, one_mul]
  refine ((adjoint I).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rwa [LinearIsometryEquiv.norm_map]

/-- A projection stays a projection in the larger space. -/
lemma iso_proj {P : G →L[ℂ] G} (hs : star P = P) (hi : P * P = P) :
    star (I ∘L P ∘L adjoint I) = I ∘L P ∘L adjoint I ∧
      (I ∘L P ∘L adjoint I) * (I ∘L P ∘L adjoint I) = I ∘L P ∘L adjoint I := by
  constructor
  · rw [star_eq_adjoint] at hs ⊢
    simp only [adjoint_comp, adjoint_adjoint, hs, comp_assoc]
  · ext x
    show I (P (adjoint I (I (P (adjoint I x))))) = I (P (adjoint I x))
    rw [iso_app hI, app_mul hi]

lemma iso_tr [FiniteDimensional ℂ G] [FiniteDimensional ℂ F] (Z : G →L[ℂ] G) :
    tr (I ∘L Z ∘L adjoint I) = tr Z := by
  have := LinearMap.trace_comp_comm' ((Z : G →ₗ[ℂ] G) ∘ₗ (adjoint I : F →ₗ[ℂ] G)) (I : G →ₗ[ℂ] F)
  refine this.trans ?_
  rw [tr]; congr 1
  ext u; show Z (adjoint I (I u)) = Z u; rw [iso_app hI]

end Isometry

/-- The trial space `I` contains the truncated ground states up to `θ`, `τ` bounds their weight above
    the cutoff, `S` is the truncated Hamiltonian on the trial space up to `ζ`, and `ρ` bounds the
    residual of the ground states. -/
structure Trial (T : Truncation Q F) (P₀ : E →L[ℂ] E) (I : G →L[ℂ] F) (S : G →L[ℂ] G)
    (τ θ ζ ρ : ℝ) : Prop where
  iso : adjoint I ∘L I = 1
  tail : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖
  near : ∀ ψ, ‖adjoint T.J (P₀ ψ) - I (adjoint I (adjoint T.J (P₀ ψ)))‖ ≤ θ * ‖P₀ ψ‖
  ham : ‖S - adjoint I ∘L T.HK ∘L I‖ ≤ ζ
  res : M.v * τ + ‖T.HK‖ * θ + ζ ≤ ρ

namespace Trial

variable {I : G →L[ℂ] F} {S : G →L[ℂ] G} {τ θ ζ ρ : ℝ} (h : Trial T P₀ I S τ θ ζ ρ)
include h

/-- Energies on the trial space are energies in the full space up to `ζ`. -/
lemma form (u : G) :
    |(⟪u, S u⟫_ℂ).re - (⟪T.J (I u), M.H (T.J (I u))⟫_ℂ).re| ≤ ζ * ‖u‖ ^ 2 := by
  have e : (⟪T.J (I u), M.H (T.J (I u))⟫_ℂ).re = (⟪u, (adjoint I ∘L T.HK ∘L I) u⟫_ℂ).re := by
    rw [← Truncation.re_HK]
    show _ = (⟪u, adjoint I (T.HK (I u))⟫_ℂ).re
    rw [adjoint_inner_right]
  rw [e, ← Complex.sub_re, ← inner_sub_right]
  change |(⟪u, (S - adjoint I ∘L T.HK ∘L I) u⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h1 := (le_opNorm (S - adjoint I ∘L T.HK ∘L I) u).trans
    (mul_le_mul_of_nonneg_right h.ham (norm_nonneg u))
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
  linarith

/-- The ground states are approximate eigenvectors on the trial space. -/
lemma residual (hG : IsGround M.H P₀ e₀ g) (ψ : E) :
    ‖S (adjoint I (adjoint T.J (P₀ ψ))) - (e₀ : ℂ) • adjoint I (adjoint T.J (P₀ ψ))‖ ≤
      ρ * ‖P₀ ψ‖ := by
  set x := adjoint T.J (P₀ ψ) with hx
  set y := adjoint I x with hy
  have hx1 : ‖x‖ ≤ ‖P₀ ψ‖ := T.norm_Jd _
  have hy1 : ‖y‖ ≤ ‖P₀ ψ‖ := (iso_adjoint_le h.iso x).trans hx1
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans h.ham
  have e : S y - (e₀ : ℂ) • y = (S - adjoint I ∘L T.HK ∘L I) y - adjoint I (T.HK (x - I y)) +
      adjoint I (T.HK x - (e₀ : ℂ) • x) := by
    show _ = S y - adjoint I (T.HK (I y)) - _ + _
    rw [map_sub, map_sub, map_sub, map_smul, ← hy]; abel
  have h1 : ‖(S - adjoint I ∘L T.HK ∘L I) y‖ ≤ ζ * ‖P₀ ψ‖ :=
    (le_opNorm _ _).trans (mul_le_mul h.ham hy1 (norm_nonneg _) hζ)
  have h2 : ‖adjoint I (T.HK (x - I y))‖ ≤ ‖T.HK‖ * (θ * ‖P₀ ψ‖) :=
    (iso_adjoint_le h.iso _).trans ((le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (h.near ψ) (norm_nonneg _)))
  have h3 : ‖adjoint I (T.HK x - (e₀ : ℂ) • x)‖ ≤ M.v * τ * ‖P₀ ψ‖ :=
    (iso_adjoint_le h.iso _).trans (Truncation.residual hG h.tail ψ)
  have h4 := mul_le_mul_of_nonneg_right h.res (norm_nonneg (P₀ ψ))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

lemma half_le (hτθ : τ + θ ≤ 1 / 2) (ψ : E) :
    ‖P₀ ψ‖ / 2 ≤ ‖adjoint I (adjoint T.J (P₀ ψ))‖ := by
  set x := adjoint T.J (P₀ ψ)
  have h1 := norm_sub_norm_le (P₀ ψ) (Q.P (P₀ ψ))
  rw [← T.JJ', T.norm_J] at h1
  have h2 := norm_sub_norm_le x (x - I (adjoint I x))
  rw [sub_sub_cancel, iso_norm h.iso] at h2
  have h3 := mul_le_mul_of_nonneg_right hτθ (norm_nonneg (P₀ ψ))
  linarith [h.tail ψ, h.near ψ]

lemma zeta_le (hτ0 : 0 ≤ τ) (hθ0 : 0 ≤ θ) : ζ ≤ ρ := by
  have h1 := mul_nonneg M.v_nonneg hτ0
  have h2 := mul_nonneg (norm_nonneg T.HK) hθ0
  linarith [h.res]

variable {l : ℝ} {Ph : G →L[ℂ] G}

/-- The lowest energy on the trial space is close to the ground energy. -/
lemma lowest (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0) (hρ : 0 ≤ ρ)
    (hτθ : τ + θ ≤ 1 / 2) (hl : IsLowest S l) : e₀ - ζ ≤ l ∧ l ≤ e₀ + 2 * ρ := by
  constructor
  · obtain ⟨u, h1, h2⟩ := hl.attained
    have h3 := hG.energy_ge M.H_sa hg.le (T.J (I u))
    have h4 := (abs_le.mp (h.form u)).1
    rw [T.norm_J, iso_norm h.iso, h1] at h3
    rw [h1, h2] at h4; linarith
  · obtain ⟨ψ, hψ⟩ : ∃ ψ, P₀ ψ ≠ 0 := by
      by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
    set y := adjoint I (adjoint T.J (P₀ ψ)) with hy
    have hφ : 0 < ‖P₀ ψ‖ := norm_pos_iff.mpr hψ
    have h1 : ‖P₀ ψ‖ / 2 ≤ ‖y‖ := h.half_le hτθ ψ
    have hy0 : 0 < ‖y‖ := by linarith
    have h2 : ‖S y - (e₀ : ℂ) • y‖ ≤ ρ * ‖P₀ ψ‖ := h.residual hG ψ
    have h3 : (⟪y, S y⟫_ℂ).re = e₀ * ‖y‖ ^ 2 + (⟪y, S y - (e₀ : ℂ) • y⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
        Complex.re_ofReal_mul]
      have : (((‖y‖ : ℂ)) ^ 2).re = ‖y‖ ^ 2 := by norm_cast
      simp only [Complex.coe_algebraMap] at *; rw [this]; ring
    have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (S y - (e₀ : ℂ) • y))
    have h5 := hl.le y
    have h6 : ‖S y - (e₀ : ℂ) • y‖ ≤ 2 * ρ * ‖y‖ := h2.trans (by nlinarith)
    have h7 : l * ‖y‖ ^ 2 ≤ (e₀ + 2 * ρ) * ‖y‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)

/-- Component of a ground state outside the low-energy space of `S`. -/
lemma outside (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (he : e₀ - ζ ≤ l) (hζ : ζ ≤ g / 4)
    (hP : IsSpectralBelow S Ph (l + g / 2)) (ψ : E) :
    ‖adjoint I (adjoint T.J (P₀ ψ)) - Ph (adjoint I (adjoint T.J (P₀ ψ)))‖ ≤
      4 * ρ / g * ‖P₀ ψ‖ := by
  set y := adjoint I (adjoint T.J (P₀ ψ))
  set w := y - Ph y with hw
  set r := S y - (e₀ : ℂ) • y with hr
  have hPw : Ph w = 0 := by rw [hw, map_sub, app_mul hP.idem, sub_self]
  have h1 := hP.above w hPw
  have h2 : S w = (e₀ : ℂ) • w + (r - Ph r) := by
    rw [hw, hr, map_sub, map_sub, map_smul, show S (Ph y) = Ph (S y) from app_mul hP.comm y]
    simp only [smul_sub]; abel
  have h3 : (⟪w, S w⟫_ℂ).re = e₀ * ‖w‖ ^ 2 + (⟪w, r⟫_ℂ).re := by
    rw [h2, inner_add_right, inner_sub_right, ← proj_inner hP.sa, hPw, inner_zero_left, sub_zero,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.re_ofReal_mul]
    norm_cast
  have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) w r)
  have h5 : ‖r‖ ≤ ρ * ‖P₀ ψ‖ := h.residual hG ψ
  have h6 : g / 4 * ‖w‖ * ‖w‖ ≤ ‖r‖ * ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
  have h7 : g / 4 * ‖w‖ ≤ ‖r‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h6 h
  rw [show 4 * ρ / g * ‖P₀ ψ‖ = 4 * (ρ * ‖P₀ ψ‖) / g by ring, le_div_iff₀ hg]
  linarith

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- The low-energy space of `S` has the dimension of the ground space. -/
lemma trace_eq (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0) (hζρ : ζ ≤ ρ)
    (hτθ : τ + θ ≤ 1 / 2) (hρg : 12 * ρ ≤ g) (hl : IsLowest S l)
    (hP : IsSpectralBelow S Ph (l + g / 2)) : tr Ph = tr P₀ := by
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans h.ham
  obtain ⟨he1, he2⟩ := h.lowest hG hg h0 (hζ0.trans hζρ) hτθ hl
  rw [tr_proj hP.idem, tr_proj hG.idem]
  norm_cast
  refine le_antisymm (rank_le (T.J ∘L I) fun u hu => ?_)
    (rank_le (adjoint I ∘L adjoint T.J) fun ψ hψ => ?_)
  · by_contra hne
    have h1 := hP.below (Ph u) (app_mul hP.idem u) hne
    have h2 : (e₀ + g) * ‖T.J (I (Ph u))‖ ^ 2 ≤ (⟪T.J (I (Ph u)), M.H (T.J (I (Ph u)))⟫_ℂ).re :=
      hG.gap _ hu
    have h3 := (abs_le.mp (h.form (Ph u))).1
    rw [T.norm_J, iso_norm h.iso] at h2
    have h4 : 0 < ‖Ph u‖ ^ 2 := by have := norm_pos_iff.mpr hne; positivity
    have h5 : (e₀ + g) * ‖Ph u‖ ^ 2 < (l + g / 2 + ζ) * ‖Ph u‖ ^ 2 := by linarith
    have := lt_of_mul_lt_mul_right h5 h4.le
    linarith
  · have h1 := h.outside hG hg he1 (by linarith) hP ψ
    have h2 := h.half_le hτθ ψ
    rw [show Ph (adjoint I (adjoint T.J (P₀ ψ))) = 0 from hψ, sub_zero] at h1
    have h3 : 4 * ρ / g ≤ 1 / 3 := by rw [div_le_iff₀ hg]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (P₀ ψ))
    exact norm_le_zero_iff.mp (by linarith)

end Trial

section Compare

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {τ κ : ℝ}

/-- A projection of the right rank that nearly contains the truncated ground states can replace the
    projection onto the ground space. -/
lemma tr_ground_sub_le (hs' : star P₀ = P₀) (hi : P₀ * P₀ = P₀) (hτ0 : 0 ≤ τ) (hκ0 : 0 ≤ κ)
    (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) {P : F →L[ℂ] F} (hPs : star P = P) (hPi : P * P = P)
    (hP : tr P = tr P₀)
    (hκ : ∀ ψ, ‖adjoint T.J (P₀ ψ) - P (adjoint T.J (P₀ ψ))‖ ≤ κ * ‖P₀ ψ‖) {Y : F →L[ℂ] F}
    (hY : ‖Y‖ ≤ 1) :
    ‖tr (P₀ * (T.J ∘L Y ∘L adjoint T.J)) - tr (P * Y)‖ ≤ 2 * (τ + κ) * hs P₀ := by
  obtain ⟨h1, h2⟩ := iso_proj T.iso hPs hPi
  have e : tr (P * Y) = tr ((T.J ∘L P ∘L adjoint T.J) * (T.J ∘L Y ∘L adjoint T.J)) := by
    rw [← iso_tr T.iso]; congr 1; ext φ
    show _ = T.J (P (adjoint T.J (T.J (Y (adjoint T.J φ)))))
    rw [T.JJ]; rfl
  have hY1 : ‖(T.J ∘L Y ∘L adjoint T.J : E →L[ℂ] E)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun φ => by
      show ‖T.J (Y (adjoint T.J φ))‖ ≤ _
      rw [T.norm_J, one_mul]
      exact ((Y.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hY)).trans (T.norm_Jd φ)
  rw [e]
  refine norm_tr_proj_sub_le hs' hi h1 h2 ((iso_tr T.iso P).trans hP) hY1 (by positivity) fun ψ => ?_
  have e : ((1 - T.J ∘L P ∘L adjoint T.J) * P₀) ψ = Q.P (P₀ ψ) +
      T.J (adjoint T.J (P₀ ψ) - P (adjoint T.J (P₀ ψ))) := by
    show P₀ ψ - T.J (P (adjoint T.J (P₀ ψ))) = _
    rw [map_sub, T.JJ']; abel
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hτ ψ) ?_)
  rw [T.norm_J]; exact hκ ψ

lemma tr_proj_pos {P : E →L[ℂ] E} (hs' : star P = P) (hi : P * P = P) (h0 : P ≠ 0) : 0 < hs P := by
  refine (hs_nonneg P).lt_of_ne' fun h => h0 ?_
  have h1 : tr P = 0 := by rw [← hs_proj hs' hi, h]; simp
  rw [tr_proj hi] at h1
  have h2 : Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 0 := by exact_mod_cast h1
  have h3 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h2)
  ext ψ; exact congrArg (fun f : E →ₗ[ℂ] E => f ψ) h3

variable [FiniteDimensional ℂ G] {I : G →L[ℂ] F} {S : G →L[ℂ] G} {θ ζ ρ l : ℝ} {Ph : G →L[ℂ] G}

/-- **Ground-state correlators from a trial space.** -/
theorem Trial.compare (h : Trial T P₀ I S τ θ ζ ρ) (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g)
    (h0 : P₀ ≠ 0) {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hBP : Commute B Q.P)
    (hτ0 : 0 ≤ τ) (hθ0 : 0 ≤ θ) (hτ : ∀ s ψ, ‖Q.P (M.U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖)
    (hτB : ∀ s ψ, ‖Q.P (M.U s (B (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖) (hτθ : τ + θ ≤ 1 / 2)
    (hρg : 12 * ρ ≤ g) (hl : IsLowest S l) (hP : IsSpectralBelow S Ph (l + g / 2)) (t : ℝ) :
    tr Ph ≠ 0 ∧ ‖tr (P₀ * (M.U (-t) * A * M.U t * B)) / tr P₀ -
      tr ((I ∘L Ph ∘L adjoint I) * (evol T.HK (-t) * T.cut A * evol T.HK t * T.cut B)) / tr Ph‖ ≤
      16 * ((1 + M.v * |t|) * τ + θ + ρ / g) := by
  have hv := M.v_nonneg
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans h.ham
  have hζρ := h.zeta_le hτ0 hθ0
  have hvτ : M.v * τ ≤ ρ := by
    have := mul_nonneg (norm_nonneg T.HK) hθ0
    linarith [h.res]
  have htr := h.trace_eq hG hg h0 hζρ hτθ hρg hl hP
  obtain ⟨he1, -⟩ := h.lowest hG hg h0 (hζ0.trans hζρ) hτθ hl
  have hpos := tr_proj_pos hG.sa hG.idem h0
  have hm : (hs P₀ : ℂ) = tr P₀ := hs_proj hG.sa hG.idem
  refine ⟨by rw [htr, ← hm]; exact_mod_cast hpos.ne', ?_⟩
  -- the low-energy projection of the truncated Hamiltonian
  obtain ⟨ψ, hψ⟩ : ∃ ψ, P₀ ψ ≠ 0 := by
    by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
  have : Nontrivial F := ⟨adjoint T.J (P₀ ψ), 0, fun hz => by
    have := Truncation.half_le (T := T) h.tail (by linarith) ψ
    rw [hz, norm_zero] at this
    linarith [norm_pos_iff.mpr hψ]⟩
  obtain ⟨l', hl'⟩ := exists_isLowest T.HK_sa
  obtain ⟨P', hP'⟩ := exists_isSpectralBelow T.HK_sa (l' + g / 2)
  have hτ1 : τ ≤ 1 / 2 := by linarith
  have hτ2 : M.v * τ ≤ g / 8 := by linarith
  have hmain := Truncation.correlator_compare hG hg h0 hA hB hBP hτ0 hτ hτB hτ1 hτ2 hl' hP' t
  have htr' := Truncation.trace_eq hG hg h0 h.tail hτ1 hτ2 hl' hP'
  have he' := (Truncation.lowest hG hg h0 h.tail hτ1 hτ2 hl').1
  set Y := evol T.HK (-t) * T.cut A * evol T.HK t * T.cut B with hY
  have hcutn : ∀ {Z : E →L[ℂ] E}, ‖Z‖ ≤ 1 → ∀ ψ, ‖T.cut Z ψ‖ ≤ ‖ψ‖ := by
    intro Z hZ ψ
    refine (T.norm_Jd _).trans ((Z.le_opNorm _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ).trans (T.norm_J ψ).le
  have hY1 : ‖Y‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun φ => by
    show ‖evol T.HK (-t) (T.cut A (evol T.HK t (T.cut B φ)))‖ ≤ _
    rw [norm_evol_apply T.HK_sa, one_mul]
    refine (hcutn hA _).trans ?_
    rw [norm_evol_apply T.HK_sa]; exact hcutn hB _
  have hρ0 : 0 ≤ ρ := hζ0.trans hζρ
  have c1 := tr_ground_sub_le (T := T) (κ := 2 * M.v * τ / g) hG.sa hG.idem hτ0 (by positivity)
    h.tail hP'.sa hP'.idem htr' (Truncation.outside hG hg h.tail he' hP') hY1
  obtain ⟨i1, i2⟩ := iso_proj h.iso hP.sa hP.idem
  have c2 := tr_ground_sub_le (T := T) (κ := θ + 4 * ρ / g) hG.sa hG.idem hτ0 (by positivity)
    h.tail i1 i2 ((iso_tr h.iso Ph).trans htr) (fun ψ => by
      set x := adjoint T.J (P₀ ψ) with hx
      have e : x - (I ∘L Ph ∘L adjoint I) x = (x - I (adjoint I x)) +
          I (adjoint I x - Ph (adjoint I x)) := by
        show x - I (Ph (adjoint I x)) = _
        rw [map_sub]; abel
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (h.near ψ) ?_)
      rw [iso_norm h.iso]; exact h.outside hG hg he1 (by linarith) hP ψ) hY1
  have c3 : ‖tr (P' * Y) / tr P' - tr ((I ∘L Ph ∘L adjoint I) * Y) / tr Ph‖ ≤
      2 * (τ + 2 * M.v * τ / g) + 2 * (τ + (θ + 4 * ρ / g)) := by
    rw [htr, htr', ← sub_div, ← hm, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_le_iff₀ hpos]
    rw [norm_sub_rev] at c1
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add c1 c2).trans (le_of_eq ?_))
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hmain c3).trans ?_)
  have d1 : 2 * M.v / g * τ ≤ 2 * (ρ / g) := by
    rw [show 2 * M.v / g * τ = 2 * (M.v * τ / g) by ring]; gcongr
  have d2 : 2 * M.v * τ / g = 2 * M.v / g * τ := by ring
  have d3 : 4 * ρ / g = 4 * (ρ / g) := by ring
  have d4 : 0 ≤ M.v * |t| * τ := by positivity
  rw [d2, d3]
  nlinarith

end Compare

end ImpurityComplexity.GappedHam

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

section Rect

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A rectangular matrix as an operator. -/
noncomputable def ropL (X : Matrix a b ℂ) : EuclideanSpace ℂ b →L[ℂ] EuclideanSpace ℂ a :=
  LinearMap.toContinuousLinearMap (toEuclideanLin X)

lemma ropL_apply (X : Matrix a b ℂ) (ψ : EuclideanSpace ℂ b) : (ropL X ψ).ofLp = X *ᵥ ψ.ofLp := rfl

lemma ropL_adjoint (X : Matrix a b ℂ) : adjoint (ropL X) = ropL Xᴴ := by
  rw [ropL, ropL, toEuclideanLin_conjTranspose_eq_adjoint]; rfl

lemma op_sandwich (X : Matrix a b ℂ) (Y : Matrix b b ℂ) :
    op (X * Y * Xᴴ) = ropL X ∘L op Y ∘L adjoint (ropL X) := by
  rw [ropL_adjoint]; ext1 ψ
  refine WithLp.ofLp_injective 2 ?_
  show _ = X *ᵥ (Y *ᵥ (Xᴴ *ᵥ ψ.ofLp))
  rw [op_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma op_compress (X : Matrix a b ℂ) (Y : Matrix a a ℂ) :
    op (Xᴴ * Y * X) = adjoint (ropL X) ∘L op Y ∘L ropL X := by
  rw [ropL_adjoint]; ext1 ψ
  refine WithLp.ofLp_injective 2 ?_
  show _ = Xᴴ *ᵥ (Y *ᵥ (X *ᵥ ψ.ofLp))
  rw [op_apply, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma ropL_iso {X : Matrix a b ℂ} (hX : Xᴴ * X = 1) : adjoint (ropL X) ∘L ropL X = 1 := by
  rw [ropL_adjoint]; ext1 ψ
  refine WithLp.ofLp_injective 2 ?_
  show Xᴴ *ᵥ (X *ᵥ ψ.ofLp) = ψ.ofLp
  rw [mulVec_mulVec, hX, one_mulVec]

lemma tr_op (X : Matrix a a ℂ) : tr (op X) = X.trace := by
  have h : ((op X : EuclideanSpace ℂ a →L[ℂ] EuclideanSpace ℂ a) : _ →ₗ[ℂ] _) =
      Matrix.toLin (EuclideanSpace.basisFun a ℂ).toBasis (EuclideanSpace.basisFun a ℂ).toBasis X := by
    rw [← toEuclideanLin_eq_toLin_orthonormal]; rfl
  rw [tr, h, Matrix.trace_toLin_eq]

/-- Correlators of density matrices as traces of operators. -/
lemma trace_corr (H A B σ : Matrix a a ℂ) (t : ℝ) :
    (A * (exp ((-(Complex.I * t)) • H) * (B * σ) * exp ((Complex.I * t) • H))).trace =
      tr (op σ * (evol (op H) (-t) * op A * evol (op H) t * op B)) := by
  have e : exp ((Complex.I * t) • H) = exp ((-(Complex.I * (-t : ℝ))) • H) := by
    congr 2; push_cast; ring
  rw [← op_evol, ← op_evol, ← e, ← map_mul, ← map_mul, ← map_mul, ← map_mul, tr_op, ← Matrix.mul_assoc,
    trace_mul_comm, trace_mul_comm σ]
  simp only [Matrix.mul_assoc]

/-- The projection onto low energies is a positive matrix. -/
theorem spectral_state {T Ph : Matrix a a ℂ} {x : ℝ} (hP : IsSpectralBelow (op T) (op Ph) x)
    (h0 : Ph.trace ≠ 0) :
    Ph.PosSemidef ∧ (Ph.trace⁻¹ • Ph).PosSemidef ∧ (Ph.trace⁻¹ • Ph).trace = 1 := by
  have hinj : Function.Injective (op : Matrix a a ℂ → _) := (toEuclideanCLM (𝕜 := ℂ) (n := a)).injective
  have h1 : Phᴴ = Ph := hinj (by rw [← op_star, hP.sa])
  have h2 : Ph * Ph = Ph := hinj (by rw [op, map_mul]; exact hP.idem)
  have h3 : Ph.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Ph
    rwa [h1, h2] at this
  have h4 : 0 ≤ Ph.trace⁻¹ := inv_nonneg_of_nonneg h3.trace_nonneg
  exact ⟨h3, h3.smul h4, by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩

/-- A lowest eigenvalue and a low-energy projection exist. -/
theorem exists_spectral_matrix [Nonempty a] {T : Matrix a a ℂ} (hT : T.IsHermitian) (g : ℝ) :
    ∃ (l : ℝ) (Ph : Matrix a a ℂ), IsLowest (op T) l ∧ IsSpectralBelow (op T) (op Ph) (l + g / 2) := by
  have hs : star (op T) = op T := by rw [op_star, hT]
  obtain ⟨l, hl⟩ := exists_isLowest hs
  obtain ⟨P, hP⟩ := exists_isSpectralBelow hs (l + g / 2)
  obtain ⟨Ph, rfl⟩ := (toEuclideanCLM (𝕜 := ℂ) (n := a)).surjective P
  exact ⟨l, Ph, hl, hP⟩

end Rect

variable {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}

/-- The size of the truncated Hamiltonian. -/
theorem norm_keep_HQ_le (h : D.Bounds Δ W Λ v) (K : ℕ) : ‖keep K (HQ D)‖ ≤ Λ + W * K + v := by
  have hW : 0 ≤ W := h.Δ_pos.le.trans h.Δ_le
  have hcut : ∀ X : Matrix (Occ m L) (Occ m L) ℂ, ‖keep K X‖ ≤ ‖X‖ := by
    intro X
    show ‖op (keep K X)‖ ≤ ‖op X‖
    rw [← cut_eq h]
    refine opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
    refine ((trunc h K).norm_Jd _).trans (((op X).le_opNorm _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((trunc h K).norm_J ψ).le (norm_nonneg _)
  have e : keep K (HQ D) = keep K (imp D.Himp) + keep K D.Eb + keep K D.Hhyb := by
    rw [HQ, Ham_eq, Vr_add, add_sub_cancel_right]; rfl
  have h1 : ‖D.Himp‖ ≤ Λ := by
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (Λ_nonneg h) h.imp_nonneg.nonneg).mpr ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
    exact h.imp_le
  have h2 : ‖keep K D.Eb‖ ≤ W * K := by
    have e : keep K D.Eb = diagonal fun x : Kept m L K => ((D.en x.1.2 : ℝ) : ℂ) :=
      submatrix_diagonal _ _ Subtype.val_injective
    rw [e, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have h0 : 0 ≤ D.en x.1.2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    have h3 : D.en x.1.2 ≤ x.1.2.card • W := Finset.sum_le_card_nsmul _ _ _ fun p _ => h.band p
    rw [nsmul_eq_mul, mul_comm] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hW)
    exact_mod_cast x.2.le
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((hcut _).trans ((norm_imp_le _).trans h1)) h2))
    ((hcut _).trans (D.norm_Hhyb_le.trans h.hyb)))

variable {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}

/-- Impurity operators keep the number of quanta. -/
lemma num_comm_imp (h : D.Bounds Δ W Λ v) (X : IOp m) : Commute (gapped h).N (op (imp X)) := by
  show op _ * op _ = op _ * op _
  rw [← map_mul, ← map_mul, num, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

lemma imp_comm_cutoff (h : D.Bounds Δ W Λ v) (K : ℕ) (X : IOp m) :
    Commute (op (imp X)) (cutoff h K).P := by
  have e : (diagonal fun x : Occ m L => ((if K ≤ x.2.card then 1 else 0 : ℝ) : ℂ)) =
      (1 : IOp m) ⊗ₖ diagonal fun S => ((if K ≤ S.card then 1 else 0 : ℝ) : ℂ) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
  show op _ * op _ = op _ * op _
  rw [← map_mul, ← map_mul, e, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

/-- Weight above the cutoff at all times, after an impurity operator acts on a ground state. -/
lemma ground_tail_le (h : D.Bounds Δ W Λ v) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op D.Himp χ = 0) (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 ≤ g) {ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    {K : ℕ} (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K) {X : IOp m} (hX : ‖X‖ ≤ 1) (s : ℝ)
    (ψ : EuclideanSpace ℂ (Occ m L)) :
    ‖(cutoff h K).P ((gapped h).U s (op (imp X) (P₀ ψ)))‖ ≤ Real.exp (-ℓ) * ‖P₀ ψ‖ := by
  set M := gapped h
  have hΔ := h.Δ_pos
  have hW : 0 < W := hΔ.trans_le h.Δ_le
  have hv := h.v_pos
  rw [gapped_H h] at hG
  have hG' := hG.shift
  -- the ground energy is not positive
  have he : e₀ - D.eb ≤ 0 := by
    obtain ⟨φ, h1, h2⟩ := exists_vacuum h hχ hχ0
    have := hG'.energy_ge M.H_sa hg φ
    rw [h1, h2] at this; linarith
  -- the cutoff
  set C := cutoffConst Δ W Λ v with hC
  have hr := one_le_div_log hℓ
  have p1 : 0 < W / Δ := by positivity
  have p2 : 0 < Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by positivity
  have p3 : 0 ≤ |Λ| / Δ := by positivity
  have hCdef : C = 4 * (W / Δ) + 2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ)) + 2 * (|Λ| / Δ) := by
    rw [hC, cutoffConst]; ring
  have hC0 : 0 < C := by linarith
  have hKC : C ≤ K := by nlinarith
  have hexp : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
  have hK1 : 2 * Λ / Δ ≤ K := by
    have : Λ / Δ ≤ |Λ| / Δ := by gcongr; exact le_abs_self _
    rw [mul_div_assoc]; linarith
  have hK2 : 2 * v * W / Δ ^ 2 ≤ K := by
    have e : 2 * v * W / Δ ^ 2 = 2 * ((v / Δ) * (W / Δ)) := by field_simp
    have : (v / Δ) * (W / Δ) ≤ Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hexp
    rw [e]; linarith
  rcases eq_or_ne (P₀ ψ) 0 with hz | hz
  · rw [hz]; simp
  have hn : 0 < ‖P₀ ψ‖ := norm_pos_iff.mpr hz
  have hn' : (‖P₀ ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set Φ := (‖P₀ ψ‖⁻¹ : ℂ) • P₀ ψ with hΦ
  have h1 : ‖Φ‖ = 1 := by rw [hΦ, norm_smul]; simp [hn.ne']
  have h2 : M.H Φ = ((e₀ - D.eb : ℝ) : ℂ) • Φ := by rw [hΦ, map_smul, hG'.eig, smul_comm]
  have h3 := ground_tail (cutoff h K) hv ((norm_op_imp_le X).trans hX) (num_comm_imp h X) h1 h2 he
    hK1 hK2 s
  have h4 := cutoff_choice (a := 2 * (W / Δ)) (c := 2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ)))
    (C := C) (l := ℓ) (K := K) (by positivity) (by positivity) (by linarith) (by linarith) hℓ hK
  have e1 : (K : ℝ) / (2 * (W / Δ)) = Δ * K / (2 * W) := by field_simp
  have e2 : (K : ℝ) / (2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ))) =
      Δ ^ 2 * K / (2 * Real.exp 1 ^ 2 * v * W) := by field_simp
  rw [e1, e2] at h4
  have h5 := h3.trans (Real.exp_le_exp.mpr (neg_le_neg h4))
  have h6 : P₀ ψ = (‖P₀ ψ‖ : ℂ) • Φ := by rw [hΦ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  rw [h6, map_smul, map_smul, map_smul, norm_smul, norm_smul, h1, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

/-- **The static part of Theorem 2.** `P₀` projects onto the ground space of the full Hamiltonian,
    with gap `g`. The columns of `J` span a trial space with fewer than `K` quanta that contains the
    ground states up to `θ`, and `T` is the Hamiltonian on it up to `ζ`. The spectral projection `Ph`
    of `T` for energies below its lowest eigenvalue `l` plus `g/2` then gives the ground-state
    correlator with the truncated dynamics. -/
theorem ritz_discrete {n : Type*} [Fintype n] [DecidableEq n] (h : D.Bounds Δ W Λ v)
    {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1) (hχ0 : op D.Himp χ = 0)
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (t : ℝ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    {J : Matrix (Kept m L K) n ℂ} (hJ : Jᴴ * J = 1) {θ ζ : ℝ}
    (hθ : ∀ ψ, op D.Ham ψ = (e₀ : ℂ) • ψ → ‖adjoint (embed m L K) ψ -
      op (J * Jᴴ) (adjoint (embed m L K) ψ)‖ ≤ θ * ‖ψ‖)
    {T : Matrix n n ℂ} (hTζ : ‖T - Jᴴ * keep K (HQ D) * J‖ ≤ ζ) {l : ℝ} (hl : IsLowest (op T) l)
    {Ph : Matrix n n ℂ} (hP : IsSpectralBelow (op T) (op Ph) (l + g / 2))
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2)
    (hsmall : 12 * ((Λ + W * K + v) * (Real.exp (-ℓ) + θ) + ζ) ≤ g) :
    Ph.trace ≠ 0 ∧ ‖corr D.Ham (imp A) (imp B) P₀ t -
      (keep K (imp A) * (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) *
        (Ph.trace⁻¹ • (J * Ph * Jᴴ))) * exp ((Complex.I * t) • keep K (HQ D)))).trace‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ +
        ((Λ + W * K + v) * (Real.exp (-ℓ) + θ) + ζ) / g) := by
  have hW : 0 ≤ W := h.Δ_pos.le.trans h.Δ_le
  have hΛ := Λ_nonneg h
  set τ := Real.exp (-ℓ) with hτdef
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
  have hG' : IsGround (gapped h).H P₀ (e₀ - D.eb) g := by
    rw [gapped_H h] at hG; exact hG.shift
  have hθ0 : 0 ≤ θ := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ, P₀ ψ ≠ 0 := by
      by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
    have := (norm_nonneg _).trans (hθ _ (hG.eig ψ))
    exact nonneg_of_mul_nonneg_left this (norm_pos_iff.mpr hψ)
  have eHK : op (keep K (HQ D)) = (trunc h K).HK := op_few_HQ h K
  have tl : ∀ {X : IOp m}, ‖X‖ ≤ 1 → ∀ s ψ, ‖(cutoff h K).P ((gapped h).U s (op (imp X) (P₀ ψ)))‖ ≤
      τ * ‖P₀ ψ‖ := fun hX s ψ => ground_tail_le h hχ hχ0 hG hg.le hℓ hK hX s ψ
  have tl1 : ∀ s ψ, ‖(cutoff h K).P ((gapped h).U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖ := by
    intro s ψ
    have h1 := tl (X := 1) norm_one_matrix_le s ψ
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rwa [e] at h1
  have hT : Trial (trunc h K) P₀ (ropL J) (op T) τ θ ζ ((Λ + W * K + v) * (τ + θ) + ζ) := by
    refine ⟨ropL_iso hJ, fun ψ => ?_, fun ψ => ?_, ?_, ?_⟩
    · have := tl1 0 ψ
      rwa [GappedHam.U, evol_zero] at this
    · have h1 := hθ _ (hG.eig ψ)
      have e : op (J * Jᴴ) = ropL J ∘L adjoint (ropL J) := by
        have := op_sandwich J 1
        rw [Matrix.mul_one] at this
        rw [this, op, map_one]; rfl
      rw [e] at h1; exact h1
    · rw [← eHK, ← op_compress, ← map_sub]; exact hTζ
    · have h1 : ‖(trunc h K).HK‖ ≤ Λ + W * K + v := by
        rw [← eHK]; exact norm_keep_HQ_le h K
      have h2 := mul_le_mul_of_nonneg_right h1 hθ0
      have h3 : 0 ≤ (Λ + W * K) * τ := by positivity
      show v * τ + _ + _ ≤ _
      linarith
  obtain ⟨h1, h2⟩ := hT.compare hG' hg h0 ((norm_op_imp_le A).trans hA) ((norm_op_imp_le B).trans hB)
    (imp_comm_cutoff h K B) hτ0 hθ0 tl1 (tl hB) hτθ hsmall hl hP t
  rw [tr_op] at h1 h2
  refine ⟨h1, ?_⟩
  have e1 : corr D.Ham (imp A) (imp B) P₀ t = tr (P₀ * ((gapped h).U (-t) * op (imp A) *
      (gapped h).U t * op (imp B))) / tr P₀ := by
    rw [corr, gapped_H h, evol_conj_shift]; rfl
  have e2 : (keep K (imp A) * (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) *
      (Ph.trace⁻¹ • (J * Ph * Jᴴ))) * exp ((Complex.I * t) • keep K (HQ D)))).trace =
      tr ((ropL J ∘L op Ph ∘L adjoint (ropL J)) * (evol (trunc h K).HK (-t) *
        (trunc h K).cut (op (imp A)) * evol (trunc h K).HK t * (trunc h K).cut (op (imp B)))) /
        Ph.trace := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_corr,
      op_sandwich, eHK, cut_eq, cut_eq, smul_eq_mul, div_eq_inv_mul]
  rw [e1, e2]
  exact h2

end ImpurityComplexity.Quench
