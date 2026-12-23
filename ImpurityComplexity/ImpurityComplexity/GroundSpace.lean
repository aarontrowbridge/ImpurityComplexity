import ImpurityComplexity.TruncatedDynamics

/-!
# Ground space and correlators of the truncated Hamiltonian

`correlator_compare`: if the evolved ground states have weight at most `τ` above the cutoff, the
correlator of the truncated Hamiltonian in its own low-energy space is within
`2τ (2 + v|t| + 2v/g)` of the exact ground-state correlator, where `g` is the many-body gap.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma proj_inner {P : E →L[ℂ] E} (hP : star P = P) (x y : E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [star_eq_adjoint] at hP
  nth_rewrite 1 [← hP]; exact adjoint_inner_left _ _ _

lemma app_mul {X Y Z : E →L[ℂ] E} (h : X * Y = Z) (ψ : E) : X (Y ψ) = Z ψ :=
  congrArg (fun X : E →L[ℂ] E => X ψ) h

lemma norm_proj_le {P : E →L[ℂ] E} (hP : star P = P) (hi : P * P = P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h : ‖P x‖ * ‖P x‖ ≤ ‖x‖ * ‖P x‖ := by
    calc ‖P x‖ * ‖P x‖ = ‖⟪x, P x⟫_ℂ‖ := by
          rw [← app_mul hi x, ← proj_inner hP, app_mul hi, inner_self_eq_norm_sq_to_K, norm_pow]
          simp [sq]
      _ ≤ _ := norm_inner_le_norm _ _
  rcases (norm_nonneg (P x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h0

variable [FiniteDimensional ℂ E]

lemma tr_proj {P : E →L[ℂ] E} (hi : P * P = P) :
    tr P = Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) := by
  refine LinearMap.IsProj.trace (p := LinearMap.range (P : E →ₗ[ℂ] E)) ⟨fun x => ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact app_mul hi y

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- An injective map between the ranges of two projections bounds the rank. -/
lemma rank_le {P : E →L[ℂ] E} {P' : F →L[ℂ] F} (R : E →L[ℂ] F)
    (h : ∀ ψ, P' (R (P ψ)) = 0 → P ψ = 0) :
    Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) ≤
      Module.finrank ℂ (LinearMap.range (P' : F →ₗ[ℂ] F)) := by
  let f : LinearMap.range (P : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (P' : F →ₗ[ℂ] F) :=
    (((P' : F →ₗ[ℂ] F) ∘ₗ (R : E →ₗ[ℂ] F)).domRestrict _).codRestrict _ fun x => ⟨R x, rfl⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨_, ψ, rfl⟩ hx
  exact Subtype.ext (h ψ (congrArg Subtype.val hx))

end Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {M : GappedHam E} {Q : M.Cutoff} (T : Truncation Q F) {P₀ : E →L[ℂ] E} {e₀ g : ℝ}

/-- The ground energy bounds the energy of every state. -/
lemma IsGround.energy_ge {H : E →L[ℂ] E} (hG : IsGround H P₀ e₀ g) (hH : star H = H) (hg : 0 ≤ g)
    (ψ : E) : e₀ * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re := by
  set a := P₀ ψ with ha
  set b := ψ - P₀ ψ with hb
  have hPb : P₀ b = 0 := by rw [hb, map_sub, app_mul hG.idem, sub_self]
  have hψ : ψ = a + b := by rw [ha, hb]; abel
  have hab : ⟪a, b⟫_ℂ = 0 := by rw [ha, proj_inner hG.sa, hPb, inner_zero_right]
  have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have h1 : ⟪a, H b⟫_ℂ = 0 := by
    rw [← proj_inner hH, hG.eig, inner_smul_left, hab, mul_zero]
  have h2 : ⟪b, H a⟫_ℂ = 0 := by rw [hG.eig, inner_smul_right, hba, mul_zero]
  have h3 : (⟪a, H a⟫_ℂ).re = e₀ * ‖a‖ ^ 2 := by
    rw [hG.eig, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]; norm_cast
  have h4 := hG.gap b hPb
  have h5 : ‖ψ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) a b
    rw [hab] at this; rw [hψ, this]; simp
  have h6 : (⟪ψ, H ψ⟫_ℂ).re = (⟪a, H a⟫_ℂ).re + (⟪b, H b⟫_ℂ).re := by
    rw [hψ, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]; simp
  rw [h6, h3, h5]
  nlinarith [sq_nonneg ‖b‖]

namespace Truncation

variable {T}

lemma residual (hG : IsGround M.H P₀ e₀ g) {τ : ℝ} (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) (ψ : E) :
    ‖T.HK (adjoint T.J (P₀ ψ)) - (e₀ : ℂ) • adjoint T.J (P₀ ψ)‖ ≤ M.v * τ * ‖P₀ ψ‖ := by
  have h := T.norm_leak_le (P₀ ψ)
  rw [hG.eig, map_smul] at h
  refine h.trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hτ ψ) M.v_nonneg

lemma half_le {τ : ℝ} (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) (hτ1 : τ ≤ 1 / 2) (ψ : E) :
    ‖P₀ ψ‖ / 2 ≤ ‖adjoint T.J (P₀ ψ)‖ := by
  have h := norm_sub_norm_le (P₀ ψ) (Q.P (P₀ ψ))
  rw [← T.JJ', T.norm_J] at h
  nlinarith [hτ ψ, norm_nonneg (P₀ ψ)]

lemma re_HK (ψ : F) : (⟪ψ, T.HK ψ⟫_ℂ).re = (⟪T.J ψ, M.H (T.J ψ)⟫_ℂ).re := by
  rw [← adjoint_inner_right]; rfl

variable {l : ℝ} {Ph : F →L[ℂ] F} {τ : ℝ}

/-- The lowest eigenvalue of the truncated Hamiltonian is close to the ground energy. -/
lemma lowest (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) (hτ1 : τ ≤ 1 / 2) (hτ2 : M.v * τ ≤ g / 8)
    (hl : IsLowest T.HK l) : e₀ ≤ l ∧ l ≤ e₀ + g / 4 := by
  constructor
  · obtain ⟨ψ, h1, h2⟩ := hl.attained
    have := hG.energy_ge M.H_sa hg.le (T.J ψ)
    rw [T.norm_J, h1, ← re_HK, h2] at this; linarith
  · obtain ⟨ψ, hψ⟩ : ∃ ψ, P₀ ψ ≠ 0 := by
      by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)
    set x := adjoint T.J (P₀ ψ) with hx
    have hφ : 0 < ‖P₀ ψ‖ := norm_pos_iff.mpr hψ
    have h1 := half_le (T := T) hτ hτ1 ψ
    have hx0 : 0 < ‖x‖ := by linarith
    have h2 := residual (T := T) hG hτ ψ
    have h3 : (⟪x, T.HK x⟫_ℂ).re = e₀ * ‖x‖ ^ 2 + (⟪x, T.HK x - (e₀ : ℂ) • x⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
        Complex.re_ofReal_mul]
      have : (((‖x‖ : ℂ)) ^ 2).re = ‖x‖ ^ 2 := by norm_cast
      simp only [Complex.coe_algebraMap] at *; rw [this]; ring
    have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (T.HK x - (e₀ : ℂ) • x))
    have h5 := hl.le x
    have h6 : ‖T.HK x - (e₀ : ℂ) • x‖ ≤ g / 4 * ‖x‖ := by
      refine h2.trans ?_
      nlinarith
    have h7 : l * ‖x‖ ^ 2 ≤ (e₀ + g / 4) * ‖x‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)

/-- Component of a ground state outside the low-energy space of the truncated Hamiltonian. -/
lemma outside (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g)
    (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) (he : e₀ ≤ l)
    (hP : IsSpectralBelow T.HK Ph (l + g / 2)) (ψ : E) :
    ‖adjoint T.J (P₀ ψ) - Ph (adjoint T.J (P₀ ψ))‖ ≤ 2 * M.v * τ / g * ‖P₀ ψ‖ := by
  set x := adjoint T.J (P₀ ψ)
  set w := x - Ph x with hw
  set r := T.HK x - (e₀ : ℂ) • x with hr
  have hPw : Ph w = 0 := by rw [hw, map_sub, app_mul hP.idem, sub_self]
  have h1 := hP.above w hPw
  have h2 : T.HK w = (e₀ : ℂ) • w + (r - Ph r) := by
    rw [hw, hr, map_sub, map_sub, map_smul, show T.HK (Ph x) = Ph (T.HK x) from app_mul hP.comm x]
    simp only [smul_sub]; abel
  have h3 : (⟪w, T.HK w⟫_ℂ).re = e₀ * ‖w‖ ^ 2 + (⟪w, r⟫_ℂ).re := by
    rw [h2, inner_add_right, inner_sub_right, ← proj_inner hP.sa, hPw, inner_zero_left, sub_zero,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.re_ofReal_mul]
    norm_cast
  have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) w r)
  have h5 := residual (T := T) hG hτ ψ
  have h6 : g / 2 * ‖w‖ * ‖w‖ ≤ ‖r‖ * ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
  have h7 : g / 2 * ‖w‖ ≤ ‖r‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h6 h
  have h8 : 2 * M.v * τ / g * ‖P₀ ψ‖ = (M.v * τ * ‖P₀ ψ‖) * (2 / g) := by ring
  rw [h8, ← div_le_iff₀ (by positivity)]
  have : ‖w‖ / (2 / g) = g / 2 * ‖w‖ := by field_simp
  rw [this]; exact h7.trans h5

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The two spaces have the same dimension. -/
lemma trace_eq (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    (hτ : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖) (hτ1 : τ ≤ 1 / 2) (hτ2 : M.v * τ ≤ g / 8)
    (hl : IsLowest T.HK l) (hP : IsSpectralBelow T.HK Ph (l + g / 2)) : tr Ph = tr P₀ := by
  obtain ⟨he1, he2⟩ := lowest (T := T) hG hg h0 hτ hτ1 hτ2 hl
  rw [tr_proj hP.idem, tr_proj hG.idem]
  norm_cast
  refine le_antisymm (rank_le T.J fun ψ hψ => ?_) (rank_le (adjoint T.J) fun ψ hψ => ?_)
  · by_contra h
    have h1 := hP.below (Ph ψ) (app_mul hP.idem ψ) h
    have h2 := hG.gap _ hψ
    rw [T.norm_J, ← re_HK] at h2
    have h3 : 0 < ‖Ph ψ‖ ^ 2 := by have := norm_pos_iff.mpr h; positivity
    nlinarith
  · have h1 := outside (T := T) hG hg hτ he1 hP ψ
    rw [hψ, sub_zero] at h1
    have h2 := half_le (T := T) hτ hτ1 ψ
    have h3 : 2 * M.v * τ / g ≤ 1 / 4 := by rw [div_le_iff₀ hg]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (P₀ ψ))
    exact norm_le_zero_iff.mp (by linarith)

/-- **Ground-state correlators from the truncated Hamiltonian.** -/
theorem correlator_compare (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hBP : Commute B Q.P) (hτ0 : 0 ≤ τ)
    (hτ : ∀ s ψ, ‖Q.P (M.U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖)
    (hτB : ∀ s ψ, ‖Q.P (M.U s (B (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖) (hτ1 : τ ≤ 1 / 2)
    (hτ2 : M.v * τ ≤ g / 8) (hl : IsLowest T.HK l) (hP : IsSpectralBelow T.HK Ph (l + g / 2))
    (t : ℝ) :
    ‖tr (P₀ * (M.U (-t) * A * M.U t * B)) / tr P₀ -
      tr (Ph * (evol T.HK (-t) * T.cut A * evol T.HK t * T.cut B)) / tr Ph‖ ≤
      2 * τ * (2 + M.v * |t| + 2 * M.v / g) := by
  have hv := M.v_nonneg
  have hU0 : ∀ φ, M.U 0 φ = φ := fun φ => by rw [U, evol_zero]; rfl
  have hτs : ∀ ψ, ‖Q.P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖ := fun ψ => by simpa [hU0] using hτ 0 ψ
  have htr := trace_eq (T := T) hG hg h0 hτs hτ1 hτ2 hl hP
  obtain ⟨he1, -⟩ := lowest (T := T) hG hg h0 hτs hτ1 hτ2 hl
  set V := evol T.HK with hV
  set X := M.U (-t) * A * M.U t * B with hX
  set Y := V (-t) * T.cut A * V t * T.cut B with hY
  -- transport to the full space
  let Y' : E →L[ℂ] E := T.J ∘L Y ∘L adjoint T.J
  let P' : E →L[ℂ] E := T.J ∘L Ph ∘L adjoint T.J
  have hcyc : ∀ Z : F →L[ℂ] F, tr (T.J ∘L Z ∘L adjoint T.J) = tr Z := by
    intro Z
    have := LinearMap.trace_comp_comm' ((Z : F →ₗ[ℂ] F) ∘ₗ (adjoint T.J : E →ₗ[ℂ] F))
      (T.J : F →ₗ[ℂ] E)
    refine this.trans ?_
    rw [tr]; congr 1
    ext ψ; show Z (adjoint T.J (T.J ψ)) = Z ψ; rw [T.JJ]
  have hmul : ∀ Z Z' : F →L[ℂ] F, (T.J ∘L Z ∘L adjoint T.J : E →L[ℂ] E) *
      (T.J ∘L Z' ∘L adjoint T.J : E →L[ℂ] E) = T.J ∘L (Z * Z') ∘L adjoint T.J := by
    intro Z Z'; ext φ
    show T.J (Z (adjoint T.J (T.J (Z' (adjoint T.J φ))))) = _
    rw [T.JJ]; rfl
  have hP'tr : tr P' = tr P₀ := (hcyc Ph).trans htr
  have hP'i : P' * P' = P' := by rw [hmul, hP.idem]
  have hP's : star P' = P' := by
    have h := hP.sa
    rw [star_eq_adjoint] at h ⊢
    simp only [P', adjoint_comp, adjoint_adjoint, h, comp_assoc]
  have hYtr : tr (Ph * Y) = tr (P' * Y') := by rw [hmul, hcyc]
  have hJ1 : ‖T.J‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun ψ => by rw [T.norm_J, one_mul]
  have hcutn : ∀ {Z : E →L[ℂ] E}, ‖Z‖ ≤ 1 → ∀ ψ, ‖T.cut Z ψ‖ ≤ ‖ψ‖ := by
    intro Z hZ ψ
    refine (T.norm_Jd _).trans ((Z.le_opNorm _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ).trans (T.norm_J ψ).le
  have hY1 : ‖Y'‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun φ => by
    show ‖T.J (V (-t) (T.cut A (V t (T.cut B (adjoint T.J φ)))))‖ ≤ _
    rw [T.norm_J, norm_evol_apply T.HK_sa, one_mul]
    refine (hcutn hA _).trans ?_
    rw [norm_evol_apply T.HK_sa]
    exact (hcutn hB _).trans (T.norm_Jd φ)
  -- the dynamics on the exact ground space
  have hdyn : ‖tr (P₀ * (X - Y'))‖ ≤ 2 * (τ + |t| * (M.v * τ)) * hs P₀ := by
    refine norm_tr_proj_le hG.sa hG.idem fun ψ => ?_
    set φ := P₀ ψ
    set c := τ + |t| * (M.v * τ) with hc
    have h1 : ‖M.U t φ - T.J (V t (adjoint T.J φ))‖ ≤ c * ‖φ‖ := by
      have := T.truncation (fun s => hτ s ψ) t
      rw [hc]; linarith
    have h2 : ‖M.U t (B φ) - T.J (V t (adjoint T.J (B φ)))‖ ≤ c * ‖φ‖ := by
      have := T.truncation (fun s => hτB s ψ) t
      rw [hc]; linarith
    have e1 : ⟪φ, X φ⟫_ℂ = ⟪M.U t φ, A (M.U t (B φ))⟫_ℂ := by
      show ⟪φ, M.U (-t) (A (M.U t (B φ)))⟫_ℂ = _
      rw [U, ← star_evol M.H_sa, star_eq_adjoint, adjoint_inner_right]; rfl
    have e2 : ⟪φ, Y' φ⟫_ℂ =
        ⟪T.J (V t (adjoint T.J φ)), A (T.J (V t (adjoint T.J (B φ))))⟫_ℂ := by
      have hBJ : adjoint T.J (B (T.J (adjoint T.J φ))) = adjoint T.J (B φ) := by
        rw [T.JJ', map_sub, map_sub, show B (Q.P φ) = Q.P (B φ) from app_mul hBP.eq φ, T.Jd_P,
          sub_zero]
      show ⟪φ, T.J (V (-t) (adjoint T.J (A (T.J (V t
        (adjoint T.J (B (T.J (adjoint T.J φ)))))))))⟫_ℂ = _
      rw [hBJ, ← adjoint_inner_left, hV, ← star_evol T.HK_sa, star_eq_adjoint, adjoint_inner_right,
        adjoint_inner_right]
    have e3 : ⟪φ, (X - Y') φ⟫_ℂ = ⟪M.U t φ - T.J (V t (adjoint T.J φ)), A (M.U t (B φ))⟫_ℂ +
        ⟪T.J (V t (adjoint T.J φ)), A (M.U t (B φ) - T.J (V t (adjoint T.J (B φ))))⟫_ℂ := by
      rw [show (X - Y') φ = X φ - Y' φ from rfl, inner_sub_right, e1, e2, inner_sub_left, map_sub,
        inner_sub_right]
      ring
    have hAn : ∀ y, ‖A y‖ ≤ ‖y‖ := fun y =>
      (A.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
    have hBn : ‖B φ‖ ≤ ‖φ‖ := (B.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
    have n1 : ‖A (M.U t (B φ))‖ ≤ ‖φ‖ := (hAn _).trans (by rw [M.norm_U_apply]; exact hBn)
    have n2 : ‖T.J (V t (adjoint T.J φ))‖ ≤ ‖φ‖ := by
      rw [T.norm_J, norm_evol_apply T.HK_sa]; exact T.norm_Jd φ
    have hc0 : 0 ≤ c := by positivity
    rw [e3]
    calc _ ≤ c * ‖φ‖ * ‖φ‖ + ‖φ‖ * (c * ‖φ‖) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_inner_le_norm _ _).trans (by gcongr))
            ((norm_inner_le_norm _ _).trans (mul_le_mul n2 ((hAn _).trans h2) (norm_nonneg _)
              (norm_nonneg _))))
      _ = _ := by ring
  -- the ground space
  have hproj : ‖tr (P₀ * Y') - tr (P' * Y')‖ ≤ 2 * (τ + 2 * M.v * τ / g) * hs P₀ := by
    refine norm_tr_proj_sub_le hG.sa hG.idem hP's hP'i hP'tr hY1 (by positivity) fun ψ => ?_
    have e : ((1 - P') * P₀) ψ = Q.P (P₀ ψ) +
        T.J (adjoint T.J (P₀ ψ) - Ph (adjoint T.J (P₀ ψ))) := by
      show P₀ ψ - T.J (Ph (adjoint T.J (P₀ ψ))) = _
      rw [map_sub, T.JJ']; abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hτs ψ) ?_)
    rw [T.norm_J]; exact outside (T := T) hG hg hτs he1 hP ψ
  have hm : (hs P₀ : ℂ) = tr P₀ := hs_proj hG.sa hG.idem
  have hm0 : 0 < hs P₀ := by
    refine (hs_nonneg P₀).lt_of_ne' fun h => h0 ?_
    have h1 : tr P₀ = 0 := by rw [← hm, h]; simp
    rw [tr_proj hG.idem] at h1
    have h2 : Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) = 0 := by exact_mod_cast h1
    have h3 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h2)
    ext ψ; exact congrArg (fun f : E →ₗ[ℂ] E => f ψ) h3
  rw [htr, hYtr, ← sub_div, ← hm, norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le,
    div_le_iff₀ hm0]
  have e : tr (P₀ * X) - tr (P' * Y') = tr (P₀ * (X - Y')) + (tr (P₀ * Y') - tr (P' * Y')) := by
    rw [mul_sub, tr_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hdyn hproj).trans (le_of_eq ?_))
  field_simp; ring

end Truncation

end ImpurityComplexity.GappedHam
