import ImpurityComplexity.PowerState

/-!
# Clusters of low energies

A degenerate ground state of an impurity in a continuous bath splits in a discrete bath into a
cluster of energies. `IsCluster H P₀ e₀ w g`: `P₀` commutes with `H`, the energies on its range
lie within `w` of `e₀`, and those on the complement are at least `e₀ + g`. An exact ground space
with gap `g` is a cluster of width `0` (`IsGround.isCluster`). `StaticTrial.trace_eq`,
`StaticTrial.spread` and `cluster_compare` give the static part of Theorem 2 for clusters,
`growth_tail` the bound on the number of bath quanta for all states of bounded energy.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open NormedSpace ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `P₀` projects onto a cluster of energies of `H` within `w` of `e₀`; all other energies are at
    least `e₀ + g`. -/
structure IsCluster (H P₀ : E →L[ℂ] E) (e₀ w g : ℝ) : Prop where
  sa : star P₀ = P₀
  idem : P₀ * P₀ = P₀
  comm : H * P₀ = P₀ * H
  width : ‖(H - (e₀ : ℂ) • 1) * P₀‖ ≤ w
  gap : ∀ ψ, P₀ ψ = 0 → (e₀ + g) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re

/-- An exact ground space is a cluster of width `0`. -/
lemma IsGround.isCluster {H P₀ : E →L[ℂ] E} {e₀ g : ℝ} (h : IsGround H P₀ e₀ g) (hH : star H = H) :
    IsCluster H P₀ e₀ 0 g where
  sa := h.sa
  idem := h.idem
  comm := by
    have h1 : H * P₀ = (e₀ : ℂ) • P₀ := by ext ψ; exact h.eig ψ
    have h2 := congrArg star h1
    rw [star_mul, h.sa, hH, star_smul, h.sa] at h2
    rw [h1, h2]; simp
  width := by
    have h1 : (H - (e₀ : ℂ) • 1) * P₀ = 0 := by
      ext ψ
      show H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ = 0
      rw [h.eig, sub_self]
    rw [h1, norm_zero]
  gap := h.gap

namespace IsCluster
variable {H P₀ : E →L[ℂ] E} {e₀ w g : ℝ}

lemma mono (h : IsCluster H P₀ e₀ w g) {w' g' : ℝ} (hw : w ≤ w') (hg : g' ≤ g) :
    IsCluster H P₀ e₀ w' g' :=
  ⟨h.sa, h.idem, h.comm, h.width.trans hw, fun ψ hψ =>
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (h.gap ψ hψ)⟩

lemma w_nonneg (h : IsCluster H P₀ e₀ w g) : 0 ≤ w := (norm_nonneg _).trans h.width

lemma res (h : IsCluster H P₀ e₀ w g) (ψ : E) :
    ‖H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ‖ ≤ w * ‖P₀ ψ‖ := by
  have h1 := (((H - (e₀ : ℂ) • 1) * P₀).le_opNorm (P₀ ψ)).trans
    (mul_le_mul_of_nonneg_right h.width (norm_nonneg _))
  have e : ((H - (e₀ : ℂ) • 1) * P₀) (P₀ ψ) = H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ := by
    show H (P₀ (P₀ ψ)) - (e₀ : ℂ) • P₀ (P₀ ψ) = _
    rw [app_mul h.idem]
  rwa [e] at h1

/-- A bound of the width from residuals. -/
lemma width_of_res {w : ℝ} (hw : 0 ≤ w) (hs : star P₀ = P₀) (hi : P₀ * P₀ = P₀)
    (h : ∀ ψ, ‖H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ‖ ≤ w * ‖P₀ ψ‖) : ‖(H - (e₀ : ℂ) • 1) * P₀‖ ≤ w :=
  opNorm_le_bound _ hw fun ψ => (h ψ).trans
    (mul_le_mul_of_nonneg_left (norm_proj_le hs hi ψ) hw)

/-- Energies on the cluster. -/
lemma form (h : IsCluster H P₀ e₀ w g) (ψ : E) :
    |(⟪P₀ ψ, H (P₀ ψ)⟫_ℂ).re - e₀ * ‖P₀ ψ‖ ^ 2| ≤ w * ‖P₀ ψ‖ ^ 2 := by
  have e : (⟪P₀ ψ, H (P₀ ψ)⟫_ℂ).re - e₀ * ‖P₀ ψ‖ ^ 2 =
      (⟪P₀ ψ, H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (h.res ψ) (norm_nonneg (P₀ ψ))
  nlinarith

/-- The bottom of the cluster bounds the energy of every state. -/
lemma energy_ge (h : IsCluster H P₀ e₀ w g) (hg : 0 ≤ g) (ψ : E) :
    (e₀ - w) * ‖ψ‖ ^ 2 ≤ (⟪ψ, H ψ⟫_ℂ).re := by
  set a := P₀ ψ with ha
  set b := ψ - P₀ ψ with hb
  have hPb : P₀ b = 0 := by rw [hb, map_sub, app_mul h.idem, sub_self]
  have hψ : ψ = a + b := by rw [ha, hb]; abel
  have hab : ⟪a, b⟫_ℂ = 0 := by rw [ha, proj_inner h.sa, hPb, inner_zero_right]
  have h1 : ⟪a, H b⟫_ℂ = 0 := by
    rw [ha, proj_inner h.sa, show P₀ (H b) = H (P₀ b) from (app_mul h.comm b).symm, hPb, map_zero,
      inner_zero_right]
  have h2 : ⟪b, H a⟫_ℂ = 0 := by
    rw [ha, app_mul h.comm ψ]
    show ⟪b, P₀ (H ψ)⟫_ℂ = 0
    rw [← proj_inner h.sa, hPb, inner_zero_left]
  have h3 := (abs_le.mp (h.form ψ)).1
  have h4 := h.gap b hPb
  have h5 : ‖ψ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) a b
    rw [hab] at this; rw [hψ, this]; simp
  have h6 : (⟪ψ, H ψ⟫_ℂ).re = (⟪a, H a⟫_ℂ).re + (⟪b, H b⟫_ℂ).re := by
    rw [hψ, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]; simp
  have hw := h.w_nonneg
  rw [h6, h5]
  nlinarith [sq_nonneg ‖b‖]

lemma exists_ne (h0 : P₀ ≠ 0) : ∃ ψ, P₀ ψ ≠ 0 := by
  by_contra h; push Not at h; exact h0 (ContinuousLinearMap.ext h)

end IsCluster

/-! ## Imaginary time on a space of bounded energy -/

/-- On the range of a projection that commutes with `H` and on which the energies are at most `b`,
    `e^{lH}` grows at most by `e^{lb}`. -/
lemma growth_of_proj {H P : E →L[ℂ] E} {b : ℝ} (hs : star P = P) (hi : P * P = P)
    (hc : H * P = P * H) (hle : ∀ ψ, (⟪P ψ, H (P ψ)⟫_ℂ).re ≤ b * ‖P ψ‖ ^ 2) {l : ℝ} (hl : 0 ≤ l)
    (ψ : E) : ‖exp (l • H) (P ψ)‖ ≤ Real.exp (l * b) * ‖P ψ‖ := by
  let Y : ℝ → E →L[ℂ] E := fun s => exp (s • H) * P
  let R : ℝ → E →L[ℂ] E := fun _ => P * H * P + (b : ℂ) • (1 - P)
  have hY : ∀ s, HasDerivAt Y (R s * Y s) s := by
    intro s
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) H s).mul_const P).congr_deriv ?_
    have h1 : P * (exp (s • H) * P) = exp (s • H) * P := by
      have h2 : Commute P (exp (s • H)) :=
        commute_exp (((show Commute H P from hc).symm).smul_right s)
      rw [← mul_assoc, h2.eq, mul_assoc, hi]
    have h3 : (1 - P) * (exp (s • H) * P) = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    have h4 : P * H * P * (exp (s • H) * P) = H * (exp (s • H) * P) := by
      rw [mul_assoc, h1, ← hc, mul_assoc, h1]
    show _ = (P * H * P + (b : ℂ) • (1 - P)) * (exp (s • H) * P)
    rw [add_mul, smul_mul_assoc, h3, smul_zero, add_zero, h4, mul_assoc]
  have hR : ∀ s φ, (⟪φ, R s φ⟫_ℂ).re ≤ b * ‖φ‖ ^ 2 := by
    intro s φ
    have e : R s φ = P (H (P φ)) + (b : ℂ) • (φ - P φ) := rfl
    have h1 : (⟪φ, P (H (P φ))⟫_ℂ).re = (⟪P φ, H (P φ)⟫_ℂ).re := by rw [proj_inner hs]
    have h2 : (⟪φ, φ - P φ⟫_ℂ).re = ‖φ‖ ^ 2 - ‖P φ‖ ^ 2 := by
      have h3 : ⟪φ, P φ⟫_ℂ = ⟪P φ, P φ⟫_ℂ := by rw [proj_inner hs, app_mul hi]
      rw [inner_sub_right, h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        Complex.sub_re]
      norm_cast
    rw [e, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, h1, h2]
    linarith [hle φ]
  have h := norm_le_of_growth (C := fun s => b * s) hY
    (fun s => by simpa using (hasDerivAt_id s).const_mul b) hR hl
  have h0 : ‖Y 0‖ ≤ 1 := by
    simp only [Y, zero_smul, exp_zero, one_mul]
    exact opNorm_le_bound _ zero_le_one fun φ => by rw [one_mul]; exact norm_proj_le hs hi φ
  have e : exp (l • H) (P ψ) = Y l (P ψ) := by
    show _ = exp (l • H) (P (P ψ))
    rw [app_mul hi]
  rw [e]
  refine ((Y l).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine h.trans ((mul_le_of_le_one_right (Real.exp_pos _).le h0).trans (le_of_eq ?_))
  congr 1; ring

variable {M : GappedHam E}

/-- A state of bounded energy has few excitations. -/
theorem growth_weight {Φ : E} {b : ℝ}
    (hΦ : ∀ l : ℝ, 0 ≤ l → ‖exp (l • M.H) Φ‖ ≤ Real.exp (l * b) * ‖Φ‖) {a : ℝ} (ha : 0 ≤ a) :
    ‖M.wt a Φ‖ ≤ Real.exp (M.v / M.Δ * Real.sinh a + a / M.Δ * b) * ‖Φ‖ := by
  have hΔ := M.Δ_pos
  set l := a / M.Δ with hl
  have hla : l * M.Δ = a := by rw [hl]; field_simp
  have hl0 : 0 ≤ l := by positivity
  have h2 : M.wt a Φ = (M.wt (l * M.Δ) * exp (-(l • M.H))) (exp (l • M.H) Φ) := by
    have h3 : (M.wt (l * M.Δ) * exp (-(l • M.H))) * exp (l • M.H) = M.wt a := by
      rw [mul_assoc, exp_neg_mul_exp, mul_one, hla]
    exact (congrArg (fun X : E →L[ℂ] E => X Φ) h3).symm
  rw [h2, Real.exp_add, mul_assoc]
  refine (le_opNorm _ _).trans (mul_le_mul ?_ (hΦ l hl0) (norm_nonneg _) (Real.exp_pos _).le)
  have := M.weighted_down hl0
  rw [hla] at this
  rwa [hla]

/-- **Excitation tail of the states of bounded energy.** `ground_tail` for every state on which
    `e^{lH}` grows at most by `e^{lb}`, `b ≥ 0`. -/
theorem growth_tail (Q : M.Cutoff) (hv : 0 < M.v) {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1)
    (hBN : Commute M.N B) {Φ : E} {b : ℝ}
    (hΦ : ∀ l : ℝ, 0 ≤ l → ‖exp (l • M.H) Φ‖ ≤ Real.exp (l * b) * ‖Φ‖)
    (hK1 : 2 * (M.Λ + b * (M.W / M.Δ)) / M.Δ ≤ Q.K) (hK2 : 2 * M.v * M.W / M.Δ ^ 2 ≤ Q.K) (s : ℝ) :
    ‖Q.P (M.U s (B Φ))‖ ≤ Real.exp (-(M.Δ * Q.K / (2 * M.W) *
      Real.log (M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W)))) * ‖Φ‖ := by
  have hΔ := M.Δ_pos
  have hW := M.W_pos
  have hK : 0 < Q.K := lt_of_lt_of_le (by positivity) hK2
  set r := M.Δ ^ 2 * Q.K / (2 * M.v * M.W) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, one_le_div (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK2; linarith
  set x := Real.log r with hx
  have hx0 : 0 ≤ x := Real.log_nonneg hr1
  have hlog : Real.log (M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W)) = x - 2 := by
    have : M.Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * M.v * M.W) = r / Real.exp 1 ^ 2 := by
      rw [hr]; field_simp
    rw [this, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp, ← hx]
    norm_num
  set l := x / M.W with hl
  have hl0 : 0 ≤ l := by positivity
  have hlW : l * M.W = x := by rw [hl]; field_simp
  have h := general_tail Q hB hBN Φ s hl0
  have hg := growth_weight hΦ hx0
  rw [hlW] at h
  refine h.trans ?_
  calc _ ≤ Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ)) *
        (Real.exp (l * M.Λ + M.v / M.W * Real.sinh x) *
          (Real.exp (M.v / M.Δ * Real.sinh x + x / M.Δ * b) * ‖Φ‖)) := by gcongr
    _ = Real.exp (-(l * M.Δ * Q.K) + M.v / M.Δ * Real.sinh (l * M.Δ) +
          (l * M.Λ + M.v / M.W * Real.sinh x) + (M.v / M.Δ * Real.sinh x + x / M.Δ * b)) *
          ‖Φ‖ := by rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hlog]
      refine Real.exp_le_exp.mpr ?_
      have hs0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
      have hs : Real.sinh x ≤ r / 2 := by
        rw [Real.sinh_eq, hx, Real.exp_log (by linarith)]
        have := Real.exp_pos (-Real.log r); linarith
      have hs1 : Real.sinh (l * M.Δ) ≤ Real.sinh x := Real.sinh_le_sinh.mpr (by
        rw [← hlW]; exact mul_le_mul_of_nonneg_left M.Δ_le hl0)
      have hvW : M.v / M.W ≤ M.v / M.Δ := by have := M.Δ_le; gcongr
      have hvr : M.v / M.Δ * r = M.Δ * Q.K / (2 * M.W) := by rw [hr]; field_simp
      have h1 : M.v / M.Δ * Real.sinh (l * M.Δ) ≤ M.v / M.Δ * (r / 2) := by
        gcongr; exact hs1.trans hs
      have h2 : M.v / M.W * Real.sinh x ≤ M.v / M.Δ * (r / 2) :=
        mul_le_mul hvW hs hs0 (by positivity)
      have h3 : M.v / M.Δ * Real.sinh x ≤ M.v / M.Δ * (r / 2) := by gcongr
      have h4 : l * (M.Λ + b * (M.W / M.Δ)) ≤ l * (M.Δ * Q.K / 2) := by
        gcongr; rw [div_le_iff₀ hΔ] at hK1; linarith
      have h4' : l * (M.Λ + b * (M.W / M.Δ)) = l * M.Λ + x / M.Δ * b := by
        rw [← hlW]; field_simp
      have h5 : l * (M.Δ * Q.K / 2) = M.Δ * Q.K / (2 * M.W) * x := by rw [hl]; field_simp
      have h6 : 0 ≤ M.Δ * Q.K / (2 * M.W) := by positivity
      nlinarith

/-! ## A trial space for a cluster -/

/-- The isometry `J` contains the cluster up to `θ`, `S` is the Hamiltonian on its range up to `ζ`,
    and `ρ` bounds the residual of the cluster and `ζ + w`. -/
structure StaticTrial (H P₀ : E →L[ℂ] E) (J : G →L[ℂ] E) (S : G →L[ℂ] G) (e₀ w θ ζ ρ : ℝ) :
    Prop where
  iso : adjoint J ∘L J = 1
  near : ∀ ψ, ‖P₀ ψ - J (adjoint J (P₀ ψ))‖ ≤ θ * ‖P₀ ψ‖
  form : ∀ u, |(⟪u, S u⟫_ℂ).re - (⟪J u, H (J u)⟫_ℂ).re| ≤ ζ * ‖u‖ ^ 2
  res : ∀ ψ, ‖S (adjoint J (P₀ ψ)) - (e₀ : ℂ) • adjoint J (P₀ ψ)‖ ≤ ρ * ‖P₀ ψ‖
  le : ζ + w ≤ ρ
  ζ_nonneg : 0 ≤ ζ

namespace StaticTrial
variable {H P₀ : E →L[ℂ] E} {J : G →L[ℂ] E} {S : G →L[ℂ] G} {e₀ w g θ ζ ρ l : ℝ}
  {Ph : G →L[ℂ] G} (h : StaticTrial H P₀ J S e₀ w θ ζ ρ) (hC : IsCluster H P₀ e₀ w g)
include h hC

lemma ρ_nonneg : 0 ≤ ρ := by linarith [h.le, h.ζ_nonneg, hC.w_nonneg]

omit hC in
lemma half_le (hθ : θ ≤ 1 / 2) (ψ : E) : ‖P₀ ψ‖ / 2 ≤ ‖adjoint J (P₀ ψ)‖ := by
  have h1 := norm_sub_norm_le (P₀ ψ) (P₀ ψ - J (adjoint J (P₀ ψ)))
  rw [sub_sub_cancel, iso_norm h.iso] at h1
  have h2 := mul_le_mul_of_nonneg_right hθ (norm_nonneg (P₀ ψ))
  linarith [h.near ψ]

/-- The lowest energy on the trial space is close to the cluster. -/
lemma lowest (hg : 0 ≤ g) (h0 : P₀ ≠ 0) (hθ : θ ≤ 1 / 2) (hl : IsLowest S l) :
    e₀ - ρ ≤ l ∧ l ≤ e₀ + 2 * ρ := by
  have hρ := h.ρ_nonneg hC
  constructor
  · obtain ⟨u, h1, h2⟩ := hl.attained
    have h3 := hC.energy_ge hg (J u)
    have h4 := (abs_le.mp (h.form u)).1
    rw [iso_norm h.iso, h1] at h3
    rw [h1, h2] at h4; linarith [h.le]
  · obtain ⟨ψ, hψ⟩ := IsCluster.exists_ne h0
    set y := adjoint J (P₀ ψ) with hy
    have hφ : 0 < ‖P₀ ψ‖ := norm_pos_iff.mpr hψ
    have h1 : ‖P₀ ψ‖ / 2 ≤ ‖y‖ := h.half_le hθ ψ
    have hy0 : 0 < ‖y‖ := by linarith
    have h2 : ‖S y - (e₀ : ℂ) • y‖ ≤ ρ * ‖P₀ ψ‖ := h.res ψ
    have h3 : (⟪y, S y⟫_ℂ).re = e₀ * ‖y‖ ^ 2 + (⟪y, S y - (e₀ : ℂ) • y⟫_ℂ).re := by
      rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]; ring
    have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (S y - (e₀ : ℂ) • y))
    have h5 := hl.le y
    have h6 : ‖S y - (e₀ : ℂ) • y‖ ≤ 2 * ρ * ‖y‖ := h2.trans (by nlinarith)
    have h7 : l * ‖y‖ ^ 2 ≤ (e₀ + 2 * ρ) * ‖y‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h7 (by positivity)

omit hC in
/-- Component of the cluster outside the space of energies of `S` below `x`. -/
lemma outside {x a : ℝ} (ha : 0 < a) (hx : e₀ + a ≤ x) (hP : IsSpectralBelow S Ph x) (ψ : E) :
    ‖adjoint J (P₀ ψ) - Ph (adjoint J (P₀ ψ))‖ ≤ ρ / a * ‖P₀ ψ‖ := by
  set y := adjoint J (P₀ ψ)
  set z := y - Ph y with hz
  set r := S y - (e₀ : ℂ) • y with hr
  have hPz : Ph z = 0 := by rw [hz, map_sub, app_mul hP.idem, sub_self]
  have h1 := hP.above z hPz
  have h2 : S z = (e₀ : ℂ) • z + (r - Ph r) := by
    rw [hz, hr, map_sub, map_sub, map_smul, show S (Ph y) = Ph (S y) from app_mul hP.comm y]
    simp only [smul_sub]; abel
  have h3 : (⟪z, S z⟫_ℂ).re = e₀ * ‖z‖ ^ 2 + (⟪z, r⟫_ℂ).re := by
    rw [h2, inner_add_right, inner_sub_right, ← proj_inner hP.sa, hPz, inner_zero_left, sub_zero,
      Complex.add_re, re_inner_smul_self]
  have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) z r)
  have h5 : ‖r‖ ≤ ρ * ‖P₀ ψ‖ := h.res ψ
  have h6 : a * ‖z‖ * ‖z‖ ≤ ‖r‖ * ‖z‖ := by nlinarith [sq_nonneg ‖z‖]
  have h7 : a * ‖z‖ ≤ ‖r‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h6 h
  rw [show ρ / a * ‖P₀ ψ‖ = ρ * ‖P₀ ψ‖ / a by ring, le_div_iff₀ ha]
  linarith

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ G]

/-- The energies of `S` below `x` span a space of the dimension of the cluster, for every threshold
    `x` between the cluster and the gap. -/
lemma rank_eq {x a : ℝ} (hθ : θ ≤ 1 / 2) (ha : 0 < a) (hx : e₀ + a ≤ x) (hxg : x ≤ e₀ + g - ζ)
    (hρa : 3 * ρ ≤ a) (hP : IsSpectralBelow S Ph x) : tr Ph = tr P₀ := by
  rw [tr_proj hP.idem, tr_proj hC.idem]
  norm_cast
  refine le_antisymm (rank_le J fun u hu => ?_) (rank_le (adjoint J) fun ψ hψ => ?_)
  · by_contra hne
    have h1 := hP.below (Ph u) (app_mul hP.idem u) hne
    have h2 : (e₀ + g) * ‖J (Ph u)‖ ^ 2 ≤ (⟪J (Ph u), H (J (Ph u))⟫_ℂ).re := hC.gap _ hu
    have h3 := (abs_le.mp (h.form (Ph u))).1
    rw [iso_norm h.iso] at h2
    have h4 : 0 < ‖Ph u‖ ^ 2 := by have := norm_pos_iff.mpr hne; positivity
    nlinarith
  · have h1 := h.outside ha hx hP ψ
    have h2 := h.half_le hθ ψ
    rw [show Ph (adjoint J (P₀ ψ)) = 0 from hψ, sub_zero] at h1
    have h3 : ρ / a ≤ 1 / 3 := by rw [div_le_iff₀ ha]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (P₀ ψ))
    exact norm_le_zero_iff.mp (by linarith)

/-- The low-energy space of `S` has the dimension of the cluster. -/
lemma trace_eq (hg : 0 < g) (h0 : P₀ ≠ 0) (hθ : θ ≤ 1 / 2) (hρg : 12 * ρ ≤ g) (hl : IsLowest S l)
    (hP : IsSpectralBelow S Ph (l + g / 2)) : tr Ph = tr P₀ := by
  obtain ⟨he1, he2⟩ := h.lowest hC hg.le h0 hθ hl
  have hw := hC.w_nonneg
  have hρ := h.ρ_nonneg hC
  exact h.rank_eq hC (a := g / 4) hθ (by linarith) (by linarith) (by linarith [h.le])
    (by linarith) hP

/-- **Width of the low-energy space.** The energies of `S` below `l + g/2` lie in `[l, l + 7ρ]`. -/
theorem spread (hg : 0 < g) (h0 : P₀ ≠ 0) (hθ : θ ≤ 1 / 2) (hρg : 12 * ρ ≤ g) (hl : IsLowest S l)
    (hP : IsSpectralBelow S Ph (l + g / 2)) {u : G} (hu : Ph u = u) :
    (⟪u, S u⟫_ℂ).re ≤ (l + 7 * ρ) * ‖u‖ ^ 2 := by
  have hρ0 := h.ρ_nonneg hC
  obtain ⟨he1, -⟩ := h.lowest hC hg.le h0 hθ hl
  have htr := h.trace_eq hC hg h0 hθ hρg hl hP
  set R : E →L[ℂ] G := adjoint J with hR
  have hlow : ∀ ψ, ‖P₀ ψ‖ / 6 ≤ ‖Ph (R (P₀ ψ))‖ := by
    intro ψ
    have h1 := h.half_le hθ ψ
    have h2 := h.outside (a := g / 4) (by linarith) (by linarith) hP ψ
    have h3 : ρ / (g / 4) ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 := norm_sub_norm_le (R (P₀ ψ)) (R (P₀ ψ) - Ph (R (P₀ ψ)))
    rw [sub_sub_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (P₀ ψ))
    linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Ph (R (P₀ ψ)) = u := by
    let f : E →ₗ[ℂ] G := (Ph : G →ₗ[ℂ] G) ∘ₗ (R : E →ₗ[ℂ] G) ∘ₗ (P₀ : E →ₗ[ℂ] E)
    have h1 : LinearMap.range f ≤ LinearMap.range (Ph : G →ₗ[ℂ] G) := by
      rintro _ ⟨ψ, rfl⟩; exact ⟨_, rfl⟩
    have h2 : Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) ≤
        Module.finrank ℂ (LinearMap.range f) := by
      let f' : LinearMap.range (P₀ : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range f :=
        (f.domRestrict _).codRestrict _ fun x => ⟨x, rfl⟩
      refine LinearMap.finrank_le_finrank_of_injective (f := f') ?_
      rw [injective_iff_map_eq_zero]
      rintro ⟨_, ψ, rfl⟩ hx
      have h3 : Ph (R (P₀ (P₀ ψ))) = 0 := congrArg Subtype.val hx
      have h4 := hlow (P₀ ψ)
      rw [h3, norm_zero, app_mul hC.idem] at h4
      exact Subtype.ext (show P₀ ψ = 0 from norm_le_zero_iff.mp (by linarith [norm_nonneg (P₀ ψ)]))
    have h3 : Module.finrank ℂ (LinearMap.range (Ph : G →ₗ[ℂ] G)) =
        Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) := by
      rw [tr_proj hP.idem, tr_proj hC.idem] at htr; exact_mod_cast htr
    have h4 := Submodule.eq_of_le_of_finrank_le h1 (h3.le.trans h2)
    have h5 : u ∈ LinearMap.range f := by rw [h4]; exact ⟨u, hu⟩
    obtain ⟨ψ, hψ⟩ := h5
    exact ⟨ψ, hψ⟩
  have e : (⟪u, S u⟫_ℂ).re = e₀ * ‖u‖ ^ 2 + (⟪u, S u - (e₀ : ℂ) • u⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]; ring
  have h6 : ‖S u - (e₀ : ℂ) • u‖ ≤ ρ * ‖P₀ ψ‖ := by
    rw [← hψ, app_mul hP.comm, mul_apply_eq_comp, ← map_smul, ← map_sub]
    exact (norm_proj_le hP.sa hP.idem _).trans (h.res ψ)
  have h7 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (S u - (e₀ : ℂ) • u))
  have h8 : ‖P₀ ψ‖ ≤ 6 * ‖u‖ := by have := hlow ψ; rw [hψ] at this; linarith
  have h9 := mul_le_mul_of_nonneg_left h6 (norm_nonneg u)
  have h10 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hρ0 (norm_nonneg u))
  have h11 := mul_le_mul_of_nonneg_right (show e₀ ≤ l + ρ by linarith) (sq_nonneg ‖u‖)
  nlinarith [sq_nonneg ‖u‖]

end StaticTrial

/-! ## Correlators -/

section compare
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
variable {Q : M.Cutoff} {T : Truncation Q F} {P₀ : E →L[ℂ] E} {e₀ w g τ : ℝ}

/-- The truncated dynamics on the range of a projection `P₀` whose evolved states have weight at
    most `τ` above the cutoff. -/
lemma tr_dynamics_le (hs' : star P₀ = P₀) (hi : P₀ * P₀ = P₀) {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hBP : Commute B Q.P) (hτ0 : 0 ≤ τ)
    (hτ : ∀ s ψ, ‖Q.P (M.U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖)
    (hτB : ∀ s ψ, ‖Q.P (M.U s (B (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖) (t : ℝ) :
    ‖tr (P₀ * (M.U (-t) * A * M.U t * B - T.J ∘L (evol T.HK (-t) * T.cut A * evol T.HK t *
      T.cut B) ∘L adjoint T.J))‖ ≤ 2 * (τ + |t| * (M.v * τ)) * hs P₀ := by
  have hv := M.v_nonneg
  set V := evol T.HK with hV
  set X := M.U (-t) * A * M.U t * B with hX
  set Y := V (-t) * T.cut A * V t * T.cut B with hY
  let Y' : E →L[ℂ] E := T.J ∘L Y ∘L adjoint T.J
  change ‖tr (P₀ * (X - Y'))‖ ≤ _
  refine norm_tr_proj_le hs' hi fun ψ => ?_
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

variable {I : G →L[ℂ] F} {S : G →L[ℂ] G} {θ ζ ρ l : ℝ} {Ph : G →L[ℂ] G}

/-- **Correlators of a cluster from a trial space.** The low-energy projection `Ph` of the static
    Hamiltonian `S` on the trial space gives the correlator in the state `P₀ / tr P₀`. -/
theorem cluster_compare (h : StaticTrial M.H P₀ (T.J ∘L I) S e₀ w θ ζ ρ)
    (hC : IsCluster M.H P₀ e₀ w g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hBP : Commute B Q.P)
    (hτ0 : 0 ≤ τ) (hθ0 : 0 ≤ θ) (hτ : ∀ s ψ, ‖Q.P (M.U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖)
    (hτB : ∀ s ψ, ‖Q.P (M.U s (B (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖) (hθ : θ ≤ 1 / 2)
    (hρg : 12 * ρ ≤ g) (hl : IsLowest S l) (hP : IsSpectralBelow S Ph (l + g / 2)) (t : ℝ) :
    tr Ph ≠ 0 ∧ ‖tr (P₀ * (M.U (-t) * A * M.U t * B)) / tr P₀ -
      tr ((I ∘L Ph ∘L adjoint I) * (evol T.HK (-t) * T.cut A * evol T.HK t * T.cut B)) / tr Ph‖ ≤
      8 * ((1 + M.v * |t|) * τ + θ + ρ / g) := by
  have hv := M.v_nonneg
  have hρ0 := h.ρ_nonneg hC
  have htr := h.trace_eq hC hg h0 hθ hρg hl hP
  obtain ⟨he1, -⟩ := h.lowest hC hg.le h0 hθ hl
  have hpos := tr_proj_pos hC.sa hC.idem h0
  have hm : (hs P₀ : ℂ) = tr P₀ := hs_proj hC.sa hC.idem
  refine ⟨by rw [htr, ← hm]; exact_mod_cast hpos.ne', ?_⟩
  set Y := evol T.HK (-t) * T.cut A * evol T.HK t * T.cut B with hY
  set X := M.U (-t) * A * M.U t * B with hX
  have hcutn : ∀ {Z : E →L[ℂ] E}, ‖Z‖ ≤ 1 → ∀ ψ, ‖T.cut Z ψ‖ ≤ ‖ψ‖ := by
    intro Z hZ ψ
    refine (T.norm_Jd _).trans ((Z.le_opNorm _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hZ).trans (T.norm_J ψ).le
  have hY1 : ‖Y‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun φ => by
    show ‖evol T.HK (-t) (T.cut A (evol T.HK t (T.cut B φ)))‖ ≤ _
    rw [norm_evol_apply T.HK_sa, one_mul]
    refine (hcutn hA _).trans ?_
    rw [norm_evol_apply T.HK_sa]; exact hcutn hB _
  have hdyn := tr_dynamics_le (T := T) hC.sa hC.idem hA hB hBP hτ0 hτ hτB t
  -- the projection on the full space
  set J := T.J ∘L I with hJ
  have hJY : ‖(T.J ∘L Y ∘L adjoint T.J : E →L[ℂ] E)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun φ => by
      show ‖T.J (Y (adjoint T.J φ))‖ ≤ _
      rw [T.norm_J, one_mul]
      exact ((Y.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hY1)).trans
        (T.norm_Jd φ)
  obtain ⟨p1, p2⟩ := iso_proj h.iso hP.sa hP.idem
  have hproj := norm_tr_proj_sub_le (κ := θ + 4 * ρ / g) hC.sa hC.idem p1 p2
    ((iso_tr h.iso Ph).trans htr) hJY (by positivity) fun ψ => by
      have e : ((1 - J ∘L Ph ∘L adjoint J) * P₀) ψ = (P₀ ψ - J (adjoint J (P₀ ψ))) +
          J (adjoint J (P₀ ψ) - Ph (adjoint J (P₀ ψ))) := by
        show P₀ ψ - J (Ph (adjoint J (P₀ ψ))) = _
        rw [map_sub]; abel
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (h.near ψ) ?_)
      rw [iso_norm h.iso]
      refine (h.outside (a := g / 4) (by linarith) (by linarith) hP ψ).trans (le_of_eq ?_)
      field_simp
  have e1 : tr ((I ∘L Ph ∘L adjoint I) * Y) =
      tr ((J ∘L Ph ∘L adjoint J) * (T.J ∘L Y ∘L adjoint T.J)) := by
    rw [← iso_tr T.iso]; congr 1; ext φ
    show T.J (I (Ph (adjoint I (Y (adjoint T.J φ))))) =
      T.J (I (Ph (adjoint (T.J ∘L I) (T.J (Y (adjoint T.J φ))))))
    rw [adjoint_comp]
    show _ = T.J (I (Ph (adjoint I (adjoint T.J (T.J (Y (adjoint T.J φ)))))))
    rw [T.JJ]
  rw [htr, ← sub_div, ← hm, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_le_iff₀ hpos, e1]
  have e : tr (P₀ * X) - tr ((J ∘L Ph ∘L adjoint J) * (T.J ∘L Y ∘L adjoint T.J)) =
      tr (P₀ * (X - T.J ∘L Y ∘L adjoint T.J)) + (tr (P₀ * (T.J ∘L Y ∘L adjoint T.J)) -
        tr ((J ∘L Ph ∘L adjoint J) * (T.J ∘L Y ∘L adjoint T.J))) := by
    rw [mul_sub, tr_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hdyn hproj).trans ?_)
  have d0 : 0 ≤ (1 + M.v * |t|) * τ := by positivity
  have d1 : 4 * ρ / g = 4 * (ρ / g) := by ring
  have d2 : 0 ≤ ρ / g := by positivity
  rw [d1, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  nlinarith

end compare

end ImpurityComplexity.GappedHam
