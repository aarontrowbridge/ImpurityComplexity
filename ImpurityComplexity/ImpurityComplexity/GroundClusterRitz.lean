import ImpurityComplexity.GroundClusterOrbitals
import ImpurityComplexity.GroundApprox

/-!
# Theorem 2 for one discrete bath whose ground space is a cluster

`cluster_error`: `ground_error_approx` for a cluster of energies of width `w` in place of an exact
ground space, and for every impurity Hamiltonian `0 ≤ h ≤ Λ₀`. The width adds a multiple of `w` to
the error of the orbitals and `w` to the residual. `trial_residual` and `growth_tail_le` hold for
single states of bounded energy.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

lemma IsCluster.shift {H P₀ : E →L[ℂ] E} {a e₀ w g : ℝ}
    (h : IsCluster (H + (a : ℂ) • 1) P₀ e₀ w g) : IsCluster H P₀ (e₀ - a) w g where
  sa := h.sa
  idem := h.idem
  comm := by
    have := h.comm
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
    exact add_right_cancel this
  width := by
    refine le_trans (le_of_eq ?_) h.width
    congr 2; push_cast; module
  gap := fun ψ h0 => by
    have := h.gap ψ h0
    rw [form_shift] at this; linarith

lemma IsCluster.unshift {H P₀ : E →L[ℂ] E} {a e₀ w g : ℝ} (h : IsCluster H P₀ e₀ w g) :
    IsCluster (H + (a : ℂ) • 1) P₀ (e₀ + a) w g where
  sa := h.sa
  idem := h.idem
  comm := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h.comm]
  width := by
    refine le_trans (le_of_eq ?_) h.width
    congr 2; push_cast; module
  gap := fun ψ h0 => by
    have := h.gap ψ h0
    rw [form_shift]; linarith

variable {M : GappedHam E} {Q : M.Cutoff} {T : Truncation Q F} {I : G →L[ℂ] F} {S : G →L[ℂ] G}

/-- Energies on a trial space inside the truncated space. -/
lemma trial_form {ζ : ℝ} (ham : ‖S - adjoint I ∘L T.HK ∘L I‖ ≤ ζ) (u : G) :
    |(⟪u, S u⟫_ℂ).re - (⟪(T.J ∘L I) u, M.H ((T.J ∘L I) u)⟫_ℂ).re| ≤ ζ * ‖u‖ ^ 2 := by
  have e : (⟪(T.J ∘L I) u, M.H ((T.J ∘L I) u)⟫_ℂ).re = (⟪u, (adjoint I ∘L T.HK ∘L I) u⟫_ℂ).re := by
    show (⟪T.J (I u), M.H (T.J (I u))⟫_ℂ).re = (⟪u, adjoint I (T.HK (I u))⟫_ℂ).re
    rw [← Truncation.re_HK, adjoint_inner_right]
  rw [e, ← Complex.sub_re, ← inner_sub_right]
  change |(⟪u, (S - adjoint I ∘L T.HK ∘L I) u⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h1 := (le_opNorm (S - adjoint I ∘L T.HK ∘L I) u).trans
    (mul_le_mul_of_nonneg_right ham (norm_nonneg u))
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
  linarith

/-- **An approximate eigenvector on a trial space.** `ψ` has weight at most `τ` above the cutoff,
    its truncation lies in the trial space up to `θ`, and `H ψ = lam ψ` up to `r`. -/
lemma trial_residual (hI : adjoint I ∘L I = 1) {ζ N : ℝ}
    (ham : ‖S - adjoint I ∘L T.HK ∘L I‖ ≤ ζ) (hN : ‖T.HK‖ ≤ N) {ψ : E} {τ θ r lam : ℝ}
    (tail : ‖Q.P ψ‖ ≤ τ * ‖ψ‖)
    (near : ‖adjoint T.J ψ - I (adjoint I (adjoint T.J ψ))‖ ≤ θ * ‖ψ‖)
    (res : ‖M.H ψ - (lam : ℂ) • ψ‖ ≤ r * ‖ψ‖) :
    ‖ψ - (T.J ∘L I) (adjoint (T.J ∘L I) ψ)‖ ≤ (τ + θ) * ‖ψ‖ ∧
      ‖S (adjoint (T.J ∘L I) ψ) - (lam : ℂ) • adjoint (T.J ∘L I) ψ‖ ≤
        (ζ + N * θ + M.v * τ + r) * ‖ψ‖ := by
  have eJ : adjoint (T.J ∘L I) ψ = adjoint I (adjoint T.J ψ) := by rw [adjoint_comp]; rfl
  rw [eJ]
  set x := adjoint T.J ψ with hx
  set y := adjoint I x with hy
  constructor
  · have e : ψ - (T.J ∘L I) y = Q.P ψ + T.J (x - I y) := by
      show ψ - T.J (I y) = _
      rw [map_sub, T.JJ']; abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add tail ?_)
    rw [T.norm_J]; exact near
  have hx1 : ‖x‖ ≤ ‖ψ‖ := T.norm_Jd _
  have hy1 : ‖y‖ ≤ ‖ψ‖ := (iso_adjoint_le hI x).trans hx1
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans ham
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have e : S y - (lam : ℂ) • y = (S - adjoint I ∘L T.HK ∘L I) y - adjoint I (T.HK (x - I y)) +
      (adjoint I (T.HK x - adjoint T.J (M.H ψ)) +
        adjoint I (adjoint T.J (M.H ψ - (lam : ℂ) • ψ))) := by
    show _ = S y - adjoint I (T.HK (I y)) - _ + _
    rw [map_sub T.HK, map_sub (adjoint I), map_sub (adjoint I), map_sub (adjoint T.J), map_smul,
      map_sub (adjoint I), map_smul, ← hx, ← hy]; abel
  have h1 : ‖(S - adjoint I ∘L T.HK ∘L I) y‖ ≤ ζ * ‖ψ‖ :=
    (le_opNorm _ _).trans (mul_le_mul ham hy1 (norm_nonneg _) hζ)
  have h2 : ‖adjoint I (T.HK (x - I y))‖ ≤ N * (θ * ‖ψ‖) :=
    (iso_adjoint_le hI _).trans ((le_opNorm _ _).trans (mul_le_mul hN near (norm_nonneg _) hN0))
  have h3 : ‖adjoint I (T.HK x - adjoint T.J (M.H ψ))‖ ≤ M.v * (τ * ‖ψ‖) :=
    (iso_adjoint_le hI _).trans ((T.norm_leak_le ψ).trans
      (mul_le_mul_of_nonneg_left tail M.v_nonneg))
  have h4 : ‖adjoint I (adjoint T.J (M.H ψ - (lam : ℂ) • ψ))‖ ≤ r * ‖ψ‖ :=
    (iso_adjoint_le hI _).trans ((T.norm_Jd _).trans res)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

end ImpurityComplexity.GappedHam

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ K : ℕ} {D : DiscreteModel m L} {Δ E Λ Λ₀ v : ℝ} {h : IOp m}

lemma Bounds.mono (hD : D.Bounds Δ E Λ₀ v) (hΛ : Λ₀ ≤ Λ) : D.Bounds Δ E Λ v :=
  { hD with
    imp_le := by
      have e : (Λ : ℂ) • (1 : IOp m) - D.Himp =
          ((Λ₀ : ℂ) • 1 - D.Himp) + ((Λ - Λ₀ : ℝ) : ℂ) • 1 := by push_cast; module
      rw [e]
      refine hD.imp_le.add (PosSemidef.one.smul ?_)
      rw [Complex.zero_le_real]; linarith }

/-- The impurity Hamiltonian bounds the ground energy from above. -/
lemma exists_low_energy (hD : D.Bounds Δ E Λ v) :
    ∃ φ : EuclideanSpace ℂ (Occ m L), ‖φ‖ = 1 ∧ (⟪φ, (gapped hD).H φ⟫_ℂ).re ≤ Λ := by
  let φ : EuclideanSpace ℂ (Occ m L) := EuclideanSpace.single (∅, ∅) 1
  have hφ : ‖φ‖ = 1 := by simp [φ]
  have ha : ∀ x, φ x = if x = (∅, ∅) then 1 else 0 := fun x => by simp [φ]
  set G := gapped hD with hG
  have hN : G.N φ = 0 := by
    show op (num m L) φ = 0
    ext x
    rw [num_diag, ofLp_toEuclideanCLM, mulVec_diagonal]
    show _ * φ x = 0
    rw [ha]; split_ifs with hx
    · subst hx; simp
    · simp
  have hb : G.Hb φ = 0 := by
    show op D.Eb φ = 0
    ext x
    rw [Eb, ofLp_toEuclideanCLM, mulVec_diagonal]
    show _ * φ x = 0
    rw [ha]; split_ifs with hx
    · subst hx; simp [en]
    · simp
  have h1 : ⟪φ, G.V φ⟫_ℂ = 0 := by
    have h2 : G.V (G.N φ + φ) = G.N (G.V φ) :=
      congrArg (fun X : EuclideanSpace ℂ (Occ m L) →L[ℂ] _ => X φ) G.raise
    rw [hN, zero_add] at h2
    rw [h2, ← proj_inner G.N_sa, hN, inner_zero_left]
  have h3 : ⟪φ, star G.V φ⟫_ℂ = 0 := by
    rw [star_eq_adjoint, adjoint_inner_right, ← inner_conj_symm, h1, map_zero]
  have e : G.H φ = G.Hi φ + G.Hb φ + (G.V φ + star G.V φ) := rfl
  refine ⟨φ, hφ, ?_⟩
  rw [e, hb, inner_add_right, inner_add_right, inner_add_right, h1, h3]
  have h4 := G.imp_le φ
  rw [hφ] at h4
  simp only [inner_zero_right, add_zero, one_pow, mul_one] at h4 ⊢
  exact h4

/-- **Weight above the cutoff of the states of bounded energy**, at all times and after an impurity
    operator. The cutoff `K` is that of `Λ ≥ Λ₀ + b E/Δ`. -/
lemma growth_tail_le (hD : D.Bounds Δ E Λ₀ v) {b : ℝ} (hb : 0 ≤ b) (hΛ : Λ₀ + b * (E / Δ) ≤ Λ)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K)
    {Φ : EuclideanSpace ℂ (Occ m L)}
    (hΦ : ∀ l : ℝ, 0 ≤ l → ‖exp (l • (gapped hD).H) Φ‖ ≤ Real.exp (l * b) * ‖Φ‖)
    {X : IOp m} (hX : ‖X‖ ≤ 1) (s : ℝ) :
    ‖(cutoff hD K).P ((gapped hD).U s (op (imp X) Φ))‖ ≤ Real.exp (-ℓ) * ‖Φ‖ := by
  have hΔ := hD.Δ_pos
  have hW : 0 < E := hΔ.trans_le hD.Δ_le
  have hv := hD.v_pos
  have hΛ₀ := Λ_nonneg hD
  have hΛ0 : 0 ≤ Λ := by have : 0 ≤ b * (E / Δ) := by positivity
                         linarith
  set C := cutoffConst Δ E Λ v with hC
  have hr := one_le_div_log hℓ
  have p1 : 0 < E / Δ := by positivity
  have p2 : 0 < Real.exp 1 ^ 2 * (v / Δ) * (E / Δ) := by positivity
  have p3 : 0 ≤ Λ / Δ := by positivity
  have hCdef : C = 4 * (E / Δ) + 2 * (Real.exp 1 ^ 2 * (v / Δ) * (E / Δ)) + 2 * (Λ / Δ) := by
    rw [hC, cutoffConst, abs_of_nonneg hΛ0]; ring
  have hC0 : 0 < C := by linarith
  have hKC : C ≤ K := by nlinarith
  have hexp : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
  have hK1 : 2 * (Λ₀ + b * (E / Δ)) / Δ ≤ K := by
    have : (Λ₀ + b * (E / Δ)) / Δ ≤ Λ / Δ := by gcongr
    rw [mul_div_assoc]; linarith
  have hK2 : 2 * v * E / Δ ^ 2 ≤ K := by
    have e : 2 * v * E / Δ ^ 2 = 2 * ((v / Δ) * (E / Δ)) := by field_simp
    have : (v / Δ) * (E / Δ) ≤ Real.exp 1 ^ 2 * (v / Δ) * (E / Δ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hexp
    rw [e]; linarith
  have h3 := growth_tail (cutoff hD K) hv ((norm_op_imp_le X).trans hX) (num_comm_imp hD X) hΦ
    hK1 hK2 s
  have h4 := cutoff_choice (a := 2 * (E / Δ)) (c := 2 * (Real.exp 1 ^ 2 * (v / Δ) * (E / Δ)))
    (C := C) (l := ℓ) (K := K) (by positivity) (by positivity) (by linarith) (by linarith) hℓ hK
  have e1 : (K : ℝ) / (2 * (E / Δ)) = Δ * K / (2 * E) := by field_simp
  have e2 : (K : ℝ) / (2 * (Real.exp 1 ^ 2 * (v / Δ) * (E / Δ))) =
      Δ ^ 2 * K / (2 * Real.exp 1 ^ 2 * v * E) := by field_simp
  rw [e1, e2] at h4
  exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h4)) (norm_nonneg _))

/-! ## The cluster of a discrete bath -/

variable {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ w g : ℝ}

/-- The top of a cluster of width at most `1/2` is at most `Λ₀ + 1`. -/
lemma cluster_top (hD : D.Bounds Δ E Λ₀ v) (hC : IsCluster (gapped hD).H P₀ e₀ w g) (hg : 0 ≤ g)
    (hw : w ≤ 1 / 2) (ψ : EuclideanSpace ℂ (Occ m L)) :
    (⟪P₀ ψ, (gapped hD).H (P₀ ψ)⟫_ℂ).re ≤ (Λ₀ + 1) * ‖P₀ ψ‖ ^ 2 := by
  obtain ⟨φ, h1, h2⟩ := exists_low_energy hD
  have h3 := hC.energy_ge hg φ
  rw [h1] at h3
  have h4 := (abs_le.mp (hC.form ψ)).2
  have h5 : (e₀ + w) * ‖P₀ ψ‖ ^ 2 ≤ (Λ₀ + 1) * ‖P₀ ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Weight above the cutoff at all times, after an impurity operator acts on a cluster. -/
lemma cluster_tail_le (hD : D.Bounds Δ E Λ₀ v) (hC : IsCluster (gapped hD).H P₀ e₀ w g)
    (hg : 0 ≤ g) (hw : w ≤ 1 / 2) (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K) {X : IOp m} (hX : ‖X‖ ≤ 1) (s : ℝ)
    (ψ : EuclideanSpace ℂ (Occ m L)) :
    ‖(cutoff hD K).P ((gapped hD).U s (op (imp X) (P₀ ψ)))‖ ≤ Real.exp (-ℓ) * ‖P₀ ψ‖ :=
  growth_tail_le hD (by linarith [Λ_nonneg hD]) hΛ hℓ hK
    (fun _ hl => growth_of_proj hC.sa hC.idem hC.comm (cluster_top hD hC hg hw) hl ψ) hX s

/-- The factor of `w` in the error of the orbitals. -/
noncomputable def wC (Δ Λ₀ v : ℝ) : ℝ := 4 * v / Δ ^ 2 + 2 / Δ * √((Λ₀ + 1 + v) / Δ)

lemma wC_nonneg (hΔ : 0 < Δ) (hv : 0 ≤ v) : 0 ≤ wC Δ Λ₀ v := by rw [wC]; positivity

/-- **The quanta of a cluster lie in few orbitals.** -/
lemma cluster_orbitals (hh : HasPar (parity (Fin m)) D.Himp false) (hD : D.Bounds Δ E Λ₀ v)
    (hC : IsCluster (gapped hD).H P₀ e₀ w g) (hg : 0 ≤ g) (hw : w ≤ 1 / 2) (hwΔ : w ≤ Δ / 2)
    {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}
    (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ)
    (ψ : EuclideanSpace ℂ (Occ m L)) :
    ‖P₀ ψ - op (orbJ Φ * (orbJ Φ)ᴴ) (P₀ ψ)‖ ≤
      (2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) +
        Nch m n₀ * ζ * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) + wC Δ Λ₀ v * w) * ‖P₀ ψ‖ := by
  have hΔ := hD.Δ_pos
  have hE : 0 < E := hΔ.trans_le hD.Δ_le
  have hv := hD.v_pos
  have hw0 := hC.w_nonneg
  have hΛ₀ := Λ_nonneg hD
  have e1 : op (HQ D) = (gapped hD).H := op_HQ hD
  have hHP : (gapped hD).H (P₀ ψ) - (e₀ : ℂ) • P₀ ψ = P₀ ((gapped hD).H ψ - (e₀ : ℂ) • ψ) := by
    rw [map_sub, map_smul]; congr 1; exact app_mul hC.comm ψ
  have h1 := orbital_weight (n₀ := n₀) hh hD hU hΦ (lam := e₀) (κ := w)
    (η := 4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * w / Δ ^ 2) (b := Λ₀ + 1) (r := w)
    (C := 4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) (ζ := ζ) (by linarith)
    (fun φ => by rw [e1]; exact hC.energy_ge hg φ)
    (a := fun j x => resolventCoeff Δ E n₀ j (x + w)) (by positivity)
    (fun j x hx => (norm_resolventCoeff_le hΔ hD.Δ_le n₀ j (by linarith)).trans (by
      gcongr
      exact (pow_le_pow_left₀ hΔ.le (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp j.isLt)))) (by positivity)
    (fun x ω hx h2 h3 => by
      have h4 := resolventCoeff_approx_shift hΔ n₀ (x := x + w) (by linarith) h2 h3 hw0 le_rfl hwΔ
      rw [Finset.sum_range, show ω + (x + w) - w = ω + x by ring] at h4
      exact h4) hζ0 hζ hw0 (ψ := P₀ ψ) (by rw [e1]; exact hC.res ψ)
    (by rw [e1, hHP]; exact cluster_top hD hC hg hw _)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h2 : ∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2) ≤ 2 * v := (sum_amp1_le D).trans (by linarith [hD.hyb])
  have h3 : (Δ - w)⁻¹ ≤ 2 / Δ := by
    rw [← one_div, div_le_div_iff₀ (by linarith) hΔ]; linarith
  have h4 : (Δ - w)⁻¹ * √((Λ₀ + 1 + v) / Δ) * w ≤ 2 / Δ * √((Λ₀ + 1 + v) / Δ) * w := by gcongr
  have h5 : (∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2)) *
      (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * w / Δ ^ 2) ≤
      2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * w / Δ ^ 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e2 : 2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * w / Δ ^ 2) =
      2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) + 4 * v / Δ ^ 2 * w := by ring
  rw [wC, add_mul]
  linarith

/-- The trial space `J` for a cluster. -/
lemma cluster_trial {n : Type*} [Fintype n] [DecidableEq n] (hD : D.Bounds Δ E Λ₀ v)
    (hC : IsCluster (gapped hD).H P₀ e₀ w g) (hg : 0 ≤ g) (hw : w ≤ 1 / 2) (h0 : P₀ ≠ 0)
    (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K) {J : Matrix (Kept m L K) n ℂ}
    (hJ : Jᴴ * J = 1) {θ ζ : ℝ} (hθ : ∀ ψ, ‖adjoint (embed m L K) (P₀ ψ) -
      op (J * Jᴴ) (adjoint (embed m L K) (P₀ ψ))‖ ≤ θ * ‖P₀ ψ‖)
    {T : Matrix n n ℂ} (hTζ : ‖T - Jᴴ * keep K (HQ D) * J‖ ≤ ζ) :
    0 ≤ θ ∧ StaticTrial (gapped hD).H P₀ ((trunc hD K).J ∘L ropL J) (op T) e₀ w
      (Real.exp (-ℓ) + θ) ζ ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) := by
  have hΔ := hD.Δ_pos
  have hE : 0 < E := hΔ.trans_le hD.Δ_le
  have hΛ₀ := Λ_nonneg hD
  have hv := hD.v_pos
  have hΛ' : Λ₀ ≤ Λ := by have : 0 ≤ (Λ₀ + 1) * (E / Δ) := by positivity
                          linarith
  have hΛ0 : 0 ≤ Λ := hΛ₀.trans hΛ'
  set τ := Real.exp (-ℓ)
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
  have hθ0 : 0 ≤ θ := by
    obtain ⟨ψ, hψ⟩ := IsCluster.exists_ne h0
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hθ ψ)) (norm_pos_iff.mpr hψ)
  have hI := ropL_iso hJ
  have eHK : op (keep K (HQ D)) = (trunc hD K).HK := op_few_HQ hD K
  have ham : ‖op T - adjoint (ropL J) ∘L (trunc hD K).HK ∘L ropL J‖ ≤ ζ := by
    rw [← eHK, ← op_compress, ← map_sub]; exact hTζ
  have hN : ‖(trunc hD K).HK‖ ≤ Λ + E * K + v := by
    rw [← eHK]; exact (norm_keep_HQ_le hD K).trans (by linarith)
  have eJ : op (J * Jᴴ) = ropL J ∘L adjoint (ropL J) := by
    have := op_sandwich J 1
    rw [Matrix.mul_one] at this
    rw [this, op, map_one]; rfl
  have key := fun ψ => trial_residual hI ham hN (ψ := P₀ ψ) (τ := τ) (θ := θ) (r := w) (lam := e₀)
    (by
      have h1 := cluster_tail_le hD hC hg hw hΛ hℓ hK (X := 1) norm_one_matrix_le 0 ψ
      have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
        rw [imp, one_kronecker_one, op, map_one]
      rw [e, GappedHam.U, evol_zero] at h1; exact h1)
    (by have h1 := hθ ψ; rw [eJ] at h1; exact h1) (hC.res ψ)
  refine ⟨hθ0, ⟨?_, fun ψ => (key ψ).1, trial_form ham, fun ψ => (key ψ).2.trans ?_, ?_,
    (norm_nonneg _).trans ham⟩⟩
  · rw [adjoint_comp]
    ext1 u
    show adjoint (ropL J) (adjoint (trunc hD K).J ((trunc hD K).J (ropL J u))) = u
    rw [(trunc hD K).JJ, iso_app hI]
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    show ζ + (Λ + E * K + v) * θ + v * τ + w ≤ _
    have : 0 ≤ (Λ + E * K) * τ := by positivity
    linarith
  · have : 0 ≤ (Λ + E * K + v) * (τ + θ) := by positivity
    linarith

/-- **The static part of Theorem 2 for a cluster.** As `ritz_discrete` and `ritz_width`, with the
    residual `ρ` increased by the width `w` of the cluster. -/
theorem ritz_cluster {n : Type*} [Fintype n] [DecidableEq n] (hD : D.Bounds Δ E Λ₀ v)
    (hC : IsCluster (gapped hD).H P₀ e₀ w g) (hg : 0 < g) (hw : w ≤ 1 / 2) (h0 : P₀ ≠ 0)
    {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (t : ℝ)
    (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ)
    (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K) {J : Matrix (Kept m L K) n ℂ}
    (hJ : Jᴴ * J = 1) {θ ζ : ℝ} (hθ : ∀ ψ, ‖adjoint (embed m L K) (P₀ ψ) -
      op (J * Jᴴ) (adjoint (embed m L K) (P₀ ψ))‖ ≤ θ * ‖P₀ ψ‖)
    {T : Matrix n n ℂ} (hTζ : ‖T - Jᴴ * keep K (HQ D) * J‖ ≤ ζ) {l : ℝ} (hl : IsLowest (op T) l)
    {Ph : Matrix n n ℂ} (hP : IsSpectralBelow (op T) (op Ph) (l + g / 2))
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2)
    (hsmall : 12 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) ≤ g) :
    ‖corr D.Ham (imp A) (imp B) P₀ t -
      (keep K (imp A) * (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) *
        (Ph.trace⁻¹ • (J * Ph * Jᴴ))) * exp ((Complex.I * t) • keep K (HQ D)))).trace‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ +
        ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) / g) ∧
    ∀ ψ, op Ph ψ = ψ → (⟪ψ, op T ψ⟫_ℂ).re ≤
      (l + 7 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w)) * ‖ψ‖ ^ 2 := by
  obtain ⟨hθ0, hS⟩ := cluster_trial hD hC hg.le hw h0 hΛ hℓ hK hJ hθ hTζ
  refine ⟨?_, fun ψ hψ => hS.spread hC hg h0 hτθ hsmall hl hP hψ⟩
  set τ := Real.exp (-ℓ) with hτdef
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
  have eHK : op (keep K (HQ D)) = (trunc hD K).HK := op_few_HQ hD K
  have tl : ∀ {X : IOp m}, ‖X‖ ≤ 1 → ∀ s ψ,
      ‖(cutoff hD K).P ((gapped hD).U s (op (imp X) (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖ :=
    fun hX s ψ => cluster_tail_le hD hC hg.le hw hΛ hℓ hK hX s ψ
  have tl1 : ∀ s ψ, ‖(cutoff hD K).P ((gapped hD).U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖ := by
    intro s ψ
    have h1 := tl (X := 1) norm_one_matrix_le s ψ
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rwa [e] at h1
  obtain ⟨-, hmain⟩ := cluster_compare (T := trunc hD K) hS hC hg h0
    ((norm_op_imp_le A).trans hA) ((norm_op_imp_le B).trans hB) (imp_comm_cutoff hD K B) hτ0
    (by positivity) tl1 (fun s ψ => tl hB s ψ) hτθ hsmall hl hP t
  have e1 : corr D.Ham (imp A) (imp B) P₀ t = tr (P₀ * ((gapped hD).U (-t) * op (imp A) *
      (gapped hD).U t * op (imp B))) / tr P₀ := by
    rw [corr, gapped_H hD, evol_conj_shift]; rfl
  have e2 : (keep K (imp A) * (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) *
      (Ph.trace⁻¹ • (J * Ph * Jᴴ))) * exp ((Complex.I * t) • keep K (HQ D)))).trace =
      tr ((ropL J ∘L op Ph ∘L adjoint (ropL J)) * (evol (trunc hD K).HK (-t) *
        (trunc hD K).cut (op (imp A)) * evol (trunc hD K).HK t *
        (trunc hD K).cut (op (imp B)))) / Ph.trace := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_corr,
      op_sandwich, eHK, cut_eq, cut_eq, smul_eq_mul, div_eq_inv_mul]
  rw [tr_op] at hmain
  rw [e1, e2]
  refine hmain.trans ?_
  change 8 * ((1 + v * |t|) * τ + (τ + θ) + _ / g) ≤ _
  have hv := hD.v_pos
  have h1 : τ ≤ (1 + v * |t|) * τ := by
    refine le_mul_of_one_le_left hτ0 ?_
    have : 0 ≤ v * |t| := by positivity
    linarith
  have h2 : 0 ≤ ((Λ + E * K + v) * (τ + θ) + ζ + w) / g :=
    div_nonneg (hS.ρ_nonneg hC) hg.le
  linarith

/-- **Theorem 2 for one discrete bath and a cluster of width `w`.** As `ground_error_approx`: the
    cluster adds `wC w` to the error `θ` of the orbitals and `w` to the residual, and no zero mode
    of the impurity is needed. -/
theorem cluster_error (hD : D.Bounds Δ E Λ₀ v) (hDh : D.Himp = h)
    (hh : HasPar (parity (Fin m)) h false)
    (hC : IsCluster (op D.Ham) P₀ e₀ w g) (hg : 0 < g) (hw : w ≤ 1 / 2) (hwΔ : w ≤ Δ / 2)
    (h0 : P₀ ≠ 0) {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hΛ : Λ₀ + (Λ₀ + 1) * (E / Δ) ≤ Λ)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ v * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    {u : ℝ} {U U₁ : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u)
    (horth : U₁ * gram D E n₀ * U₁ᴴ = 1) {ζ' θ : ℝ} (hζ'0 : 0 ≤ ζ')
    (hζ' : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U₁ a, orbV D E n₀ c⟫_ℂ • corb D E U₁ a‖ ≤ ζ')
    (hθ : 2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) +
      Nch m n₀ * ζ' * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E) + wC Δ Λ₀ v * w ≤ θ)
    {Tm : Matrix (Kept m M K) (Kept m M K) ℂ} {ζ : ℝ}
    (hTm : ‖Tm - keep K (statH h U₁ (gram D E n₀) (emom D E n₀))‖ ≤ ζ)
    {l : ℝ} (hl : IsLowest (op Tm) l) {Ph : Matrix (Kept m M K) (Kept m M K) ℂ}
    (hP : IsSpectralBelow (op Tm) (op Ph) (l + g / 2))
    (hτθ : Real.exp (-ℓ) + θ ≤ 1 / 2)
    (hsmall : 12 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) ≤ g)
    {q : List (ℂ × ℂ)} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {η κ : ℝ} (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T η)
    (hκ : ∀ o', ‖HS (fun p => |D.ε p|) (gamp D E n₀)
      (swapStep U hu hU (part B o') o' (part_par B o')) -
      HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ)
    {σ' : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ'0 : σ'.PosSemidef) (hσ'1 : σ'.trace = 1)
    {ηs : ℝ} (hηs : 0 ≤ ηs)
    (hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤
        (l + 7 * ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w)) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((σ' - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U hu hU h hh (fill K σ') A B ht‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ +
        ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) / g) +
      ηs + 4 * (Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 +
        2 * (κ * (Real.pi / 2 * u))) := by
  obtain ⟨Φ, hΦ⟩ := exists_orbIso (orthonormal_corb horth)
  have hhD : HasPar (parity (Fin m)) D.Himp false := hDh ▸ hh
  have hh1 : h.IsHermitian := hDh ▸ hD.imp_nonneg.1
  have hC' : IsCluster (gapped hD).H P₀ (e₀ - D.eb) w g := by
    rw [gapped_H hD] at hC; exact hC.shift
  have hθ' : ∀ ψ, ‖adjoint (embed m L K) (P₀ ψ) -
      op (orbK K Φ * (orbK K Φ)ᴴ) (adjoint (embed m L K) (P₀ ψ))‖ ≤ θ * ‖P₀ ψ‖ := fun ψ =>
    orbital_weight_keep hΦ ((cluster_orbitals hhD hD hC' hg.le hw hwΔ (orthonormal_corb horth) hΦ
      hζ'0 hζ' ψ).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))) K
  have hT' : ‖Tm - (orbK K Φ)ᴴ * keep K (HQ D) * orbK K Φ‖ ≤ ζ := by
    rw [static_matrix_keep hhD hΦ K, hDh]; exact hTm
  obtain ⟨hR, hgap⟩ := ritz_cluster hD hC' hg hw h0 hA hB t hΛ hℓ hK (orbK_iso hΦ K) hθ' hT' hl hP
    hτθ hsmall
  set σ := Ph.trace⁻¹ • Ph with hσdef
  set R := orbK K Φ * σ * (orbK K Φ)ᴴ with hRdef
  set R' := orbK K Φ * σ' * (orbK K Φ)ᴴ with hR'def
  have hR1 : ‖corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R‖ ≤
      16 * ((1 + v * |t|) * Real.exp (-ℓ) + θ +
        ((Λ + E * K + v) * (Real.exp (-ℓ) + θ) + ζ + w) / g) := by
    have eR : R = Ph.trace⁻¹ • (orbK K Φ * Ph * (orbK K Φ)ᴴ) := by
      rw [hRdef, hσdef, Matrix.mul_smul, Matrix.smul_mul]
    rw [keptCorr, eR]; exact hR
  have hR2 : ‖keptCorr D K A B t R - keptCorr D K A B t R'‖ ≤ ηs :=
    keptCorr_state_le hD hA hB t (orbK_iso hΦ K) hηs (hσ' hgap)
  obtain ⟨hs0, hs1⟩ := start_state (K := K) hσ'0 hσ'1
  set εm := Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 +
    2 * (κ * (Real.pi / 2 * u))
  have hmodel : ∀ o o', ‖qsec (· = 0) (ruleG Γ q E n₀)
      (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K)
      (groundS U hu hU hh ht A B o o') - keptCorr D K (part A o) (part B o') t R'‖ ≤ εm := by
    intro o o'
    have h1 := model_error (D := D) (E := E) hh1 hu hU hU₁ hh ht hA hB o o' hK0 hs0 hs1 htT hη hc
      (hκ o')
    have h2 := kstate_ground (K := K) hDh hh1 (HQ_herm hD) U₁ hu hU₁ hh ht A B o o'
      (swap_few (D := D) (E := E) (U := U₁) (hu := hu) (hU := hU₁) (B := part B o') (o := o')
        (hB := part_par B o') (w := fun p => |D.ε p|) hΦ σ')
    rwa [h2] at h1
  have e : corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U hu hU h hh (fill K σ') A B ht =
      (corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R) +
      (keptCorr D K A B t R - keptCorr D K A B t R') + ∑ o, ∑ o',
        (keptCorr D K (part A o) (part B o') t R' - qsec (· = 0) (ruleG Γ q E n₀)
          (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K)
          (groundS U hu hU hh ht A B o o')) := by
    rw [← keptCorr_parts (D := D) A B t R']
    simp only [auxGround, groundS, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖∑ o, ∑ o', (keptCorr D K (part A o) (part B o') t R' - qsec (· = 0) (ruleG Γ q E n₀)
      (((phase m M)ᴴ * fill K σ' * phase m M) ⊗ₖ zeroK K) (groundS U hu hU hh ht A B o o'))‖ ≤
      4 * εm := by
    calc _ ≤ ∑ o : Bool, ∑ o' : Bool, εm := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o' _ => ?_)
          rw [norm_sub_rev]; exact hmodel o o'
      _ = 4 * εm := by simp only [Fintype.sum_bool]; ring
  linarith [norm_add_le (corr D.Ham (imp A) (imp B) P₀ t - keptCorr D K A B t R)
    (keptCorr D K A B t R - keptCorr D K A B t R')]

end ImpurityComplexity.Quench
