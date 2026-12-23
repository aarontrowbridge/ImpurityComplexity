import ImpurityComplexity.DMFTMultiZero

/-!
# Theorem 6 with driven couplings at every temperature

`dmft_coupled_iterations_of_nonneg` is part (a) of the DMFT theorem with a drive of the impurity and
of the couplings for every `β ≥ 0`, and `stability_coupled_of_nonneg` is the contour stability lemma
on one fold for every `β ≥ 0`. Part (b), `dmft_coupled_fixed` and `dmft_coupled_converges`, has no
condition on `β`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ}

/-- **Contour stability on one fold** with driven impurity Hamiltonian and driven couplings, as
    `stability_coupled`, for every `β ≥ 0`. -/
theorem stability_coupled_of_nonneg {S : Imp hT hβ m} (D : Drive S) (hs : S.Nil)
    (Λ : CouplingDrive m) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) {K K' : Lab m → ℂ}
    (hKd : K = cpl (Λ.along T β) (mbath hT hβ ω V))
    (hK' : Integrable K' (nu2 (kel hT hβ) m))
    (hε : knr (nu2 (kel hT hβ) m) (K' - K) ≤ 1 / 4) {X : List (Ins S.N)} (hX : Adw S X) :
    D.Phi K' [] ≠ 0 ∧ ‖D.Phi K X / D.Phi K []‖ ≤ 1 ∧
      ‖D.Phi K' X / D.Phi K' [] - D.Phi K X / D.Phi K []‖ ≤
        4 * knr (nu2 (kel hT hβ) m) (K' - K) := by
  have hi := integrable_mbath (hT := hT) (hβ := hβ) ω V
  have hdb : DB hT hβ K := by
    rw [hKd]; exact DB.couple_all Λ hi (DB.matrix_bath ω V)
  have hKint : Integrable K (nu2 (kel hT hβ) m) := by
    rw [hKd]; exact integrable_cpl (Λ.measurable_along hT hβ) (Λ.along_le T β) hi
  exact stability_driven D hs hKint hK' hdb hε hX

namespace Drive

variable {S : Imp hT hβ m} (D : Drive S) (Λ : CouplingDrive m)

lemma cpl_dominated_of_nonneg (hs : S.Nil) (α₀ : Fin m) {Δ : L1C (kel hT hβ)}
    (h : Δ ∈ baths hT hβ m) : (D.cplFun hs α₀ Λ).Dominated (ker (kel hT hβ) Δ) := by
  have hf := Λ.measurable_along hT hβ
  have hf1 := Λ.along_le T β
  have hK := integrable_kerL (kel hT hβ) Δ
  have hKl := integrable_labK (m := m) hK
  have hKc := integrable_cpl hf hf1 hKl
  obtain ⟨Z, hZ, hZK, hdom⟩ := D.dom hs hKc (DB.couple_all Λ hKl h)
  have hnil : Adw S [] := ⟨by simp, by simp, by simp, by simp [Dis]⟩
  refine ⟨Z, hZ, hZK, fun q => hdom _ (gi_adw α₀ q), fun K' hK' => ?_⟩
  have i2 := integrable_labK (m := m) hK'
  have i3 := integrable_cpl hf hf1 i2
  have n2 := knr_cpl_le hf1 (i2.sub hKl)
  rw [cpl_sub, ← labK_sub, knr_labK (hK'.sub hK)] at n2
  have n3 : Z * (Real.exp (knr (nu2 (kel hT hβ) m) (cpl (Λ.along T β) (labK K') -
      cpl (Λ.along T β) (labK (ker (kel hT hβ) Δ)))) - 1) ≤
      Z * (Real.exp (m * knorm (cm (kel hT hβ)) (K' - ker (kel hT hβ) Δ)) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr n2]) hZ.le
  refine ⟨fun q => ?_, ?_⟩
  · have h1 := norm_phyb_add_sub_le (D.base hs) (gi_adw α₀ q).norm hKc (i3.sub hKc) (B' := Z)
      fun a => (Adw_labels (gi_adw α₀ q) a).mono fun u hu => hdom _ hu
    rw [add_sub_cancel] at h1
    exact h1.trans n3
  · have h1 := norm_phyb_add_sub_le (D.base hs) (X := []) (by simp) hKc (i3.sub hKc) (B' := Z)
      fun a => (Adw_labels hnil a).mono fun u hu => hdom _ hu
    rw [add_sub_cancel] at h1
    exact h1.trans n3

/-- **Step 2 with driven couplings** for every `β ≥ 0`: the self-consistency map sends hybridization
    functions of driven baths to hybridization functions of driven baths. -/
theorem cpl_step_of_nonneg (hs : S.Nil) (α₀ : Fin m) (t : ℝ) {Δ : L1C (kel hT hβ)}
    (h : Δ ∈ baths hT hβ m) :
    dmftMap (inc (kel hT hβ)) t (D.cplFun hs α₀ Λ).green Δ ∈ baths hT hβ m := by
  have hf := Λ.measurable_along hT hβ
  have hf1 := Λ.along_le T β
  have hKl := integrable_labK (m := m) (integrable_kerL (kel hT hβ) Δ)
  have hKm : Measurable (cpl (Λ.along T β) (labK (m := m) (ker (kel hT hβ) Δ))) :=
    measurable_cpl hf (measurable_labK (measurable_kerL _ Δ))
  have hKc := integrable_cpl hf hf1 hKl
  have hd := DB.couple_all Λ hKl h
  have h1 := D.gK_db hs hKm hKc hd
  have h2 := (h1.diag α₀ (D.measurable_gK hs hKm hKc) (D.integrable_gK hs hKm hKc hd)).smul
    (sq_nonneg t)
  have e : ∀ κ : ℝ × ℝ → ℂ, (t ^ 2) • labK (m := m) κ = labK ((t ^ 2) • κ) := fun κ => by
    funext y; simp only [labK, Pi.smul_apply]; split_ifs <;> simp
  rw [diagK, e] at h2
  refine h2.congr (labK_congr ?_)
  exact ((ker_smul_ae _ (t ^ 2) _).trans
    ((D.ker_green_cpl Λ hs α₀ Δ).const_smul (t ^ 2))).symm

end Drive

variable {S : Imp hT hβ m}

/-- **Theorem 6(a) with a drive of the impurity and of the couplings, for every `β ≥ 0`.** As
    `dmft_coupled_iterations`: the exact iteration of `Δ ↦ t² G[λ Δ λ̄]` starts at the hybridization
    function of a bath and `Δt 0` is arbitrary; with `L_C = 2T + β`, `L_Φ = 4 m t² L_C²`, solver
    error at most `η`, and the guard on the errors, `‖Δt r - Δ r‖₁ ≤ L_Φ^r e₀ + t² L_C² η
    ∑_{j<r} L_Φ^j` for `r ≤ R`, and `‖G[Δt R] - G[Δ R]‖_∞ ≤ 4 m e_R` if `m e_R ≤ 1/4`. -/
theorem dmft_coupled_iterations_of_nonneg (D : Drive S) (hs : S.Nil) (α₀ : Fin m)
    (Λ : CouplingDrive m) {t η : ℝ} {R : ℕ}
    {Δ Δt : ℕ → L1C (kel hT hβ)} {Gt : ℕ → BM (CT (kel hT hβ))} (h0 : Δ 0 ∈ Drive.baths hT hβ m)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - (D.cplFun hs α₀ Λ).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r))
    (hguard : m * max ‖Δt 0 - Δ 0‖ ((4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
      t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range (R - 1), (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ≤ 1 / 4) :
    (∀ r ≤ R, Δ r ∈ Drive.baths hT hβ m) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * ‖Δt 0 - Δ 0‖ +
        t ^ 2 * (2 * T + β) ^ 2 * η *
          ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ∧
      (m * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖(D.cplFun hs α₀ Λ).green (Δt R) - (D.cplFun hs α₀ Λ).green (Δ R)‖ ≤
          4 * m * ‖Δt R - Δ R‖) := by
  have hc : (D.cplFun hs α₀ Λ).c = m := rfl
  have he : ∀ e₀ r, dmftError (D.cplFun hs α₀ Λ).c t (arcLen (kel hT hβ)) e₀ η r =
      (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * e₀ + t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j := by
    intro e₀ r
    simp only [dmftError, dmftRate, hc, arcLen_kel]
  have h := (D.cplFun hs α₀ Λ).finite_iterations (B := Drive.baths hT hβ m)
    (fun Δ h => D.cpl_dominated_of_nonneg Λ hs α₀ h) (fun Δ h => D.cpl_step_of_nonneg Λ hs α₀ t h)
    (subset_closure h0) hΔ hGt hΔt (by rw [he, hc]; exact hguard)
  simp only [he] at h
  simp only [hc] at h
  exact ⟨fun r hr => DB.closure (fun _ h => h) _ (h.1 r hr), h.2⟩

end

end ImpurityComplexity.Hyb
