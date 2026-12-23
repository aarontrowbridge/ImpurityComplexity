import ImpurityComplexity.ContinuousGroundSpace

/-!
# Ground-state correlators of finite models converge

`SemiBdd.exists_cluster_lowest`: a gap of `H` gives clusters of precise finite models at the ground
energy of `H`. The traces of `e^{iAt} X' e^{-iAt} Y'` against the cluster projections
are close to the traces over the ground space of `H` (`trace_est`). `groundCorr_close`: the clusters
have the dimension of the ground space, and their correlators approach `groundCorr`.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open ContinuousLinearMap GappedHam
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {H : F →ₗ.[ℂ] F} {b g : ℝ}

/-- `SemiBdd.exists_cluster` with the ground energy as the centre of the clusters. -/
theorem SemiBdd.exists_cluster_lowest (h : SemiBdd H b) (hb : 0 ≤ b) (hg : HasSpecGap H g)
    {g' w : ℝ} (hg0 : 0 < g') (hg' : g' < g) (hw : 0 < w) :
    ∃ κ > 0, ∃ χ : F, ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {A : G →L[ℂ] G} {J : G →L[ℂ] F},
      IsModel H b κ A J → (∃ φ, ‖J φ - χ‖ ≤ κ) →
        ∃ P₀, IsCluster A P₀ (lowest H) w g' ∧ P₀ ≠ 0 := by
  obtain ⟨δ, hδ, h5⟩ := exists_between (lt_min hw (lt_min hg0 (sub_pos.mpr hg')))
  obtain ⟨h6, h7⟩ := lt_min_iff.mp h5
  obtain ⟨h8, h9⟩ := lt_min_iff.mp h7
  obtain ⟨κ, hκ, H₁, H₂⟩ := h.model_energies hb (lowest H + g') hδ
  obtain ⟨χ, hχ⟩ := H₁ (lowest H) hg.isLeast.1 (by linarith)
  refine ⟨κ, hκ, χ, fun {G _ _ _ _ A J} hA hφ => ?_⟩
  obtain ⟨v, l, hv⟩ := exists_eigenbasis hA.sa
  obtain ⟨l₀, v₀, hv₀, hl₀, hl₀E⟩ := hχ hA hφ
  refine cluster_of_eigenvalues hA.sa v hv hw.le (fun i hi => ?_) ?_
  · obtain ⟨x, hx, hxl⟩ := H₂ hA (l i) (v i) (v.orthonormal.1 i) (hv i) hi.le
    have h11 : x = lowest H := by
      by_contra h12
      linarith [hg.gap x hx h12, (abs_le.mp hxl).2]
    rw [h11, abs_sub_comm] at hxl
    exact hxl.trans h6.le
  · by_contra hcon
    push Not at hcon
    have h10 : (lowest H + g') * ‖v₀‖ ^ 2 ≤ (⟪v₀, A v₀⟫_ℂ).re := by
      rw [form_eq v hA.sa hv, norm_sq_eq v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcon i) (sq_nonneg _)
    rw [hl₀, re_inner_smul_self, hv₀] at h10
    linarith [(abs_le.mp hl₀E).2]

lemma IsModel.weaken {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {κ κ' : ℝ} {A : G →L[ℂ] G} {J : G →L[ℂ] F} (hM : IsModel H b κ A J) (hκ : κ ≤ κ') :
    IsModel H b κ' A J :=
  ⟨hM.sa, hM.lower, hM.iso, hM.mem, fun φ => (hM.close φ).trans
    (mul_le_mul_of_nonneg_right hκ (by positivity))⟩

section model
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : G →L[ℂ] G} {J : G →L[ℂ] F} {P₀ : G →L[ℂ] G} {κ w g' : ℝ}

/-- `X'` acts on the finite model as `X` on the range of `J`, and changes the energy by a bounded
    factor. -/
structure ActsAs (A : G →L[ℂ] G) (J : G →L[ℂ] F) (X : F →L[ℂ] F) (X' : G →L[ℂ] G) (C : ℝ) :
    Prop where
  eq : ∀ φ, X (J φ) = J (X' φ)
  le : ∀ φ, ‖A (X' φ)‖ + ‖X' φ‖ ≤ C * (‖A φ‖ + ‖φ‖)

/-- `e^{iHt} X e^{-iHt} Y` acts on a finite model as `e^{iAt} X' e^{-iAt} Y'`. -/
lemma heis_close (h : SemiBdd H b) (hκ : 0 ≤ κ) (hM : IsModel H b κ A J) {X Y : F →L[ℂ] F}
    {X' Y' : G →L[ℂ] G} {C : ℝ} (hC : 0 ≤ C) (hX : ActsAs A J X X' C) (hY : ActsAs A J Y Y' C)
    (t : ℝ) (φ : G) :
    ‖(evolution H (-t) * X * evolution H t * Y) (J φ) -
        J ((evol A (-t) * X' * evol A t * Y') φ)‖ ≤
      κ * |t| * (‖X‖ * C + C ^ 2) * (‖A φ‖ + ‖φ‖) := by
  have hU := h.isPropagator
  set U := evolution H
  set φ₁ := Y' φ with hφ₁
  set φ₂ := evol A t φ₁ with hφ₂
  set φ₃ := X' φ₂ with hφ₃
  have k1 : ‖A φ₂‖ + ‖φ₂‖ = ‖A φ₁‖ + ‖φ₁‖ := by
    have h3 : A φ₂ = evol A t (A φ₁) := congrArg (fun X : G →L[ℂ] G => X φ₁) (evol_comm A t)
    rw [h3, hφ₂, norm_evol_apply hM.sa, norm_evol_apply hM.sa]
  have k2 := hY.le φ
  have k3 := hX.le φ₂
  have e1 : ‖U t (J φ₁) - J φ₂‖ ≤ κ * (‖A φ₁‖ + ‖φ₁‖) * |t| := hU.model_close h hκ hM t φ₁
  have e2 : ‖U (-t) (J φ₃) - J (evol A (-t) φ₃)‖ ≤ κ * (‖A φ₃‖ + ‖φ₃‖) * |t| := by
    have := hU.model_close h hκ hM (-t) φ₃
    rwa [abs_neg] at this
  have e : (U (-t) * X * U t * Y) (J φ) - J ((evol A (-t) * X' * evol A t * Y') φ) =
      U (-t) (X (U t (J φ₁) - J φ₂)) + (U (-t) (J φ₃) - J (evol A (-t) φ₃)) := by
    show U (-t) (X (U t (Y (J φ)))) - J (evol A (-t) (X' (evol A t (Y' φ)))) = _
    rw [hY.eq, map_sub X, hX.eq, map_sub]; abel
  rw [e]
  have k4 : κ * (‖A φ₁‖ + ‖φ₁‖) * |t| ≤ κ * (C * (‖A φ‖ + ‖φ‖)) * |t| := by gcongr
  have k5 : κ * (‖A φ₃‖ + ‖φ₃‖) * |t| ≤ κ * (C * (C * (‖A φ‖ + ‖φ‖))) * |t| := by
    have : ‖A φ₃‖ + ‖φ₃‖ ≤ C * (C * (‖A φ‖ + ‖φ‖)) :=
      k3.trans (mul_le_mul_of_nonneg_left (k1.le.trans k2) hC)
    gcongr
  calc _ ≤ ‖X‖ * (κ * (C * (‖A φ‖ + ‖φ‖)) * |t|) + κ * (C * (C * (‖A φ‖ + ‖φ‖))) * |t| := by
        refine norm_add_le_of_le ?_ (e2.trans k5)
        rw [hU.norm]
        exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (e1.trans k4) (norm_nonneg _))
    _ = _ := by ring

variable [FiniteDimensional ℂ G] {K : Submodule ℂ F} [FiniteDimensional ℂ K] {ι : Type*}
  [Fintype ι] (v : OrthonormalBasis ι ℂ K)

/-- **The trace estimate.** If the range of `P₀` is within `δ` of `K` and contains an orthonormal
    basis of `K` up to `δ`, and `Z'` acts on the model as `Z` up to `β`, then `tr (P₀ Z')` is close
    to the trace of `Z` over `K`. -/
theorem trace_est (hM : IsModel H b κ A J) {e₀ : ℝ} (hC : IsCluster A P₀ e₀ w g') (hw : w ≤ 1)
    {δ β M : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hM0 : 0 ≤ M)
    (hnear : ∀ y, ∃ ψ ∈ K, ‖J (P₀ y) - ψ‖ ≤ δ * ‖P₀ y‖)
    (hreach : ∀ i, ‖J (P₀ (adjoint J (v i))) - v i‖ ≤ δ) {Z : F →L[ℂ] F} {Z' : G →L[ℂ] G}
    (hZ : ∀ φ, ‖Z (J φ) - J (Z' φ)‖ ≤ β * (‖A φ‖ + ‖φ‖)) (hZn : ∀ ψ, ‖Z ψ‖ ≤ M * ‖ψ‖)
    (hZn' : ∀ φ, ‖Z' φ‖ ≤ M * ‖φ‖) :
    ‖tr (P₀ * Z') - ∑ i, ⟪(v i : F), Z (v i)⟫_ℂ‖ ≤
      δ * M * hs P₀ + Fintype.card ι * (β * (|e₀| + 2) + 2 * M * δ) := by
  let T : K →L[ℂ] G := P₀ ∘L adjoint J ∘L K.subtypeL
  have hT : ∀ u : K, T u = P₀ (adjoint J u) := fun u => rfl
  have hTa : ∀ y, adjoint T y = K.orthogonalProjectionOnto (J (P₀ y)) := fun y => by
    refine ext_inner_left ℂ fun u => ?_
    rw [adjoint_inner_right, hT, proj_inner hC.sa, adjoint_inner_left, Submodule.coe_inner]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u _).symm
  have hTP : ∀ y, adjoint T (P₀ y) = adjoint T y := fun y => by
    rw [hTa, hTa, app_mul hC.idem]
  -- the part of the cluster outside the range of `T`
  let S : G →L[ℂ] G := T ∘L adjoint T
  have hS : ∀ y, S y = P₀ (adjoint J (K.orthogonalProjectionOnto (J (P₀ y)) : K)) := fun y => by
    show T (adjoint T y) = _
    rw [hTa, hT]
  have hSP : S * P₀ = S := by ext y; show T (adjoint T (P₀ y)) = T (adjoint T y); rw [hTP]
  have hout : ∀ y, ‖(P₀ - S) (P₀ y)‖ ≤ δ * ‖P₀ y‖ := fun y => by
    have h1 : (P₀ - S) (P₀ y) =
        P₀ (adjoint J (J (P₀ y) - K.starProjection (J (P₀ y)))) := by
      show P₀ (P₀ y) - S (P₀ y) = _
      rw [hS, map_sub, map_sub, hM.adjoint_mul, app_mul hC.idem]; rfl
    rw [h1]
    refine (norm_proj_le hC.sa hC.idem _).trans ((hM.norm_adjoint_le _).trans ?_)
    obtain ⟨ψ, hψ, hd⟩ := hnear y
    rw [Submodule.starProjection_minimal]
    exact (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨ψ, hψ⟩ : K)).trans hd
  have h1 : tr (P₀ * Z') - ∑ i, ⟪T (v i), Z' (T (v i))⟫_ℂ = tr (P₀ * (Z' * (P₀ - S))) := by
    have h2 : ∑ i, ⟪T (v i), Z' (T (v i))⟫_ℂ = tr (Z' * S) := by
      have h3 := LinearMap.trace_comp_comm' (R := ℂ) (T : K →ₗ[ℂ] G)
        ((adjoint T ∘L Z' : G →L[ℂ] K) : G →ₗ[ℂ] K)
      rw [LinearMap.trace_eq_sum_inner _ v] at h3
      have h4 : tr (Z' * S) = tr (S * Z') := tr_mul_comm _ _
      rw [h4]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
      show _ = ⟪v i, adjoint T (Z' (T (v i)))⟫_ℂ
      rw [adjoint_inner_right]
    have h5 : tr (P₀ * (Z' * (P₀ - S))) = tr (Z' * (P₀ - S)) := by
      rw [tr_mul_comm, mul_assoc, sub_mul, hC.idem, hSP]
    rw [h2, h5, mul_sub, tr_sub, tr_mul_comm P₀ Z']
  have h2 : ‖tr (P₀ * (Z' * (P₀ - S)))‖ ≤ δ * M * hs P₀ := by
    refine norm_tr_proj_le hC.sa hC.idem fun y => ?_
    refine (norm_inner_le_norm _ _).trans ?_
    show ‖P₀ y‖ * ‖Z' ((P₀ - S) (P₀ y))‖ ≤ _
    have h3 := (hZn' ((P₀ - S) (P₀ y))).trans (mul_le_mul_of_nonneg_left (hout y) hM0)
    calc _ ≤ ‖P₀ y‖ * (M * (δ * ‖P₀ y‖)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring
  -- the basis of `K`
  have h3 : ∀ i, ‖⟪T (v i), Z' (T (v i))⟫_ℂ - ⟪(v i : F), Z (v i)⟫_ℂ‖ ≤
      β * (|e₀| + 2) + 2 * M * δ := fun i => by
    have hv1 : ‖(v i : F)‖ = 1 := v.orthonormal.1 i
    set a := T (v i) with ha
    have haP : P₀ a = a := app_mul hC.idem _
    have ha1 : ‖a‖ ≤ 1 := by
      rw [ha, hT]
      exact (norm_proj_le hC.sa hC.idem _).trans ((hM.norm_adjoint_le _).trans hv1.le)
    have haJ : ‖J a - v i‖ ≤ δ := hreach i
    have haA : ‖A a‖ + ‖a‖ ≤ |e₀| + 2 := by
      have h4 := hC.res a
      rw [haP] at h4
      have h5 : ‖A a‖ ≤ ‖A a - (e₀ : ℂ) • a‖ + ‖(e₀ : ℂ) • a‖ := by
        have := norm_add_le (A a - (e₀ : ℂ) • a) ((e₀ : ℂ) • a)
        rwa [sub_add_cancel] at this
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h5
      have h6 : w * ‖a‖ ≤ 1 := by
        have := mul_le_mul hw ha1 (norm_nonneg _) zero_le_one
        linarith
      have h7 : |e₀| * ‖a‖ ≤ |e₀| := mul_le_of_le_one_right (abs_nonneg _) ha1
      linarith
    have hJa : ‖J a‖ ≤ 1 := by rw [hM.iso]; exact ha1
    have e : ⟪a, Z' a⟫_ℂ - ⟪(v i : F), Z (v i)⟫_ℂ = -⟪J a, Z (J a) - J (Z' a)⟫_ℂ +
        ⟪J a, Z (J a - v i)⟫_ℂ + ⟪J a - v i, Z (v i)⟫_ℂ := by
      have h4 : ⟪a, Z' a⟫_ℂ = ⟪J a, J (Z' a)⟫_ℂ := by
        have h5 := adjoint_inner_right J a (J (Z' a))
        rwa [hM.adjoint_mul] at h5
      rw [h4, map_sub, inner_sub_right, inner_sub_right, inner_sub_left]; ring
    rw [e]
    calc _ ≤ β * (|e₀| + 2) + M * δ + M * δ := by
          refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_
          · rw [norm_neg]
            refine (norm_inner_le_norm _ _).trans ?_
            calc _ ≤ 1 * (β * (|e₀| + 2)) := mul_le_mul hJa
                  ((hZ a).trans (mul_le_mul_of_nonneg_left haA hβ)) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
          · refine (norm_inner_le_norm _ _).trans ?_
            calc _ ≤ 1 * (M * δ) := mul_le_mul hJa
                  ((hZn _).trans (mul_le_mul_of_nonneg_left haJ hM0)) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
          · refine (norm_inner_le_norm _ _).trans ?_
            have h4 := hZn (v i : F)
            rw [hv1, mul_one] at h4
            calc _ ≤ δ * M := mul_le_mul haJ h4 (norm_nonneg _) hδ
              _ = _ := mul_comm _ _
      _ = _ := by ring
  have e : tr (P₀ * Z') - ∑ i, ⟪(v i : F), Z (v i)⟫_ℂ =
      (tr (P₀ * Z') - ∑ i, ⟪T (v i), Z' (T (v i))⟫_ℂ) +
        ∑ i, (⟪T (v i), Z' (T (v i))⟫_ℂ - ⟪(v i : F), Z (v i)⟫_ℂ) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e, h1]
  refine norm_add_le_of_le h2 ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h3 i).trans
    (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end model

/-- **The correlators of the clusters converge.** Let `H ≥ -b` have a spectral gap and a
    finite-dimensional ground space. For `ε > 0` there are `κ, w > 0` such that every finite model
    with precision `κ` that comes within `κ` of a basis of the ground space, with a cluster of width
    `w` at the ground energy, has the correlator `groundCorr H X Y t` up to `ε`. -/
theorem groundCorr_close (h : SemiBdd H b) (hb : 0 ≤ b) (hg : HasSpecGap H g) (hg0 : 0 < g)
    {g' : ℝ} (hg' : 0 < g') [FiniteDimensional ℂ (groundSpace H)] (X Y : F →L[ℂ] F) (t : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ w > 0, ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {A : G →L[ℂ] G} {J : G →L[ℂ] F}
      {P₀ X' Y' : G →L[ℂ] G}, IsModel H b κ A J → IsCluster A P₀ (lowest H) w g' →
      (∀ i, ∃ φ, ‖J φ - stdOrthonormalBasis ℂ (groundSpace H) i‖ ≤ κ) → ActsAs A J X X' C →
      ActsAs A J Y Y' C →
      ‖tr (P₀ * (evol A (-t) * X' * evol A t * Y')) / tr P₀ - groundCorr H X Y t‖ ≤ ε := by
  set d := Module.finrank ℂ (groundSpace H) with hd
  have hd0 : 0 < d := by
    have : Nontrivial (groundSpace H) :=
      (Submodule.nontrivial_iff_ne_bot).mpr (ground_ne_bot h hg hg0)
    exact Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set v := stdOrthonormalBasis ℂ (groundSpace H) with hv
  set M := ‖X‖ * ‖Y‖ with hM
  have hM0 : 0 ≤ M := by positivity
  set δ := min (1 / (8 * (d : ℝ))) (ε / (6 * (M + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd : δ * (8 * d) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδε : δ * (6 * (M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨κ₁, hκ₁, w₁, hw₁, H₁⟩ := cluster_near h hb hg hg0 hδ0
  obtain ⟨κ₂, hκ₂, H₂⟩ := ground_reach h hb hg hg' hδ0
  set a := |t| * (‖X‖ * C + C ^ 2) * (|lowest H| + 2) with ha
  have ha0 : 0 ≤ a := by positivity
  set κ := min (min κ₁ κ₂) (ε / (2 * (a + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min hκ₁ hκ₂) (by positivity)
  have hκa : κ * (2 * (a + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have k1 : κ ≤ κ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κ₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨κ, hκ0, min w₁ 1, lt_min hw₁ one_pos,
    fun {G _ _ _ _ A J P₀ X' Y'} hA hP hφ hX hY => ?_⟩
  have hnear := H₁ (hA.weaken k1) (hP.mono (min_le_left _ _) le_rfl)
  have hv1 : ∀ i, ‖(v i : F)‖ = 1 := fun i => v.orthonormal.1 i
  have hreach : ∀ i, ‖J (P₀ (adjoint J (v i))) - v i‖ ≤ δ := fun i =>
    H₂ (hA.weaken k2) hP _ (v i).2 (hv1 i) ((hφ i).imp fun φ hφ => hφ.trans k2)
  -- the rank of the cluster
  have hr : hs P₀ = d := by
    have h1 := trace_est v hA hP (min_le_right _ _) hδ0.le (β := 0) le_rfl (M := 1) zero_le_one
      hnear hreach (Z := 1) (Z' := 1) (fun φ => by
        show ‖J φ - J φ‖ ≤ _; rw [sub_self, norm_zero, zero_mul])
      (fun ψ => by rw [one_mul]; exact le_rfl) (fun φ => by rw [one_mul]; exact le_rfl)
    have h2 : ∑ i, ⟪(v i : F), (1 : F →L[ℂ] F) (v i)⟫_ℂ = (d : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ => show ⟪(v i : F), (1 : F →L[ℂ] F) (v i)⟫_ℂ = 1 by
        show ⟪(v i : F), v i⟫_ℂ = 1
        rw [inner_self_eq_norm_sq_to_K, hv1 i]; simp]
      simp [hd]
    rw [mul_one, h2, ← hs_proj hP.sa hP.idem, Fintype.card_fin, ← hd] at h1
    have h3 : ‖((hs P₀ : ℝ) : ℂ) - (d : ℂ)‖ = |hs P₀ - d| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h3] at h1
    have hr0 := hs_nonneg P₀
    have h4 := abs_le.mp h1
    have h5 : hs P₀ ≤ 2 * d := by nlinarith
    have h6 : |hs P₀ - d| < 1 := h1.trans_lt (by nlinarith)
    have h7 : hs P₀ = Module.finrank ℂ (LinearMap.range (P₀ : G →ₗ[ℂ] G)) := by
      have := (hs_proj hP.sa hP.idem).trans (tr_proj hP.idem)
      exact_mod_cast this
    rw [h7] at h6 ⊢
    generalize Module.finrank ℂ (LinearMap.range (P₀ : G →ₗ[ℂ] G)) = r at h6 ⊢
    have h8 := abs_lt.mp h6
    have h9 : r < d + 1 := by exact_mod_cast (by linarith : (r : ℝ) < d + 1)
    have h10 : d < r + 1 := by exact_mod_cast (by linarith : (d : ℝ) < r + 1)
    have h11 : r = d := by omega
    rw [h11]
  -- the traces
  have hU := h.isPropagator
  have hXn : ∀ φ, ‖X' φ‖ ≤ ‖X‖ * ‖φ‖ := fun φ => by
    rw [← hA.iso, ← hX.eq, ← hA.iso φ]; exact X.le_opNorm _
  have hYn : ∀ φ, ‖Y' φ‖ ≤ ‖Y‖ * ‖φ‖ := fun φ => by
    rw [← hA.iso, ← hY.eq, ← hA.iso φ]; exact Y.le_opNorm _
  have h1 := trace_est v hA hP (min_le_right _ _) hδ0.le
    (β := κ * |t| * (‖X‖ * C + C ^ 2)) (by positivity) hM0 hnear hreach
    (Z := evolution H (-t) * X * evolution H t * Y) (Z' := evol A (-t) * X' * evol A t * Y')
    (heis_close h hκ0.le hA hC hX hY t) (fun ψ => by
      show ‖evolution H (-t) (X (evolution H t (Y ψ)))‖ ≤ _
      rw [hU.norm, hM, mul_assoc]
      refine (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hU.norm]; exact Y.le_opNorm _) (fun φ => by
      show ‖evol A (-t) (X' (evol A t (Y' φ)))‖ ≤ _
      rw [norm_evol_apply hA.sa, hM, mul_assoc]
      refine (hXn _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_evol_apply hA.sa]; exact hYn φ)
  have hcard : (Fintype.card (Fin (Module.finrank ℂ (groundSpace H))) : ℝ) = d := by
    rw [Fintype.card_fin]
  rw [hcard, hr] at h1
  have h2 : tr P₀ = (d : ℂ) := by rw [← hs_proj hP.sa hP.idem, hr]; push_cast; rfl
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have h5 : groundCorr H X Y t = (∑ i, ⟪(v i : F),
      (evolution H (-t) * X * evolution H t * Y) (v i)⟫_ℂ) / (d : ℂ) := groundCorr_eq H X Y t
  rw [h5, h2, ← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  have h3 : κ * |t| * (‖X‖ * C + C ^ 2) * (|lowest H| + 2) = κ * a := by rw [ha]; ring
  rw [h3]
  have h4 : 3 * M * δ + κ * a ≤ ε := by nlinarith
  calc δ * M * d + d * (κ * a + 2 * M * δ) = (3 * M * δ + κ * a) * d := by ring
    _ ≤ ε * d := mul_le_mul_of_nonneg_right h4 (by positivity)

end ImpurityComplexity.ContGap
