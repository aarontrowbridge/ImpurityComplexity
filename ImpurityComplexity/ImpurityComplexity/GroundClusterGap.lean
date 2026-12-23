import ImpurityComplexity.GroundClusterCapture
import ImpurityComplexity.GroundClusterTheorem

/-!
# The gap is a property of the density and the impurity

`HasGap.persists`: if discrete baths arbitrarily close to `Γ` have narrow clusters with gaps up to
`g`, then every discrete bath close enough to `Γ` has a cluster of any prescribed width and of any
gap below `min g Δ`. Both baths are compared with the static matrix of `capture`, which is the
same for all of them. `hasGap_iff`: so the gap depends on `Γ` and the impurity alone.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℂ G]

/-- **A cluster from the compression to a trial space.** `S` is the compression of `H` to the
    range of the isometry `J` up to `η`. The energies of `S` are at least `e₀ - η`, exactly `r ≥
    1` of them lie below `e₀ + η`, and no other lies below `e₀ + g - η`. If the trial space
    contains every eigenvector of `H` for an energy below `e₀ + g'` that is at most `κ` above the
    lowest one, up to `η`, then `H` has a cluster of width `3η` and gap `g'`. -/
theorem exists_cluster {H : E →L[ℂ] E} (hH : star H = H) {S : G →L[ℂ] G} {J : G →L[ℂ] E}
    (hJ : adjoint J ∘L J = 1) {e₀ g g' η κ : ℝ} {r : ℕ} (hr : 0 < r) (hη : 0 < η) (hg' : 0 < g')
    (hgg : g' < g) (hform : ∀ u, |(⟪u, S u⟫_ℂ).re - (⟪J u, H (J u)⟫_ℂ).re| ≤ η * ‖u‖ ^ 2)
    (hlow : ∀ u, (e₀ - η) * ‖u‖ ^ 2 ≤ (⟪u, S u⟫_ℂ).re) {Pa Pg : G →L[ℂ] G}
    (hPa : IsSpectralBelow S Pa (e₀ + η)) (hPg : IsSpectralBelow S Pg (e₀ + g - η))
    (ra : tr Pa = r) (rg : tr Pg = r)
    (hcap : ∀ (lam : ℝ) (ψ : E), H ψ = (lam : ℂ) • ψ → lam < e₀ + g' →
      (∀ φ, (lam - κ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re) →
      ‖ψ - J (adjoint J ψ)‖ ≤ η * ‖ψ‖ ∧
        ‖S (adjoint J ψ) - (lam : ℂ) • adjoint J ψ‖ ≤ η * ‖ψ‖)
    (hκ : g' + 3 * η ≤ κ) (h1 : 3 * η ≤ 1) (h2 : 2 * η ≤ g')
    (h3 : (r + 1) * η * (2 * g + 3) < g - g') : ∃ P₀, IsCluster H P₀ e₀ (3 * η) g' ∧ P₀ ≠ 0 := by
  classical
  obtain ⟨b, l, hb⟩ := exists_eigenbasis hH
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hJn : ∀ u, ‖J u‖ = ‖u‖ := iso_norm hJ
  -- at least `r` energies below `e₀ + 2η`
  have hA : r ≤ (Finset.univ.filter fun i => l i < e₀ + 2 * η).card := by
    set A := Finset.univ.filter fun i => l i < e₀ + 2 * η with hAdef
    let f : LinearMap.range (Pa : G →ₗ[ℂ] G) →ₗ[ℂ] (A → ℂ) :=
      LinearMap.pi fun i => ((innerSL ℂ (b i)) ∘L J : G →ₗ[ℂ] ℂ) ∘ₗ Submodule.subtype _
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, hu⟩ h0
      obtain ⟨u', rfl⟩ := hu
      have hc : ∀ i ∈ A, ⟪b i, J (Pa u')⟫_ℂ = 0 := fun i hi => congrFun h0 ⟨i, hi⟩
      by_contra hne
      have hne' : Pa u' ≠ 0 := fun h => hne (Subtype.ext h)
      have k1 := hPa.below (Pa u') (app_mul hPa.idem u') hne'
      have k2 := (abs_le.mp (hform (Pa u'))).1
      have k3 : (e₀ + 2 * η) * ‖J (Pa u')‖ ^ 2 ≤ (⟪J (Pa u'), H (J (Pa u'))⟫_ℂ).re := by
        rw [form_eq b hH hb, norm_sq_eq b, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : l i < e₀ + 2 * η
        · rw [hc i (by simp [hAdef, hi])]; simp
        · exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (sq_nonneg _)
      rw [hJn] at k3
      linarith
    have h4 := LinearMap.finrank_le_finrank_of_injective hf
    have h5 : Module.finrank ℂ (LinearMap.range (Pa : G →ₗ[ℂ] G)) = r := by
      rw [tr_proj hPa.idem] at ra; exact_mod_cast ra
    rw [h5, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h4
    exact h4
  have hne : (Finset.univ.filter fun i => l i < e₀ + 2 * η).Nonempty :=
    Finset.card_pos.mp (hr.trans_le hA)
  -- the lowest energy
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ l ⟨hne.choose, Finset.mem_univ _⟩
  have hmin : ∀ φ, l i₀ * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re := fun φ => by
    rw [form_eq b hH hb, norm_sq_eq b, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ _)) (sq_nonneg _)
  have hlt0 : l i₀ < e₀ + 2 * η :=
    (hi₀ _ (Finset.mem_univ _)).trans_lt (Finset.mem_filter.mp hne.choose_spec).2
  have hbot : e₀ - 3 * η ≤ l i₀ := by
    obtain ⟨c1, c2⟩ := hcap (l i₀) (b i₀) (hb i₀) (by linarith) fun φ =>
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hmin φ)
    rw [b.orthonormal.1 i₀, mul_one] at c1 c2
    set y := adjoint J (b i₀) with hy
    have c3 := norm_sub_norm_le (b i₀) (b i₀ - J y)
    rw [sub_sub_cancel, hJn, b.orthonormal.1 i₀] at c3
    have c4 : 1 / 2 ≤ ‖y‖ := by linarith
    have c5 := hlow y
    have c6 : (⟪y, S y⟫_ℂ).re = l i₀ * ‖y‖ ^ 2 + (⟪y, S y - (l i₀ : ℂ) • y⟫_ℂ).re := by
      rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]; ring
    have c7 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (S y - (l i₀ : ℂ) • y))
    have c8 : ‖y‖ * ‖S y - (l i₀ : ℂ) • y‖ ≤ ‖y‖ * η := mul_le_mul_of_nonneg_left c2 (norm_nonneg _)
    have c9 : ‖y‖ * η ≤ 2 * η * ‖y‖ ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hη.le (norm_nonneg y)) (by linarith : 0 ≤ 2 * ‖y‖ - 1)]
    have c10 : (e₀ - η) * ‖y‖ ^ 2 ≤ (l i₀ + 2 * η) * ‖y‖ ^ 2 := by linarith
    linarith [le_of_mul_le_mul_right c10 (by positivity)]
  have hcap' : ∀ i, l i < e₀ + g' → ‖b i - J (adjoint J (b i))‖ ≤ η ∧
      ‖S (adjoint J (b i)) - (l i : ℂ) • adjoint J (b i)‖ ≤ η := fun i hi => by
    have := hcap (l i) (b i) (hb i) hi fun φ =>
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hmin φ)
    rwa [b.orthonormal.1 i, mul_one] at this
  -- at most `r` energies below `e₀ + g'`
  have hB : (Finset.univ.filter fun i => l i < e₀ + g').card ≤ r := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hAsub, hAc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
    have hAl : ∀ i ∈ A, l i < e₀ + g' := fun i hi => (Finset.mem_filter.mp (hAsub hi)).2
    let ψ : (A → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ fun i : A => b i
    have hψ : ∀ c, ψ c = ∑ i : A, c i • b i := fun c => rfl
    have hin : ∀ c j, ⟪b j, ψ c⟫_ℂ = if hj : j ∈ A then c ⟨j, hj⟩ else 0 := by
      intro c j
      rw [hψ, inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hi
          rw [ite_eq_right]
          exact fun h => hi (Subtype.ext h.symm)
        · simp
      · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h : j = i => hj ?_
        rw [h]; exact i.2
    have hci : ∀ c (i : A), ‖c i‖ ≤ ‖ψ c‖ := fun c i => by
      have := hin c i
      rw [dite_eq_left i.2] at this
      rw [← this]
      exact (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1, one_mul])
    set η' := ((r : ℝ) + 1) * η with hη'
    have hη'0 : 0 < η' := by positivity
    have hcard : (Fintype.card A : ℝ) = r + 1 := by
      rw [Fintype.card_coe, hAc]; push_cast; ring
    have hsum : ∀ (c : A → ℂ) (x : A → G), (∀ i, ‖x i‖ ≤ η) → ‖∑ i, c i • x i‖ ≤ η' * ‖ψ c‖ := by
      intro c x hx
      calc _ ≤ ∑ _i : A, ‖ψ c‖ * η := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [norm_smul]; exact mul_le_mul (hci c i) (hx i) (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hη']; ring
    have hsum' : ∀ (c : A → ℂ) (x : A → E), (∀ i, ‖x i‖ ≤ η) → ‖∑ i, c i • x i‖ ≤ η' * ‖ψ c‖ := by
      intro c x hx
      calc _ ≤ ∑ _i : A, ‖ψ c‖ * η := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [norm_smul]; exact mul_le_mul (hci c i) (hx i) (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hη']; ring
    have hg0 : 0 < g := hg'.trans hgg
    have hη'1 : η' ≤ 1 := by
      by_contra h
      push Not at h
      have h4 : η' * (2 * g + 3) < g - g' := h3
      nlinarith
    let f : (A → ℂ) →ₗ[ℂ] LinearMap.range (Pg : G →ₗ[ℂ] G) :=
      ((Pg : G →ₗ[ℂ] G) ∘ₗ (adjoint J : E →ₗ[ℂ] G) ∘ₗ ψ).codRestrict _ fun c => ⟨_, rfl⟩
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c h0
      have h4 : Pg (adjoint J (ψ c)) = 0 := congrArg Subtype.val h0
      set x := ψ c with hx
      set u := adjoint J x with hu
      -- the part outside the trial space
      have k1 : ‖x - J u‖ ≤ η' * ‖x‖ := by
        have e : x - J u = ∑ i : A, c i • (b i - J (adjoint J (b i))) := by
          rw [hu, hx, hψ, map_sum, map_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_sub]
        rw [e]; exact hsum' c _ fun i => (hcap' i (hAl i i.2)).1
      -- the residual
      set y := H x - (e₀ : ℂ) • x with hy
      have k2 : ‖(S u - (e₀ : ℂ) • u) - adjoint J y‖ ≤ η' * ‖x‖ := by
        have e : (S u - (e₀ : ℂ) • u) - adjoint J y =
            ∑ i : A, c i • (S (adjoint J (b i)) - (l i : ℂ) • adjoint J (b i)) := by
          have e1 : S u = ∑ i : A, c i • S (adjoint J (b i)) := by
            rw [hu, hx, hψ, map_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
          have e2 : adjoint J (H x) = ∑ i : A, c i • ((l i : ℂ) • adjoint J (b i)) := by
            rw [hx, hψ, map_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hb, map_smul]
          rw [hy, map_sub, map_smul, e2, e1]
          simp only [smul_sub, Finset.sum_sub_distrib]
          abel
        rw [e]; exact hsum c _ fun i => (hcap' i (hAl i i.2)).2
      have hcoord : ∀ i, ⟪b i, y⟫_ℂ = ((l i - e₀ : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := fun i => by
        rw [hy, inner_sub_right, inner_smul_right, coord_H b hH hb]; push_cast; ring
      have hzero : ∀ i, ⟪b i, x⟫_ℂ ≠ 0 → |l i - e₀| ≤ g + 1 ∧ l i ≤ e₀ + g' := fun i hi => by
        have : i ∈ A := by
          by_contra h
          exact hi (by rw [hx, hin, dite_eq_right h])
        have h5 := hAl i this
        have h6 := hi₀ i (Finset.mem_univ _)
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h5.le⟩
      have k3 : ‖y‖ ≤ (g + 1) * ‖x‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, norm_sq_eq b, norm_sq_eq b x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        rcases eq_or_ne ⟪b i, x⟫_ℂ 0 with h | h
        · rw [h]; simp
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hzero i h).1 2) (sq_nonneg _)
      have k4 : (⟪x, y⟫_ℂ).re ≤ g' * ‖x‖ ^ 2 := by
        have e : (⟪x, y⟫_ℂ).re = (⟪x, H x⟫_ℂ).re - e₀ * ‖x‖ ^ 2 := by
          rw [hy, inner_sub_right, Complex.sub_re, re_inner_smul_self]
        have h5 : (⟪x, H x⟫_ℂ).re ≤ (e₀ + g') * ‖x‖ ^ 2 := by
          rw [form_eq b hH hb, norm_sq_eq b x, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rcases eq_or_ne ⟪b i, x⟫_ℂ 0 with h | h
          · rw [h]; simp
          · exact mul_le_mul_of_nonneg_right (hzero i h).2 (sq_nonneg _)
        rw [e]; linarith
      have hux : ‖u‖ ≤ ‖x‖ := iso_adjoint_le hJ x
      -- energies on the trial space
      have k5 := hPg.above u h4
      have k6 : (⟪u, S u⟫_ℂ).re = e₀ * ‖u‖ ^ 2 +
          (⟪u, (S u - (e₀ : ℂ) • u) - adjoint J y⟫_ℂ).re + (⟪J u, y⟫_ℂ).re := by
        rw [← adjoint_inner_right J u y, inner_sub_right, inner_sub_right, Complex.sub_re,
          Complex.sub_re, re_inner_smul_self]; ring
      have k7 : (⟪u, (S u - (e₀ : ℂ) • u) - adjoint J y⟫_ℂ).re ≤ η' * ‖x‖ ^ 2 := by
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        calc _ ≤ ‖x‖ * (η' * ‖x‖) := mul_le_mul hux k2 (norm_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      have k8 : (⟪J u, y⟫_ℂ).re ≤ (g' + η' * (g + 1)) * ‖x‖ ^ 2 := by
        have e : (⟪J u, y⟫_ℂ).re = (⟪x, y⟫_ℂ).re - (⟪x - J u, y⟫_ℂ).re := by
          rw [inner_sub_left, Complex.sub_re]; ring
        have h5 := (abs_le.mp ((Complex.abs_re_le_norm _).trans
          (norm_inner_le_norm (𝕜 := ℂ) (x - J u) y))).1
        have h6 : ‖x - J u‖ * ‖y‖ ≤ (η' * ‖x‖) * ((g + 1) * ‖x‖) :=
          mul_le_mul k1 k3 (norm_nonneg _) (by positivity)
        rw [e]; linarith
      have k9 : (1 - η') * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have h5 : ⟪J u, x - J u⟫_ℂ = 0 := by
          rw [inner_sub_right, ← adjoint_inner_right J u x, ← adjoint_inner_right J u (J u),
            iso_app hJ, sub_self]
        have h6 : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖x - J u‖ ^ 2 := by
          have h7 := norm_add_sq (𝕜 := ℂ) (J u) (x - J u)
          rw [h5, add_sub_cancel, hJn] at h7
          rw [h7]; simp
        have h7 : ‖x - J u‖ ^ 2 ≤ (η' * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k1 2
        have h8 : (η' * ‖x‖) ^ 2 ≤ η' * ‖x‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        linarith
      have hgη : 0 ≤ g - η := by
        have : η ≤ η' := by rw [hη']; nlinarith
        have h4 : η' * (2 * g + 3) < g - g' := h3
        nlinarith
      have k10 : (g - η) * ((1 - η') * ‖x‖ ^ 2) ≤ (g' + η' * (g + 2)) * ‖x‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left k9 hgη
        linarith
      by_contra hc0
      have hx0 : 0 < ‖x‖ := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
        exact (norm_pos_iff.mpr hi).trans_le (hci c i)
      have k11 : (g - η) * (1 - η') ≤ g' + η' * (g + 2) := by
        refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ‖x‖ ^ 2)
        linarith
      have h5 : η ≤ η' := by rw [hη']; nlinarith
      have h6 : η' * (2 * g + 3) < g - g' := h3
      nlinarith
    have h4 := LinearMap.finrank_le_finrank_of_injective hf
    have h5 : Module.finrank ℂ (LinearMap.range (Pg : G →ₗ[ℂ] G)) = r := by
      rw [tr_proj hPg.idem] at rg; exact_mod_cast rg
    rw [h5, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hAc] at h4
    omega
  -- the energies below `e₀ + g'` lie below `e₀ + 2η`
  have hAB : ∀ i, l i < e₀ + g' → l i < e₀ + 2 * η := by
    intro i hi
    have hsub : (Finset.univ.filter fun i => l i < e₀ + 2 * η) ⊆
        Finset.univ.filter fun i => l i < e₀ + g' := fun j hj => by
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (hB.trans hA)
    have : i ∈ Finset.univ.filter fun i => l i < e₀ + 2 * η := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (Finset.mem_filter.mp this).2
  -- the projection
  obtain ⟨P, hP⟩ := exists_isSpectralBelow hH (e₀ + g')
  have hPb : ∀ i ψ, ¬ l i < e₀ + g' → ⟪b i, P ψ⟫_ℂ = 0 := by
    intro i ψ hi
    have hzero : P (b i) = 0 := by
      by_contra h0
      have k1 : H (P (b i)) = (l i : ℂ) • P (b i) := by
        rw [app_mul hP.comm (b i), show (P * H) (b i) = P (H (b i)) from rfl, hb, map_smul]
      have k2 := hP.below (P (b i)) (app_mul hP.idem _) h0
      rw [k1, re_inner_smul_self] at k2
      have k3 : 0 < ‖P (b i)‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
      exact hi (lt_of_mul_lt_mul_right k2 k3.le)
    rw [← proj_inner hP.sa, hzero, inner_zero_left]
  refine ⟨P, ⟨hP.sa, hP.idem, hP.comm,
    IsCluster.width_of_res (by linarith) hP.sa hP.idem fun ψ => ?_, hP.above⟩, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_eq b, norm_sq_eq b (P ψ), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ⟪b i, H (P ψ) - (e₀ : ℂ) • P ψ⟫_ℂ = ((l i - e₀ : ℝ) : ℂ) * ⟪b i, P ψ⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, coord_H b hH hb]; push_cast; ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hi : l i < e₀ + g'
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
      have := hAB i hi
      have := hi₀ i (Finset.mem_univ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hPb i ψ hi]; simp
  · rintro rfl
    have k1 := hP.above (b i₀) rfl
    rw [hb, re_inner_smul_self] at k1
    have := le_of_mul_le_mul_right k1 (by rw [b.orthonormal.1 i₀]; norm_num)
    linarith

end ImpurityComplexity.GappedHam

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

variable {m : ℕ} {Δ E Λ : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {h : IOp m}

lemma exp_eigen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H : V →L[ℂ] V} {ψ : V} {lam : ℝ} (hψ : H ψ = (lam : ℂ) • ψ) (l : ℝ) :
    exp (l • H) ψ = (Real.exp (l * lam) : ℂ) • ψ := by
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (l • H)).mapL
    (ContinuousLinearMap.apply ℂ V ψ)
  have hp : ∀ n : ℕ, ((l • H) ^ n) ψ = ((l * lam : ℝ) : ℂ) ^ n • ψ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      show ((l • H) ^ n) (l • H ψ) = _
      rw [hψ]
      have : l • (lam : ℂ) • ψ = ((l * lam : ℝ) : ℂ) • ψ := by
        rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
      rw [this, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((l * lam : ℝ) : ℂ)).smul_const ψ
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h3
  refine h2.unique ?_
  convert h3 using 2 with n
  show ((n.factorial : ℂ))⁻¹ • ((l • H) ^ n) ψ = _
  rw [hp, smul_smul, smul_eq_mul]

open scoped MatrixOrder in
lemma exists_upper (h1 : h.PosSemidef) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ((Λ : ℂ) • 1 - h).PosSemidef := by
  refine ⟨‖h‖, norm_nonneg _, ?_⟩
  have h3 := (CStarAlgebra.norm_le_iff_le_algebraMap h (norm_nonneg h)
    (Matrix.nonneg_iff_posSemidef.mpr h1)).mp le_rfl
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h3
  convert h3 using 2

lemma op_ham {L : ℕ} (D : DiscreteModel m L) :
    op D.Ham = op (HQ D) + ((D.eb : ℝ) : ℂ) • 1 := by
  have h3 : D.Ham = HQ D + ((D.eb : ℝ) : ℂ) • 1 := by rw [HQ, sub_add_cancel]
  conv_lhs => rw [h3]
  rw [op, map_add, map_smul, map_one]

/-- The states of a cluster satisfy the hypotheses of `capture`. -/
lemma nearLow_cluster {L : ℕ} {D : DiscreteModel m L} {v κ b e₀ w g : ℝ}
    (hB : D.Bounds Δ E Λ v) {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)}
    (hC : IsCluster (op (HQ D)) P₀ e₀ w g) (hg : 0 ≤ g) (hw : w ≤ 1 / 2) (hwκ : w ≤ κ)
    (hb : Λ + 1 ≤ b) (ψ : EuclideanSpace ℂ (Occ m L)) :
    NearLow (op (HQ D)) κ b w e₀ (P₀ ψ) := by
  have e1 : op (HQ D) = (gapped hB).H := op_HQ hB
  have hC' := hC
  rw [e1] at hC'
  have htop : ∀ φ, (⟪P₀ φ, op (HQ D) (P₀ φ)⟫_ℂ).re ≤ b * ‖P₀ φ‖ ^ 2 := fun φ => by
    rw [e1]
    exact (cluster_top hB hC' hg hw φ).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hHP : op (HQ D) (P₀ ψ) - (e₀ : ℂ) • P₀ ψ = P₀ (op (HQ D) ψ - (e₀ : ℂ) • ψ) := by
    rw [map_sub, map_smul]; congr 1; exact app_mul hC.comm ψ
  exact ⟨hC.res ψ, by rw [hHP]; exact htop _,
    fun l hl => growth_of_proj hC.sa hC.idem hC.comm htop hl ψ,
    fun φ => (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hC.energy_ge hg φ)⟩

/-- An exact eigenvector satisfies the hypotheses of `capture` with `r = 0`. -/
lemma nearLow_eigen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H : V →L[ℂ] V} {ψ : V} {lam κ b : ℝ} (hψ : H ψ = (lam : ℂ) • ψ) (hb : lam ≤ b)
    (hlow : ∀ φ, (lam - κ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re) : NearLow H κ b 0 lam ψ := by
  have h0 : H ψ - (lam : ℂ) • ψ = 0 := by rw [hψ, sub_self]
  refine ⟨by rw [h0]; simp, by rw [h0]; simp, fun l hl => ?_, hlow⟩
  rw [exp_eigen hψ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hl))
    (norm_nonneg _)

/-- **The gap persists.** If the continuous model has a gap `g > 0` in the sense of `HasGap`, then
    for every `g' < min(g, Δ)` and every width `w > 0`, all discrete baths close enough to `Γ`
    have a cluster of width `w` and gap `g'`. -/
theorem HasGap.persists (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    {g : ℝ} (hg : 0 < g) (H : HasGap Γ Δ E h g) {g' : ℝ} (hg' : g' < g) (hgΔ : g' < Δ) {w : ℝ}
    (hw : 0 < w) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∃ (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
        IsCluster (op D.Ham) P₀ e₀ w g' ∧ P₀ ≠ 0 := by
  have hE0 : 0 < E := hΔ.trans_le hE
  obtain ⟨Λ, hΛ0, h2⟩ := exists_upper h1
  -- a positive gap below `g`
  obtain ⟨g₀, hg₀, hg'₀⟩ : ∃ g₀, g₀ < g ∧ max g' 0 < g₀ := by
    obtain ⟨y, h3, h4⟩ := exists_between (max_lt hg' hg)
    exact ⟨y, h4, h3⟩
  replace H := H g₀ hg₀
  replace hg := (le_max_right g' 0).trans_lt hg'₀
  replace hg' := (le_max_left g' 0).trans_lt hg'₀
  clear hg'₀ hg₀
  generalize g₀ = g at H hg hg'
  obtain ⟨g₁, hg₁, hg₁0, hg₁g, hg₁Δ⟩ : ∃ g₁, g' ≤ g₁ ∧ 0 < g₁ ∧ g₁ < g ∧ g₁ < Δ := by
    have h3 : 0 < min g Δ := lt_min hg hΔ
    exact ⟨max g' (min g Δ / 2), le_max_left _ _, lt_max_of_lt_right (by linarith),
      max_lt hg' (by linarith [min_le_left g Δ]), max_lt hgΔ (by linarith [min_le_right g Δ])⟩
  set κ := (g₁ + Δ) / 2 with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκΔ : κ < Δ := by rw [hκdef]; linarith
  set b := Λ + 1 + g with hb
  have hb0 : 0 ≤ b := by positivity
  -- the number of energies in a cluster is bounded
  obtain ⟨M₁, K₁, S₁, C₁, ε₁, -, hC₁, hε₁, hε₁1, H₁⟩ := capture (h := h) hi hp h0 hΔ hE hh h1 h2 hΛ0
    hκ0 hκΔ hb0 (show (0 : ℝ) < 1 / 8 by norm_num)
  set R := Fintype.card (Kept m M₁ K₁) with hR
  -- the precision
  set η := min (min (w / 3) (1 / 3)) (min (min (g₁ / 2) ((κ - g₁) / 3))
    ((g - g₁) / (2 * (R + 1) * (2 * g + 3)))) with hη
  have hκg : 0 < κ - g₁ := by rw [hκdef]; linarith
  have hgg : 0 < g - g₁ := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have a1 : η ≤ w / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : η ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : η ≤ g₁ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have a4 : η ≤ (κ - g₁) / 3 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have a5 : (R + 1) * η * (2 * g + 3) < g - g₁ := by
    have h3 : η ≤ (g - g₁) / (2 * (R + 1) * (2 * g + 3)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨M, K, S, C₂, ε₂, hS, hC₂, hε₂, hε₂1, H₂⟩ := capture (h := h) hi hp h0 hΔ hE hh h1 h2 hΛ0
    hκ0 hκΔ hb0 (show 0 < η / 16 by positivity)
  have hSs : star (op S) = op S := by rw [op_star, hS.eq]
  -- a discrete bath with a narrow cluster
  set ε₀ := min (min ε₁ ε₂) (min (min (1 / 2) κ) (min (1 / (8 * (1 + C₁))) (η / (16 * (1 + C₂)))))
    with hε₀
  have hκ1 : 0 < κ := by positivity
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  have b1 : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : ε₀ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : ε₀ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have b4 : ε₀ ≤ κ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have b5 : (1 + C₁) * ε₀ ≤ 1 / 8 := by
    have h3 : ε₀ ≤ 1 / (8 * (1 + C₁)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  have b6 : (1 + C₂) * ε₀ ≤ η / 16 := by
    have h3 : ε₀ ≤ η / (16 * (1 + C₂)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  obtain ⟨L₀, D₀, P₀, e, hD₀h, hD₀, hC, hP₀⟩ := H ε₀ hε₀0
  have hB₀ : D₀.Bounds Δ E Λ (vΓ Γ) := bounds_of hD₀ (b1.trans hε₁1) hΔ hE
    (by rw [hD₀h]; exact h1) (by rw [hD₀h]; exact h2)
  rw [op_ham] at hC
  replace hC := hC.shift
  set e₀ := e - D₀.eb with he₀
  have hnear := nearLow_cluster hB₀ hC hg.le b3 b4 (by rw [hb]; linarith : Λ + 1 ≤ b)
  have hrank : Module.finrank ℂ (LinearMap.range
      (P₀ : EuclideanSpace ℂ (Occ m L₀) →ₗ[ℂ] EuclideanSpace ℂ (Occ m L₀))) ≤ R := by
    obtain ⟨J, hJ, -, hJc⟩ := H₁ L₀ D₀ hD₀h (hD₀.mono b1)
    refine (rank_le (P' := 1) (adjoint J) fun ψ hψ => ?_).trans ?_
    · have h3 := (hJc ε₀ e₀ (P₀ ψ) hε₀0.le (hnear ψ)).1
      rw [show adjoint J (P₀ ψ) = 0 from hψ, map_zero, sub_zero] at h3
      have h4 : (1 / 8 + C₁ * ε₀) * ‖P₀ ψ‖ ≤ 1 / 2 * ‖P₀ ψ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact norm_le_zero_iff.mp (by linarith)
    · exact (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace])
  set r := Module.finrank ℂ (LinearMap.range
    (P₀ : EuclideanSpace ℂ (Occ m L₀) →ₗ[ℂ] EuclideanSpace ℂ (Occ m L₀))) with hr
  have hrP : tr P₀ = r := tr_proj hC.idem
  have hr0 : 0 < r := by
    have h3 := tr_proj_pos hC.sa hC.idem hP₀
    have h4 : ((hs P₀ : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by rw [hs_proj hC.sa hC.idem, hrP]; simp
    have h5 : hs P₀ = r := by exact_mod_cast h4
    rw [h5] at h3
    exact_mod_cast h3
  -- the static matrix
  obtain ⟨J₀, hJ₀, hJf, hJc⟩ := H₂ L₀ D₀ hD₀h (hD₀.mono b2)
  have hw0 := hC.w_nonneg
  have hC₂0 : 0 ≤ C₂ * ε₀ := by positivity
  have hst : StaticTrial (op (HQ D₀)) P₀ J₀ (op S) e₀ ε₀ (η / 8) (η / 16) (η / 8) := by
    refine ⟨hJ₀, fun ψ => ?_, hJf, fun ψ => ?_, by linarith, by positivity⟩
    · exact (hJc ε₀ e₀ (P₀ ψ) hw0 (hnear ψ)).1.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · exact (hJc ε₀ e₀ (P₀ ψ) hw0 (hnear ψ)).2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨Pa, hPa⟩ := exists_isSpectralBelow hSs (e₀ + η)
  obtain ⟨Pg, hPg⟩ := exists_isSpectralBelow hSs (e₀ + g - η)
  have ra : tr Pa = r := (hst.rank_eq hC (by linarith) hη0 le_rfl (by linarith)
    (by linarith) hPa).trans hrP
  have rg : tr Pg = r := (hst.rank_eq hC (by linarith) hη0 (by linarith) (by linarith)
    (by linarith) hPg).trans hrP
  have hlow : ∀ u, (e₀ - η) * ‖u‖ ^ 2 ≤ (⟪u, op S u⟫_ℂ).re := fun u => by
    have h3 := (abs_le.mp (hJf u)).1
    have h4 := hC.energy_ge hg.le (J₀ u)
    rw [iso_norm hJ₀] at h4
    nlinarith [sq_nonneg ‖u‖]
  have he₀b : e₀ ≤ Λ + 1 / 2 := by
    obtain ⟨φ, h3, h4⟩ := exists_low_energy hB₀
    have h5 := hC.energy_ge hg.le φ
    rw [h3, op_HQ hB₀] at h5
    linarith
  -- every other bath
  refine ⟨ε₂, hε₂, fun L D hDh hD => ?_⟩
  have hB : D.Bounds Δ E Λ (vΓ Γ) := bounds_of hD hε₂1 hΔ hE
    (by rw [hDh]; exact h1) (by rw [hDh]; exact h2)
  obtain ⟨J, hJ, hJf', hJc'⟩ := H₂ L D hDh hD
  have hHs : star (op (HQ D)) = op (HQ D) := by rw [op_star, (HQ_herm hB).eq]
  have hrR : ((r : ℝ) + 1) * η * (2 * g + 3) < g - g₁ := by
    refine lt_of_le_of_lt ?_ a5
    have : (r : ℝ) ≤ R := by exact_mod_cast hrank
    gcongr
  obtain ⟨P, hP, hP0⟩ := exists_cluster hHs hJ hr0 hη0 hg₁0 hg₁g
    (fun u => (hJf' u).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) hlow hPa hPg
    ra rg (fun lam ψ hψ hl hφ => by
      have h3 := hJc' 0 lam ψ le_rfl (nearLow_eigen hψ (by rw [hb]; linarith) hφ)
      rw [mul_zero, add_zero] at h3
      have h4 : η / 16 * ‖ψ‖ ≤ η * ‖ψ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact ⟨h3.1.trans h4, h3.2.trans h4⟩) (κ := κ) (by linarith) (by linarith) (by linarith) hrR
  refine ⟨P, e₀ + D.eb, ?_, hP0⟩
  rw [op_ham]
  exact hP.unshift.mono (by linarith) hg₁

/-- **The gap is a property of `Γ` and `h`.** For `0 < g ≤ Δ`, the condition `HasGap` that some
    discrete baths close to `Γ` have narrow clusters with any gap `g' < g` holds if and only if all
    discrete baths close enough to `Γ` have them. -/
theorem hasGap_iff (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) {g : ℝ} (hg : 0 < g) (hgΔ : g ≤ Δ) :
    HasGap Γ Δ E h g ↔ ∀ g' < g, ∀ w > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h →
      Approx D Γ Δ E ε →
        ∃ (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
          IsCluster (op D.Ham) P₀ e₀ w g' ∧ P₀ ≠ 0 := by
  refine ⟨fun H g' hg' w hw => H.persists hi hp h0 hΔ hE hh h1 hg hg' (hg'.trans_le hgΔ) hw,
    fun H g' hg' w hw => ?_⟩
  obtain ⟨ε, hε, H'⟩ := H g' hg' w hw
  obtain ⟨L, D, hD, hA⟩ := exists_approx hi hp h0 hΔ hE (lt_min hε hw) h
  obtain ⟨P₀, e₀, hC, hP⟩ := H' L D hD (hA.mono (min_le_left _ _))
  exact ⟨L, D, P₀, e₀, hD, hA.mono (min_le_right _ _), hC, hP⟩

end ImpurityComplexity.Quench
