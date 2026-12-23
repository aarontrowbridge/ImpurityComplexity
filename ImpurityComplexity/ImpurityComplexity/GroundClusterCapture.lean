import ImpurityComplexity.GroundClusterClose

/-!
# One trial space for the low energies of all discrete baths close to the density

`exists_shift_coeff`: polynomials in `ξ` approximate `1/(ω + x)` on the band for all `x ≥ -κ`, `κ
< Δ`. `capture`: for every precision there is one matrix `S`, built from `Γ` and `h` alone, that
is the compression of the Hamiltonian of every discrete bath close enough to `Γ` to a trial space,
and the trial space contains the states of bounded energy less than `κ` above the ground energy.
-/

namespace ImpurityComplexity

open Complex Finset

/-- **The resolvent below the band.** For `0 ≤ κ < Δ ≤ E` and `η > 0` there are bounded coefficients
    of a polynomial in `ξ(ω) = 1/(ω + iE)` that is within `η` of `1/(ω + x)` for all `ω` in `[Δ, E]`
    and `x ≥ -κ`. -/
theorem exists_shift_coeff {Δ E κ η : ℝ} (hΔ : 0 < Δ) (hE : Δ ≤ E) (hκ0 : 0 ≤ κ) (hκ : κ < Δ)
    (hη : 0 < η) : ∃ (n₀ : ℕ) (C : ℝ) (a : Fin (n₀ + 1) → ℝ → ℂ), 0 ≤ C ∧
      (∀ j x, -κ ≤ x → ‖a j x‖ ≤ C) ∧
      ∀ x ω : ℝ, -κ ≤ x → Δ ≤ ω → ω ≤ E →
        ‖(1 : ℂ) / ((ω + x : ℝ) : ℂ) - ∑ j, a j x * poleFun E ω ^ (j : ℕ)‖ ≤ η := by
  have hE0 : 0 < E := hΔ.trans_le hE
  -- `f ω = ω / (ω² + E²)` increases on `[0, E]`
  have hf : ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ E → y / (y ^ 2 + E ^ 2) ≤ z / (z ^ 2 + E ^ 2) := by
    intro y z hy hyz hz
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ (z - y) * (E * E - y * z) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hfs : κ / (κ ^ 2 + E ^ 2) < Δ / (Δ ^ 2 + E ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 < (Δ - κ) * (E * E - κ * Δ) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  set f₁ := κ / (κ ^ 2 + E ^ 2) with hf₁
  set f₂ := Δ / (Δ ^ 2 + E ^ 2) with hf₂
  have hf₁0 : 0 ≤ f₁ := by positivity
  -- the centre
  set d := 2 * E ^ 2 * (f₁ + f₂) with hd
  have hd0 : 0 < d := by positivity
  set R := 1 / (2 * d) with hR
  have hR0 : 0 < R := by positivity
  have hf12 : f₁ + f₂ ≠ 0 := by positivity
  have hdE : (1 / (2 * E)) ^ 2 = (1 / d) * ((f₁ + f₂) / 2) := by rw [hd]; field_simp
  have hW : ∀ x : ℝ, -κ ≤ x → R ≤ ‖poleFun E (-x) - poleCentre d E‖ := by
    intro x hx
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [normSq_poleFun_sub hE0 hd0, hdE]
    have h1 : -x / ((-x) ^ 2 + E ^ 2) ≤ f₁ := by
      rcases le_total 0 (-x) with h | h
      · exact hf _ _ h (by linarith) (by linarith)
      · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans hf₁0
    have h2 : (1 / d) * (-x / ((-x) ^ 2 + E ^ 2)) ≤ (1 / d) * ((f₁ + f₂) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  set β := (1 / d) * ((f₂ - f₁) / 2) with hβ
  have hβ0 : 0 < β := by have : 0 < f₂ - f₁ := by linarith
                         positivity
  set r := √(R ^ 2 - β) with hr
  have hA : ∀ ω : ℝ, Δ ≤ ω → ω ≤ E → ‖poleFun E ω - poleCentre d E‖ ≤ r := by
    intro ω h1 h2
    refine Real.le_sqrt_of_sq_le ?_
    rw [normSq_poleFun_sub hE0 hd0, hdE]
    have h3 := mul_le_mul_of_nonneg_left (hf _ _ hΔ.le h1 h2) (by positivity : 0 ≤ 1 / d)
    have e : (1 / d) * ((f₁ + f₂) / 2) - (1 / d) * f₂ = -β := by rw [hβ]; ring
    linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrR : r < R := by
    rw [hr, Real.sqrt_lt' hR0]; linarith
  -- the number of powers
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hrR
  have hq0 : 0 ≤ r / R := by positivity
  have hdr : 0 < R - r := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < η * (R - r) * E ^ 2 by positivity) hq1
  set C := 1 / E + (1 / E) ^ 2 * ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
    ‖poleCentre d E‖ ^ (j - k) * (j.choose k : ℝ) * (1 / R) ^ (j + 1) with hC
  have hξ : ∀ x : ℝ, ‖poleFun E x‖ ≤ 1 / E := norm_poleFun_le hE0
  have hinv : ∀ x : ℝ, -κ ≤ x → ‖(poleFun E (-x) - poleCentre d E)⁻¹‖ ≤ 1 / R := fun x hx => by
    rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hR0 (hW x hx)
  refine ⟨n, C, fun j x => resolventCoeff d E n j x, by positivity, fun k x hx => ?_,
    fun x ω hx h1 h2 => ?_⟩
  · show ‖resolventCoeff d E n k x‖ ≤ C
    rw [resolventCoeff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs
      · rw [norm_neg]; exact hξ _
      · rw [norm_zero]; positivity
    · rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hξ _) 2) ?_ (norm_nonneg _)
        (by positivity)
      refine (norm_sum_le _ _).trans (le_trans ?_ (Finset.single_le_sum
        (f := fun k => ∑ j ∈ range (n + 1), ‖poleCentre d E‖ ^ (j - k) * (j.choose k : ℝ) *
          (1 / R) ^ (j + 1)) (fun k _ => by positivity) (Finset.mem_range.mpr k.isLt)))
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_natCast]
      gcongr
      exact hinv x hx
  · have hW0 := hW x hx
    have hWne : poleFun E (-x) - poleCentre d E ≠ 0 := norm_pos_iff.mp (hR0.trans_le hW0)
    have hgap : R - r ≤ ‖poleFun E (-x) - poleFun E ω‖ := by
      have h4 := norm_sub_norm_le (poleFun E (-x) - poleCentre d E) (poleFun E ω - poleCentre d E)
      rw [sub_sub_sub_cancel_right] at h4
      linarith [hA ω h1 h2]
    have hne2 : poleFun E (-x) - poleFun E ω ≠ 0 := norm_pos_iff.1 (hdr.trans_le hgap)
    have hωx : (ω : ℂ) + x ≠ 0 := by
      have : (0 : ℝ) < ω + x := by linarith
      exact_mod_cast this.ne'
    have hrem := geom_remainder hWne (a := poleFun E ω - poleCentre d E)
      (by rwa [sub_sub_sub_cancel_right]) (n + 1)
    rw [sub_sub_sub_cancel_right] at hrem
    rw [← Finset.sum_range (fun j => resolventCoeff d E n j x * poleFun E ω ^ j),
      sum_resolventCoeff, ofReal_add, one_div_add_eq hE0 hωx hne2, add_sub_add_left_eq_sub,
      div_eq_mul_inv, ← mul_sub, hrem, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
      norm_inv (_ - poleFun E ω)]
    have hr1 : ‖poleFun E ω - poleCentre d E‖ * ‖(poleFun E (-x) - poleCentre d E)⁻¹‖ ≤ r / R := by
      calc _ ≤ r * (1 / R) := mul_le_mul (hA ω h1 h2) (hinv x hx) (norm_nonneg _) hr0
        _ = r / R := by ring
    have hpow : (‖poleFun E ω - poleCentre d E‖ * ‖(poleFun E (-x) - poleCentre d E)⁻¹‖) ^ (n + 1) ≤
        η * (R - r) * E ^ 2 := by
      calc _ ≤ (r / R) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hr1 _
        _ ≤ (r / R) ^ n := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ n)
        _ ≤ _ := hn.le
    calc _ ≤ (1 / E) ^ 2 * (η * (R - r) * E ^ 2 * (R - r)⁻¹) := by
          gcongr
          exact hξ _
      _ = η := by field_simp

namespace Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace ContinuousLinearMap Exchange DiscreteModel GappedHam ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m : ℕ} {Δ E Λ₀ : ℝ} {h : IOp m}

/-- `ψ` is an eigenvector of `H` for the energy `lam` up to `r`, its energies are at most `b`, and
    no energy of `H` lies below `lam - κ`. -/
structure NearLow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (H : V →L[ℂ] V) (κ b r lam : ℝ) (ψ : V) : Prop where
  res : ‖H ψ - (lam : ℂ) • ψ‖ ≤ r * ‖ψ‖
  top : (⟪H ψ - (lam : ℂ) • ψ, H (H ψ - (lam : ℂ) • ψ)⟫_ℂ).re ≤ b * ‖H ψ - (lam : ℂ) • ψ‖ ^ 2
  growth : ∀ l : ℝ, 0 ≤ l → ‖exp (l • H) ψ‖ ≤ Real.exp (l * b) * ‖ψ‖
  low : ∀ φ, (lam - κ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re

/-- The cutoff makes `(1 + K) e^{-ℓ}` small. -/
lemma exists_cutoff {C a b η : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ (ℓ : ℝ) (K : ℕ), 4 ≤ ℓ ∧ 0 < K ∧ C * (ℓ / Real.log ℓ) ≤ K ∧
      (a + b * K) * Real.exp (-ℓ) ≤ η := by
  have h1 : Filter.Tendsto (fun x : ℝ => (a + b * (C + 1)) * (x ^ 1 * Real.exp (-x))) Filter.atTop
      (nhds ((a + b * (C + 1)) * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _
  rw [mul_zero] at h1
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp (h1.eventually_lt_const hη)
  set ℓ := max x 4 with hℓ
  have hℓ4 : 4 ≤ ℓ := le_max_right _ _
  refine ⟨ℓ, max 1 ⌈C * (ℓ / Real.log ℓ)⌉₊, hℓ4, by positivity, ?_, ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  · have h2 := (hx ℓ (le_max_left _ _)).le
    have h3 : ((max 1 ⌈C * (ℓ / Real.log ℓ)⌉₊ : ℕ) : ℝ) ≤ (C + 1) * ℓ := by
      push_cast
      refine max_le ?_ (k_le hC hℓ4)
      nlinarith
    have h4 : a + b * ((max 1 ⌈C * (ℓ / Real.log ℓ)⌉₊ : ℕ) : ℝ) ≤ (a + b * (C + 1)) * ℓ := by
      have h5 := mul_le_mul_of_nonneg_left h3 hb
      have h6 : a ≤ a * ℓ := le_mul_of_one_le_right ha (by linarith)
      linarith
    calc _ ≤ (a + b * (C + 1)) * ℓ * Real.exp (-ℓ) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = (a + b * (C + 1)) * (ℓ ^ 1 * Real.exp (-ℓ)) := by ring
      _ ≤ η := h2

set_option maxHeartbeats 1000000 in
/-- **One trial space for all discrete baths close to `Γ`.** For `κ < Δ`, a bound `b` of the
    energies and `η > 0` there are a Hermitian matrix `S`, made from `Γ` and `h`, and constants
    `C₁`, `ε` such that every discrete bath within `ε` of `Γ` has an isometry `J` for which `S` is
    the compression of the Hamiltonian up to `η`, and which contains every `ψ` with `NearLow` up
    to `η + C₁ r`, with the same bound of the residual. -/
theorem capture {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ₀ : ℂ) • 1 - h).PosSemidef) (hΛ₀ : 0 ≤ Λ₀) {κ b η : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < Δ)
    (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ (M K : ℕ) (S : Matrix (Kept m M K) (Kept m M K) ℂ) (C₁ ε : ℝ), S.IsHermitian ∧ 0 ≤ C₁ ∧
      0 < ε ∧ ε ≤ 1 ∧ ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
        ∃ J : EuclideanSpace ℂ (Kept m M K) →L[ℂ] EuclideanSpace ℂ (Occ m L),
          adjoint J ∘L J = 1 ∧
          (∀ u, |(⟪u, op S u⟫_ℂ).re - (⟪J u, op (HQ D) (J u)⟫_ℂ).re| ≤ η * ‖u‖ ^ 2) ∧
          ∀ r lam ψ, 0 ≤ r → NearLow (op (HQ D)) κ b r lam ψ →
            ‖ψ - J (adjoint J ψ)‖ ≤ (η + C₁ * r) * ‖ψ‖ ∧
            ‖op S (adjoint J ψ) - (lam : ℂ) • adjoint J ψ‖ ≤ (η + C₁ * r) * ‖ψ‖ := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set v := vΓ Γ with hv
  have hv1 : 1 ≤ v := one_le_vΓ
  have hv0 : 0 < v := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ₀ + b * (E / Δ) = Λ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [← hΛ]; positivity
  have hΛΛ : Λ₀ ≤ Λ := by have : 0 ≤ b * (E / Δ) := by positivity
                          linarith
  -- the cutoff
  obtain ⟨ℓ, K, hℓ4, hK0, hK, hτ⟩ := exists_cutoff (C := cutoffConst Δ E Λ v) (a := 1 + Λ + v)
    (b := E) (cutoffConst_nonneg hΔ hE0.le hv0.le) (by positivity) hE0.le
    (show 0 < η / 4 by positivity)
  set N := Λ + E * K + v with hN
  have hN0 : 0 ≤ N := by positivity
  set τ := Real.exp (-ℓ)
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτN : (1 + N) * τ ≤ η / 4 := by
    refine le_trans (le_of_eq ?_) hτ
    rw [hN]; ring
  -- the orbitals
  set η₁ := η / (16 * v * (1 + N)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  obtain ⟨n₀, C, a, hC0, hCa, ha⟩ := exists_shift_coeff hΔ hE hκ0 hκ hη₁0
  set P := (Nch m n₀ : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  set s := min 1 (η / (16 * P * (C + 1) * (1 + N))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  obtain ⟨M, U, hMN, hO⟩ := exists_orbData (gramΓ_posSemidef hi hp h0 hΔ hE (n₀ := n₀))
    (ϑ := s ^ 2) (by positivity)
  set bU := 1 / √(s ^ 2) with hbU
  have hb1 : 1 ≤ bU := by rw [hbU, Real.sqrt_sq hs0.le]; exact one_le_one_div hs0 hs1
  -- the closeness
  have hγ0 : 0 ≤ gamC E v n₀ := by rw [gamC]; positivity
  have hc₀0 : 0 ≤ c0C Δ E n₀ := by rw [c0C]; positivity
  set ζ₀ := η / 4 with hζ₀
  set ca := 16 * (Nch m n₀ : ℝ) ^ 8 * bU ^ 4 * gamC E v n₀ ^ 2 * c0C Δ E n₀ with hca
  set cb := (Nch m n₀ : ℝ) ^ 5 * bU ^ 3 * c0C Δ E n₀ with hcb
  set cc := (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((2 * bU) ^ 2 * gamC E v n₀ * (cb + c0C Δ E n₀)) with hcc
  have hca0 : 0 ≤ ca := by positivity
  have hcb0 : 0 ≤ cb := by positivity
  have hcc0 : 0 ≤ cc := by positivity
  set X := ca / s ^ 2 + cb / bU + cc / ζ₀ with hX
  have p1 : 0 ≤ ca / s ^ 2 := by positivity
  have p2 : 0 ≤ cb / bU := by positivity
  have p3 : 0 ≤ cc / ζ₀ := by positivity
  have hX0 : 0 ≤ X := by linarith
  set ε := 1 / (1 + X) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have ka : ca * ε ≤ s ^ 2 := eps_le (by positivity) hX0 (by linarith)
  have kb : cb * ε ≤ bU := eps_le (by positivity) hX0 (by linarith)
  have kc : cc * ε ≤ ζ₀ := eps_le (by positivity) hX0 (by linarith)
  have hdk : 0 < Δ - κ := by linarith
  set c₁ := (Δ - κ)⁻¹ * √((b + v) / Δ) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨M, K, keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀)), (1 + N) * c₁ + 1, ε,
    (statH_herm h1.1 _ (emomΓ_isHermitian hi hp h0 hΔ hE)).submatrix _, by positivity, hε0, hε1,
    fun L D hDh hD => ?_⟩
  obtain ⟨U₁, horth, -, -, hζ', hTm⟩ := static_data hi hp h0 hΔ hE hs0 hs1 hb1 hO hε0 hε1
    (ζ₀ := ζ₀) (le_trans (le_of_eq (by rw [hca]; ring)) ka) kb
    (le_trans (le_of_eq (by rw [hcc, hcb]; ring)) kc) D hD
  have hB : D.Bounds Δ E Λ₀ v :=
    bounds_of hD hε1 hΔ hE (by rw [hDh]; exact h1) (by rw [hDh]; exact h2)
  have hhD : HasPar (parity (Fin m)) D.Himp false := hDh ▸ hh
  obtain ⟨Φ, hΦ⟩ := exists_orbIso (orthonormal_corb horth)
  have e1 : op (HQ D) = (gapped hB).H := op_HQ hB
  have eHK : op (keep K (HQ D)) = (trunc hB K).HK := op_few_HQ hB K
  set I := ropL (orbK (m := m) K Φ) with hI'
  have hI : adjoint I ∘L I = 1 := ropL_iso (orbK_iso hΦ K)
  have ham : ‖op (keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))) -
      adjoint I ∘L (trunc hB K).HK ∘L I‖ ≤ ζ₀ := by
    rw [← eHK, ← op_compress, ← map_sub, static_matrix_keep hhD hΦ K, hDh]
    exact hTm h K
  have hNn : ‖(trunc hB K).HK‖ ≤ N := by
    rw [← eHK]; exact (norm_keep_HQ_le hB K).trans (by linarith)
  refine ⟨(trunc hB K).J ∘L I, ?_, fun u => ?_, fun r lam ψ hr0 hψ => ?_⟩
  · rw [adjoint_comp]
    ext1 u
    show adjoint I (adjoint (trunc hB K).J ((trunc hB K).J (I u))) = u
    rw [(trunc hB K).JJ, iso_app hI]
  · rw [e1]
    exact (trial_form ham u).trans (mul_le_mul_of_nonneg_right (by rw [hζ₀]; linarith)
      (sq_nonneg _))
  -- the state
  have hψ' := hψ
  rw [e1] at hψ'
  have tail : ‖(cutoff hB K).P ψ‖ ≤ τ * ‖ψ‖ := by
    have h3 := growth_tail_le hB hb hΛ.le hℓ4 hK hψ'.growth (X := 1) norm_one_matrix_le 0
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rw [e, GappedHam.U, evol_zero] at h3
    exact h3
  have near := orbital_weight_keep hΦ (orbital_weight hhD hB (orthonormal_corb horth) hΦ hκ hψ.low
    hC0 hCa hη₁0.le ha (Real.sqrt_nonneg _) hζ' hr0 hψ.res hψ.top) K
  have eJ : op (orbK (m := m) K Φ * (orbK K Φ)ᴴ) = I ∘L adjoint I := by
    have := op_sandwich (orbK (m := m) K Φ) 1
    rw [Matrix.mul_one] at this
    rw [this, op, map_one]; rfl
  rw [eJ] at near
  set θ := (∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2)) * η₁ + (Δ - κ)⁻¹ * √((b + v) / Δ) * r +
    Nch m n₀ * √(2 * s ^ 2) * C with hθ
  have hθ1 : (1 + N) * θ ≤ η / 4 + (1 + N) * c₁ * r := by
    have h3 : (∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2)) * η₁ ≤ 2 * v * η₁ :=
      mul_le_mul_of_nonneg_right ((sum_amp1_le D).trans (by linarith [hB.hyb])) hη₁0.le
    have h4 : √(2 * s ^ 2) ≤ 2 * s := by
      calc √(2 * s ^ 2) ≤ √((2 * s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * s := Real.sqrt_sq (by positivity)
    have h5 : Nch m n₀ * √(2 * s ^ 2) * C ≤ P * (2 * s) * (C + 1) := by
      gcongr
      · rw [hP]; linarith
      · linarith
    have h6 : s ≤ η / (16 * P * (C + 1) * (1 + N)) := min_le_right _ _
    have h7 : P * (2 * s) * (C + 1) * (1 + N) ≤ η / 8 := by
      rw [le_div_iff₀ (by positivity)] at h6
      linarith
    have h8 : 2 * v * η₁ * (1 + N) = η / 8 := by rw [hη₁]; field_simp; norm_num
    calc (1 + N) * θ ≤ (1 + N) * (2 * v * η₁ + c₁ * r + P * (2 * s) * (C + 1)) :=
          mul_le_mul_of_nonneg_left (by rw [hθ, ← hc₁]; linarith) (by linarith)
      _ = 2 * v * η₁ * (1 + N) + P * (2 * s) * (C + 1) * (1 + N) + (1 + N) * c₁ * r := by ring
      _ ≤ _ := by linarith
  have hθ0 : 0 ≤ θ := by
    have := hη₁0.le
    positivity
  obtain ⟨k1, k2⟩ := trial_residual hI ham hNn tail near hψ'.res
  have hNτ : 0 ≤ N * τ := by positivity
  have hNθ : 0 ≤ N * θ := by positivity
  refine ⟨k1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),
    k2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · linarith
  · have h3 : (gapped hB).v * τ ≤ N * τ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ0.le
      show v ≤ N
      have : 0 ≤ Λ + E * K := by positivity
      linarith
    linarith

end Quench

end ImpurityComplexity
