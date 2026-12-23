import ImpurityComplexity.GappedSquaring

/-!
# Gapped discrete baths without a normalization of the impurity energy

The paper assumes `0 ≤ H_imp ≤ Λ`. The bound `E₀ ≤ 0` on the ground energy, which the tails of the
excitations use, needs an eigenvalue `0` of `H_imp`. `exists_lower`: subtracting the lowest
eigenvalue `a ≥ 0` of `H_imp` gives a model with this eigenvalue and the same bounds. The shift
moves all energies by `a` and changes no correlator. `gapped_discrete_full` is `gapped_discrete`,
and `trunc_data` the comparison with the truncated Hamiltonian, for every model within the bounds.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {D : DiscreteModel m L} {Δ W Λ v : ℝ}

/-- The model with all impurity energies lowered by `a`. -/
noncomputable def lower (D : DiscreteModel m L) (a : ℝ) : DiscreteModel m L :=
  { D with Himp := D.Himp - (a : ℂ) • 1 }

lemma lower_Ham (D : DiscreteModel m L) (a : ℝ) : D.Ham = (lower D a).Ham + (a : ℂ) • 1 := by
  have e : (imp (D.Himp - (a : ℂ) • 1) : Matrix (Occ m L) (Occ m L) ℂ) =
      imp D.Himp - (a : ℂ) • 1 := by
    show impL (D.Himp - (a : ℂ) • 1) = impL D.Himp - _
    rw [map_sub, map_smul]
    congr 2
    exact one_kronecker_one
  show _ = imp (D.Himp - (a : ℂ) • 1) + D.Hhyb + D.Hbath + (a : ℂ) • 1
  rw [e, Ham]; abel

lemma lower_HQ (D : DiscreteModel m L) (a : ℝ) : HQ D = HQ (lower D a) + (a : ℂ) • 1 := by
  have e : (lower D a).eb = D.eb := rfl
  rw [HQ, HQ, e, lower_Ham D a]; abel

lemma keep_shift (K : ℕ) (X : Matrix (Occ m L) (Occ m L) ℂ) (z : ℂ) :
    keep K (X + z • 1) = keep K X + z • 1 := by
  ext i j
  simp only [keep, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Subtype.val_inj]

lemma op_shift_add {a : Type*} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) (z : ℂ) :
    op (X + z • 1) = op X + z • 1 := by rw [op, map_add, map_smul, map_one]

/-- **The lowest impurity energy can be taken to be zero.** -/
theorem exists_lower (h : D.Bounds Δ W Λ v) : ∃ a : ℝ, 0 ≤ a ∧ (lower D a).Bounds Δ W Λ v ∧
    ∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op (lower D a).Himp χ = 0 := by
  have hs : star (op D.Himp) = op D.Himp := by rw [op_star, h.imp_nonneg.1.eq]
  obtain ⟨b, lam, hb⟩ := exists_eigenbasis hs
  have hn : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Finset (Fin m))) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ lam ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hform : ∀ ψ, lam i * ‖ψ‖ ^ 2 ≤ (⟪ψ, op D.Himp ψ⟫_ℂ).re := fun ψ => by
    rw [form_eq b hs hb, norm_sq_eq b, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ _)) (sq_nonneg _)
  have ha : 0 ≤ lam i := by
    have := form_nonneg h.imp_nonneg (b i)
    rwa [hb, re_inner_smul_self, b.orthonormal.1 i, one_pow, mul_one] at this
  have hherm : (D.Himp - (lam i : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, h.imp_nonneg.1.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hop : ∀ ψ, op (D.Himp - (lam i : ℂ) • 1) ψ = op D.Himp ψ - (lam i : ℂ) • ψ := fun ψ => by
    rw [op, map_sub, map_smul, map_one]; rfl
  refine ⟨lam i, ha, ⟨h.Δ_pos, h.Δ_le, h.v_pos, h.gap, h.band, ?_, ?_, h.hyb⟩, b i,
    b.orthonormal.1 i, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
    have h1 := hform (WithLp.toLp 2 x)
    have h2 : 0 ≤ (⟪WithLp.toLp 2 x, op (D.Himp - (lam i : ℂ) • 1) (WithLp.toLp 2 x)⟫_ℂ).re := by
      rw [hop, inner_sub_right, Complex.sub_re, re_inner_smul_self]; linarith
    have h3 : ⟪WithLp.toLp 2 x, op (D.Himp - (lam i : ℂ) • 1) (WithLp.toLp 2 x)⟫_ℂ =
        star x ⬝ᵥ ((D.Himp - (lam i : ℂ) • 1) *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [h3] at h2
    have h4 := hherm.im_star_dotProduct_mulVec_self x
    exact Complex.nonneg_iff.mpr ⟨h2, h4.symm⟩
  · have e : (Λ : ℂ) • (1 : IOp m) - (D.Himp - (lam i : ℂ) • 1) =
        ((Λ : ℂ) • 1 - D.Himp) + (lam i : ℂ) • 1 := by abel
    show ((Λ : ℂ) • (1 : IOp m) - (D.Himp - (lam i : ℂ) • 1)).PosSemidef
    rw [e]
    exact h.imp_le.add (PosSemidef.one.smul (by exact_mod_cast ha))
  · show op (D.Himp - (lam i : ℂ) • 1) (b i) = 0
    rw [hop, hb, sub_self]

lemma corr_shift {a : Type*} [Fintype a] [DecidableEq a] (H A B : Matrix a a ℂ)
    (P : EuclideanSpace ℂ a →L[ℂ] EuclideanSpace ℂ a) (x t : ℝ) :
    corr (H + (x : ℂ) • 1) A B P t = corr H A B P t := by
  rw [corr, corr, op_shift_add, evol_conj_shift]

/-- **Theorem 4 (gapped discrete baths, error bound), for `0 ≤ H_imp ≤ Λ`.** `gapped_discrete`
    without a zero mode of `H_imp`. -/
theorem gapped_discrete_full (h : D.Bounds Δ W Λ v)
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) {K : ℕ}
    (hK : K = ⌈cutoffConst Δ W Λ v * (ellStar v t g δ / Real.log (ellStar v t g δ))⌉₊)
    {l : ℝ} (hl : IsLowest (op (keep K D.Ham)) l)
    {Ph : EuclideanSpace ℂ (Kept m L K) →L[ℂ] EuclideanSpace ℂ (Kept m L K)}
    (hP : IsSpectralBelow (op (keep K D.Ham)) Ph (l + g / 2)) :
    ‖corr D.Ham (imp A) (imp B) P₀ t -
      corr (keep K D.Ham) (keep K (imp A)) (keep K (imp B)) Ph t‖ ≤ δ / 2 := by
  obtain ⟨a, -, h', χ, hχ, hχ0⟩ := exists_lower h
  rw [lower_Ham D a, op_shift_add] at hG
  rw [lower_Ham D a, keep_shift, op_shift_add] at hl hP
  have hP' := hP.shift
  rw [show l + g / 2 - a = l - a + g / 2 by ring] at hP'
  rw [lower_Ham D a, keep_shift, corr_shift, corr_shift]
  exact gapped_discrete h' hχ hχ0 hG.shift hg h0 hA hB t hδ hδ1 hK hl.shift hP'

variable {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}

/-- What the truncated Hamiltonian `T` gives with tails up to `e^{-ℓ}`: its lowest energy `l`, its
    projection onto the energies below `l + g/2`, which spread by at most `7 v e^{-ℓ}`, and the
    correlators. -/
def TruncData (D : DiscreteModel m L)
    (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (g v ℓ : ℝ) (K : ℕ) : Prop :=
  ∃ (l : ℝ) (Ph : Matrix (Kept m L K) (Kept m L K) ℂ), IsLowest (op (keep K (HQ D))) l ∧
    IsSpectralBelow (op (keep K (HQ D))) (op Ph) (l + g / 2) ∧
    (∀ ψ, op Ph ψ = ψ → (⟪ψ, op (keep K (HQ D)) ψ⟫_ℂ).re ≤
      (l + 7 * (v * Real.exp (-ℓ))) * ‖ψ‖ ^ 2) ∧
    ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ,
      ‖corr D.Ham (imp A) (imp B) P₀ t - (keep K (imp A) *
        (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) * (Ph.trace⁻¹ • Ph)) *
          exp ((Complex.I * t) • keep K (HQ D)))).trace‖ ≤
        2 * Real.exp (-ℓ) * (2 + v * |t| + 2 * v / g)

/-- The comparison for a model with a zero mode of `H_imp`. -/
lemma trunc_data_zero (h : D.Bounds Δ W Λ v) {χ : EuclideanSpace ℂ (Finset (Fin m))}
    (hχ : ‖χ‖ = 1) (hχ0 : op D.Himp χ = 0) (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g)
    (h0 : P₀ ≠ 0) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) {K : ℕ} (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    (hsmall : 12 * (v * Real.exp (-ℓ)) ≤ g) : TruncData D P₀ g v ℓ K := by
  set τ := Real.exp (-ℓ) with hτ
  set T := keep K (HQ D) with hTdef
  have hv := h.v_pos
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ4 : τ ≤ 1 / 2 := by
    have : τ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hT : T.IsHermitian := (HQ_herm h).submatrix _
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos h.Δ_pos h.Δ_le hv.le) hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hT g
  have hG' : IsGround (gapped h).H P₀ (e₀ - D.eb) g := by
    rw [gapped_H h] at hG; exact hG.shift
  have eHK : op T = (trunc h K).HK := op_few_HQ h K
  have tl : ∀ {X : IOp m}, ‖X‖ ≤ 1 → ∀ s ψ,
      ‖(cutoff h K).P ((gapped h).U s (op (imp X) (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖ :=
    fun hX s ψ => ground_tail_le h hχ hχ0 hG hg.le hℓ hK hX s ψ
  have tl1 : ∀ s ψ, ‖(cutoff h K).P ((gapped h).U s (P₀ ψ))‖ ≤ τ * ‖P₀ ψ‖ := by
    intro s ψ
    have h1 := tl (X := 1) norm_one_matrix_le s ψ
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rwa [e] at h1
  have hJ : (1 : Matrix (Kept m L K) (Kept m L K) ℂ)ᴴ * 1 = 1 := by simp
  have hTr : Trial (trunc h K) P₀ (ropL (1 : Matrix (Kept m L K) (Kept m L K) ℂ)) (op T) τ 0 0
      (v * τ) := by
    have e1 : ropL (1 : Matrix (Kept m L K) (Kept m L K) ℂ) = 1 := by
      ext ψ y; simp [ropL_apply]
    refine ⟨ropL_iso hJ, fun ψ => ?_, fun ψ => ?_, ?_, ?_⟩
    · have := tl1 0 ψ; rwa [GappedHam.U, evol_zero] at this
    · rw [e1]; simp
    · rw [← eHK, ← op_compress, ← map_sub]; simp
    · show v * τ + _ * 0 + 0 ≤ v * τ; simp
  refine ⟨l, Ph, hl, hP, fun ψ hψ => hTr.spread hG' hg h0 hτ0.le le_rfl (by linarith) hsmall hl
    hP hψ, fun A B hA hB t => ?_⟩
  have hm := GappedHam.Truncation.correlator_compare (T := trunc h K) (M := gapped h) hG' hg h0
    ((norm_op_imp_le A).trans hA) ((norm_op_imp_le B).trans hB) (imp_comm_cutoff h K B) hτ0.le tl1
    (tl hB) hτ4 (show v * τ ≤ g / 8 by linarith) (eHK ▸ hl) (eHK ▸ hP) t
  have e1 : corr D.Ham (imp A) (imp B) P₀ t = tr (P₀ * ((gapped h).U (-t) * op (imp A) *
      (gapped h).U t * op (imp B))) / tr P₀ := by
    rw [corr, gapped_H h, evol_conj_shift]; rfl
  have e2 : (keep K (imp A) * (exp ((-(Complex.I * t)) • T) * (keep K (imp B) *
      (Ph.trace⁻¹ • Ph)) * exp ((Complex.I * t) • T))).trace =
      tr (op Ph * (evol (trunc h K).HK (-t) * (trunc h K).cut (op (imp A)) *
        evol (trunc h K).HK t * (trunc h K).cut (op (imp B)))) / tr (op Ph) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_corr,
      eHK, cut_eq, cut_eq, smul_eq_mul, div_eq_inv_mul, tr_op]
  rw [e1, e2]
  exact hm

/-- **The truncated Hamiltonian for every model with `0 ≤ H_imp ≤ Λ`.** -/
theorem trunc_data (h : D.Bounds Δ W Λ v) (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g)
    (h0 : P₀ ≠ 0) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) {K : ℕ} (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    (hsmall : 12 * (v * Real.exp (-ℓ)) ≤ g) : TruncData D P₀ g v ℓ K := by
  obtain ⟨a, -, h', χ, hχ, hχ0⟩ := exists_lower h
  rw [lower_Ham D a, op_shift_add] at hG
  obtain ⟨l, Ph, hl, hP, hw, hc⟩ := trunc_data_zero h' hχ hχ0 hG.shift hg h0 hℓ hK hsmall
  have eT : keep K (HQ D) = keep K (HQ (lower D a)) + (a : ℂ) • 1 := by
    rw [lower_HQ D a, keep_shift]
  have eT' : op (keep K (HQ (lower D a))) = op (keep K (HQ D)) + ((-a : ℝ) : ℂ) • 1 := by
    rw [← op_shift_add, eT]; congr 1; push_cast; module
  refine ⟨l + a, Ph, ?_, ?_, fun ψ hψ => ?_, fun A B hA hB t => ?_⟩
  · rw [eT'] at hl; simpa using hl.shift
  · rw [eT'] at hP
    have := hP.shift
    rwa [show l + g / 2 - -a = l + a + g / 2 by ring] at this
  · have := hw ψ hψ
    rw [eT, op_shift_add, form_shift]; linarith
  · have := hc A B hA hB t
    rw [trace_corr] at this ⊢
    rwa [lower_Ham D a, corr_shift, eT, op_shift_add, evol_conj_shift]

end ImpurityComplexity.Quench
