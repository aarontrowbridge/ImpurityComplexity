import ImpurityComplexity.DMFTFullRuntimeBath
import ImpurityComplexity.DMFTLoopNodes
import ImpurityComplexity.UniformQuadHolder
import ImpurityComplexity.RidgeFit

/-!
# The error of one fit

One step of the DMFT iteration fits the weights of the modes to computed values `Y` of the next
hybridization function on a grid of pairs of points of the contour. `fit_step`: if the values are
known up to `E`, and some weights reproduce the bath up to `ε`, the fitted modes are within
`L_C² (E + small terms)` of the bath in `L¹(C × C)`, with the factor `1` in front of `E`, and the
weights stay bounded.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology Sectorial Ridge

variable {M : ℕ} {T β : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the fit: the value of the mode `k` at the pair `p j` of points. -/
def gridA (T β : ℝ) (z : Fin M → ℂ) (p : ι → ℝ × ℝ) : Matrix ι (Fin M) ℂ := fun j k =>
  pσ (p j) * (gu β (pU T β (p j)) (z k) * exp (-I * z k * pS T β (p j)))

/-- The weights `(1 + |z_k|)^κ`. -/
def nodeP (κ : ℝ) (z : Fin M → ℂ) (k : Fin M) : ℝ := (1 + ‖z k‖) ^ κ

lemma nodeP_pos (κ : ℝ) (z : Fin M → ℂ) (k : Fin M) : 0 < nodeP κ z k := by
  unfold nodeP; positivity

lemma one_le_nodeP {κ : ℝ} (hκ : 0 ≤ κ) (z : Fin M → ℂ) (k : Fin M) : 1 ≤ nodeP κ z k :=
  Real.one_le_rpow (by linarith [norm_nonneg (z k)]) hκ

lemma gridA_mulVec {z : Fin M → ℂ} {p : ι → ℝ × ℝ} (hp : ∀ j, Later T β (p j)) (w : Fin M → ℂ)
    (j : ι) : (gridA T β z p *ᵥ w) j = modeF T β z w (p j) := by
  rw [modeF_later z w (hp j), mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The nodes lie in the lower half of the sector `|Im z| ≤ |Re z|`. -/
def Low (z : Fin M → ℂ) : Prop := ∀ k, |(z k).im| ≤ |(z k).re| ∧ (z k).im ≤ 0

lemma norm_gridA_le (hβ : 0 ≤ β) {z : Fin M → ℂ} (hz : Low z) (p : ι → ℝ × ℝ) (j : ι) (k : Fin M) :
    ‖gridA T β z p j k‖ ≤ 2 := by
  have h1 := pU_mem_Icc (T := T) hβ (p j)
  rw [gridA, norm_mul, norm_pσ_eq, one_mul]
  exact (adm_kernel h1.1 h1.2 (pS_nonneg T β (p j))).bound _ (hz k).1 (hz k).2

lemma norm_modeF_eq (z w : Fin M → ℂ) (q : ℝ × ℝ) :
    ‖modeF T β z w q‖ = ‖modeJ z w β (pS T β q) (pU T β q)‖ := by
  rw [modeF, norm_mul, norm_pσ_eq, one_mul]
  split_ifs
  · rfl
  · rw [RCLike.norm_conj]

/-- Elements of `L¹(C × C)` with the same kernel are equal. -/
lemma eq_of_ker_ae {Cl : Closed} {Δ Δ' : L1C Cl} (h : ker Cl Δ =ᵐ[cm2 Cl] ker Cl Δ') : Δ = Δ' := by
  have h1 := knorm_ker_sub Cl Δ' Δ
  have h2 : knorm (cm Cl) (ker Cl Δ - ker Cl Δ') = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with q hq
    simp [hq]
  rw [h2] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)

/-- Sums of modes in `L¹(C × C)`, with their norm in terms of `modeJ`. -/
structure ModeClass (hT : 0 < T) (hβ : 0 ≤ β) (z : Fin M → ℂ)
    (Λ : (Fin M → ℂ) → L1C (kel hT hβ)) : Prop where
  ker_eq : ∀ w, ker (kel hT hβ) (Λ w) =ᵐ[cm2 (kel hT hβ)] modeK hT hβ z w
  norm_eq : ∀ w, ‖Λ w‖ = NJ T β (modeJ z w β)

variable {hT : 0 < T} {hβ : 0 ≤ β} {z : Fin M → ℂ} {Λ : (Fin M → ℂ) → L1C (kel hT hβ)}

lemma ModeClass.sub (hΛ : ModeClass hT hβ z Λ) (w w' : Fin M → ℂ) : Λ w' - Λ w = Λ (w' - w) := by
  refine eq_of_ker_ae ?_
  filter_upwards [ker_congr (kel hT hβ) (Lp.coeFn_sub (Λ w') (Λ w)), hΛ.ker_eq w, hΛ.ker_eq w',
    hΛ.ker_eq (w' - w)] with q h1 h2 h3 h4
  have h5 := modeF_add T β z (w' - w) w q
  rw [sub_add_cancel] at h5
  rw [h1, ker_sub, Pi.sub_apply, h2, h3, h4, modeK, modeK, modeK, h5]
  ring

/-- Modes that reproduce the bath, in `L¹(C × C)`. -/
lemma ModeClass.sub_bath (hΛ : ModeClass hT hβ z Λ) {ε : ℝ} {w₀ : Fin M → ℂ} {Γ : ℂ → ℂ}
    (hΓ : Pos Γ) (hi : Integrable fun x : ℝ => Γ x) (h : Reproduces β ε z w₀ Γ) :
    ‖Λ (fun k => (Real.pi : ℂ)⁻¹ * w₀ k) - bathL hT hβ Γ‖ ≤ (2 * T + β) ^ 2 * ε :=
  norm_sub_bathL_le hT hβ hΓ hi (hΛ.ker_eq _) (modeF_sub_densF_le hβ hΓ h)

/-- The bound of a grid for a function that varies by at most `H (|s - s'|^κ + |u - u'|^κ)`. -/
def GridBound (T β h κ : ℝ) (p : ι → ℝ × ℝ) (v : ι → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ → ℂ) (H : ℝ), 0 ≤ H →
    (∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 β, ∀ u' ∈ Set.Icc 0 β,
      ‖f s u - f s' u'‖ ≤ H * (|s - s'| ^ κ + |u - u'| ^ κ)) →
    NJ T β f ≤ (2 * T + β) ^ 2 * (∑ j, v j * ‖f (pS T β (p j)) (pU T β (p j))‖ + 2 * H * h ^ κ)

/-- **The error of one fit.** The grid `p` with weights `v` has the bound `GridBound` with spacing
    `h`; the weights `w₀` reproduce the bath with density `Γ` up to `ε` and have the mass
    `∑ |w₀ k| (1 + |z k|)^κ ≤ C`; the data `Y` are within `E` of the hybridization function of the
    bath on the grid; the weights `W` are within `τ` of the regularized fit to `Y`. Then
    `∑ |W k| (1 + |z k|)^κ ≤ Q = √M ((ε + E)/√μ + C) + τ ∑ (1 + |z k|)^κ`, and the modes with the
    weights `W` are within `L_C² (E + 2 ε + √μ C + 2 M τ + 8 (Q + C) h^κ)` of the bath in
    `L¹(C × C)`. -/
theorem fit_step (hΛ : ModeClass hT hβ z Λ) (hz : Low z) {κ h : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {p : ι → ℝ × ℝ} {v : ι → ℝ} (hp : ∀ j, Later T β (p j)) (hv : ∀ j, 0 ≤ v j)
    (hv1 : ∑ j, v j ≤ 1) (hg : GridBound T β h κ p v) {ε E C mu τ : ℝ} (hε : 0 ≤ ε) (hE : 0 ≤ E)
    (hm : 0 < mu) (hτ : 0 ≤ τ) {w₀ : Fin M → ℂ} {Γ : ℂ → ℂ} (hΓ : Pos Γ)
    (hi : Integrable fun x : ℝ => Γ x) (hr : Reproduces β ε z w₀ Γ)
    (hC : ∑ k, ‖w₀ k‖ * nodeP κ z k ≤ C) {Y : ι → ℂ}
    (hY : ∀ j, ‖Y j - densF T β Γ (p j)‖ ≤ E) {W : Fin M → ℂ}
    (hW : ∀ k, ‖W k - fit (gridA T β z p) v (nodeP κ z) mu Y k‖ ≤ τ) :
    ∑ k, ‖W k‖ * nodeP κ z k ≤
        Real.sqrt M * ((ε + E) / Real.sqrt mu + C) + τ * ∑ k, nodeP κ z k ∧
      ‖Λ W - bathL hT hβ Γ‖ ≤ (2 * T + β) ^ 2 * (E + 2 * ε + Real.sqrt mu * C + 2 * M * τ +
        8 * (Real.sqrt M * ((ε + E) / Real.sqrt mu + C) + τ * ∑ k, nodeP κ z k + C) * h ^ κ) := by
  set A := gridA T β z p with hA
  set P := nodeP κ z with hP
  have hP0 : ∀ k, 0 < P k := nodeP_pos κ z
  set w' := fit A v P mu Y with hw'
  set w : Fin M → ℂ := fun k => (Real.pi : ℂ)⁻¹ * w₀ k with hw
  set Q := Real.sqrt M * ((ε + E) / Real.sqrt mu + C) + τ * ∑ k, P k with hQ
  have hpi : ‖(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hPn : ∀ (x : Fin M → ℂ) k, 0 ≤ P k * ‖x k‖ := fun x k =>
    mul_nonneg (hP0 k).le (norm_nonneg _)
  have hwC : ∑ k, P k * ‖w k‖ ≤ C := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hC
    rw [hw, mul_comm, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hpi) (hP0 k).le
  have hwC2 : Real.sqrt (∑ k, (P k * ‖w k‖) ^ 2) ≤ C := by
    refine le_trans ?_ hwC
    refine (Real.sqrt_le_left (Finset.sum_nonneg fun k _ => hPn w k)).mpr ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hPn w k
  have hdata : ∀ j, ‖(A *ᵥ w) j - Y j‖ ≤ ε + E := fun j => by
    rw [hA, gridA_mulVec hp]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (densF T β Γ (p j)) _).trans ?_
    refine add_le_add (modeF_sub_densF_le hβ hΓ hr (p j)) ?_
    rw [norm_sub_rev]; exact hY j
  obtain ⟨-, b2, -, b4⟩ := fit_bounds (A := A) (v := v) (P := P) hv hv1 hP0 hm (y := Y) (w := w)
    (by linarith) hdata hwC2
  rw [Fintype.card_fin] at b4
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun k _ => hPn w k).trans hwC
  -- the mass of the new weights
  have hmass : ∑ k, ‖W k‖ * P k ≤ Q := by
    have h1 : ∀ k, ‖W k‖ * P k ≤ P k * ‖w' k‖ + τ * P k := fun k => by
      have h2 : ‖W k‖ ≤ ‖w' k‖ + τ := by
        have := norm_le_norm_add_norm_sub' (W k) (w' k)
        linarith [hW k]
      have h3 := mul_le_mul_of_nonneg_right h2 (hP0 k).le
      linarith
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add b4 le_rfl
  refine ⟨hmass, ?_⟩
  have hQ0 : 0 ≤ Q := (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hP0 k).le).trans
    hmass
  -- the difference of the modes
  have hdm : ∑ k, ‖(W - w) k‖ * (1 + ‖z k‖) ^ κ ≤ Q + C := by
    calc _ ≤ ∑ k, (‖W k‖ * P k + P k * ‖w k‖) := Finset.sum_le_sum fun k _ => by
          have h3 := mul_le_mul_of_nonneg_right (norm_sub_le (W k) (w k)) (hP0 k).le
          calc _ ≤ (‖W k‖ + ‖w k‖) * P k := h3
            _ = _ := by ring
      _ ≤ Q + C := by rw [Finset.sum_add_distrib]; exact add_le_add hmass hwC
  have hN := hg (modeJ z (W - w) β) (4 * (Q + C)) (by positivity)
    fun s hs s' hs' u hu u' hu' => modes_holder hκ hκ1 (fun k => (hz k).1) (fun k => (hz k).2) hdm
      hs.1 hs'.1 hu hu'
  have hmean : ∑ j, v j * ‖modeJ z (W - w) β (pS T β (p j)) (pU T β (p j))‖ ≤
      ε + E + Real.sqrt mu * C + 2 * M * τ := by
    have h1 : ∀ j, ‖modeJ z (W - w) β (pS T β (p j)) (pU T β (p j))‖ ≤
        ‖(A *ᵥ w') j - (A *ᵥ w) j‖ + 2 * M * τ := fun j => by
      rw [← norm_modeF_eq, ← gridA_mulVec hp, ← hA]
      have h2 : A *ᵥ (W - w) = (A *ᵥ w' - A *ᵥ w) + A *ᵥ (W - w') := by
        rw [← mulVec_sub, ← mulVec_add]; congr 1; abel
      rw [h2, Pi.add_apply, Pi.sub_apply]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [mulVec, dotProduct]
      calc _ ≤ ∑ _k : Fin M, 2 * τ := norm_sum_le_of_le _ fun k _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_gridA_le hβ hz p j k) (hW k) (norm_nonneg _) zero_le_two
        _ = _ := by simp; ring
    calc _ ≤ ∑ j, v j * (‖(A *ᵥ w') j - (A *ᵥ w) j‖ + 2 * M * τ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hv j)
      _ = ∑ j, v j * ‖(A *ᵥ w') j - (A *ᵥ w) j‖ + (∑ j, v j) * (2 * M * τ) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := add_le_add ((sum_le_rms hv hv1).trans b2)
          (mul_le_of_le_one_left (by positivity) hv1)
  have hd1 : ‖Λ W - Λ w‖ ≤ (2 * T + β) ^ 2 * (ε + E + Real.sqrt mu * C + 2 * M * τ +
      2 * (4 * (Q + C)) * h ^ κ) := by
    rw [hΛ.sub, hΛ.norm_eq]
    exact hN.trans (by gcongr)
  have hd2 := hΛ.sub_bath hΓ hi hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Λ w) _).trans ((add_le_add hd1 hd2).trans_eq ?_)
  ring

end

end ImpurityComplexity.Hyb
