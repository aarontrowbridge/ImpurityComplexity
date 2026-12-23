import ImpurityComplexity.UniformQuadFamily
import ImpurityComplexity.ModesSparseMass
import ImpurityComplexity.ThermalFactor

/-!
# One quadrature for a class of densities

In `quadrature` the rule may depend on the density. Here one rule serves all densities with the
same singular points and constants `(S, σ, C, r, a)`: the nodes and the coefficients are fixed, and
only the values of the density at the nodes change. The proof applies `quadrature_mass` to the joint
density of `UniformQuadFamily`, multiplied by a weight of size `(1 + |ω|)^κ`, so the sum of the
weights with the factors `(1 + |ω|)^κ`, `κ = min(1, a/2)`, is bounded too.
Main results: `quadrature_uniform_mass`, `quadrature_uniform`, `nodes_uniform_mass`,
`nodes_uniform`.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `∑ |w| ‖Γ(ω)‖ (1 + |ω|)^κ`. -/
noncomputable def wmass (κ : ℝ) (Γ : ℂ → E) (l : List (ℂ × ℂ)) : ℝ :=
  (l.map fun p => ‖p.2‖ * ‖Γ p.1‖ * (1 + ‖p.1‖) ^ κ).sum

/-- **Uniform quadrature with bounded weights.** For singular points `S ∋ 0` and constants
    `0 < σ ≤ 1`, `C`, `r, a > 0` there is `K` such that for every `0 < ε < 1/2` one rule with at
    most `K log² (1/ε)` nodes, in the sectors, below the axis and of modulus at most `(1/ε)^K`,
    serves every density of the class and every admissible factor with error `ε`. For every density
    of the class the weighted mass `∑ |w_m| ‖Γ(ω_m)‖ (1 + |ω_m|)^κ`, `κ = min(1, a/2)`, is at
    most `K`. -/
theorem quadrature_uniform_mass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {S : Finset ℝ} {σ r a : ℝ} (C : ℝ) (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ l : List (ℂ × ℂ), (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
        GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) l ∧
        ∀ Γ : ℂ → E, IsSectorial Γ S σ C r a →
          (∀ F, Adm F → Integrable (fun x : ℝ => F x • Γ x) ∧
            ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε) ∧
          wmass (min 1 (a / 2)) Γ l ≤ K := by
  set κ := min 1 (a / 2) with hκdef
  have hκ : 0 ≤ κ := le_min zero_le_one (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκa : κ < a := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C', G⟩ := (joint_sectorial (E := E) (C := C) h0 hσ hσ1 hr ha).weighted hκ hκ1 hκa
  obtain ⟨K, hK, h⟩ := quadrature_mass G
  refine ⟨2 * K, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨l, a1, a2, a3, a4⟩ := h ε hε hε2
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε]; linarith)
  have hKL : 0 ≤ K * Real.log (1 / ε) := by positivity
  have hKL2 : 0 ≤ K * Real.log (1 / ε) ^ 2 := by positivity
  refine ⟨l, a1.trans (by linarith), fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1,
    (a2 p hp).2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩, fun Γ hΓ => ?_⟩
  let i : Dens E S σ C r a := ⟨Γ, hΓ⟩
  let ev : lp (fun _ : Dens E S σ C r a => E) ∞ →L[ℂ] E := lp.evalCLM ℂ (fun _ => E) ∞ i
  have hev : ∀ v, ev v = v i := fun v => rfl
  have hdom : ∀ {z : ℂ}, z ∈ dom S σ → |z.im| ≤ |z.re| := fun hz => (dom_sub h0 hσ hσ1 hz).le
  constructor
  · intro F hF
    obtain ⟨b1, b2⟩ := a4 _ (hF.div_sqWt hκ)
    have e1 : ∀ z ∈ dom S σ, ev ((F z * (sqWt κ z)⁻¹) • sqWt κ z • jointDens E S σ C r a z) =
        F z • Γ z := by
      intro z hz
      rw [smul_smul, inv_mul_cancel_right₀ (sqWt_ne (hdom hz)), map_smul, hev, joint_apply hz]
    have hae : (fun x : ℝ => ev ((F x * (sqWt κ x)⁻¹) • sqWt κ x • jointDens E S σ C r a x))
        =ᵐ[volume] fun x : ℝ => F x • Γ x := by
      have h1 : ∀ᵐ x : ℝ, x ∉ (S : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp (S.finite_toSet.measure_zero volume)
      filter_upwards [h1] with x hx
      refine e1 x ?_
      show |((x : ℝ) : ℂ).im| < σ * dS S ((x : ℝ) : ℂ).re
      rw [ofReal_im, ofReal_re, abs_zero]
      exact mul_pos hσ ((S.finite_toSet.isClosed.notMem_iff_infDist_pos ⟨0, h0⟩).mp hx)
    refine ⟨(ev.integrable_comp b1).congr hae, ?_⟩
    have e2 : ruleSum l (fun z => F z • Γ z) =
        ev (ruleSum l fun z => (F z * (sqWt κ z)⁻¹) • sqWt κ z • jointDens E S σ C r a z) := by
      rw [ruleSum, ruleSum, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      simp only [Function.comp]
      rw [map_smul, e1 _ (a2 p hp).1]
    rw [← integral_congr_ae hae, ev.integral_comp_comm b1, e2, ← map_sub, hev]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i).trans b2
  · have h1 : wmass κ Γ l ≤ 2 * mass (fun z => sqWt κ z • jointDens E S σ C r a z) l := by
      rw [wmass, mass, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun p hp => ?_
      have hz := (a2 p hp).1
      have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (jointDens E S σ C r a p.1) i
      rw [joint_apply hz] at h2
      have h3 := le_norm_sqWt hκ hκ1 (hdom hz)
      rw [norm_smul]
      calc ‖p.2‖ * ‖Γ p.1‖ * (1 + ‖p.1‖) ^ κ
          ≤ ‖p.2‖ * ‖jointDens E S σ C r a p.1‖ * (2 * ‖sqWt κ p.1‖) := by gcongr
        _ = _ := by ring
    linarith

lemma half_le_log_inv {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 / 2 ≤ Real.log (1 / ε) := by
  have h1 : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log two_pos (by
    rw [le_div_iff₀ hε]; linarith)
  linarith [Real.log_two_gt_d9]

/-- **Uniform quadrature.** The rule of `quadrature` can be chosen for all densities with the same
    `(S, σ, C, r, a)` at once: `K` depends only on the class, and the rule only on the class and
    `ε`. The mass is weighted with `(1 + |ω|)^κ`, `κ = min(1, a/2)`. The bound of the mass by `K`
    alone is `quadrature_uniform_mass`. -/
theorem quadrature_uniform (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {S : Finset ℝ} {σ r a : ℝ} (C : ℝ) (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ l : List (ℂ × ℂ), (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
        GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) l ∧
        ∀ Γ : ℂ → E, IsSectorial Γ S σ C r a →
          (∀ F, Adm F → Integrable (fun x : ℝ => F x • Γ x) ∧
            ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε) ∧
          (l.map fun p => ‖p.2‖ * ‖Γ p.1‖ * (1 + ‖p.1‖) ^ min 1 (a / 2)).sum ≤
            K * Real.log (1 / ε) := by
  obtain ⟨K, hK, h⟩ := quadrature_uniform_mass E C h0 hσ hσ1 hr ha
  refine ⟨2 * K, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨l, a1, a2, a3⟩ := h ε hε hε2
  have hL := half_le_log_inv hε hε2
  have hKL : 0 ≤ K * Real.log (1 / ε) := mul_nonneg hK.le (by linarith)
  have hKL2 : 0 ≤ K * Real.log (1 / ε) ^ 2 := by positivity
  refine ⟨l, a1.trans (by linarith), fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1,
    (a2 p hp).2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩, fun Γ hΓ => ⟨(a3 Γ hΓ).1, ?_⟩⟩
  refine ((a3 Γ hΓ).2 : _ ≤ K).trans ?_
  nlinarith

/-! ## Nodes and weights with an index -/

/-- **Uniform nodes with bounded weights.** `nodes_uniform` with the weighted sum of the weights
    bounded by `K` for all `ε`. -/
theorem nodes_uniform_mass {S : Finset ℝ} {σ r a : ℝ} (C : ℝ) (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (M : ℕ) (z : Fin M → ℂ), (M : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
        (∀ k, z k ∈ dom S σ ∧ (z k).im < 0 ∧ ‖z k‖ ≤ Real.exp (K * Real.log (1 / ε))) ∧
        ∀ Γ : ℂ → ℂ, IsSectorial Γ S σ C r a → ∃ w : Fin M → ℂ,
          (∀ β s u : ℝ, 0 ≤ s → u ∈ Set.Icc 0 β →
            Integrable (fun x : ℝ => gu β u x * exp (-I * x * s) * Γ x) ∧
            ‖(∫ x : ℝ, gu β u x * exp (-I * x * s) * Γ x) -
              ∑ k, w k * (gu β u (z k) * exp (-I * z k * s))‖ ≤ ε) ∧
          ∑ k, ‖w k‖ * (1 + ‖z k‖) ^ min 1 (a / 2) ≤ K := by
  obtain ⟨K, hK, h⟩ := quadrature_uniform_mass ℂ C h0 hσ hσ1 hr ha
  refine ⟨K, hK, fun ε hε hε2 => ?_⟩
  obtain ⟨l, a1, a2, a3⟩ := h ε hε hε2
  refine ⟨l.length, fun k => (l.get k).1, a1, fun k => a2 _ (l.get_mem k), fun Γ hΓ => ?_⟩
  obtain ⟨b1, b2⟩ := a3 Γ hΓ
  refine ⟨fun k => (l.get k).2 * Γ (l.get k).1, fun β s u hs hu => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := b1 _ (adm_kernel hu.1 hu.2 hs)
    refine ⟨c1, ?_⟩
    have e : ruleSum l (fun z => (gu β u z * exp (-I * z * s)) • Γ z) =
        ∑ k : Fin l.length, (l.get k).2 * Γ (l.get k).1 *
          (gu β u (l.get k).1 * exp (-I * (l.get k).1 * s)) := by
      conv_lhs => rw [← List.ofFn_get l]
      rw [ruleSum_ofFn]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul]; ring
    rw [← e]; exact c2
  · refine le_trans (le_of_eq ?_) b2
    conv_rhs => rw [← List.ofFn_get l]
    rw [wmass, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, norm_mul]

/-- **Uniform nodes.** For a class of scalar densities, given by singular points `S ∋ 0` and the
    constants `0 < σ ≤ 1`, `C`, `r, a > 0`, there is `K` such that for every `0 < ε < 1/2` there are
    `M ≤ K log² (1/ε)` nodes `z_k` in the sectors, below the axis and of modulus at most `(1/ε)^K`,
    that serve the whole class: every density `Γ` of the class has weights `w_k` with
    `|∫ g_u(x) e^{-ixs} Γ(x) dx - ∑ w_k g_u(z_k) e^{-i z_k s}| ≤ ε` for all `β`, `s ≥ 0` and
    `u ∈ [0, β]`, and `∑ |w_k| (1 + |z_k|)^κ ≤ K log (1/ε)`, `κ = min(1, a/2)`. -/
theorem nodes_uniform {S : Finset ℝ} {σ r a : ℝ} (C : ℝ) (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (M : ℕ) (z : Fin M → ℂ), (M : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
        (∀ k, z k ∈ dom S σ ∧ (z k).im < 0 ∧ ‖z k‖ ≤ Real.exp (K * Real.log (1 / ε))) ∧
        ∀ Γ : ℂ → ℂ, IsSectorial Γ S σ C r a → ∃ w : Fin M → ℂ,
          (∀ β s u : ℝ, 0 ≤ s → u ∈ Set.Icc 0 β →
            Integrable (fun x : ℝ => gu β u x * exp (-I * x * s) * Γ x) ∧
            ‖(∫ x : ℝ, gu β u x * exp (-I * x * s) * Γ x) -
              ∑ k, w k * (gu β u (z k) * exp (-I * z k * s))‖ ≤ ε) ∧
          ∑ k, ‖w k‖ * (1 + ‖z k‖) ^ min 1 (a / 2) ≤ K * Real.log (1 / ε) := by
  obtain ⟨K, hK, h⟩ := nodes_uniform_mass C h0 hσ hσ1 hr ha
  refine ⟨2 * K, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨M, z, a1, a2, a3⟩ := h ε hε hε2
  have hL := half_le_log_inv hε hε2
  have hKL : 0 ≤ K * Real.log (1 / ε) := mul_nonneg hK.le (by linarith)
  have hKL2 : 0 ≤ K * Real.log (1 / ε) ^ 2 := by positivity
  refine ⟨M, z, a1.trans (by linarith), fun k => ⟨(a2 k).1, (a2 k).2.1,
    (a2 k).2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩, fun Γ hΓ => ?_⟩
  obtain ⟨w, b1, b2⟩ := a3 Γ hΓ
  exact ⟨w, b1, b2.trans (by nlinarith)⟩

end ImpurityComplexity.Sectorial
