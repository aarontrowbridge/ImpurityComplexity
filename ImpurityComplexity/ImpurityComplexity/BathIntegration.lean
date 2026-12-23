import Mathlib.Analysis.Calculus.SmoothSeries
import ImpurityComplexity.HybCoupling

/-!
# Bath integration in continuous time

Proves `measurable_dctr`, `hasDerivAt_hyb`, `bath_eom`, and `bath_integration`:
`Ψ(λ) = hyb (H₀ + λ B) ((1 - λ²) K_b) Y` is constant in `λ`, so
`ctr (bathH HS c ε + hybB d c V) Y = hyb (bathH HS c ε) d (bathK ε V) Y`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Joint measurability and coupling derivative of `hyb` -/

lemma measurable_dctr (Cl : Closed) (H₀ B : Matrix n n ℂ) (u : ℝ) (d : Matrix n n ℂ)
    (X : List (Ins n)) (m : ℕ) :
    Measurable fun p : Fin m → ℝ × ℝ => dctr Cl H₀ B u (X ++ pairs d p) := by
  let Ω := (Fin m → ℝ × ℝ) × ℝ
  let T : List ((Ω → ℝ) × Matrix n n ℂ × Bool) :=
    (template d X m).map (fun e => (e.1 ∘ Prod.fst, e.2)) ++ [(Prod.snd, B, false)]
  have hT : ∀ e ∈ T, Measurable e.1 := by
    intro e he
    simp only [T, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨e', he', rfl⟩ | rfl
    · simp only [template, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with ⟨x, -, rfl⟩ | ⟨j, rfl | rfl⟩
      · exact measurable_const
      · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
      · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)
    · exact measurable_snd
  have hctr : Measurable fun ω : Ω =>
      ctr Cl.toContour (Hl H₀ B u) ((X ++ pairs d ω.1) ++ [⟨ω.2, B, false⟩]) := by
    have h := measurable_ctr Cl.toContour (Hl H₀ B u) T hT
    have heq : (fun ω : Ω => ctr Cl.toContour (Hl H₀ B u)
        (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n))) =
        (fun ω : Ω => ctr Cl.toContour (Hl H₀ B u) ((X ++ pairs d ω.1) ++ [⟨ω.2, B, false⟩])) := by
      funext ω
      congr 1
      simp only [T, List.map_append, List.map_map, List.map_cons, List.map_nil]
      congr 1
      exact template_map d X ω.1
    rwa [← heq]
  have hprod : Measurable fun ω : Ω =>
      Cl.dz ω.2 * ctr Cl.toContour (Hl H₀ B u) ((X ++ pairs d ω.1) ++ [⟨ω.2, B, false⟩]) :=
    (Cl.dz_meas.comp measurable_snd).mul hctr
  have hint : Measurable fun p : Fin m → ℝ × ℝ =>
      ∫ τ, Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) ((X ++ pairs d p) ++ [⟨τ, B, false⟩]) ∂cm Cl :=
    hprod.stronglyMeasurable.integral_prod_right'.measurable
  have heq : (fun p : Fin m → ℝ × ℝ => dctr Cl H₀ B u (X ++ pairs d p)) =
      fun p => -I * ∫ τ, Cl.dz τ *
        ctr Cl.toContour (Hl H₀ B u) ((X ++ pairs d p) ++ [⟨τ, B, false⟩]) ∂cm Cl := by
    funext p
    simp only [dctr, intervalIntegral.integral_of_le Cl.hab.le, cm]
  rw [heq]
  exact measurable_const.mul hint

/-- The derivative of the functional in the coupling. -/
def dhyb (Cl : Closed) (H₀ B : Matrix n n ℂ) (u : ℝ) (d : Matrix n n ℂ) (K : ℝ × ℝ → ℂ)
    (X : List (Ins n)) : ℂ :=
  ∑' m, ((m.factorial : ℂ)⁻¹ *
    ∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p) ∂pm (cm Cl) m)

private lemma hasDerivAt_term (Cl : Closed) {H₀ B : Matrix n n ℂ} (hH₀ : H₀.IsHermitian)
    (hB : B.IsHermitian) {d : Matrix n n ℂ} (hd : ‖d‖ ≤ 1) {X : List (Ins n)}
    (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hXt : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K ((cm Cl).prod (cm Cl))) (m : ℕ) (u₀ : ℝ) :
    HasDerivAt (fun u => term Cl.toContour (cm Cl) (Hl H₀ B u) d K X m)
      ((m.factorial : ℂ)⁻¹ *
        ∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u₀ (X ++ pairs d p) ∂pm (cm Cl) m) u₀ := by
  have hcomp : IsCompact (Metric.closedBall u₀ 1) := isCompact_closedBall u₀ 1
  obtain ⟨Zm, hZm⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_zf Cl H₀ B).continuousOn
  have hZm0 : 0 ≤ Zm := by
    have h0 := hZm u₀ (Metric.mem_closedBall_self zero_le_one)
    exact (norm_nonneg _).trans h0
  set C₀ : ℝ := Zm * nrm B * (Cl.M * (Cl.b - Cl.a))
  have hM0 : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ Cl.b - Cl.a := sub_nonneg.mpr Cl.hab.le
    have : 0 ≤ nrm B := (zero_le_one).trans (one_le_nrm B)
    positivity
  have hHl_herm : ∀ u : ℝ, (Hl H₀ B u).IsHermitian := fun u => by
    rw [Hl, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hH₀.eq, hB.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hnorm_ins : ∀ p : Fin m → ℝ × ℝ, ∀ x ∈ X ++ pairs d p, ‖x.op‖ ≤ 1 := by
    intro p x hx
    rcases List.mem_append.mp hx with hxX | hxp
    · exact hX x hxX
    · simp only [pairs, pblock, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
        List.not_mem_nil, or_false] at hxp
      rcases hxp with ⟨_, ⟨j, rfl⟩, rfl | rfl⟩
      · simpa [Matrix.l2_opNorm_conjTranspose] using hd
      · exact hd
  have hF_meas : ∀ᶠ u in nhds u₀, AEStronglyMeasurable
      (fun p : Fin m → ℝ × ℝ => (∏ j, K (p j)) * ctr Cl.toContour (Hl H₀ B u) (X ++ pairs d p))
      (pm (cm Cl) m) :=
    Filter.Eventually.of_forall fun u =>
      (integrable_term Cl.toContour (cm Cl) (hHl_herm u) hd hK hX m).aestronglyMeasurable
  have hF_int : Integrable
      (fun p : Fin m → ℝ × ℝ => (∏ j, K (p j)) * ctr Cl.toContour (Hl H₀ B u₀) (X ++ pairs d p))
      (pm (cm Cl) m) :=
    integrable_term Cl.toContour (cm Cl) (hHl_herm u₀) hd hK hX m
  have hF'_meas : AEStronglyMeasurable
      (fun p : Fin m → ℝ × ℝ => (∏ j, K (p j)) * dctr Cl H₀ B u₀ (X ++ pairs d p))
      (pm (cm Cl) m) :=
    ((Integrable.fintype_prod (f := fun _ q => K q) fun _ => hK).aestronglyMeasurable).mul
      (measurable_dctr Cl H₀ B u₀ d X m).aestronglyMeasurable
  have hbound_int : Integrable (fun p : Fin m → ℝ × ℝ => (∏ j, ‖K (p j)‖) * C₀) (pm (cm Cl) m) :=
    (integrable_prod_norm (cm Cl) hK m).mul_const C₀
  have hbound : ∀ᵐ p ∂pm (cm Cl) m, ∀ u ∈ Metric.ball u₀ 1,
      ‖(∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p)‖ ≤ (∏ j, ‖K (p j)‖) * C₀ := by
    refine Filter.Eventually.of_forall fun p u hu => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have h1 := norm_dctr_le Cl H₀ B hH₀ hB u (hnorm_ins p)
    have hzf : zf Cl H₀ B u ≤ Zm :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hZm u (Metric.ball_subset_closedBall hu))
    have hMb : 0 ≤ nrm B * (Cl.M * (Cl.b - Cl.a)) := by
      have : 0 ≤ Cl.b - Cl.a := sub_nonneg.mpr Cl.hab.le
      have : 0 ≤ nrm B := zero_le_one.trans (one_le_nrm B)
      positivity
    calc ‖dctr Cl H₀ B u (X ++ pairs d p)‖
        ≤ zf Cl H₀ B u * nrm B * (Cl.M * (Cl.b - Cl.a)) := h1
      _ = zf Cl H₀ B u * (nrm B * (Cl.M * (Cl.b - Cl.a))) := by ring
      _ ≤ Zm * (nrm B * (Cl.M * (Cl.b - Cl.a))) := mul_le_mul_of_nonneg_right hzf hMb
      _ = C₀ := by ring
  have hderiv : ∀ᵐ p ∂pm (cm Cl) m, ∀ u ∈ Metric.ball u₀ 1,
      HasDerivAt (fun u => (∏ j, K (p j)) * ctr Cl.toContour (Hl H₀ B u) (X ++ pairs d p))
        ((∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p)) u := by
    filter_upwards [ae_times Cl hXt d m] with p hp u _
    exact (hasDerivAt_ctr Cl H₀ B u (X ++ pairs d p) hp).const_mul (∏ j, K (p j))
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hderiv
  exact hint_deriv.2.const_mul ((m.factorial : ℂ)⁻¹)

theorem hasDerivAt_hyb (Cl : Closed) {H₀ B : Matrix n n ℂ} (hH₀ : H₀.IsHermitian)
    (hB : B.IsHermitian) {d : Matrix n n ℂ} (hd : ‖d‖ ≤ 1) {X : List (Ins n)}
    (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hXt : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K ((cm Cl).prod (cm Cl))) (u₀ : ℝ) :
    HasDerivAt (fun u => hyb Cl.toContour (cm Cl) (Hl H₀ B u) d K X)
      (dhyb Cl H₀ B u₀ d K X) u₀ := by
  have hcomp : IsCompact (Metric.closedBall u₀ 1) := isCompact_closedBall u₀ 1
  obtain ⟨Zm, hZm⟩ := hcomp.exists_bound_of_continuousOn (continuous_zf Cl H₀ B).continuousOn
  have hZm0 : 0 ≤ Zm := (norm_nonneg _).trans (hZm u₀ (Metric.mem_closedBall_self zero_le_one))
  set C₀ : ℝ := Zm * nrm B * (Cl.M * (Cl.b - Cl.a))
  have hHl_herm : ∀ u : ℝ, (Hl H₀ B u).IsHermitian := fun u => by
    rw [Hl, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, hH₀.eq, hB.eq,
      Complex.star_def, Complex.conj_ofReal]
  let f : ℕ → ℝ → ℂ := fun m u => term Cl.toContour (cm Cl) (Hl H₀ B u) d K X m
  let f' : ℕ → ℝ → ℂ := fun m u => (m.factorial : ℂ)⁻¹ *
    ∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p) ∂pm (cm Cl) m
  let bound : ℕ → ℝ := fun m => C₀ * (knorm (cm Cl) K ^ m / m.factorial)
  have hsum_bound : Summable bound := (hasSum_exp (knorm (cm Cl) K)).summable.mul_left C₀
  have hdiff : ∀ m, ∀ u ∈ Metric.ball u₀ 1, HasDerivAt (f m) (f' m u) u := fun m u _ =>
    hasDerivAt_term Cl hH₀ hB hd hX hXt hK m u
  have hle : ∀ m, ∀ u ∈ Metric.ball u₀ 1, ‖f' m u‖ ≤ bound m := by
    intro m u hu
    simp only [f', bound, norm_mul, norm_inv, Complex.norm_natCast]
    have hnorm_ins : ∀ p : Fin m → ℝ × ℝ, ∀ x ∈ X ++ pairs d p, ‖x.op‖ ≤ 1 := by
      intro p x hx
      rcases List.mem_append.mp hx with hxX | hxp
      · exact hX x hxX
      · simp only [pairs, pblock, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
          List.not_mem_nil, or_false] at hxp
        rcases hxp with ⟨_, ⟨j, rfl⟩, rfl | rfl⟩
        · simpa [Matrix.l2_opNorm_conjTranspose] using hd
        · exact hd
    have hzf : zf Cl H₀ B u ≤ Zm :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hZm u (Metric.ball_subset_closedBall hu))
    have hM0 : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
    have hMb : 0 ≤ nrm B * (Cl.M * (Cl.b - Cl.a)) := by
      have : 0 ≤ Cl.b - Cl.a := sub_nonneg.mpr Cl.hab.le
      have : 0 ≤ nrm B := zero_le_one.trans (one_le_nrm B)
      positivity
    have hint_le : ‖∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p) ∂pm (cm Cl) m‖ ≤
        C₀ * knorm (cm Cl) K ^ m := by
      calc ‖∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p) ∂pm (cm Cl) m‖
          ≤ ∫ p, ‖(∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p)‖ ∂pm (cm Cl) m :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p, (∏ j, ‖K (p j)‖) * C₀ ∂pm (cm Cl) m := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_prod_norm (cm Cl) hK m).mul_const C₀) (Filter.Eventually.of_forall fun p => ?_)
            dsimp only
            rw [norm_mul, norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            calc ‖dctr Cl H₀ B u (X ++ pairs d p)‖
                ≤ zf Cl H₀ B u * nrm B * (Cl.M * (Cl.b - Cl.a)) := norm_dctr_le Cl H₀ B hH₀ hB u (hnorm_ins p)
              _ = zf Cl H₀ B u * (nrm B * (Cl.M * (Cl.b - Cl.a))) := by ring
              _ ≤ Zm * (nrm B * (Cl.M * (Cl.b - Cl.a))) := mul_le_mul_of_nonneg_right hzf hMb
              _ = C₀ := by ring
        _ = (∫ p, ∏ j, ‖K (p j)‖ ∂pm (cm Cl) m) * C₀ := integral_mul_const _ _
        _ = knorm (cm Cl) K ^ m * C₀ := by
            rw [pm, integral_fintype_prod_eq_prod (f := fun _ q => ‖K q‖)]
            simp [knorm]
        _ = C₀ * knorm (cm Cl) K ^ m := by ring
    calc ((m.factorial : ℝ)⁻¹) *
          ‖∫ p, (∏ j, K (p j)) * dctr Cl H₀ B u (X ++ pairs d p) ∂pm (cm Cl) m‖
        ≤ ((m.factorial : ℝ)⁻¹) * (C₀ * knorm (cm Cl) K ^ m) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C₀ * (knorm (cm Cl) K ^ m / m.factorial) := by ring
  have hsum0 : Summable (fun m => f m u₀) :=
    summable_term Cl.toContour (cm Cl) (hHl_herm u₀) hd hK hX
  have hres := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (u := bound)
    hsum_bound Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected hdiff hle
    (Metric.mem_ball_self zero_lt_one) hsum0 (Metric.mem_ball_self zero_lt_one)
  exact hres

/-! ### Bath structure and equation of motion -/

/-- The bath: modes `c p` with levels `ε p` coupled to `d` with amplitudes `V p`. -/
structure IsBathOf (HS d : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ) : Prop where
  car : ∀ p q, c p * (c q)ᴴ + (c q)ᴴ * c p = if p = q then 1 else 0
  cc : ∀ p q, c p * c q + c q * c p = 0
  dc : ∀ p, d * c p = -(c p * d)
  dcH : ∀ p, d * (c p)ᴴ = -((c p)ᴴ * d)
  hs : ∀ p, HS * c p = c p * HS
  herm : HS.IsHermitian

/-- The bath Hamiltonian `H_S + Σ ε_p c_p† c_p`. -/
def bathH (HS : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ) (ε : Fin k → ℝ) :
    Matrix n n ℂ :=
  HS + ∑ p, (ε p : ℂ) • ((c p)ᴴ * c p)

/-- The hybridization `Σ_p V_p d† c_p + V̄_p c_p† d`. -/
def hybB (d : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ) (V : Fin k → ℂ) :
    Matrix n n ℂ :=
  ∑ p, (V p • (dᴴ * c p) + (starRingEnd ℂ (V p)) • ((c p)ᴴ * d))

/-- The kernel of the bath on the parameter interval:
    `-ż(σ) ż(σ') Σ_p |V_p|² e^{-iε_p(z(σ) - z(σ'))} (θ(σ' ≤ σ) - n_F(ε_p))`. -/
def bathK (Cl : Closed) {k : ℕ} (ε : Fin k → ℝ) (V : Fin k → ℂ) (q : ℝ × ℝ) : ℂ :=
  -(Cl.dz q.1 * Cl.dz q.2) * ∑ p, ((‖V p‖ ^ 2 : ℝ) : ℂ) *
    exp (-I * ε p * (Cl.z q.1 - Cl.z q.2)) *
    ((if q.2 ≤ q.1 then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ))

lemma bathH_herm {HS d : Matrix n n ℂ} {k : ℕ} {c : Fin k → Matrix n n ℂ}
    (hb : IsBathOf HS d c) (ε : Fin k → ℝ) : (bathH HS c ε).IsHermitian := by
  rw [bathH, Matrix.IsHermitian, conjTranspose_add, hb.herm.eq, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

lemma hybB_herm (d : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ) (V : Fin k → ℂ) :
    (hybB d c V).IsHermitian := by
  rw [hybB, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_conj, add_comm]

lemma ctr_smul_last (C : Contour) (H : Matrix n n ℂ) (M : List (Ins n)) (τ : ℝ) (a : ℂ)
    (A : Matrix n n ℂ) (b : Bool) (hτ : ∀ y ∈ M, y.t ≠ τ) :
    ctr C H (M ++ [⟨τ, a • A, b⟩]) = a * ctr C H (M ++ [⟨τ, A, b⟩]) := by
  rw [ctr_insert C H M ⟨τ, a • A, b⟩ hτ, ctr_insert C H M ⟨τ, A, b⟩ hτ]
  simp only [heis, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma ctr_add_last (C : Contour) (H : Matrix n n ℂ) (M : List (Ins n)) (τ : ℝ)
    (A B : Matrix n n ℂ) (b : Bool) (hτ : ∀ y ∈ M, y.t ≠ τ) :
    ctr C H (M ++ [⟨τ, A + B, b⟩]) =
      ctr C H (M ++ [⟨τ, A, b⟩]) + ctr C H (M ++ [⟨τ, B, b⟩]) := by
  rw [ctr_insert C H M ⟨τ, A + B, b⟩ hτ, ctr_insert C H M ⟨τ, A, b⟩ hτ,
    ctr_insert C H M ⟨τ, B, b⟩ hτ]
  simp only [heis, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

lemma ctr_zero_last (C : Contour) (H : Matrix n n ℂ) (M : List (Ins n)) (τ : ℝ) (b : Bool)
    (hτ : ∀ y ∈ M, y.t ≠ τ) :
    ctr C H (M ++ [⟨τ, 0, b⟩]) = 0 := by
  have := ctr_smul_last C H M τ 0 0 b hτ
  simpa using this

lemma ctr_sum_last {ι : Type*} (C : Contour) (H : Matrix n n ℂ) (M : List (Ins n)) (τ : ℝ)
    (s : Finset ι) (f : ι → Matrix n n ℂ) (b : Bool) (hτ : ∀ y ∈ M, y.t ≠ τ) :
    ctr C H (M ++ [⟨τ, ∑ i ∈ s, f i, b⟩]) = ∑ i ∈ s, ctr C H (M ++ [⟨τ, f i, b⟩]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ctr_zero_last C H M τ b hτ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ctr_add_last C H M τ _ _ b hτ, ih]

private lemma fermiOcc_neg (β ε : ℝ) : fermiOcc β (-ε) = 1 - fermiOcc β ε := by
  unfold fermiOcc
  have h1 : 0 < Real.exp (β * ε) := Real.exp_pos _
  have h2 : Real.exp (β * -ε) = (Real.exp (β * ε))⁻¹ := by
    rw [mul_neg, Real.exp_neg]
  rw [h2]
  have hne1 : 1 + Real.exp (β * ε) ≠ 0 := by linarith
  have hne2 : 1 + (Real.exp (β * ε))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

private lemma bath_comm_c {HS d : Matrix n n ℂ} {k : ℕ} {c : Fin k → Matrix n n ℂ}
    (hb : IsBathOf HS d c) (ε : Fin k → ℝ) (V : Fin k → ℂ) (lam : ℝ) (p : Fin k) :
    Hl (bathH HS c ε) (hybB d c V) lam * c p - c p * Hl (bathH HS c ε) (hybB d c V) lam =
      -(((ε p : ℂ) • c p) + (((lam : ℂ) * starRingEnd ℂ (V p)) • d)) := by
  have hdHc : c p * dᴴ = -(dᴴ * c p) := by
    have h := congrArg conjTranspose (hb.dcH p)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg] at h
    exact h
  have h1 : bathH HS c ε * c p - c p * bathH HS c ε = -((ε p : ℂ) • c p) := by
    rw [bathH, add_mul, mul_add, hb.hs p, add_sub_add_left_eq_sub, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hrew : ∀ q, (ε q : ℂ) • ((c q)ᴴ * c q) * c p - c p * ((ε q : ℂ) • ((c q)ᴴ * c q)) =
        (ε q : ℂ) • ((c q)ᴴ * c q * c p - c p * ((c q)ᴴ * c q)) := fun q => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp_rw [hrew]
    have hterm : ∀ q, (c q)ᴴ * c q * c p - c p * ((c q)ᴴ * c q) =
        if p = q then -(c p) else 0 := fun q => by
      have hcc : c q * c p = -(c p * c q) := eq_neg_of_add_eq_zero_left (hb.cc q p)
      have hcar : c p * (c q)ᴴ + (c q)ᴴ * c p = if p = q then 1 else 0 := hb.car p q
      calc (c q)ᴴ * c q * c p - c p * ((c q)ᴴ * c q)
          = (c q)ᴴ * (c q * c p) - (c p * (c q)ᴴ) * c q := by simp [Matrix.mul_assoc]
        _ = (c q)ᴴ * (-(c p * c q)) - (c p * (c q)ᴴ) * c q := by rw [hcc]
        _ = -((c p * (c q)ᴴ + (c q)ᴴ * c p) * c q) := by noncomm_ring
        _ = -((if p = q then (1 : Matrix n n ℂ) else 0) * c q) := by rw [hcar]
        _ = if p = q then -(c p) else 0 := by split_ifs with h <;> simp_all
    simp only [hterm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg]
  have h2 : hybB d c V * c p - c p * hybB d c V = -((starRingEnd ℂ (V p)) • d) := by
    rw [hybB, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ q, (V q • (dᴴ * c q) + starRingEnd ℂ (V q) • ((c q)ᴴ * d)) * c p -
        c p * (V q • (dᴴ * c q) + starRingEnd ℂ (V q) • ((c q)ᴴ * d)) =
        if p = q then -(starRingEnd ℂ (V p) • d) else 0 := fun q => by
      have hcc : c q * c p = -(c p * c q) := eq_neg_of_add_eq_zero_left (hb.cc q p)
      have hdHc' : c p * dᴴ = -(dᴴ * c p) := hdHc
      have hpart1 : dᴴ * c q * c p - c p * (dᴴ * c q) = 0 := by
        calc dᴴ * c q * c p - c p * (dᴴ * c q)
            = dᴴ * (c q * c p) - (c p * dᴴ) * c q := by simp [Matrix.mul_assoc]
          _ = dᴴ * (-(c p * c q)) - (-(dᴴ * c p)) * c q := by rw [hcc, hdHc']
          _ = 0 := by noncomm_ring
      have hpart2 : (c q)ᴴ * d * c p - c p * ((c q)ᴴ * d) =
          if p = q then -d else 0 := by
        have hcar : c p * (c q)ᴴ + (c q)ᴴ * c p = if p = q then 1 else 0 := hb.car p q
        have hdc : d * c p = -(c p * d) := hb.dc p
        calc (c q)ᴴ * d * c p - c p * ((c q)ᴴ * d)
            = (c q)ᴴ * (d * c p) - (c p * (c q)ᴴ) * d := by simp [Matrix.mul_assoc]
          _ = (c q)ᴴ * (-(c p * d)) - (c p * (c q)ᴴ) * d := by rw [hdc]
          _ = -((c p * (c q)ᴴ + (c q)ᴴ * c p) * d) := by noncomm_ring
          _ = -((if p = q then (1 : Matrix n n ℂ) else 0) * d) := by rw [hcar]
          _ = if p = q then -d else 0 := by split_ifs with h <;> simp_all
      calc (V q • (dᴴ * c q) + starRingEnd ℂ (V q) • ((c q)ᴴ * d)) * c p -
            c p * (V q • (dᴴ * c q) + starRingEnd ℂ (V q) • ((c q)ᴴ * d))
          = V q • (dᴴ * c q * c p - c p * (dᴴ * c q)) +
            starRingEnd ℂ (V q) • ((c q)ᴴ * d * c p - c p * ((c q)ᴴ * d)) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
            abel
        _ = if p = q then -(starRingEnd ℂ (V p) • d) else 0 := by
            rw [hpart1, hpart2, smul_zero, zero_add]
            split_ifs with h
            · subst h; rw [smul_neg]
            · rw [smul_zero]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Hl, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  calc bathH HS c ε * c p + (lam : ℂ) • (hybB d c V * c p) -
        (c p * bathH HS c ε + (lam : ℂ) • (c p * hybB d c V))
      = (bathH HS c ε * c p - c p * bathH HS c ε) +
        (lam : ℂ) • (hybB d c V * c p - c p * hybB d c V) := by
        rw [smul_sub]; abel
    _ = -((ε p : ℂ) • c p) + (lam : ℂ) • (-((starRingEnd ℂ (V p)) • d)) := by rw [h1, h2]
    _ = -((ε p : ℂ) • c p + ((lam : ℂ) * starRingEnd ℂ (V p)) • d) := by
        rw [smul_neg, smul_smul]; abel

private lemma bath_comm_cH {HS d : Matrix n n ℂ} {k : ℕ} {c : Fin k → Matrix n n ℂ}
    (hb : IsBathOf HS d c) (ε : Fin k → ℝ) (V : Fin k → ℂ) (lam : ℝ) (p : Fin k) :
    Hl (bathH HS c ε) (hybB d c V) lam * (c p)ᴴ - (c p)ᴴ * Hl (bathH HS c ε) (hybB d c V) lam =
      -((-ε p : ℝ) • (c p)ᴴ + ((-(lam : ℂ) * V p) • dᴴ)) := by
  have h := congrArg conjTranspose (bath_comm_c hb ε V lam p)
  have hH : (Hl (bathH HS c ε) (hybB d c V) lam)ᴴ = Hl (bathH HS c ε) (hybB d c V) lam := by
    rw [Hl, conjTranspose_add, (bathH_herm hb ε).eq, conjTranspose_smul, (hybB_herm d c V).eq,
      Complex.star_def, Complex.conj_ofReal]
  simp only [conjTranspose_sub, conjTranspose_mul, hH, conjTranspose_neg, conjTranspose_add,
    conjTranspose_smul, Complex.star_def, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply] at h
  have h1 : Hl (bathH HS c ε) (hybB d c V) lam * (c p)ᴴ -
      (c p)ᴴ * Hl (bathH HS c ε) (hybB d c V) lam =
      -((c p)ᴴ * Hl (bathH HS c ε) (hybB d c V) lam -
        Hl (bathH HS c ε) (hybB d c V) lam * (c p)ᴴ) := by abel
  rw [h1, h]
  simp only [neg_mul, neg_smul, neg_add, neg_neg, Complex.coe_smul]

private lemma integrable_bathK_ctr (Cl : Closed) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (d : Matrix n n ℂ) {k : ℕ} (ε : Fin k → ℝ) (V : Fin k → ℂ) (L : List (Ins n)) :
    Integrable (fun q : ℝ × ℝ => bathK Cl ε V q * ctr Cl.toContour H (L ++ pblock d q))
      ((cm Cl).prod (cm Cl)) := by
  have hmeas_ctr : Measurable (fun q : ℝ × ℝ => ctr Cl.toContour H (L ++ pblock d q)) := by
    let T : List ((ℝ × ℝ → ℝ) × Matrix n n ℂ × Bool) :=
      L.map (fun x => (fun _ => x.t, x.op, x.odd)) ++
        [(Prod.fst, dᴴ, true), (Prod.snd, d, true)]
    have hT : ∀ e ∈ T, Measurable e.1 := by
      intro e he
      simp only [T, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, -, rfl⟩ | rfl | rfl
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_snd
    have h := measurable_ctr Cl.toContour H T hT
    have heq : (fun q : ℝ × ℝ => ctr Cl.toContour H
        (T.map fun e => (⟨e.1 q, e.2.1, e.2.2⟩ : Ins n))) =
        (fun q : ℝ × ℝ => ctr Cl.toContour H (L ++ pblock d q)) := by
      funext q; congr 1
      simp only [T, List.map_append, List.map_map, List.map_cons, List.map_nil, pblock]
      congr 1; conv_rhs => rw [← List.map_id L]
      rfl
    rwa [← heq]
  have hmeas_K : Measurable (bathK Cl ε V) := by
    unfold bathK
    refine ((Cl.dz_meas.comp measurable_fst).mul (Cl.dz_meas.comp measurable_snd)).neg.mul ?_
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    refine (measurable_const.mul ?_).mul ?_
    · exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((Cl.cont.measurable.comp measurable_fst).sub
          (Cl.cont.measurable.comp measurable_snd)))
    · refine Measurable.sub ?_ measurable_const
      exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const
  have hcomp : IsCompact (Set.Icc Cl.a Cl.b ×ˢ Set.Icc Cl.a Cl.b) :=
    isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℝ := fun q => ∑ p, ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2
  have hg_cont : Continuous g := by
    have hterm_c : ∀ p : Fin k, Continuous fun q : ℝ × ℝ =>
        ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2 := fun p =>
      (continuous_const.mul (continuous_norm.comp (Complex.continuous_exp.comp
        (continuous_const.mul ((Cl.cont.comp continuous_fst).sub (Cl.cont.comp continuous_snd)))))).mul
        continuous_const
    have haux : ∀ s : Finset (Fin k), Continuous fun q : ℝ × ℝ =>
        ∑ p ∈ s, ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [continuous_const]
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        exact (hterm_c a).add ih
    exact haux Finset.univ
  obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hCg0 : 0 ≤ Cg := by
    have h0 := hCg (Cl.a, Cl.a) ⟨⟨le_rfl, Cl.hab.le⟩, ⟨le_rfl, Cl.hab.le⟩⟩
    exact (norm_nonneg _).trans h0
  let Cctr : ℝ := (heat H Cl.β).trace.re *
    ((L.map (fun x => nrm x.op)).prod * (nrm dᴴ * nrm d))
  have hbound : ∀ᵐ q ∂((cm Cl).prod (cm Cl)),
      ‖bathK Cl ε V q * ctr Cl.toContour H (L ++ pblock d q)‖ ≤ Cl.M * Cl.M * Cg * Cctr := by
    have hmem : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q ∈ Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b := by
      rw [cm, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with q hq
    have hq_icc : q ∈ Set.Icc Cl.a Cl.b ×ˢ Set.Icc Cl.a Cl.b :=
      ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩
    have hK_le : ‖bathK Cl ε V q‖ ≤ Cl.M * Cl.M * Cg := by
      unfold bathK
      rw [norm_mul, norm_neg, norm_mul]
      have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
      have hdz : ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ ≤ Cl.M * Cl.M :=
        mul_le_mul (Cl.dz_le q.1) (Cl.dz_le q.2) (norm_nonneg _) hM
      have hsum_le : ‖∑ p, ((‖V p‖ ^ 2 : ℝ) : ℂ) * exp (-I * ε p * (Cl.z q.1 - Cl.z q.2)) *
          ((if q.2 ≤ q.1 then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ))‖ ≤ Cg := by
        refine (norm_sum_le _ _).trans ?_
        have hstep : ∑ p, ‖((‖V p‖ ^ 2 : ℝ) : ℂ) * exp (-I * ε p * (Cl.z q.1 - Cl.z q.2)) *
            ((if q.2 ≤ q.1 then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ))‖ ≤ g q := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hf0 : 0 ≤ fermiOcc Cl.β (ε p) := by unfold fermiOcc; positivity
          have hf1 : fermiOcc Cl.β (ε p) ≤ 1 := by
            unfold fermiOcc
            rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (Cl.β * ε p)]
          calc ‖(if q.2 ≤ q.1 then (1 : ℂ) else 0) - (fermiOcc Cl.β (ε p) : ℂ)‖
              ≤ ‖(if q.2 ≤ q.1 then (1 : ℂ) else 0)‖ + ‖(fermiOcc Cl.β (ε p) : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                have hite : ‖(if q.2 ≤ q.1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
                have hfn : ‖(fermiOcc Cl.β (ε p) : ℂ)‖ ≤ 1 := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hf0]; exact hf1
                linarith
            _ = 2 := by norm_num
        exact hstep.trans (by
          have h := hCg q hq_icc
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => by positivity)] at h
          exact h)
      exact mul_le_mul hdz hsum_le (norm_nonneg _) (mul_nonneg hM hM)
    have hctr_le : ‖ctr Cl.toContour H (L ++ pblock d q)‖ ≤ Cctr := by
      have h1 := norm_ctr_le' Cl.toContour hH (L ++ pblock d q)
      refine h1.trans_eq ?_
      simp only [Cctr, pblock, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
    have hCctr0 : 0 ≤ Cctr := (norm_nonneg _).trans hctr_le
    rw [norm_mul]
    exact mul_le_mul hK_le hctr_le (norm_nonneg _) (by
      have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0); positivity)
  exact Integrable.mono' (integrable_const _) (hmeas_K.mul hmeas_ctr).aestronglyMeasurable hbound

private lemma alg_part1 (dzτ dzσ Vp Vpc e f c : ℂ) (lam nV2 : ℝ)
    (hVp : Vp * Vpc = (nV2 : ℂ)) :
    -I * (dzτ * (Vp * (-I * dzσ * e * f * (↑lam * Vpc * c)))) =
      ↑lam * (-(dzτ * dzσ) * ↑nV2 * e * f * c) := by
  calc -I * (dzτ * (Vp * (-I * dzσ * e * f * (↑lam * Vpc * c))))
      = ↑lam * ((I * I) * (dzτ * dzσ) * (Vp * Vpc) * e * f * c) := by ring
    _ = ↑lam * (-(dzτ * dzσ) * ↑nV2 * e * f * c) := by rw [Complex.I_mul_I, hVp]; ring

private lemma alg_part2 (dzτ dzσ Vp Vpc e f c : ℂ) (lam nV2 : ℝ)
    (hVp : Vpc * Vp = (nV2 : ℂ)) :
    -I * (dzτ * (Vpc * (-I * dzσ * e * -f * ((-↑lam * Vp) * c)))) =
      ↑lam * (-(dzσ * dzτ) * ↑nV2 * e * f * c) := by
  calc -I * (dzτ * (Vpc * (-I * dzσ * e * -f * ((-↑lam * Vp) * c))))
      = ↑lam * ((I * I) * (dzσ * dzτ) * (Vpc * Vp) * e * f * c) := by ring
    _ = ↑lam * (-(dzσ * dzτ) * ↑nV2 * e * f * c) := by rw [Complex.I_mul_I, hVp]; ring

private lemma integrable_bathK_term_left (Cl : Closed) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (d : Matrix n n ℂ) (ε : ℝ) (V : ℂ) (L : List (Ins n)) (τ : ℝ) :
    Integrable (fun σ => -(Cl.dz τ * Cl.dz σ) * ((‖V‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε * (Cl.z τ - Cl.z σ)) *
        ((if σ ≤ τ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
        ctr Cl.toContour H (L ++ pblock d (τ, σ))) (cm Cl) := by
  have hmeas_c : Measurable fun σ => ctr Cl.toContour H (L ++ pblock d (τ, σ)) := by
    let T : List ((ℝ → ℝ) × Matrix n n ℂ × Bool) :=
      L.map (fun x => (fun _ => x.t, x.op, x.odd)) ++
        [(fun _ => τ, dᴴ, true), (id, d, true)]
    have hT : ∀ e ∈ T, Measurable e.1 := by
      intro e he
      simp only [T, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, -, rfl⟩ | rfl | rfl
      · exact measurable_const
      · exact measurable_const
      · exact measurable_id
    have h := measurable_ctr Cl.toContour H T hT
    have heq : (fun σ => ctr Cl.toContour H (T.map fun e => (⟨e.1 σ, e.2.1, e.2.2⟩ : Ins n))) =
        (fun σ => ctr Cl.toContour H (L ++ pblock d (τ, σ))) := by
      funext σ; congr 1
      simp only [T, List.map_append, List.map_map, List.map_cons, List.map_nil, pblock]
      congr 1; conv_rhs => rw [← List.map_id L]
      rfl
    rwa [← heq]
  have hmeas : Measurable fun σ => -(Cl.dz τ * Cl.dz σ) * ((‖V‖ ^ 2 : ℝ) : ℂ) *
      exp (-I * ε * (Cl.z τ - Cl.z σ)) *
      ((if σ ≤ τ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
      ctr Cl.toContour H (L ++ pblock d (τ, σ)) := by
    refine (((((measurable_const.mul Cl.dz_meas).neg.mul measurable_const).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub Cl.cont.measurable)))).mul
      ((Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const).sub measurable_const)).mul hmeas_c)
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub Cl.cont)))).continuousOn
  have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe Cl.a ⟨le_rfl, Cl.hab.le⟩)
  let Cctr : ℝ := (heat H Cl.β).trace.re * ((L.map (fun x => nrm x.op)).prod * (nrm dᴴ * nrm d))
  refine Integrable.mono' (integrable_const (Cl.M * Cl.M * ‖V‖ ^ 2 * Ce * 2 * Cctr))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
  have hσ_icc : σ ∈ Set.Icc Cl.a Cl.b := Set.Ioc_subset_Icc_self hσ
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  have h1 : ‖-(Cl.dz τ * Cl.dz σ)‖ ≤ Cl.M * Cl.M := by
    rw [norm_neg, norm_mul]; exact mul_le_mul (Cl.dz_le τ) (Cl.dz_le σ) (norm_nonneg _) hM
  have h2 : ‖exp (-I * ε * (Cl.z τ - Cl.z σ))‖ ≤ Ce := by
    have h := hCe σ hσ_icc
    dsimp only [Function.comp_apply] at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have h3 : ‖(if σ ≤ τ then (1 : ℂ) else 0) - (fermiOcc Cl.β ε : ℂ)‖ ≤ 2 := by
    have hf0 : 0 ≤ fermiOcc Cl.β ε := by unfold fermiOcc; positivity
    have hf1 : fermiOcc Cl.β ε ≤ 1 := by
      unfold fermiOcc; rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (Cl.β * ε)]
    have hite : ‖(if σ ≤ τ then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hfn : ‖(fermiOcc Cl.β ε : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hf0]; exact hf1
    linarith [norm_sub_le (if σ ≤ τ then (1 : ℂ) else 0) (fermiOcc Cl.β ε : ℂ)]
  have h4 : ‖ctr Cl.toContour H (L ++ pblock d (τ, σ))‖ ≤ Cctr := by
    refine (norm_ctr_le' Cl.toContour hH (L ++ pblock d (τ, σ))).trans_eq ?_
    simp only [Cctr, pblock, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hmul1 : ‖-(Cl.dz τ * Cl.dz σ)‖ * ‖V‖ ^ 2 * ‖exp (-I * ↑ε * (Cl.z τ - Cl.z σ))‖ *
      ‖(if σ ≤ τ then (1 : ℂ) else 0) - ↑(fermiOcc Cl.β ε)‖ ≤
      Cl.M * Cl.M * ‖V‖ ^ 2 * Ce * 2 := by
    gcongr
  exact mul_le_mul hmul1 h4 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM hM) (sq_nonneg _)) hCe0) (by norm_num))

private lemma integrable_bathK_term_right (Cl : Closed) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (d : Matrix n n ℂ) (ε : ℝ) (V : ℂ) (L : List (Ins n)) (τ : ℝ) :
    Integrable (fun σ => -(Cl.dz σ * Cl.dz τ) * ((‖V‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε * (Cl.z σ - Cl.z τ)) *
        ((if τ ≤ σ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
        ctr Cl.toContour H (L ++ pblock d (σ, τ))) (cm Cl) := by
  have hmeas_c : Measurable fun σ => ctr Cl.toContour H (L ++ pblock d (σ, τ)) := by
    let T : List ((ℝ → ℝ) × Matrix n n ℂ × Bool) :=
      L.map (fun x => (fun _ => x.t, x.op, x.odd)) ++
        [(id, dᴴ, true), (fun _ => τ, d, true)]
    have hT : ∀ e ∈ T, Measurable e.1 := by
      intro e he
      simp only [T, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, -, rfl⟩ | rfl | rfl
      · exact measurable_const
      · exact measurable_id
      · exact measurable_const
    have h := measurable_ctr Cl.toContour H T hT
    have heq : (fun σ => ctr Cl.toContour H (T.map fun e => (⟨e.1 σ, e.2.1, e.2.2⟩ : Ins n))) =
        (fun σ => ctr Cl.toContour H (L ++ pblock d (σ, τ))) := by
      funext σ; congr 1
      simp only [T, List.map_append, List.map_map, List.map_cons, List.map_nil, pblock]
      congr 1; conv_rhs => rw [← List.map_id L]
      rfl
    rwa [← heq]
  have hmeas : Measurable fun σ => -(Cl.dz σ * Cl.dz τ) * ((‖V‖ ^ 2 : ℝ) : ℂ) *
      exp (-I * ε * (Cl.z σ - Cl.z τ)) *
      ((if τ ≤ σ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
      ctr Cl.toContour H (L ++ pblock d (σ, τ)) := by
    refine (((((Cl.dz_meas.mul measurable_const).neg.mul measurable_const).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Cl.cont.measurable.sub measurable_const)))).mul
      ((Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const).sub measurable_const)).mul hmeas_c)
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp (Complex.continuous_exp.comp
      (continuous_const.mul (Cl.cont.sub continuous_const)))).continuousOn
  have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe Cl.a ⟨le_rfl, Cl.hab.le⟩)
  let Cctr : ℝ := (heat H Cl.β).trace.re * ((L.map (fun x => nrm x.op)).prod * (nrm dᴴ * nrm d))
  refine Integrable.mono' (integrable_const (Cl.M * Cl.M * ‖V‖ ^ 2 * Ce * 2 * Cctr))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
  have hσ_icc : σ ∈ Set.Icc Cl.a Cl.b := Set.Ioc_subset_Icc_self hσ
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  have h1 : ‖-(Cl.dz σ * Cl.dz τ)‖ ≤ Cl.M * Cl.M := by
    rw [norm_neg, norm_mul]; exact mul_le_mul (Cl.dz_le σ) (Cl.dz_le τ) (norm_nonneg _) hM
  have h2 : ‖exp (-I * ε * (Cl.z σ - Cl.z τ))‖ ≤ Ce := by
    have h := hCe σ hσ_icc
    dsimp only [Function.comp_apply] at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have h3 : ‖(if τ ≤ σ then (1 : ℂ) else 0) - (fermiOcc Cl.β ε : ℂ)‖ ≤ 2 := by
    have hf0 : 0 ≤ fermiOcc Cl.β ε := by unfold fermiOcc; positivity
    have hf1 : fermiOcc Cl.β ε ≤ 1 := by
      unfold fermiOcc; rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (Cl.β * ε)]
    have hite : ‖(if τ ≤ σ then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hfn : ‖(fermiOcc Cl.β ε : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hf0]; exact hf1
    linarith [norm_sub_le (if τ ≤ σ then (1 : ℂ) else 0) (fermiOcc Cl.β ε : ℂ)]
  have h4 : ‖ctr Cl.toContour H (L ++ pblock d (σ, τ))‖ ≤ Cctr := by
    refine (norm_ctr_le' Cl.toContour hH (L ++ pblock d (σ, τ))).trans_eq ?_
    simp only [Cctr, pblock, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hmul1 : ‖-(Cl.dz σ * Cl.dz τ)‖ * ‖V‖ ^ 2 * ‖exp (-I * ↑ε * (Cl.z σ - Cl.z τ))‖ *
      ‖(if τ ≤ σ then (1 : ℂ) else 0) - ↑(fermiOcc Cl.β ε)‖ ≤
      Cl.M * Cl.M * ‖V‖ ^ 2 * Ce * 2 := by
    gcongr
  exact mul_le_mul hmul1 h4 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM hM) (sq_nonneg _)) hCe0) (by norm_num))

private lemma bath_eom_part2 (Cl : Closed) (H d : Matrix n n ℂ) (ε : ℝ) (V : ℂ) (lam : ℝ)
    (L : List (Ins n)) (τ : ℝ) (hτ : ∀ y ∈ L, y.t ≠ τ)
    (hae_σ : ∀ᵐ σ ∂cm Cl, (∀ y ∈ L, y.t ≠ σ) ∧ σ ≠ τ) :
    -I * (Cl.dz τ * (starRingEnd ℂ V * ∫ σ, -I * Cl.dz σ *
        exp (-I * (-ε : ℝ) * (Cl.z τ - Cl.z σ)) *
        ((if σ < τ then 1 else 0 : ℂ) - (fermiOcc Cl.β (-ε) : ℂ)) *
        ctr Cl.toContour H (L ++ [⟨τ, -d, true⟩] ++ [⟨σ, (-(lam : ℂ) * V) • dᴴ, true⟩])
        ∂cm Cl)) =
      lam * ∫ σ, -(Cl.dz σ * Cl.dz τ) * ((‖V‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε * (Cl.z σ - Cl.z τ)) *
        ((if τ ≤ σ then 1 else 0 : ℂ) - (fermiOcc Cl.β ε : ℂ)) *
        ctr Cl.toContour H (L ++ pblock d (σ, τ)) ∂cm Cl := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_σ] with σ ⟨hσL, hστ⟩
  have hnot1 : ∀ y ∈ L ++ [⟨τ, -d, true⟩], y.t ≠ σ := by
    intro y hy
    rcases List.mem_append.mp hy with hyL | hyτ
    · exact hσL y hyL
    · rw [List.mem_singleton.mp hyτ]; exact hστ.symm
  have hnot2 : ∀ y ∈ L ++ [⟨σ, dᴴ, true⟩], y.t ≠ τ := by
    intro y hy
    rcases List.mem_append.mp hy with hyL | hyσ
    · exact hτ y hyL
    · rw [List.mem_singleton.mp hyσ]; exact hστ
  have hsm := ctr_smul_last Cl.toContour H (L ++ [(⟨τ, -d, true⟩ : Ins n)]) σ (-(lam : ℂ) * V) dᴴ true hnot1
  rw [hsm]
  have hswap : ctr Cl.toContour H (L ++ [⟨τ, -d, true⟩] ++ [⟨σ, dᴴ, true⟩]) =
      ctr Cl.toContour H (L ++ pblock d (σ, τ)) := by
    have hne : (⟨τ, -d, true⟩ : Ins n) ≠ ⟨σ, dᴴ, true⟩ := fun h =>
      hστ (congrArg Ins.t h).symm
    have hs1 : ctr Cl.toContour H (L ++ ⟨τ, -d, true⟩ :: ⟨σ, dᴴ, true⟩ :: []) =
        -ctr Cl.toContour H (L ++ ⟨σ, dᴴ, true⟩ :: ⟨τ, -d, true⟩ :: []) :=
      ctr_swap Cl.toContour H L [] hne rfl rfl
    have hs2 : ctr Cl.toContour H (L ++ [⟨σ, dᴴ, true⟩] ++ [⟨τ, (-1 : ℂ) • d, true⟩]) =
        (-1 : ℂ) * ctr Cl.toContour H (L ++ [⟨σ, dᴴ, true⟩] ++ [⟨τ, d, true⟩]) :=
      ctr_smul_last Cl.toContour H (L ++ [(⟨σ, dᴴ, true⟩ : Ins n)]) τ (-1) d true hnot2
    have hl1 : L ++ [⟨τ, -d, true⟩] ++ [⟨σ, dᴴ, true⟩] =
        L ++ ⟨τ, -d, true⟩ :: ⟨σ, dᴴ, true⟩ :: [] := by simp
    have hl2 : L ++ ⟨σ, dᴴ, true⟩ :: ⟨τ, -d, true⟩ :: [] =
        L ++ [⟨σ, dᴴ, true⟩] ++ [⟨τ, (-1 : ℂ) • d, true⟩] := by simp
    have hl3 : L ++ [⟨σ, dᴴ, true⟩] ++ [⟨τ, d, true⟩] = L ++ pblock d (σ, τ) := by
      simp [pblock]
    rw [hl1, hs1, hl2, hs2, hl3]; ring
  rw [hswap, fermiOcc_neg]
  have hstep : (if σ < τ then (1 : ℂ) else 0) - ((1 - fermiOcc Cl.β ε : ℝ) : ℂ) =
      -((if τ ≤ σ then (1 : ℂ) else 0) - (fermiOcc Cl.β ε : ℂ)) := by
    push_cast
    by_cases hle : τ ≤ σ
    · have hlt : ¬(σ < τ) := not_lt.mpr hle
      simp [hle, hlt]
    · have hlt : σ < τ := lt_of_not_ge hle
      simp [hle, hlt]
  have hexp : -I * ((-ε : ℝ) : ℂ) * (Cl.z τ - Cl.z σ) =
      -I * (ε : ℂ) * (Cl.z σ - Cl.z τ) := by push_cast; ring
  have hVp : starRingEnd ℂ V * V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hstep, hexp]
  exact alg_part2 (Cl.dz τ) (Cl.dz σ) V (starRingEnd ℂ V)
    (exp (-I * ↑ε * (Cl.z σ - Cl.z τ)))
    ((if τ ≤ σ then 1 else 0) - ↑(fermiOcc Cl.β ε))
    (ctr Cl.toContour H (L ++ pblock d (σ, τ))) lam (‖V‖ ^ 2) hVp

private lemma bath_eom_term (Cl : Closed) (HS d : Matrix n n ℂ) {k : ℕ}
    (c : Fin k → Matrix n n ℂ) (ε : Fin k → ℝ) (V : Fin k → ℂ) (hb : IsBathOf HS d c)
    (lam : ℝ) (L : List (Ins n)) (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) (hpar : Even (nodd L))
    (hgr : ∀ y ∈ L, ∀ p, c p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c p) ∧
      (c p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c p)ᴴ))
    (τ : ℝ) (hτ : ∀ y ∈ L, y.t ≠ τ) (hτ_icc : τ ∈ Set.Icc Cl.a Cl.b) (p : Fin k) :
    -I * (Cl.dz τ * ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam)
      (L ++ [⟨τ, V p • (dᴴ * c p) + (starRingEnd ℂ (V p)) • ((c p)ᴴ * d), false⟩])) =
      lam * (∫ σ, -(Cl.dz τ * Cl.dz σ) * ((‖V p‖ ^ 2 : ℝ) : ℂ) *
          exp (-I * ε p * (Cl.z τ - Cl.z σ)) *
          ((if σ ≤ τ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
          ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d (τ, σ)) ∂cm Cl +
        ∫ σ, -(Cl.dz σ * Cl.dz τ) * ((‖V p‖ ^ 2 : ℝ) : ℂ) *
          exp (-I * ε p * (Cl.z σ - Cl.z τ)) *
          ((if τ ≤ σ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
          ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d (σ, τ)) ∂cm Cl) := by
  set H := Hl (bathH HS c ε) (hybB d c V) lam
  rw [ctr_add_last Cl.toContour H L τ _ _ false hτ,
    ctr_smul_last Cl.toContour H L τ (V p) (dᴴ * c p) false hτ,
    ctr_smul_last Cl.toContour H L τ (starRingEnd ℂ (V p)) ((c p)ᴴ * d) false hτ]
  have hdHc : c p * dᴴ = -(dᴴ * c p) := by
    have h := congrArg conjTranspose (hb.dcH p)
    simpa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg] using h
  have h1_eom := eom Cl H (c p) dᴴ (((lam : ℂ) * starRingEnd ℂ (V p)) • d) (ε p)
    (bath_comm_c hb ε V lam p) L hL hτ_icc hτ (fun y hy => (hgr y hy p).1) hdHc hpar
  have hcd_eq : (c p)ᴴ * d = (-d) * (c p)ᴴ := by
    have h := hb.dcH p
    have h' := congrArg Neg.neg h
    simpa [neg_mul] using h'.symm
  have hcH_negd : (c p)ᴴ * (-d) = -((-d) * (c p)ᴴ) := by
    rw [mul_neg, neg_mul, hb.dcH p, neg_neg]
  have h2_eom := eom Cl H (c p)ᴴ (-d) ((-(lam : ℂ) * V p) • dᴴ) (-ε p)
    (bath_comm_cH hb ε V lam p) L hL hτ_icc hτ (fun y hy => (hgr y hy p).2) hcH_negd hpar
  rw [hcd_eq, h1_eom, h2_eom, intervalIntegral.integral_of_le Cl.hab.le,
    intervalIntegral.integral_of_le Cl.hab.le]
  have hae_σ : ∀ᵐ σ ∂cm Cl, (∀ y ∈ L, y.t ≠ σ) ∧ σ ≠ τ := by
    have h1 : ∀ᵐ σ ∂cm Cl, ∀ y ∈ L, y.t ≠ σ := ae_restrict_of_ae (ae_not_time L)
    have h2 : ∀ᵐ σ ∂cm Cl, σ ≠ τ := by
      have : (volume : Measure ℝ) {τ} = 0 := Real.volume_singleton
      exact ae_restrict_of_ae (by rw [ae_iff]; simp [this])
    filter_upwards [h1, h2] with σ hσ1 hσ2
    exact ⟨hσ1, hσ2⟩
  have hpart1 : -I * (Cl.dz τ * (V p * ∫ σ, -I * Cl.dz σ * exp (-I * ε p * (Cl.z τ - Cl.z σ)) *
      ((if σ < τ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
      ctr Cl.toContour H (L ++ [⟨τ, dᴴ, true⟩] ++ [⟨σ, ((lam : ℂ) * starRingEnd ℂ (V p)) • d, true⟩])
      ∂cm Cl)) =
      lam * ∫ σ, -(Cl.dz τ * Cl.dz σ) * ((‖V p‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε p * (Cl.z τ - Cl.z σ)) *
        ((if σ ≤ τ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
        ctr Cl.toContour H (L ++ pblock d (τ, σ)) ∂cm Cl := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_σ] with σ ⟨hσL, hστ⟩
    have hnot : ∀ y ∈ L ++ [⟨τ, dᴴ, true⟩], y.t ≠ σ := by
      intro y hy
      rcases List.mem_append.mp hy with hyL | hyτ
      · exact hσL y hyL
      · rw [List.mem_singleton.mp hyτ]; exact hστ.symm
    have hsm := ctr_smul_last Cl.toContour H (L ++ [(⟨τ, dᴴ, true⟩ : Ins n)]) σ ((lam : ℂ) * starRingEnd ℂ (V p)) d true hnot
    rw [hsm]
    have hlt_le : (if σ < τ then (1 : ℂ) else 0) = if σ ≤ τ then 1 else 0 := by
      by_cases hle : σ ≤ τ
      · have hlt : σ < τ := lt_of_le_of_ne hle hστ
        simp [hle, hlt]
      · have hlt : ¬(σ < τ) := fun h => hle h.le
        simp [hle, hlt]
    have hVp : V p * starRingEnd ℂ (V p) = ((‖V p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpblk : L ++ [⟨τ, dᴴ, true⟩] ++ [⟨σ, d, true⟩] = L ++ pblock d (τ, σ) := by
      simp [pblock]
    rw [hlt_le, hpblk]
    exact alg_part1 (Cl.dz τ) (Cl.dz σ) (V p) (starRingEnd ℂ (V p))
      (exp (-I * ↑(ε p) * (Cl.z τ - Cl.z σ)))
      ((if σ ≤ τ then 1 else 0) - ↑(fermiOcc Cl.β (ε p)))
      (ctr Cl.toContour H (L ++ pblock d (τ, σ))) lam (‖V p‖ ^ 2) hVp
  have hpart2 := bath_eom_part2 Cl H d (ε p) (V p) lam L τ hτ hae_σ
  rw [mul_add, mul_add, hpart1, hpart2, ← mul_add]

theorem bath_eom (Cl : Closed) (HS d : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ)
    (ε : Fin k → ℝ) (V : Fin k → ℂ) (hb : IsBathOf HS d c) (lam : ℝ) (L : List (Ins n))
    (hL : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) (hpar : Even (nodd L))
    (hgr : ∀ y ∈ L, ∀ p, c p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c p) ∧
      (c p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c p)ᴴ)) :
    dctr Cl (bathH HS c ε) (hybB d c V) lam L =
      2 * lam * ∫ q, bathK Cl ε V q *
        ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d q)
          ∂(cm Cl).prod (cm Cl) := by
  have hH : (Hl (bathH HS c ε) (hybB d c V) lam).IsHermitian := by
    rw [Hl, Matrix.IsHermitian, conjTranspose_add, (bathH_herm hb ε).eq, conjTranspose_smul,
      (hybB_herm d c V).eq, Complex.star_def, Complex.conj_ofReal]
  let f : ℝ × ℝ → ℂ := fun q => bathK Cl ε V q *
    ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d q)
  have hf_int : Integrable f ((cm Cl).prod (cm Cl)) :=
    integrable_bathK_ctr Cl _ hH d ε V L
  have hI1 : ∫ τ, (∫ σ, f (τ, σ) ∂cm Cl) ∂cm Cl = ∫ q, f q ∂((cm Cl).prod (cm Cl)) :=
    (integral_prod f hf_int).symm
  have hI2 : ∫ τ, (∫ σ, f (σ, τ) ∂cm Cl) ∂cm Cl = ∫ q, f q ∂((cm Cl).prod (cm Cl)) := by
    rw [← integral_prod_symm f hf_int]
  have hsum_int : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ → ℂ),
      (∀ i ∈ s, Integrable (g i) (cm Cl)) →
      (∑ i ∈ s, ∫ σ, g i σ ∂cm Cl = ∫ σ, ∑ i ∈ s, g i σ ∂cm Cl) ∧
        Integrable (fun σ => ∑ i ∈ s, g i σ) (cm Cl) := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty => exact ⟨by simp, integrable_zero _ _ _⟩
    | cons a s ha ih =>
      obtain ⟨ih_eq, ih_int⟩ := ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))
      have ha_int := hg a (Finset.mem_cons_self _ _)
      refine ⟨?_, by simp_rw [Finset.sum_cons]; exact ha_int.add ih_int⟩
      simp only [Finset.sum_cons]
      rw [ih_eq, ← integral_add ha_int ih_int]
  have htau : ∀ᵐ τ ∂cm Cl,
      -I * (Cl.dz τ * ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam)
        (L ++ [⟨τ, hybB d c V, false⟩])) =
        lam * (∫ σ, f (τ, σ) ∂cm Cl + ∫ σ, f (σ, τ) ∂cm Cl) := by
    have hnotL : ∀ᵐ τ ∂cm Cl, ∀ y ∈ L, y.t ≠ τ :=
      ae_restrict_of_ae (ae_not_time L)
    have hIoc : ∀ᵐ τ ∂cm Cl, τ ∈ Set.Ioc Cl.a Cl.b :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hnotL, hIoc] with τ hτ hτ_ioc
    have hτ_icc : τ ∈ Set.Icc Cl.a Cl.b := Set.Ioc_subset_Icc_self hτ_ioc
    have hlin : ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam)
        (L ++ [⟨τ, hybB d c V, false⟩]) =
        ∑ p : Fin k, ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam)
          (L ++ [⟨τ, V p • (dᴴ * c p) + (starRingEnd ℂ (V p)) • ((c p)ᴴ * d), false⟩]) :=
      ctr_sum_last Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) L τ Finset.univ _ false hτ
    rw [hlin]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ =>
      bath_eom_term Cl HS d c ε V hb lam L hL hpar hgr τ hτ hτ_icc p]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hL_sum := (hsum_int Finset.univ
      (fun p σ => -(Cl.dz τ * Cl.dz σ) * ((‖V p‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε p * (Cl.z τ - Cl.z σ)) *
        ((if σ ≤ τ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
        ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d (τ, σ)))
      (fun p _ => integrable_bathK_term_left Cl (Hl (bathH HS c ε) (hybB d c V) lam) hH d (ε p) (V p) L τ)).1
    have hR_sum := (hsum_int Finset.univ
      (fun p σ => -(Cl.dz σ * Cl.dz τ) * ((‖V p‖ ^ 2 : ℝ) : ℂ) *
        exp (-I * ε p * (Cl.z σ - Cl.z τ)) *
        ((if τ ≤ σ then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ)) *
        ctr Cl.toContour (Hl (bathH HS c ε) (hybB d c V) lam) (L ++ pblock d (σ, τ)))
      (fun p _ => integrable_bathK_term_right Cl (Hl (bathH HS c ε) (hybB d c V) lam) hH d (ε p) (V p) L τ)).1
    rw [hL_sum, hR_sum]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      simp only [f, bathK, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
      simp only [f, bathK, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
  rw [dctr, intervalIntegral.integral_of_le Cl.hab.le, ← integral_const_mul]
  rw [integral_congr_ae htau, integral_const_mul, integral_add hf_int.integral_prod_left
    hf_int.integral_prod_right, hI1, hI2]
  ring


/-! ### Bath integration -/

private lemma integrable_bathK (Cl : Closed) {k : ℕ} (ε : Fin k → ℝ) (V : Fin k → ℂ) :
    Integrable (bathK Cl ε V) ((cm Cl).prod (cm Cl)) := by
  have hmeas_K : Measurable (bathK Cl ε V) := by
    unfold bathK
    refine ((Cl.dz_meas.comp measurable_fst).mul (Cl.dz_meas.comp measurable_snd)).neg.mul ?_
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    refine (measurable_const.mul ?_).mul ?_
    · exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((Cl.cont.measurable.comp measurable_fst).sub
          (Cl.cont.measurable.comp measurable_snd)))
    · refine Measurable.sub ?_ measurable_const
      exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const
  have hcomp : IsCompact (Set.Icc Cl.a Cl.b ×ˢ Set.Icc Cl.a Cl.b) :=
    isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℝ := fun q => ∑ p, ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2
  have hg_cont : Continuous g := by
    have hterm_c : ∀ p : Fin k, Continuous fun q : ℝ × ℝ =>
        ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2 := fun p =>
      (continuous_const.mul (continuous_norm.comp (Complex.continuous_exp.comp
        (continuous_const.mul ((Cl.cont.comp continuous_fst).sub (Cl.cont.comp continuous_snd)))))).mul
        continuous_const
    have haux : ∀ s : Finset (Fin k), Continuous fun q : ℝ × ℝ =>
        ∑ p ∈ s, ‖V p‖ ^ 2 * ‖exp (-I * ε p * (Cl.z q.1 - Cl.z q.2))‖ * 2 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [continuous_const]
      · intro a s ha ih
        simp_rw [Finset.sum_insert ha]
        exact (hterm_c a).add ih
    exact haux Finset.univ
  obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hmem : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q ∈ Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b := by
    rw [cm, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  refine Integrable.mono' (integrable_const (Cl.M * Cl.M * Cg)) hmeas_K.aestronglyMeasurable ?_
  filter_upwards [hmem] with q hq
  have hq_icc : q ∈ Set.Icc Cl.a Cl.b ×ˢ Set.Icc Cl.a Cl.b :=
    ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩
  unfold bathK
  rw [norm_mul, norm_neg, norm_mul]
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  have hdz : ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ ≤ Cl.M * Cl.M :=
    mul_le_mul (Cl.dz_le q.1) (Cl.dz_le q.2) (norm_nonneg _) hM
  have hsum_le : ‖∑ p, ((‖V p‖ ^ 2 : ℝ) : ℂ) * exp (-I * ε p * (Cl.z q.1 - Cl.z q.2)) *
      ((if q.2 ≤ q.1 then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ))‖ ≤ Cg := by
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ p, ‖((‖V p‖ ^ 2 : ℝ) : ℂ) * exp (-I * ε p * (Cl.z q.1 - Cl.z q.2)) *
        ((if q.2 ≤ q.1 then 1 else 0 : ℂ) - (fermiOcc Cl.β (ε p) : ℂ))‖ ≤ g q := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hf0 : 0 ≤ fermiOcc Cl.β (ε p) := by unfold fermiOcc; positivity
      have hf1 : fermiOcc Cl.β (ε p) ≤ 1 := by
        unfold fermiOcc
        rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (Cl.β * ε p)]
      have hite : ‖(if q.2 ≤ q.1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      have hfn : ‖(fermiOcc Cl.β (ε p) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hf0]; exact hf1
      linarith [norm_sub_le (if q.2 ≤ q.1 then (1 : ℂ) else 0) (fermiOcc Cl.β (ε p) : ℂ)]
    exact hstep.trans (by
      have h := hCg q hq_icc
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => by positivity)] at h
      exact h)
  exact mul_le_mul hdz hsum_le (norm_nonneg _) (mul_nonneg hM hM)

private lemma term_smul_kernel (C : Contour) (μ : Measure ℝ) (H d : Matrix n n ℂ)
    (K : ℝ × ℝ → ℂ) (X : List (Ins n)) (s : ℂ) (m : ℕ) :
    term C μ H d (fun q => s * K q) X m = s ^ m * term C μ H d K X m := by
  simp only [term, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

private lemma hyb_zero_kernel (C : Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (H d : Matrix n n ℂ) (X : List (Ins n)) :
    hyb C μ H d (fun _ => 0) X = ctr C H X := by
  rw [hyb, tsum_eq_single 0]
  · rw [term, integral_pm_zero]; simp [pairs_zero]
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [term]

private lemma dterm_eq_succ (Cl : Closed) (HS d : Matrix n n ℂ) {k : ℕ}
    (c : Fin k → Matrix n n ℂ) (ε : Fin k → ℝ) (V : Fin k → ℂ) (hb : IsBathOf HS d c)
    (hd : ‖d‖ ≤ 1) (hdd : d * d = 0) (Y : List (Ins n)) (hY : ∀ x ∈ Y, ‖x.op‖ ≤ 1)
    (hYt : ∀ x ∈ Y, x.t ∈ Set.Icc Cl.a Cl.b) (hpar : Even (nodd Y))
    (hgr : ∀ y ∈ Y, ∀ p, c p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c p) ∧
      (c p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c p)ᴴ))
    (lam : ℝ) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * ∫ u, (∏ j, bathK Cl ε V (u j)) *
        dctr Cl (bathH HS c ε) (hybB d c V) lam (Y ++ pairs d u) ∂pm (cm Cl) m =
      2 * (lam : ℂ) * ((m + 1 : ℕ) : ℂ) *
        term Cl.toContour (cm Cl) (Hl (bathH HS c ε) (hybB d c V) lam) d (bathK Cl ε V) Y (m + 1) := by
  set H := Hl (bathH HS c ε) (hybB d c V) lam
  have hH : H.IsHermitian := by
    rw [show H = bathH HS c ε + (lam : ℂ) • hybB d c V from rfl, Matrix.IsHermitian,
      conjTranspose_add, (bathH_herm hb ε).eq, conjTranspose_smul, (hybB_herm d c V).eq,
      Complex.star_def, Complex.conj_ofReal]
  have hK : Integrable (bathK Cl ε V) ((cm Cl).prod (cm Cl)) := integrable_bathK Cl ε V
  -- For a.e. u under pm (cm Cl) m, all times of u lie in Ioc Cl.a Cl.b ⊆ Icc Cl.a Cl.b
  have hae_u : ∀ᵐ u ∂pm (cm Cl) m, ∀ j : Fin m, (u j).1 ∈ Set.Icc Cl.a Cl.b ∧
      (u j).2 ∈ Set.Icc Cl.a Cl.b := by
    let S : Set (ℝ × ℝ) := Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b
    have hSc : ((cm Cl).prod (cm Cl)) Sᶜ = 0 := by
      have hmem : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q ∈ S := by
        rw [cm, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      rwa [ae_iff] at hmem
    have h1 : ∀ j : Fin m, ∀ᵐ u ∂pm (cm Cl) m, u j ∈ S := by
      intro j
      rw [ae_iff]
      have hset : {u : Fin m → ℝ × ℝ | ¬u j ∈ S} =
          Set.univ.pi (Function.update (fun _ : Fin m => (Set.univ : Set (ℝ × ℝ))) j Sᶜ) := by
        ext u; simp [Set.mem_pi, Function.update_apply]
      rw [hset, pm, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hSc]
    filter_upwards [ae_all_iff.mpr h1] with u hu j
    exact ⟨Set.Ioc_subset_Icc_self (hu j).1, Set.Ioc_subset_Icc_self (hu j).2⟩
  -- Rewrite dctr via bath_eom a.e.
  have hcongr : ∫ u, (∏ j, bathK Cl ε V (u j)) *
        dctr Cl (bathH HS c ε) (hybB d c V) lam (Y ++ pairs d u) ∂pm (cm Cl) m =
      2 * (lam : ℂ) * ∫ u, (∏ j, bathK Cl ε V (u j)) *
        ∫ q, bathK Cl ε V q * ctr Cl.toContour H (Y ++ pairs d u ++ pblock d q)
          ∂((cm Cl).prod (cm Cl)) ∂pm (cm Cl) m := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_u] with u hu
    have hL_t : ∀ x ∈ Y ++ pairs d u, x.t ∈ Set.Icc Cl.a Cl.b := by
      intro x hx
      rcases List.mem_append.mp hx with hxY | hxp
      · exact hYt x hxY
      · simp only [pairs, pblock, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
          List.not_mem_nil, or_false] at hxp
        rcases hxp with ⟨q, ⟨j, rfl⟩, rfl | rfl⟩
        · exact (hu j).1
        · exact (hu j).2
    have hL_par : Even (nodd (Y ++ pairs d u)) := by
      have h1 : nodd (Y ++ pairs d u) = nodd Y + nodd (pairs d u) := by
        simp [nodd, List.countP_append]
      have h2 : Even (nodd (pairs d u)) := by
        have hlen : ∀ l : List (ℝ × ℝ), Even (nodd (l.flatMap (pblock d))) := by
          intro l; induction l with
          | nil => simp [nodd]
          | cons q l ih =>
            rcases ih with ⟨r, hr⟩
            refine ⟨r + 1, ?_⟩
            simp only [List.flatMap_cons, pblock, nodd, List.countP_append, List.countP_cons,
              List.countP_nil, ↓reduceIte] at hr ⊢
            rw [hr]; ring
        exact hlen (List.ofFn u)
      rw [h1]; exact hpar.add h2
    have hL_gr : ∀ y ∈ Y ++ pairs d u, ∀ p,
        c p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c p) ∧
        (c p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c p)ᴴ) := by
      intro y hy p
      rcases List.mem_append.mp hy with hyY | hyp
      · exact hgr y hyY p
      · simp only [pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hyp
        rcases hyp with ⟨q, -, rfl | rfl⟩
        · refine ⟨?_, ?_⟩
          · have h := congrArg conjTranspose (hb.dcH p)
            simpa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg] using h
          · have h := congrArg conjTranspose (hb.dc p)
            simpa [conjTranspose_mul, conjTranspose_neg] using h
        · refine ⟨?_, ?_⟩
          · have h := congrArg Neg.neg (hb.dc p)
            simpa using h.symm
          · have h := congrArg Neg.neg (hb.dcH p); simpa using h.symm
    rw [bath_eom Cl HS d c ε V hb lam (Y ++ pairs d u) hL_t hL_par hL_gr]
    ring
  rw [hcongr]
  -- Now combine the iterated integral over pm m and μ×μ into pm (m + 1) via relabel_preserving
  have he : MeasurePreserving (relabel (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)))
      ((pm (cm Cl) m).prod (pm (cm Cl) 1)) (pm (cm Cl) (m + 1)) :=
    relabel_preserving (cm Cl) finSumFinEquiv
  have h1_mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ))
      (pm (cm Cl) 1) ((cm Cl).prod (cm Cl)) :=
    MeasureTheory.measurePreserving_funUnique ((cm Cl).prod (cm Cl)) (Fin 1)
  have hinner : ∀ u : Fin m → ℝ × ℝ,
      (∏ j, bathK Cl ε V (u j)) *
        ∫ q, bathK Cl ε V q * ctr Cl.toContour H (Y ++ pairs d u ++ pblock d q)
          ∂((cm Cl).prod (cm Cl)) =
      ∫ v, split2 Cl.toContour (H := H) (d := d) (bathK Cl ε V) (bathK Cl ε V) Y m 1 (u, v)
        ∂pm (cm Cl) 1 := by
    intro u
    rw [← integral_const_mul, ← h1_mp.integral_comp']
    congr 1; ext v
    simp only [split2, MeasurableEquiv.funUnique_apply, Fin.prod_univ_one]
    have hp1 : pairs d v = pblock d (v 0) := by
      simp [pairs, List.ofFn_succ, List.ofFn_zero]
    have hdef : (default : Fin 1) = 0 := rfl
    rw [hp1, hdef]; ring
  simp_rw [hinner]
  have hint_s2 : Integrable (split2 Cl.toContour (H := H) (d := d) (bathK Cl ε V) (bathK Cl ε V) Y m 1)
      ((pm (cm Cl) m).prod (pm (cm Cl) 1)) :=
    integrable_split2 Cl.toContour (cm Cl) hH hd hY hK hK hdd m 1
  rw [← integral_prod _ hint_s2]
  have hrel : ∫ w, split2 Cl.toContour (H := H) (d := d) (bathK Cl ε V) (bathK Cl ε V) Y m 1 w
        ∂((pm (cm Cl) m).prod (pm (cm Cl) 1)) =
      ∫ p, (∏ j : Fin (m + 1), bathK Cl ε V (p j)) * ctr Cl.toContour H (Y ++ pairs d p)
        ∂pm (cm Cl) (m + 1) := by
    rw [← he.integral_comp']
    congr 1; ext w
    exact (split2_relabel Cl.toContour hdd Y finSumFinEquiv (fun _ => bathK Cl ε V)
      (bathK Cl ε V) (bathK Cl ε V) (fun _ => rfl) (fun _ => rfl) w).symm
  rw [hrel]
  simp only [term]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, mul_inv]
  field_simp [hm1]

/-- **Continuous-time bath integration.** Integrating out a finite quadratic fermionic bath
    reduces the coupled contour-ordered trace `ctr (H₀ + B) Y` to the hybridization functional
    `hyb H₀ d K_b Y` with the bath hybridization kernel `bathK`. -/
theorem bath_integration (Cl : Closed) (HS d : Matrix n n ℂ) {k : ℕ} (c : Fin k → Matrix n n ℂ)
    (ε : Fin k → ℝ) (V : Fin k → ℂ) (hb : IsBathOf HS d c) (hd : ‖d‖ ≤ 1) (hdd : d * d = 0)
    (Y : List (Ins n)) (hY : ∀ x ∈ Y, ‖x.op‖ ≤ 1) (hYt : ∀ x ∈ Y, x.t ∈ Set.Icc Cl.a Cl.b)
    (hpar : Even (nodd Y))
    (hgr : ∀ y ∈ Y, ∀ p, c p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c p) ∧
      (c p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c p)ᴴ)) :
    ctr Cl.toContour (bathH HS c ε + hybB d c V) Y =
      hyb Cl.toContour (cm Cl) (bathH HS c ε) d (bathK Cl ε V) Y := by
  let H₀ := bathH HS c ε
  let B := hybB d c V
  let K := bathK Cl ε V
  have hH₀ : H₀.IsHermitian := bathH_herm hb ε
  have hB : B.IsHermitian := hybB_herm d c V
  have hK : Integrable K ((cm Cl).prod (cm Cl)) := integrable_bathK Cl ε V
  let T : ℕ → ℝ → ℂ := fun m u =>
    term Cl.toContour (cm Cl) (Hl H₀ B u) d K Y m
  let g : ℕ → ℝ → ℂ := fun m u => ((1 - u ^ 2 : ℝ) : ℂ) ^ m * T m u
  let Ψ : ℝ → ℂ := fun u => ∑' m, g m u
  have hΨ_eq : ∀ u : ℝ, Ψ u =
      hyb Cl.toContour (cm Cl) (Hl H₀ B u) d (fun q => ((1 - u ^ 2 : ℝ) : ℂ) * K q) Y := by
    intro u
    simp only [Ψ, g, T, hyb]
    congr 1; ext m
    exact (term_smul_kernel Cl.toContour (cm Cl) (Hl H₀ B u) d K Y ((1 - u ^ 2 : ℝ) : ℂ) m).symm
  have hderiv : ∀ u₀ : ℝ, HasDerivAt Ψ 0 u₀ := by
    intro u₀
    let Bterm : ℕ → ℝ → ℂ := fun m u =>
      (if m = 0 then 0 else (m : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) ^ (m - 1) * (-2 * (u : ℂ))) * T m u
    let Aterm : ℕ → ℝ → ℂ := fun m u =>
      ((1 - u ^ 2 : ℝ) : ℂ) ^ m * (2 * (u : ℂ) * ((m + 1 : ℕ) : ℂ) * T (m + 1) u)
    let g' : ℕ → ℝ → ℂ := fun m u => Bterm m u + Aterm m u
    have hgm : ∀ m u, HasDerivAt (g m) (g' m u) u := by
      intro m u
      have hT : HasDerivAt (T m) (2 * (u : ℂ) * ((m + 1 : ℕ) : ℂ) * T (m + 1) u) u := by
        have h1 := hasDerivAt_term Cl hH₀ hB hd hY hYt hK m u
        rwa [dterm_eq_succ Cl HS d c ε V hb hd hdd Y hY hYt hpar hgr u m] at h1
      have hpoly : HasDerivAt (fun x : ℝ => ((1 - x ^ 2 : ℝ) : ℂ) ^ m)
          (if m = 0 then 0 else (m : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) ^ (m - 1) * (-2 * (u : ℂ))) u := by
        cases m with
        | zero => simp [hasDerivAt_const]
        | succ k =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have hcast : HasDerivAt (fun x : ℝ => ((1 - x ^ 2 : ℝ) : ℂ)) ((-2 * u : ℝ) : ℂ) u := by
            have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
            have h2 := (hasDerivAt_const u (1 : ℂ)).sub (h1.pow 2)
            convert h2 using 1
            · ext x; push_cast; rfl
            · push_cast; ring
          have hpow := hcast.pow (k + 1)
          convert hpow using 1
          push_cast; ring
      exact hpoly.mul hT
    -- Uniform summable bound on ball u₀ 1
    let R : ℝ := 1 + (|u₀| + 1) ^ 2
    have hR0 : 0 ≤ R := by positivity
    let M : ℝ := |u₀| + 1
    have hM0 : 0 ≤ M := by positivity
    obtain ⟨Cz, hCz⟩ := (isCompact_Icc (a := u₀ - 1) (b := u₀ + 1)).exists_bound_of_continuousOn
      (continuous_zf Cl H₀ B).continuousOn
    have hCz0 : 0 ≤ Cz := by
      have h0 := hCz u₀ ⟨by linarith, by linarith⟩
      exact (norm_nonneg _).trans h0
    let κ : ℝ := knorm (cm Cl) K
    have hκ0 : 0 ≤ κ := knorm_nonneg (cm Cl) K
    let bound : ℕ → ℝ := fun m =>
      2 * M * Cz * ((m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial) +
        R ^ m * ((m + 1 : ℕ) : ℝ) * (κ ^ (m + 1) / (m + 1).factorial))
    have hbound_sum : Summable bound := by
      have hs1 : Summable fun m : ℕ => (m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial) := by
        have h : ∀ m : ℕ, (m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial) ≤
            κ * ((R * κ) ^ (m - 1) / (m - 1).factorial) := by
          intro m
          cases m with
          | zero => simp; positivity
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
            have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            apply le_of_eq
            field_simp [hk, hfac]
        refine Summable.of_nonneg_of_le (fun m => by positivity) h ?_
        have hs0 : Summable fun k : ℕ => κ * ((R * κ) ^ k / k.factorial) :=
          (hasSum_exp' (R * κ)).mul_left κ
        rw [← summable_nat_add_iff 1]
        simpa using hs0
      have hs2 : Summable fun m : ℕ => R ^ m * ((m + 1 : ℕ) : ℝ) * (κ ^ (m + 1) / (m + 1).factorial) := by
        have h : ∀ m : ℕ, R ^ m * ((m + 1 : ℕ) : ℝ) * (κ ^ (m + 1) / (m + 1).factorial) =
            κ * ((R * κ) ^ m / m.factorial) := by
          intro m
          simp only [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hfac]
        simp_rw [h]
        exact (hasSum_exp' (R * κ)).mul_left κ
      exact (hs1.add hs2).mul_left (2 * M * Cz)
    have hnorm_le : ∀ m : ℕ, ∀ u ∈ Metric.ball u₀ 1, ‖g' m u‖ ≤ bound m := by
      intro m u hu
      have hu_abs : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
      have hu_icc : u ∈ Set.Icc (u₀ - 1) (u₀ + 1) := by
        rw [abs_lt] at hu_abs; exact ⟨by linarith, by linarith⟩
      have hu_le : |u| ≤ M := by
        calc |u| = |(u - u₀) + u₀| := by ring_nf
          _ ≤ |u - u₀| + |u₀| := abs_add_le _ _
          _ ≤ 1 + |u₀| := by linarith
          _ = M := by ring
      have h1u : ‖((1 - u ^ 2 : ℝ) : ℂ)‖ ≤ R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        calc |1 - u ^ 2| ≤ |1| + |u ^ 2| := abs_sub _ _
          _ = 1 + |u| ^ 2 := by rw [abs_one, abs_pow]
          _ ≤ 1 + M ^ 2 := by gcongr
          _ = R := rfl
      have hHu : (Hl H₀ B u).IsHermitian := by
        rw [Hl, Matrix.IsHermitian, conjTranspose_add, hH₀.eq, conjTranspose_smul, hB.eq,
          Complex.star_def, Complex.conj_ofReal]
      have hzf : (heat (Hl H₀ B u) Cl.β).trace.re ≤ Cz := by
        have h := hCz u hu_icc
        have hnn : 0 ≤ zf Cl H₀ B u := by
          unfold zf
          exact (norm_nonneg _).trans (by
            simpa [ctr] using norm_ctr_le Cl.toContour hHu ([] : List (Ins n)) (by simp))
        have h1 : zf Cl H₀ B u ≤ Cz := by
          rwa [Real.norm_of_nonneg hnn] at h
        exact h1
      have hTm : ∀ j : ℕ, ‖T j u‖ ≤ Cz * (κ ^ j / j.factorial) := by
        intro j
        exact (norm_term_le Cl.toContour (cm Cl) hHu hd hK hY j).trans
          (mul_le_mul_of_nonneg_right hzf (by positivity))
      have hB_le : ‖Bterm m u‖ ≤ 2 * M * Cz * ((m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial)) := by
        cases m with
        | zero => simp [Bterm]
        | succ k =>
          simp only [Bterm, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, norm_mul, norm_pow,
            Complex.norm_natCast, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          have h1u' : |1 - u ^ 2| ≤ R := by rwa [Complex.norm_real, Real.norm_eq_abs] at h1u
          have hpow : |1 - u ^ 2| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg _) h1u' k
          have hTk := hTm (k + 1)
          have h1 : ((k + 1 : ℕ) : ℝ) * |1 - u ^ 2| ^ k * (2 * |u|) * ‖T (k + 1) u‖ ≤
              ((k + 1 : ℕ) : ℝ) * R ^ k * (2 * M) * (Cz * (κ ^ (k + 1) / (k + 1).factorial)) := by
            gcongr
          linarith
      have hA_le : ‖Aterm m u‖ ≤
          2 * M * Cz * (R ^ m * ((m + 1 : ℕ) : ℝ) * (κ ^ (m + 1) / (m + 1).factorial)) := by
        simp only [Aterm, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        have h1u' : |1 - u ^ 2| ≤ R := by rwa [Complex.norm_real, Real.norm_eq_abs] at h1u
        have hpow : |1 - u ^ 2| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg _) h1u' m
        have hTm1 := hTm (m + 1)
        have h1 : |1 - u ^ 2| ^ m * (2 * |u| * ((m + 1 : ℕ) : ℝ) * ‖T (m + 1) u‖) ≤
            R ^ m * (2 * M * ((m + 1 : ℕ) : ℝ) * (Cz * (κ ^ (m + 1) / (m + 1).factorial))) := by
          gcongr
        linarith
      calc ‖g' m u‖ = ‖Bterm m u + Aterm m u‖ := rfl
        _ ≤ ‖Bterm m u‖ + ‖Aterm m u‖ := norm_add_le _ _
        _ ≤ bound m := by simp only [bound]; linarith
    have hsum_u₀ : Summable (fun m => g m u₀) := by
      have hHu₀ : (Hl H₀ B u₀).IsHermitian := by
        rw [Hl, Matrix.IsHermitian, conjTranspose_add, hH₀.eq, conjTranspose_smul, hB.eq,
          Complex.star_def, Complex.conj_ofReal]
      have h1 := summable_term Cl.toContour (cm Cl) hHu₀ hd
        (hK.const_mul ((1 - u₀ ^ 2 : ℝ) : ℂ)) hY
      refine h1.congr fun m => ?_
      exact term_smul_kernel Cl.toContour (cm Cl) (Hl H₀ B u₀) d K Y ((1 - u₀ ^ 2 : ℝ) : ℂ) m
    have hD := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (u := bound)
      hbound_sum Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
      (fun m u _ => hgm m u) hnorm_le (Metric.mem_ball_self zero_lt_one) hsum_u₀
      (Metric.mem_ball_self zero_lt_one)
    -- Show ∑' m, g' m u₀ = 0 by telescoping: Bterm 0 u₀ = 0 and Aterm m u₀ = -Bterm (m+1) u₀
    have hB_sum : Summable (fun m => Bterm m u₀) := by
      refine Summable.of_norm_bounded (g := fun m => 2 * M * Cz * ((m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial))) ?_ ?_
      · have hs1 : Summable fun m : ℕ => (m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial) := by
          have h : ∀ m : ℕ, (m : ℝ) * R ^ (m - 1) * (κ ^ m / m.factorial) ≤
              κ * ((R * κ) ^ (m - 1) / (m - 1).factorial) := by
            intro m
            cases m with
            | zero => simp; positivity
            | succ k =>
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
              have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
              have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              apply le_of_eq; field_simp [hk, hfac]
          refine Summable.of_nonneg_of_le (fun m => by positivity) h ?_
          rw [← summable_nat_add_iff 1]
          simpa using (hasSum_exp' (R * κ)).mul_left κ
        exact hs1.mul_left (2 * M * Cz)
      · intro m
        cases m with
        | zero => simp [Bterm]
        | succ k =>
          have hHu₀ : (Hl H₀ B u₀).IsHermitian := by
            rw [Hl, Matrix.IsHermitian, conjTranspose_add, hH₀.eq, conjTranspose_smul, hB.eq,
              Complex.star_def, Complex.conj_ofReal]
          have h1u : ‖((1 - u₀ ^ 2 : ℝ) : ℂ)‖ ≤ R := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            calc |1 - u₀ ^ 2| ≤ |1| + |u₀ ^ 2| := abs_sub _ _
              _ = 1 + |u₀| ^ 2 := by rw [abs_one, abs_pow]
              _ ≤ 1 + M ^ 2 := by gcongr; linarith
              _ = R := rfl
          have hzf : (heat (Hl H₀ B u₀) Cl.β).trace.re ≤ Cz := by
            have h := hCz u₀ ⟨by linarith, by linarith⟩
            have hnn : 0 ≤ zf Cl H₀ B u₀ := by
              unfold zf
              exact (norm_nonneg _).trans (by
                simpa [ctr] using norm_ctr_le Cl.toContour hHu₀ ([] : List (Ins n)) (by simp))
            rwa [Real.norm_of_nonneg hnn] at h
          have hTk : ‖T (k + 1) u₀‖ ≤ Cz * (κ ^ (k + 1) / (k + 1).factorial) :=
            (norm_term_le Cl.toContour (cm Cl) hHu₀ hd hK hY (k + 1)).trans
              (mul_le_mul_of_nonneg_right hzf (by positivity))
          simp only [Bterm, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, norm_mul, norm_pow,
            Complex.norm_natCast, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          have h1u' : |1 - u₀ ^ 2| ≤ R := by rwa [Complex.norm_real, Real.norm_eq_abs] at h1u
          have hpow : |1 - u₀ ^ 2| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg _) h1u' k
          have hu_le : |u₀| ≤ M := by linarith
          have h1 : ((k + 1 : ℕ) : ℝ) * |1 - u₀ ^ 2| ^ k * (2 * |u₀|) * ‖T (k + 1) u₀‖ ≤
              ((k + 1 : ℕ) : ℝ) * R ^ k * (2 * M) * (Cz * (κ ^ (k + 1) / (k + 1).factorial)) := by
            gcongr
          linarith
    have hA_eq : ∀ m : ℕ, Aterm m u₀ = -Bterm (m + 1) u₀ := by
      intro m
      simp only [Aterm, Bterm, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      ring
    have hA_sum : Summable (fun m => Aterm m u₀) := by
      simp_rw [hA_eq]
      exact (hB_sum.comp_injective Nat.succ_injective).neg
    have htsum_zero : ∑' m, g' m u₀ = 0 := by
      change ∑' m, (Bterm m u₀ + Aterm m u₀) = 0
      rw [hB_sum.tsum_add hA_sum, hB_sum.tsum_eq_zero_add]
      simp_rw [hA_eq, tsum_neg]
      simp [Bterm]
    rwa [htsum_zero] at hD
  have hconst : Ψ 1 = Ψ 0 :=
    is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
      (fun u => (hderiv u).deriv) 1 0
  rw [hΨ_eq 1, hΨ_eq 0] at hconst
  have h1 : Hl H₀ B 1 = bathH HS c ε + hybB d c V := by simp [Hl, H₀, B]
  have h0 : Hl H₀ B 0 = bathH HS c ε := by simp [Hl, H₀]
  have hk1 : (fun q => ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * K q) = (fun _ => 0) := by
    ext q; simp
  have hk0 : (fun q => ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * K q) = bathK Cl ε V := by
    ext q; simp [K]
  rw [h1, h0, hk1, hk0, hyb_zero_kernel] at hconst
  exact hconst

end

end ImpurityComplexity.Hyb
