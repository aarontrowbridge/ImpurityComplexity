import ImpurityComplexity.DynamicsFromStatics
import ImpurityComplexity.Dqc1Sampling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The imaginary-time interaction-picture expansion

For `H = A + B` with `A` Hermitian, `duhamel` gives
`e^{-tH} = e^{-tA} - ∫₀ᵗ e^{-(t-s)A} B e^{-sH} ds`. Iterating it, `heat_eq_sum_dyson` writes
`e^{-tH}` as the first `N` terms of the expansion in `B` plus a remainder that tends to zero.
Each term is bounded through the Schatten-Hölder estimate
`thermal_correlator_le`: `|Tr (C D_r)| ≤ Z_A (β‖B‖)^r / r!` (`norm_trace_dyson_le`). Hence the
truncation error `trace_heat_sub_expansion_le` and `partition_le`: `Z_A ≤ e^{β‖B‖} Z_H`.
`truncation` is Theorem C.1 of Jiang et al.
-/

namespace ImpurityComplexity.CTQMC

open Matrix MeasureTheory Complex NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

section Duhamel

lemma heat_ofReal (A : Matrix n n ℂ) (t : ℝ) : heat A (t : ℂ) = exp (t • (-A)) := by
  rw [heat, Complex.coe_smul]

lemma hasDerivAt_heat (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heat A (s : ℂ)) (-A * heat A (t : ℂ)) t := by
  simp only [heat_ofReal]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t

lemma hasDerivAt_heat' (A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heat A (s : ℂ)) (heat A (t : ℂ) * -A) t := by
  simp only [heat_ofReal]
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t

lemma continuous_heat (A : Matrix n n ℂ) : Continuous fun t : ℝ => heat A (t : ℂ) :=
  (differentiable_heat A).continuous.comp continuous_ofReal

/-- **Duhamel's formula** `e^{-t(A+B)} = e^{-tA} - ∫₀ᵗ e^{-(t-s)A} B e^{-s(A+B)} ds`. -/
theorem duhamel (A B : Matrix n n ℂ) (t : ℝ) :
    heat (A + B) (t : ℂ) = heat A (t : ℂ) -
      ∫ s in (0 : ℝ)..t, heat A ((t - s : ℝ) : ℂ) * B * heat (A + B) (s : ℂ) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => heat A ((t - s : ℝ) : ℂ) * heat (A + B) (s : ℂ))
      (-(heat A ((t - s : ℝ) : ℂ) * B * heat (A + B) (s : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => heat A ((t - s : ℝ) : ℂ))
        (-(heat A ((t - s : ℝ) : ℂ) * -A)) s := by
      have := (hasDerivAt_heat' A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      simpa [Function.comp_def] using this
    convert h1.mul (hasDerivAt_heat (A + B) s) using 1
    noncomm_ring
  have hc : Continuous fun s : ℝ => -(heat A ((t - s : ℝ) : ℂ) * B * heat (A + B) (s : ℂ)) :=
    (((continuous_heat A).comp (continuous_const.sub continuous_id)).mul continuous_const |>.mul
      (continuous_heat (A + B))).neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at this
  simp only [sub_self, ofReal_zero, heat_zero, one_mul, mul_one, sub_zero] at this
  rw [sub_eq_add_neg, this]; abel

end Duhamel

section Dyson

variable (A B : Matrix n n ℂ)

/-- The iterated integrals of the expansion: `dyson A B f 0 = f` and
    `dyson A B f (r + 1) t = ∫₀ᵗ e^{-(t-s)A} B (dyson A B f r s) ds`. -/
noncomputable def dyson (f : ℝ → Matrix n n ℂ) : ℕ → ℝ → Matrix n n ℂ
  | 0 => f
  | r + 1 => fun t => ∫ s in (0 : ℝ)..t, heat A ((t - s : ℝ) : ℂ) * B * dyson f r s

/-- The expansion of `e^{-tH}` truncated at order `K`: `∑_{r ≤ K} (-1)^r D_r(t)`. -/
noncomputable def expansion (K : ℕ) (t : ℝ) : Matrix n n ℂ :=
  ∑ r ∈ Finset.range (K + 1), (-1 : ℂ) ^ r • dyson A B (fun s => heat A (s : ℂ)) r t

variable {A B}

lemma dyson_zero (f : ℝ → Matrix n n ℂ) : dyson A B f 0 = f := rfl

lemma dyson_succ (f : ℝ → Matrix n n ℂ) (r : ℕ) (t : ℝ) :
    dyson A B f (r + 1) t = ∫ s in (0 : ℝ)..t, heat A ((t - s : ℝ) : ℂ) * B * dyson A B f r s :=
  rfl

lemma continuous_integrand {f : ℝ → Matrix n n ℂ} (hf : Continuous f) :
    Continuous (Function.uncurry fun t s : ℝ => heat A ((t - s : ℝ) : ℂ) * B * f s) :=
  (((continuous_heat A).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul
    (hf.comp continuous_snd)

lemma continuous_primitive {f : ℝ → Matrix n n ℂ} (hf : Continuous f) :
    Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, heat A ((t - s : ℝ) : ℂ) * B * f s := by
  have h : Continuous fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..p.2, heat A ((p.1 - s : ℝ) : ℂ) * B * f s :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (continuous_integrand hf)
  exact (h.comp (continuous_id.prodMk continuous_id)).congr fun t => rfl

lemma continuous_dyson {f : ℝ → Matrix n n ℂ} (hf : Continuous f) (r : ℕ) :
    Continuous (dyson A B f r) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact (continuous_primitive ih).congr fun t => (dyson_succ f r t).symm

lemma intervalIntegrable_integrand {f : ℝ → Matrix n n ℂ} (hf : Continuous f) (t a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => heat A ((t - s : ℝ) : ℂ) * B * f s) volume a b :=
  ((continuous_integrand (A := A) (B := B) hf).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable a b

lemma dyson_sub {f g : ℝ → Matrix n n ℂ} (hf : Continuous f) (hg : Continuous g) (r : ℕ) :
    dyson A B (f - g) r = dyson A B f r - dyson A B g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t
    rw [Pi.sub_apply, dyson_succ, dyson_succ, dyson_succ, ih]
    simp only [Pi.sub_apply, mul_sub]
    exact intervalIntegral.integral_sub
      (intervalIntegrable_integrand (continuous_dyson hf r) t 0 t)
      (intervalIntegrable_integrand (continuous_dyson hg r) t 0 t)

lemma dyson_one_dyson (f : ℝ → Matrix n n ℂ) (r : ℕ) :
    dyson A B (dyson A B f 1) r = dyson A B f (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => funext t; rw [dyson_succ, ih, dyson_succ f (r + 1) t]

/-- **The expansion with remainder.** `e^{-tH} = ∑_{r<N} (-1)^r D_r(t) + (-1)^N R_N(t)`, where the
    remainder `R_N` is the `N`-fold iterated integral with `e^{-sH}` innermost. -/
theorem heat_eq_sum_dyson (N : ℕ) (t : ℝ) :
    heat (A + B) (t : ℂ) = ∑ r ∈ Finset.range N,
      (-1 : ℂ) ^ r • dyson A B (fun s => heat A (s : ℂ)) r t +
      (-1 : ℂ) ^ N • dyson A B (fun s => heat (A + B) (s : ℂ)) N t := by
  have hD : (fun s : ℝ => heat (A + B) (s : ℂ)) =
      (fun s : ℝ => heat A (s : ℂ)) - dyson A B (fun s => heat (A + B) (s : ℂ)) 1 := by
    funext s; exact duhamel A B s
  have hstep : ∀ N, dyson A B (fun s => heat (A + B) (s : ℂ)) N =
      dyson A B (fun s => heat A (s : ℂ)) N -
        dyson A B (fun s => heat (A + B) (s : ℂ)) (N + 1) := by
    intro N
    conv_lhs => rw [hD]
    rw [dyson_sub (continuous_heat A) (continuous_dyson (continuous_heat _) 1), dyson_one_dyson]
  induction N with
  | zero => simp [dyson_zero]
  | succ N ih =>
    rw [ih, hstep N, Finset.sum_range_succ, Pi.sub_apply, smul_sub, pow_succ]
    simp only [mul_neg, mul_one, neg_smul]
    abel

/-- `∫₀ˢ c (c u)^r / r! du = (c s)^{r+1} / (r+1)!`. -/
lemma integral_pow_div (c s : ℝ) (r : ℕ) :
    ∫ u in (0 : ℝ)..s, c * ((c * u) ^ r / r.factorial) = (c * s) ^ (r + 1) / (r + 1).factorial := by
  have : (fun u : ℝ => c * ((c * u) ^ r / r.factorial)) =
      fun u => (c * c ^ r / r.factorial) * u ^ r := by
    funext u; rw [mul_pow]; ring
  rw [this, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The iterated integrals tend to zero. -/
lemma tendsto_dyson {f : ℝ → Matrix n n ℂ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N => dyson A B f N t) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (continuous_heat A).continuousOn
  set c := a * ‖B‖
  have key : ∀ N, ∀ s ∈ Set.Icc (0 : ℝ) t, ‖dyson A B f N s‖ ≤ M * ((c * s) ^ N / N.factorial) := by
    intro N
    induction N with
    | zero => intro s hs; simpa [dyson_zero] using hM s hs
    | succ N ih =>
      intro s hs
      rw [dyson_succ, ← integral_pow_div, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun u hu => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hu' : u ∈ Set.Icc (0 : ℝ) t := ⟨hu.1.le, hu.2.trans hs.2⟩
      have hsu : s - u ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩
      have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
      calc ‖heat A ((s - u : ℝ) : ℂ) * B * dyson A B f N u‖
          ≤ ‖heat A ((s - u : ℝ) : ℂ)‖ * ‖B‖ * ‖dyson A B f N u‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
        _ ≤ a * ‖B‖ * (M * ((c * u) ^ N / N.factorial)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ha _ hsu) (norm_nonneg _)) (ih u hu')
              (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (ha _ hsu)) (norm_nonneg _))
        _ = M * (c * ((c * u) ^ N / N.factorial)) := by ring
  refine squeeze_zero_norm (fun N => key N t ⟨ht, le_rfl⟩) ?_
  simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (c * t)).const_mul M

end Dyson

section Bound

variable {A B : Matrix n n ℂ}

lemma word_append (A : Matrix n n ℂ) (l : List (ℝ × Matrix n n ℂ)) (u : ℝ) (X : Matrix n n ℂ) :
    word A (l ++ [(u, X)]) = word A l * (heat A (u : ℂ) * X) := by
  simp [word, List.map_append, List.prod_append]

omit [Fintype n] [DecidableEq n] in
lemma sum_append (l : List (ℝ × Matrix n n ℂ)) (u : ℝ) (X : Matrix n n ℂ) :
    ((l ++ [(u, X)]).map Prod.fst).sum = (l.map Prod.fst).sum + u := by
  simp [List.map_append, List.sum_append]

lemma slices_append {l : List (ℝ × Matrix n n ℂ)} (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) {u : ℝ}
    (hu : 0 ≤ u) {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) :
    ∀ p ∈ l ++ [(u, X)], 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hl p h
  · rw [List.mem_singleton.mp h]; exact ⟨hu, hX⟩

/-- `X ↦ Tr (P X C)` as a continuous linear map. -/
noncomputable def traceL (P C : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ P ∘ₗ LinearMap.mulRight ℂ C)

lemma traceL_apply (P C X : Matrix n n ℂ) : traceL P C X = (P * X * C).trace := by
  simp [traceL, Matrix.mul_assoc]

/-- **Schatten-Hölder for the iterated integrals.** For a word `w` of imaginary-time slices and
    contractions, `|Tr (w D_r(t) C)| ≤ Z_A(|w| + t) (c t)^r / r!` if `‖B‖ ≤ c`. -/
theorem norm_trace_word_dyson_le (hA : A.IsHermitian) {c : ℝ} (hB : ‖B‖ ≤ c) (r : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ∀ l : List (ℝ × Matrix n n ℂ), (∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) →
      ∀ C : Matrix n n ℂ, ‖C‖ ≤ 1 →
      ‖(word A l * dyson A B (fun s => heat A (s : ℂ)) r t * C).trace‖ ≤
        (heat A (((l.map Prod.fst).sum + t : ℝ) : ℂ)).trace.re * ((c * t) ^ r / r.factorial) := by
  induction r with
  | zero =>
    intro t ht l hl C hC
    have h := thermal_correlator_le A hA (l ++ [(t, C)]) (by simp) (slices_append hl ht hC) 1
      norm_one_matrix_le
    rw [word_append, sum_append, mul_one] at h
    simpa [dyson_zero, Matrix.mul_assoc] using h
  | succ r ih =>
    intro t ht l hl C hC
    have hc : 0 ≤ c := (norm_nonneg _).trans hB
    set Z := (heat A (((l.map Prod.fst).sum + t : ℝ) : ℂ)).trace.re
    have e : (word A l * dyson A B (fun s => heat A (s : ℂ)) (r + 1) t * C).trace =
        ∫ s in (0 : ℝ)..t, (word A l * (heat A ((t - s : ℝ) : ℂ) * B *
          dyson A B (fun s => heat A (s : ℂ)) r s) * C).trace := by
      rw [← traceL_apply, dyson_succ, ← (traceL _ _).intervalIntegral_comp_comm
        (intervalIntegrable_integrand (continuous_dyson (continuous_heat A) r) t 0 t)]
      simp only [traceL_apply]
    rw [e, show Z * ((c * t) ^ (r + 1) / (r + 1).factorial) =
      ∫ s in (0 : ℝ)..t, Z * (c * ((c * s) ^ r / r.factorial)) by
        rw [intervalIntegral.integral_const_mul, integral_pow_div]]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rcases hc.eq_or_lt with h0 | h0
    · have : B = 0 := norm_le_zero_iff.mp (h0 ▸ hB)
      simp [this, ← h0]
    · set B' : Matrix n n ℂ := ((c⁻¹ : ℝ) : ℂ) • B
      have hB' : ‖B'‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hc, inv_mul_le_one₀ h0]
        exact hB
      have hBB : B = (c : ℂ) • B' := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_smul]
      have h := ih s hs.1.le (l ++ [(t - s, B')]) (slices_append hl (by linarith [hs.2]) hB')
        C hC
      rw [word_append, sum_append, show (l.map Prod.fst).sum + (t - s) + s =
        (l.map Prod.fst).sum + t by ring] at h
      have e2 : word A l * (heat A ((t - s : ℝ) : ℂ) * B *
          dyson A B (fun s => heat A (s : ℂ)) r s) * C =
          (c : ℂ) • (word A l * (heat A ((t - s : ℝ) : ℂ) * B') *
            dyson A B (fun s => heat A (s : ℂ)) r s * C) := by
        have : heat A ((t - s : ℝ) : ℂ) * B = (c : ℂ) • (heat A ((t - s : ℝ) : ℂ) * B') := by
          rw [← Matrix.mul_smul, ← hBB]
        rw [this]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [e2, Matrix.trace_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
      calc c * ‖_‖ ≤ c * (Z * ((c * s) ^ r / r.factorial)) := by gcongr
        _ = Z * (c * ((c * s) ^ r / r.factorial)) := by ring

/-- **Bound on the terms.** `|Tr (C D_r(t))| ≤ Z_A(t) (c t)^r / r!` for a contraction `C`. -/
theorem norm_trace_dyson_le (hA : A.IsHermitian) {c : ℝ} (hB : ‖B‖ ≤ c) (r : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(C * dyson A B (fun s => heat A (s : ℂ)) r t).trace‖ ≤
      (heat A (t : ℂ)).trace.re * ((c * t) ^ r / r.factorial) := by
  have h := norm_trace_word_dyson_le hA hB r t ht [(0, C)]
    (by intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨le_rfl, hC⟩) 1 norm_one_matrix_le
  simpa [word, heat_zero] using h

lemma norm_trace_expansion_le (hA : A.IsHermitian) {c : ℝ} (hB : ‖B‖ ≤ c) (K : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(C * expansion A B K t).trace‖ ≤
      (heat A (t : ℂ)).trace.re * ∑ r ∈ Finset.range (K + 1), (c * t) ^ r / r.factorial := by
  rw [expansion, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  exact norm_trace_dyson_le hA hB r ht hC

/-- **Truncation error.** `|Tr (C e^{-tH}) - Tr (C G_K)| ≤ Z_A(t) ∑_{r > K} (c t)^r / r!`. -/
theorem trace_heat_sub_expansion_le (hA : A.IsHermitian) {c : ℝ} (hB : ‖B‖ ≤ c) (K : ℕ) {t : ℝ}
    (ht : 0 ≤ t) {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(C * heat (A + B) (t : ℂ)).trace - (C * expansion A B K t).trace‖ ≤
      (heat A (t : ℂ)).trace.re * (Real.exp (c * t) -
        ∑ r ∈ Finset.range (K + 1), (c * t) ^ r / r.factorial) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hB
  set Z := (heat A (t : ℂ)).trace.re
  set R : ℕ → Matrix n n ℂ := fun N => dyson A B (fun s => heat (A + B) (s : ℂ)) N t
  have hR : Tendsto (fun N => Z * (Real.exp (c * t) -
      ∑ r ∈ Finset.range (K + 1), (c * t) ^ r / r.factorial) + ‖traceL C 1 (R N)‖) atTop
      (𝓝 (Z * (Real.exp (c * t) - ∑ r ∈ Finset.range (K + 1), (c * t) ^ r / r.factorial) + 0)) :=
    tendsto_const_nhds.add (by
      simpa using ((traceL C 1).continuous.tendsto 0).comp
        (tendsto_dyson (A := A) (B := B) (continuous_heat (A + B)) ht) |>.norm)
  refine ge_of_tendsto (by simpa using hR) (eventually_atTop.mpr ⟨K + 1, fun N hN => ?_⟩)
  have e : (C * heat (A + B) (t : ℂ)).trace - (C * expansion A B K t).trace =
      ∑ r ∈ Finset.Ico (K + 1) N, (-1 : ℂ) ^ r *
        (C * dyson A B (fun s => heat A (s : ℂ)) r t).trace + (-1 : ℂ) ^ N * traceL C 1 (R N) := by
    rw [heat_eq_sum_dyson N t, expansion, Finset.sum_Ico_eq_sub _ hN]
    simp only [traceL_apply, Matrix.mul_one, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, R]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  have hs : ∑ r ∈ Finset.Ico (K + 1) N, (c * t) ^ r / r.factorial ≤
      Real.exp (c * t) - ∑ r ∈ Finset.range (K + 1), (c * t) ^ r / r.factorial := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    linarith [Real.sum_le_exp_of_nonneg (mul_nonneg hc ht) N]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Finset.Ico (K + 1) N, ‖(-1 : ℂ) ^ r *
        (C * dyson A B (fun s => heat A (s : ℂ)) r t).trace‖
      ≤ ∑ r ∈ Finset.Ico (K + 1) N, Z * ((c * t) ^ r / r.factorial) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact norm_trace_dyson_le hA hB r ht hC
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hZ : 0 ≤ Z := by
          have := norm_trace_dyson_le (B := B) hA hB 0 ht norm_one_matrix_le
          simp only [dyson_zero, Matrix.one_mul, pow_zero, Nat.factorial_zero, Nat.cast_one,
            div_one, mul_one] at this
          exact (norm_nonneg _).trans this
        exact mul_le_mul_of_nonneg_left hs hZ

/-- `|Tr (C e^{-t(A+B)})| ≤ e^{t c} Z_A(t)` for a contraction `C`. -/
theorem norm_trace_heat_le (hA : A.IsHermitian) {c : ℝ} (hB : ‖B‖ ≤ c) {t : ℝ} (ht : 0 ≤ t)
    {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖(C * heat (A + B) (t : ℂ)).trace‖ ≤ (heat A (t : ℂ)).trace.re * Real.exp (c * t) := by
  have h1 := trace_heat_sub_expansion_le hA hB 0 ht hC
  have h2 := norm_trace_expansion_le hA hB 0 ht hC
  calc _ ≤ ‖(C * heat (A + B) (t : ℂ)).trace - (C * expansion A B 0 t).trace‖ +
        ‖(C * expansion A B 0 t).trace‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have := add_le_add h1 h2
      rw [← mul_add, sub_add_cancel] at this
      exact this

end Bound

section TheoremC1

variable {A B : Matrix n n ℂ}

/-- `Z_A ≤ e^{β‖B‖} Z_{A+B}`: the expansion around `A + B` with perturbation `-B`. -/
theorem partition_le (hH : (A + B).IsHermitian) {W : ℝ} (hW : ‖B‖ ≤ W) {β : ℝ} (hβ : 0 ≤ β) :
    (heat A (β : ℂ)).trace.re ≤ Real.exp (β * W) * (heat (A + B) (β : ℂ)).trace.re := by
  have h := norm_trace_heat_le hH (B := -B) (c := W) (by rwa [norm_neg]) hβ norm_one_matrix_le
  rw [add_neg_cancel_right, Matrix.one_mul, mul_comm W] at h
  exact (Complex.re_le_norm _).trans (h.trans_eq (mul_comm _ _))

lemma heat_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (heat H (t : ℂ)).IsHermitian := by
  rw [IsHermitian, heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]
  simp

/-- The tail `∑_{r > K} x^r / r!` with `K ≥ 4 e x + log₂(16/ε)` is at most `e^{-x} ε / 16`. -/
theorem exp_mul_tail_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℕ}
    (hK : 4 * Real.exp 1 * x + Real.logb 2 (16 / ε) ≤ K) :
    Real.exp x * (Real.exp x - ∑ r ∈ Finset.range (K + 1), x ^ r / r.factorial) ≤ ε / 16 := by
  have hlog : 4 ≤ Real.logb 2 (16 / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), le_div_iff₀ hε]
    norm_num; linarith
  have hKx : 4 * Real.exp 1 * x < K + 1 := by linarith
  have hterm : ∀ m : ℕ, K + 1 ≤ m → x ^ m / m.factorial ≤ (1 / 4) ^ m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos K).trans_le hm
    have h1 := Real.pow_div_factorial_le_exp _ (le_of_lt hm0) m
    have h2 : Real.exp 1 * x / m ≤ 1 / 4 := by
      rw [div_le_iff₀ hm0]
      have : (K + 1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.exp_pos 1]
    have h3 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_natCast_mul, mul_one]
    calc x ^ m / m.factorial = (x / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ (x / m) ^ m * Real.exp 1 ^ m := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp 1 * x / m) ^ m := by rw [← mul_pow]; ring
      _ ≤ (1 / 4) ^ m := pow_le_pow_left₀ (by positivity) h2 m
  have hs := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hs
  have htail := (hasSum_nat_add_iff' (K + 1)).mpr hs
  have hgeo : HasSum (fun i : ℕ => (1 / 4 : ℝ) ^ (i + (K + 1)))
      ((1 / 4) ^ (K + 1) * (1 - 1 / 4)⁻¹) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((1 / 4 : ℝ) ^ (K + 1))
    simpa [pow_add, mul_comm] using this
  have hT := _root_.hasSum_le (fun i => hterm (i + (K + 1)) (by omega)) htail hgeo
  have hT' : Real.exp x - ∑ r ∈ Finset.range (K + 1), x ^ r / r.factorial ≤ 1 / 2 ^ K := by
    refine hT.trans ?_
    rw [_root_.one_div_pow, pow_succ]
    have : (4 : ℝ) ^ K = 2 ^ K * 2 ^ K := by rw [← mul_pow]; norm_num
    rw [this]
    have h2 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    rw [show (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num, div_mul_div_comm, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2K : Real.exp x * (16 / ε) ≤ 2 ^ K := by
    have h1 : (2 : ℝ) ^ (4 * Real.exp 1 * x + Real.logb 2 (16 / ε)) ≤ 2 ^ (K : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hK
    rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
      Real.rpow_natCast] at h1
    refine le_trans ?_ h1
    gcongr
    rw [Real.rpow_def_of_pos two_pos]
    gcongr
    have h1 := Real.log_two_gt_d9
    have h2 := Real.exp_one_gt_d9
    have h3 : 1 ≤ Real.log 2 * (4 * Real.exp 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hx]
  have htail0 : 0 ≤ Real.exp x - ∑ r ∈ Finset.range (K + 1), x ^ r / r.factorial :=
    sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hx _)
  calc Real.exp x * (Real.exp x - ∑ r ∈ Finset.range (K + 1), x ^ r / r.factorial)
      ≤ Real.exp x * (1 / 2 ^ K) := mul_le_mul_of_nonneg_left hT' (Real.exp_pos x).le
    _ ≤ ε / 16 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left h2K hε.le
      field_simp at this ⊢
      linarith

/-- The trace of `C e^{-βH}` for Hermitian `C` and `H` is real. -/
lemma trace_mul_heat_im {H C : Matrix n n ℂ} (hH : H.IsHermitian) (hC : C.IsHermitian) (β : ℝ) :
    (C * heat H (β : ℂ)).trace.im = 0 :=
  trace_mul_im_eq_zero hC (heat_isHermitian hH β)

/-- **Theorem C.1 (truncating the interaction-picture expansion).** Let `H = A + B` with `A, B`
    Hermitian and `‖B‖ ≤ W`, let `O` be Hermitian with `‖O‖ ≤ 1`, and let `K` satisfy
    `e^{βW} ∑_{r > K} (βW)^r / r! ≤ ε / 16` (by `exp_mul_tail_le`, `K ≥ 4eβW + log₂(16/ε)`
    suffices). With `Z_K = Re Tr G_K`, `N_K = Re Tr (O G_K)` and `Z = Tr e^{-βH}`:
    `Z_K ≥ 15 Z / 16`, `|Z_K - Z| ≤ ε Z / 16`, `|N_K / Z_K - ⟨O⟩| ≤ 2ε/15`, `|N_K / Z_K| < 6/5`. -/
theorem truncation [Nonempty n] (hA : A.IsHermitian) (hB : B.IsHermitian) {W : ℝ} (hW : ‖B‖ ≤ W)
    {β : ℝ} (hβ : 0 ≤ β) {O : Matrix n n ℂ} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℕ}
    (hK : Real.exp (β * W) * (Real.exp (β * W) -
      ∑ r ∈ Finset.range (K + 1), (β * W) ^ r / r.factorial) ≤ ε / 16) :
    15 / 16 * (heat (A + B) (β : ℂ)).trace.re ≤ (expansion A B K β).trace.re ∧
    |(expansion A B K β).trace.re - (heat (A + B) (β : ℂ)).trace.re| ≤
      ε / 16 * (heat (A + B) (β : ℂ)).trace.re ∧
    ‖(((O * expansion A B K β).trace.re / (expansion A B K β).trace.re : ℝ) : ℂ) -
      thermalAvg (A + B) β O‖ ≤ 2 * ε / 15 ∧
    |(O * expansion A B K β).trace.re / (expansion A B K β).trace.re| < 6 / 5 := by
  have hH : (A + B).IsHermitian := hA.add hB
  obtain ⟨hZ, hZr⟩ := partition_pos hH hβ
  set Z := (heat (A + B) (β : ℂ)).trace.re
  set ZK := (expansion A B K β).trace.re
  set NK := (O * expansion A B K β).trace.re
  set N := (O * heat (A + B) (β : ℂ)).trace.re
  have hNr : (O * heat (A + B) (β : ℂ)).trace = (N : ℂ) :=
    Complex.ext rfl (by simp [trace_mul_heat_im hH hO β])
  have herr : ∀ C : Matrix n n ℂ, ‖C‖ ≤ 1 →
      ‖(C * heat (A + B) (β : ℂ)).trace - (C * expansion A B K β).trace‖ ≤ ε / 16 * Z := by
    intro C hC
    have h1 := trace_heat_sub_expansion_le hA hW K hβ hC
    have h2 := partition_le hH hW hβ
    have htail : 0 ≤ Real.exp (W * β) - ∑ r ∈ Finset.range (K + 1), (W * β) ^ r / r.factorial :=
      sub_nonneg.mpr (Real.sum_le_exp_of_nonneg (mul_nonneg ((norm_nonneg _).trans hW) hβ) _)
    rw [mul_comm W β] at h1 htail
    calc _ ≤ _ := h1
      _ ≤ Real.exp (β * W) * Z * (Real.exp (β * W) -
          ∑ r ∈ Finset.range (K + 1), (β * W) ^ r / r.factorial) :=
          mul_le_mul_of_nonneg_right h2 htail
      _ = Real.exp (β * W) * (Real.exp (β * W) -
          ∑ r ∈ Finset.range (K + 1), (β * W) ^ r / r.factorial) * Z := by ring
      _ ≤ ε / 16 * Z := mul_le_mul_of_nonneg_right hK hZ.le
  have hZK : |ZK - Z| ≤ ε / 16 * Z := by
    have h := herr 1 norm_one_matrix_le
    rw [Matrix.one_mul, Matrix.one_mul, hZr] at h
    rw [abs_sub_comm]
    calc |Z - ZK| = |((Z : ℂ) - (expansion A B K β).trace).re| := by simp [ZK]
      _ ≤ _ := (Complex.abs_re_le_norm _).trans h
  have hNK : |NK - N| ≤ ε / 16 * Z := by
    have h := herr O hO1
    rw [hNr] at h
    rw [abs_sub_comm]
    calc |N - NK| = |((N : ℂ) - (O * expansion A B K β).trace).re| := by simp [NK]
      _ ≤ _ := (Complex.abs_re_le_norm _).trans h
  have hN : |N| ≤ Z := by
    have h := thermal_correlator_le _ hH [(β, 1)] (by simp)
      (by intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hβ, norm_one_matrix_le⟩) O hO1
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      List.sum_cons, List.sum_nil, add_zero] at h
    rw [Matrix.trace_mul_comm, hNr, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have h1 : 15 / 16 * Z ≤ ZK := by
    have := (abs_le.mp hZK).1
    nlinarith
  have hZK0 : 0 < ZK := lt_of_lt_of_le (by positivity) h1
  have havg : thermalAvg (A + B) β O = ((N / Z : ℝ) : ℂ) := by
    rw [thermalAvg, Matrix.trace_mul_comm, hNr, hZr, Complex.ofReal_div]
  refine ⟨h1, hZK, ?_, ?_⟩
  · rw [havg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      div_sub_div _ _ hZK0.ne' hZ.ne', abs_div, abs_of_pos (mul_pos hZK0 hZ),
      div_le_iff₀ (mul_pos hZK0 hZ)]
    have e : NK * Z - ZK * N = (NK - N) * Z + N * (Z - ZK) := by ring
    rw [e]
    calc |(NK - N) * Z + N * (Z - ZK)| ≤ |NK - N| * Z + |N| * |Z - ZK| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hZ]
      _ ≤ ε / 16 * Z * Z + Z * (ε / 16 * Z) := by
          gcongr
          rw [abs_sub_comm]; exact hZK
      _ ≤ 2 * ε / 15 * (ZK * Z) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε / 15 * Z)
          nlinarith
  · rw [abs_div, abs_of_pos hZK0, div_lt_iff₀ hZK0]
    have := (abs_le.mp hNK)
    have := (abs_le.mp hN)
    rcases abs_cases NK with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

end TheoremC1

end ImpurityComplexity.CTQMC
