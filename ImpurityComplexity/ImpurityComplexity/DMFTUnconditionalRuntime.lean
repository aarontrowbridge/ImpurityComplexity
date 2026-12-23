import ImpurityComplexity.HybFunctional
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unconditional, Sectoriality-Free Contractive DMFT Running-Time Theorem

This file formalizes an unconditional, sectoriality-free running-time theorem for self-consistent
real-time Bethe-lattice dynamical mean-field theory (DMFT) in the contractive regime
`q = 4 * n_s * t_*^2 * L_C^2 ≤ 1/4`.

In the contractive ball `‖Δ‖_1 ≤ 1 / (8 n_s)`, neither auxiliary bath modes nor uniform
sectoriality of the DMFT iterates is required:
1. **Hybridization series truncation (`hyb_trunc_sub_le`, `hyb_ratio_trunc_sub_le`,
   `hyb_trunc_cutoff_le`, `hyb_ratio_trunc_le_half`):** Truncating the exact continuous-time
   hybridization expansion `Hyb.hyb` at order `K = ⌈2 log(32/η) / log(2 + log(32/η))⌉₊ + 2`
   achieves ratio error `≤ η / 2` for every integrable kernel with `‖Δ‖_1 ≤ 1/4`.
2. **Contour grid discretization (`grid_coincidence_measure_le`, `grid_off_diag_riemann_error_le`,
   `dmft_grid_riemann_error_le`, `dmft_ratio_grid_error_le`):** Discretizing `[0, L_C]` into
   `N_g = ⌈640 (1 + L_lip * L_C) / η⌉₊` uniform cells gives coincident-cell measure
   `≤ (2k + 2)^2 L_C^{2k} / N_g`, off-diagonal Lipschitz Riemann error
   `≤ (2k L_lip L_C / N_g) L_C^{2k}`, and total ratio discretization error `≤ η / 2`.
3. **Unconditional contractive convergence and runtime (`dmft_unconditional_converges`,
   `dmft_unconditional_runtime_bound`, `dmft_runtime_strictly_faster_than_exp_log_sq`):**
   Iterating `R = ⌈log(1/δ) / log(1/q)⌉₊` steps from `Δ^{(0)} = 0` with solver error `η = δ / 2`
   converges to error `≤ δ` in total arithmetic operations bounded by
   `d_imp^3 * ((1 + L_lip * L_C) / δ)^(1080 * log(1/δ) / log(2 + log(1/δ)))`,
   strictly asymptotically faster than `exp(c * log^2 X)` for every `c > 0` and with no `N_orb`
   dependence in the quasipolynomial exponent.
4. **Concrete witness (`dmft_unconditional_witness`):** Nonvacuous instantiation at
   `N_orb = 1`, `n_s = 2`, `d_imp = 4`, `L_C = 1`, `t_* = 1/8`, `δ = 1/10`.
-/

namespace ImpurityComplexity.DMFTUnconditionalRuntime

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator BigOperators

/-! ## Section 1: Hybridization Series Truncation Bounds -/

section Truncation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `K`-truncated hybridization partial sum `∑_{m=0}^{K} term m` of `Hyb.hyb`. -/
def hybTrunc (C : Hyb.Contour) (μ : Measure ℝ) (H d : Matrix n n ℂ)
    (Δ : ℝ × ℝ → ℂ) (X : List (Hyb.Ins n)) (K : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (K + 1), Hyb.term C μ H d Δ X m

lemma trace_heat_eq_re {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (heat H (β : ℂ)).trace = (((heat H (β : ℂ)).trace.re : ℝ) : ℂ) := by
  obtain ⟨V, h1, -, hV⟩ := heat_spectral hH
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]
  have h : ∑ i, Complex.exp (-(β : ℂ) * hH.eigenvalues i) =
      ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.ofReal_re]

lemma trace_heat_re_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < (heat H (β : ℂ)).trace.re := by
  obtain ⟨V, h1, -, hV⟩ := heat_spectral hH
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]
  have h : ∑ i, Complex.exp (-(β : ℂ) * hH.eigenvalues i) =
      ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

lemma trace_heat_re_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 ≤ (heat H (β : ℂ)).trace.re := by
  obtain ⟨V, h1, -, hV⟩ := heat_spectral hH
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]
  have h : ∑ i, Complex.exp (-(β : ℂ) * hH.eigenvalues i) =
      ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)

lemma pm_zero_univ (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Hyb.pm μ 0 Set.univ = 1 := by
  have h : (Set.univ : Set (Fin 0 → ℝ × ℝ)) = Set.univ.pi fun _ => Set.univ := by
    ext; simp
  rw [Hyb.pm, h, Measure.pi_pi]
  simp

lemma term_nil_zero (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (H d : Matrix n n ℂ) (Δ : ℝ × ℝ → ℂ) :
    Hyb.term C μ H d Δ [] 0 = (heat H (C.β : ℂ)).trace := by
  unfold Hyb.term
  have hctr : ∀ p : Fin 0 → ℝ × ℝ,
      (∏ j : Fin 0, Δ (p j)) * Hyb.ctr C H ([] ++ Hyb.pairs d p) =
        (heat H (C.β : ℂ)).trace := fun p => by
    have hp : Hyb.pairs d p = [] := by
      simp [Hyb.pairs]
    simp [hp, Hyb.ctr, Hyb.inv, Hyb.tsort]
  simp_rw [hctr]
  rw [integral_const, Measure.real, pm_zero_univ μ]
  simp

lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
    have hle : b + 1 ≤ a + b + 1 := Nat.add_le_add_right (Nat.le_add_left b a) 1
    calc a.factorial * ((b + 1) * b.factorial)
        = (b + 1) * (a.factorial * b.factorial) := by ring
      _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul hle ih

lemma exp_tail_term_le {A : ℝ} (hA : 0 ≤ A) (K j : ℕ) :
    A ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ) ≤
      (A ^ (K + 1) / ((K + 1).factorial : ℝ)) * (A ^ j / (j.factorial : ℝ)) := by
  rw [pow_add, ← mul_div_mul_comm]
  gcongr
  exact_mod_cast factorial_mul_factorial_le_add (K + 1) j

lemma hasSum_exp_tail_bound (A : ℝ) (K : ℕ) :
    HasSum (fun j : ℕ => (A ^ (K + 1) / ((K + 1).factorial : ℝ)) * (A ^ j / (j.factorial : ℝ)))
      ((A ^ (K + 1) / ((K + 1).factorial : ℝ)) * Real.exp A) :=
  (Hyb.hasSum_exp A).mul_left _

/-- **Tail bound for the `K`-truncated hybridization functional.**
    For any integrable kernel `Δ` with `‖Δ‖₁ ≤ A`, truncating `Hyb.hyb` at order `K` incurs error
    at most `Tr(e^{-β H}) * (A^(K+1) / (K+1)!) * exp A`. -/
theorem hyb_trunc_sub_le (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {A : ℝ} (hKA : Hyb.knorm μ Δ ≤ A) (K : ℕ) :
    ‖Hyb.hyb C μ H d Δ X - hybTrunc C μ H d Δ X K‖ ≤
      (heat H C.β).trace.re * (A ^ (K + 1) / ((K + 1).factorial : ℝ)) * Real.exp A := by
  have hA : 0 ≤ A := (Hyb.knorm_nonneg μ Δ).trans hKA
  have hZ0 : 0 ≤ (heat H C.β).trace.re := trace_heat_re_nonneg hH C.β
  have hsum : Summable (Hyb.term C μ H d Δ X) := Hyb.summable_term C μ hH hd hΔ hX
  have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
  have hdiff : Hyb.hyb C μ H d Δ X - hybTrunc C μ H d Δ X K =
      ∑' j, Hyb.term C μ H d Δ X (j + (K + 1)) := by
    unfold Hyb.hyb hybTrunc
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff]
  have hmaj : HasSum (fun j : ℕ =>
        (heat H C.β).trace.re * ((A ^ (K + 1) / ((K + 1).factorial : ℝ)) * (A ^ j / (j.factorial : ℝ))))
      ((heat H C.β).trace.re * (A ^ (K + 1) / ((K + 1).factorial : ℝ)) * Real.exp A) := by
    rw [mul_assoc]
    exact (hasSum_exp_tail_bound A K).mul_left _
  refine tsum_of_norm_bounded hmaj fun j => ?_
  have h1 := Hyb.norm_term_le C μ hH hd hΔ hX (j + (K + 1))
  have h2 : Hyb.knorm μ Δ ^ (j + (K + 1)) ≤ A ^ (j + (K + 1)) :=
    pow_le_pow_left₀ (Hyb.knorm_nonneg μ Δ) hKA _
  have h3 : (heat H C.β).trace.re * (Hyb.knorm μ Δ ^ (j + (K + 1)) / ((j + (K + 1)).factorial : ℝ)) ≤
      (heat H C.β).trace.re * (A ^ (K + 1 + j) / ((K + 1 + j).factorial : ℝ)) := by
    have hcomm : j + (K + 1) = K + 1 + j := Nat.add_comm j (K + 1)
    rw [hcomm] at h2 ⊢
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) hZ0
  exact (h1.trans h3).trans (mul_le_mul_of_nonneg_left (exp_tail_term_le hA K j) hZ0)

/-- Upper bound on the partial sum `hybTrunc`: `‖hybTrunc‖ ≤ Tr(e^{-β H}) * exp A`. -/
lemma norm_hybTrunc_le (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {A : ℝ} (hKA : Hyb.knorm μ Δ ≤ A) (K : ℕ) :
    ‖hybTrunc C μ H d Δ X K‖ ≤ (heat H C.β).trace.re * Real.exp A := by
  have hA : 0 ≤ A := (Hyb.knorm_nonneg μ Δ).trans hKA
  have hZ0 : 0 ≤ (heat H C.β).trace.re := trace_heat_re_nonneg hH C.β
  calc ‖hybTrunc C μ H d Δ X K‖
      ≤ ∑ m ∈ Finset.range (K + 1), ‖Hyb.term C μ H d Δ X m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (K + 1), (heat H C.β).trace.re * (A ^ m / (m.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => (Hyb.norm_term_le C μ hH hd hΔ hX m).trans ?_
        have hpow : Hyb.knorm μ Δ ^ m ≤ A ^ m :=
          pow_le_pow_left₀ (Hyb.knorm_nonneg μ Δ) hKA m
        gcongr
    _ = (heat H C.β).trace.re * ∑ m ∈ Finset.range (K + 1), (A ^ m / (m.factorial : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (heat H C.β).trace.re * Real.exp A := by
        gcongr
        exact sum_le_hasSum _ (fun m _ => by positivity) (Hyb.hasSum_exp A)

/-- Lower bound on the exact and truncated partition functions for `‖Δ‖₁ ≤ A`. -/
theorem hyb_partition_lower_bound [Nonempty n] (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {A : ℝ} (hKA : Hyb.knorm μ Δ ≤ A) (K : ℕ) :
    (heat H C.β).trace.re * (2 - Real.exp A) ≤ ‖Hyb.hyb C μ H d Δ []‖ ∧
      (heat H C.β).trace.re * (2 - Real.exp A) ≤ ‖hybTrunc C μ H d Δ [] K‖ := by
  have hA : 0 ≤ A := (Hyb.knorm_nonneg μ Δ).trans hKA
  have hZ0 : 0 < (heat H C.β).trace.re := trace_heat_re_pos hH C.β
  have hsum : Summable (Hyb.term C μ H d Δ []) :=
    Hyb.summable_term C μ hH hd hΔ (X := []) (by simp)
  have h0 : Hyb.term C μ H d Δ [] 0 = ((heat H C.β).trace.re : ℂ) := by
    rw [term_nil_zero]
    exact trace_heat_eq_re hH C.β
  have htail_exp : HasSum (fun j : ℕ => A ^ (j + 1) / ((j + 1).factorial : ℝ)) (Real.exp A - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Hyb.hasSum_exp A)
    simpa using h
  have hnorm_sub_hyb : ‖Hyb.hyb C μ H d Δ [] - ((heat H C.β).trace.re : ℂ)‖ ≤
      (heat H C.β).trace.re * (Real.exp A - 1) := by
    have heq : Hyb.hyb C μ H d Δ [] - ((heat H C.β).trace.re : ℂ) =
        ∑' j, Hyb.term C μ H d Δ [] (j + 1) := by
      unfold Hyb.hyb
      rw [hsum.tsum_eq_zero_add, h0, add_sub_cancel_left]
    rw [heq]
    refine tsum_of_norm_bounded (htail_exp.mul_left _) fun j => ?_
    have h1 := Hyb.norm_term_le C μ hH hd hΔ (X := []) (by simp) (j + 1)
    have hpow : Hyb.knorm μ Δ ^ (j + 1) ≤ A ^ (j + 1) :=
      pow_le_pow_left₀ (Hyb.knorm_nonneg μ Δ) hKA _
    exact h1.trans (by gcongr)
  have hnorm_sub_trunc : ‖hybTrunc C μ H d Δ [] K - ((heat H C.β).trace.re : ℂ)‖ ≤
      (heat H C.β).trace.re * (Real.exp A - 1) := by
    have heq : hybTrunc C μ H d Δ [] K - ((heat H C.β).trace.re : ℂ) =
        ∑ j ∈ Finset.range K, Hyb.term C μ H d Δ [] (j + 1) := by
      unfold hybTrunc
      rw [Finset.sum_range_succ', h0, add_sub_cancel_right]
    rw [heq]
    calc ‖∑ j ∈ Finset.range K, Hyb.term C μ H d Δ [] (j + 1)‖
        ≤ ∑ j ∈ Finset.range K, ‖Hyb.term C μ H d Δ [] (j + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, (heat H C.β).trace.re * (A ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := Hyb.norm_term_le C μ hH hd hΔ (X := []) (by simp) (j + 1)
          have hpow : Hyb.knorm μ Δ ^ (j + 1) ≤ A ^ (j + 1) :=
            pow_le_pow_left₀ (Hyb.knorm_nonneg μ Δ) hKA _
          exact h1.trans (by gcongr)
      _ = (heat H C.β).trace.re * ∑ j ∈ Finset.range K, (A ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (heat H C.β).trace.re * (Real.exp A - 1) := by
          gcongr
          exact sum_le_hasSum _ (fun j _ => by positivity) htail_exp
  have hZnorm : ‖((heat H C.β).trace.re : ℂ)‖ = (heat H C.β).trace.re := by
    simp [abs_of_pos hZ0]
  constructor
  · have htri := norm_sub_norm_le ((heat H C.β).trace.re : ℂ) (Hyb.hyb C μ H d Δ [])
    rw [norm_sub_rev, hZnorm] at htri
    linarith
  · have htri := norm_sub_norm_le ((heat H C.β).trace.re : ℂ) (hybTrunc C μ H d Δ [] K)
    rw [norm_sub_rev, hZnorm] at htri
    linarith

/-- **Ratio truncation bound for `Hyb.hyb`.**
    When `‖Δ‖₁ ≤ A ≤ 1/4`, both `Z_Δ` and `Z_{Δ, K}` are bounded below by `Z₀ / 2 > 0`, and
    `‖N_Δ[X] / Z_Δ - N_{Δ, K}[X] / Z_{Δ, K}‖ ≤ 16 * A^(K+1) / (K+1)!`. -/
theorem hyb_ratio_trunc_sub_le [Nonempty n] (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {A : ℝ} (hKA : Hyb.knorm μ Δ ≤ A) (hA4 : A ≤ 1 / 4) (K : ℕ) :
    Hyb.hyb C μ H d Δ [] ≠ 0 ∧ hybTrunc C μ H d Δ [] K ≠ 0 ∧
      ‖Hyb.hyb C μ H d Δ X / Hyb.hyb C μ H d Δ [] -
        hybTrunc C μ H d Δ X K / hybTrunc C μ H d Δ [] K‖ ≤
        16 * (A ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  have hA : 0 ≤ A := (Hyb.knorm_nonneg μ Δ).trans hKA
  have hZ0 : 0 < (heat H C.β).trace.re := trace_heat_re_pos hH C.β
  have hexp : Real.exp A ≤ 4 / 3 := (Real.exp_le_exp.mpr hA4).trans exp_quarter_le
  obtain ⟨hZlow, hZKlow⟩ := hyb_partition_lower_bound C μ hH hd hΔ hKA K
  have hZhalf : (heat H C.β).trace.re / 2 ≤ ‖Hyb.hyb C μ H d Δ []‖ := by nlinarith
  have hZKhalf : (heat H C.β).trace.re / 2 ≤ ‖hybTrunc C μ H d Δ [] K‖ := by nlinarith
  have hZne : Hyb.hyb C μ H d Δ [] ≠ 0 := norm_pos_iff.mp (by linarith)
  have hZKne : hybTrunc C μ H d Δ [] K ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hZne, hZKne, ?_⟩
  set N := Hyb.hyb C μ H d Δ X
  set Z := Hyb.hyb C μ H d Δ []
  set NK := hybTrunc C μ H d Δ X K
  set ZK := hybTrunc C μ H d Δ [] K
  set T := A ^ (K + 1) / ((K + 1).factorial : ℝ)
  have hT : 0 ≤ T := by positivity
  have hNdiff : ‖N - NK‖ ≤ (heat H C.β).trace.re * T * (4 / 3) := by
    have h1 := hyb_trunc_sub_le C μ hH hd hΔ hX hKA K
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hZdiff : ‖Z - ZK‖ ≤ (heat H C.β).trace.re * T * (4 / 3) := by
    have h1 := hyb_trunc_sub_le C μ hH hd hΔ (X := []) (by simp) hKA K
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hNK : ‖NK‖ ≤ (heat H C.β).trace.re * (4 / 3) :=
    (norm_hybTrunc_le C μ hH hd hΔ hX hKA K).trans (mul_le_mul_of_nonneg_left hexp hZ0.le)
  have hid : N / Z - NK / ZK = (N - NK) / Z - (NK / ZK) * ((Z - ZK) / Z) := by
    field_simp [hZne, hZKne]
    ring
  rw [hid]
  have hterm1 : ‖(N - NK) / Z‖ ≤ (8 / 3) * T := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZne)]
    nlinarith
  have hterm2 : ‖(Z - ZK) / Z‖ ≤ (8 / 3) * T := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZne)]
    nlinarith
  have hratio : ‖NK / ZK‖ ≤ 8 / 3 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZKne)]
    nlinarith
  have hprod : ‖(NK / ZK) * ((Z - ZK) / Z)‖ ≤ (8 / 3) * ((8 / 3) * T) := by
    rw [norm_mul]
    exact mul_le_mul hratio hterm2 (norm_nonneg _) (by norm_num)
  have htri := norm_sub_le ((N - NK) / Z) ((NK / ZK) * ((Z - ZK) / Z))
  nlinarith

/-- Truncation order `K = ⌈2 log(32/η) / log(2 + log(32/η))⌉₊ + 2`. -/
def truncOrder (η : ℝ) : ℕ :=
  ⌈2 * Real.log (32 / η) / Real.log (2 + Real.log (32 / η))⌉₊ + 2

lemma log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hy2 : 0 < y / 2 := by linarith
  have hsplit : Real.log y = Real.log (y / 2) + Real.log 2 := by
    rw [← Real.log_mul hy2.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  have hle := Real.log_le_sub_one_of_pos hy2
  linarith

lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsq, Real.log_pow]
    norm_num
  linarith [log_le_half_self hs]

lemma pow_div_factorial_le_exp_self (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have h := sum_le_hasSum (Finset.range (m + 1)) (fun k _ => by positivity) (Hyb.hasSum_exp (m : ℝ))
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans h

/-- **Factorial/Stirling cutoff theorem.**
    For `0 ≤ A ≤ 1/4` and `0 < η < 1/2`, choosing `K = truncOrder η` guarantees
    `16 * A^(K+1) / (K+1)! ≤ η / 2`. -/
theorem hyb_trunc_cutoff_le {A η : ℝ} (hA0 : 0 ≤ A) (hA4 : A ≤ 1 / 4)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    16 * (A ^ (truncOrder η + 1) / ((truncOrder η + 1).factorial : ℝ)) ≤ η / 2 := by
  set M : ℝ := 32 / η
  have hM64 : 64 < M := by
    rw [show (64 : ℝ) = 32 / (1 / 2) by norm_num]
    exact div_lt_div_of_pos_left (by norm_num) hη0 hη1
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := by linarith
  set L : ℝ := Real.log M
  have hLpos : 0 < L := Real.log_pos hM1
  set x : ℝ := 2 + L
  have hx2 : 2 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.sqrt x := log_le_sqrt hx0
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  set m : ℕ := truncOrder η + 1
  have hm_ge : 2 * L / Real.log x + 3 ≤ (m : ℝ) := by
    have hceil : 2 * L / Real.log x ≤ (⌈2 * L / Real.log x⌉₊ : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (⌈2 * L / Real.log x⌉₊ : ℝ) + 3 := by
      simp only [m, truncOrder, M, L, x]
      push_cast
      ring
    linarith
  have hm_ge_sqrt : 2 * L / Real.sqrt x + 3 ≤ (m : ℝ) := by
    have hdiv : 2 * L / Real.sqrt x ≤ 2 * L / Real.log x :=
      div_le_div_of_nonneg_left (by linarith) hlogx_pos hlogx_le
    linarith
  have h3sqrt : 4 ≤ 3 * Real.sqrt x := by
    have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx0.le]
      nlinarith
    nlinarith [hsqrtx_pos]
  have hm_ge_2sqrt : 2 * Real.sqrt x ≤ (m : ℝ) := by
    have hmul : 2 * Real.sqrt x * Real.sqrt x ≤ (m : ℝ) * Real.sqrt x := by
      have h1 : (2 * L / Real.sqrt x + 3) * Real.sqrt x ≤ (m : ℝ) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hm_ge_sqrt hsqrtx_pos.le
      have h2 : (2 * L / Real.sqrt x + 3) * Real.sqrt x = 2 * L + 3 * Real.sqrt x := by
        field_simp [hsqrtx_pos.ne']
      have h3 : 2 * Real.sqrt x * Real.sqrt x = 2 * x := by
        rw [mul_assoc, Real.mul_self_sqrt hx0.le]
      linarith
    exact le_of_mul_le_mul_right hmul hsqrtx_pos
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hratio_ge : Real.sqrt x ≤ 4 * (m : ℝ) / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  have hlog_ratio : Real.log x / 2 ≤ Real.log (4 * (m : ℝ) / Real.exp 1) := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.log (4 * (m : ℝ) / Real.exp 1) :=
      Real.log_le_log hsqrtx_pos hratio_ge
    have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt hx0.le]
    linarith
  have hm_ge_base : 2 * L / Real.log x ≤ (m : ℝ) := by linarith
  have hL_le : L ≤ (m : ℝ) * Real.log (4 * (m : ℝ) / Real.exp 1) := by
    have h1 : (2 * L / Real.log x) * (Real.log x / 2) ≤
        (m : ℝ) * Real.log (4 * (m : ℝ) / Real.exp 1) :=
      mul_le_mul hm_ge_base hlog_ratio (by positivity) (by positivity)
    have h2 : (2 * L / Real.log x) * (Real.log x / 2) = L := by
      field_simp [hlogx_pos.ne']
    linarith
  have hM_le_pow : M ≤ (4 * (m : ℝ) / Real.exp 1) ^ m := by
    have hbase : 0 < 4 * (m : ℝ) / Real.exp 1 := lt_of_lt_of_le hsqrtx_pos hratio_ge
    calc M = Real.exp L := (Real.exp_log hM0).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log (4 * (m : ℝ) / Real.exp 1)) := Real.exp_le_exp.mpr hL_le
      _ = (4 * (m : ℝ) / Real.exp 1) ^ m := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hbase m)]
  have hfact_ge : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    have h1 := pow_div_factorial_le_exp_self m
    have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfpos] at h1
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hM_le_fact : M ≤ 4 ^ m * (m.factorial : ℝ) := by
    have hrewrite : (4 * (m : ℝ) / Real.exp 1) ^ m = 4 ^ m * ((m : ℝ) ^ m / Real.exp (m : ℝ)) := by
      rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_div_assoc]
    calc M ≤ (4 * (m : ℝ) / Real.exp 1) ^ m := hM_le_pow
      _ = 4 ^ m * ((m : ℝ) ^ m / Real.exp (m : ℝ)) := hrewrite
      _ ≤ 4 ^ m * (m.factorial : ℝ) := by gcongr
  have hquarter : 16 * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) ≤ η / 2 := by
    have hden : (0 : ℝ) < 4 ^ m * (m.factorial : ℝ) := by positivity
    have h1 : 32 / η ≤ 4 ^ m * (m.factorial : ℝ) := hM_le_fact
    rw [div_le_iff₀ hη0] at h1
    have h2 : 16 * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ)) =
        16 / (4 ^ m * (m.factorial : ℝ)) := by
      rw [_root_.one_div_pow]
      field_simp
    rw [h2, div_le_iff₀ hden]
    linarith
  have hpowA : A ^ m ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ hA0 hA4 m
  exact (by gcongr : 16 * (A ^ m / (m.factorial : ℝ)) ≤
    16 * ((1 / 4 : ℝ) ^ m / (m.factorial : ℝ))).trans hquarter

/-- **Complete unconditional truncation theorem for `Hyb.hyb`.**
    For any integrable kernel `Δ` with `‖Δ‖₁ ≤ 1/4` and any `0 < η < 1/2`, truncating `Hyb.hyb`
    at order `truncOrder η` gives ratio error `≤ η / 2`. -/
theorem hyb_ratio_trunc_le_half [Nonempty n] (C : Hyb.Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ : Integrable Δ (μ.prod μ))
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    (hK : Hyb.knorm μ Δ ≤ 1 / 4) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    Hyb.hyb C μ H d Δ [] ≠ 0 ∧ hybTrunc C μ H d Δ [] (truncOrder η) ≠ 0 ∧
      ‖Hyb.hyb C μ H d Δ X / Hyb.hyb C μ H d Δ [] -
        hybTrunc C μ H d Δ X (truncOrder η) / hybTrunc C μ H d Δ [] (truncOrder η)‖ ≤ η / 2 := by
  obtain ⟨hZ, hZK, hbound⟩ :=
    hyb_ratio_trunc_sub_le C μ hH hd hΔ hX hK le_rfl (truncOrder η)
  exact ⟨hZ, hZK, hbound.trans (hyb_trunc_cutoff_le (by norm_num) le_rfl hη0 hη1)⟩

end Truncation

/-! ## Section 2: Contour Grid Discretization & Coincidence Measure Bounds -/

section GridDiscretization

/-- The `a`-th uniform grid cell `[a * L_C / N_g, (a + 1) * L_C / N_g)` on `[0, L_C)`. -/
def gridCell (L_C : ℝ) (N_g : ℕ) (a : Fin N_g) : Set ℝ :=
  Set.Ico ((a : ℝ) * (L_C / (N_g : ℝ))) (((a : ℝ) + 1) * (L_C / (N_g : ℝ)))

/-- The midpoint of the `a`-th uniform grid cell. -/
def gridPt (L_C : ℝ) (N_g : ℕ) (a : Fin N_g) : ℝ :=
  ((a : ℝ) + 1 / 2) * (L_C / (N_g : ℝ))

/-- The product grid box in `ℝ^{2k}` indexed by `α : Fin (2 * k) → Fin N_g`. -/
def gridBox (k : ℕ) (L_C : ℝ) (N_g : ℕ) (α : Fin (2 * k) → Fin N_g) : Set (Fin (2 * k) → ℝ) :=
  Set.univ.pi fun i => gridCell L_C N_g (α i)

/-- The midpoint of `gridBox k L_C N_g α`. -/
def gridBoxCenter (k : ℕ) (L_C : ℝ) (N_g : ℕ) (α : Fin (2 * k) → Fin N_g) : Fin (2 * k) → ℝ :=
  fun i => gridPt L_C N_g (α i)

/-- The half-open contour hypercube `[0, L_C)^{2k}`. -/
def gridCube (k : ℕ) (L_C : ℝ) : Set (Fin (2 * k) → ℝ) :=
  Set.univ.pi fun _ => Set.Ico 0 L_C

/-- A grid cell index `α : Fin (2 * k) → Fin N_g` is coincident (with respect to external cell
    indices `a₁, a₂`) if any internal coordinate shares a cell with `a₁`, `a₂`, or another
    internal coordinate. -/
def IsCoincident {k N_g : ℕ} (a₁ a₂ : Fin N_g) (α : Fin (2 * k) → Fin N_g) : Prop :=
  (∃ i, α i = a₁) ∨ (∃ i, α i = a₂) ∨ (∃ i j, i ≠ j ∧ α i = α j)

instance {k N_g : ℕ} (a₁ a₂ : Fin N_g) : DecidablePred (IsCoincident (k := k) a₁ a₂) := by
  intro α
  unfold IsCoincident
  infer_instance

/-- The union of all coincident grid boxes in `[0, L_C)^{2k}`. -/
def coincidenceSet (k : ℕ) (L_C : ℝ) (N_g : ℕ) (a₁ a₂ : Fin N_g) : Set (Fin (2 * k) → ℝ) :=
  ⋃ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), gridBox k L_C N_g α

/-- Uniform midpoint Riemann sum over the `N_g^{2k}` grid cells on `[0, L_C)^{2k}`. -/
def gridRiemannSum (k : ℕ) (L_C : ℝ) (N_g : ℕ) (f : (Fin (2 * k) → ℝ) → ℂ) : ℂ :=
  ∑ α : Fin (2 * k) → Fin N_g,
    (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α)

lemma measurableSet_gridCell (L_C : ℝ) (N_g : ℕ) (a : Fin N_g) :
    MeasurableSet (gridCell L_C N_g a) :=
  measurableSet_Ico

lemma measurableSet_gridBox (k : ℕ) (L_C : ℝ) (N_g : ℕ) (α : Fin (2 * k) → Fin N_g) :
    MeasurableSet (gridBox k L_C N_g α) :=
  MeasurableSet.univ_pi fun i => measurableSet_gridCell L_C N_g (α i)

lemma volume_gridCell (L_C : ℝ) (N_g : ℕ) (a : Fin N_g) :
    volume (gridCell L_C N_g a) = ENNReal.ofReal (L_C / (N_g : ℝ)) := by
  unfold gridCell
  rw [Real.volume_Ico]
  congr 1
  ring

lemma volume_gridBox (k : ℕ) {L_C : ℝ} (hL : 0 ≤ L_C) (N_g : ℕ)
    (α : Fin (2 * k) → Fin N_g) :
    volume (gridBox k L_C N_g α) = ENNReal.ofReal ((L_C / (N_g : ℝ)) ^ (2 * k)) := by
  unfold gridBox
  change Measure.pi (fun _ : Fin (2 * k) => (volume : Measure ℝ))
      (Set.univ.pi fun i => gridCell L_C N_g (α i)) = _
  rw [Measure.pi_pi]
  simp_rw [volume_gridCell L_C N_g]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (div_nonneg hL (Nat.cast_nonneg N_g)) (2 * k)).symm

lemma volume_real_gridBox (k : ℕ) {L_C : ℝ} (hL : 0 ≤ L_C) (N_g : ℕ)
    (α : Fin (2 * k) → Fin N_g) :
    Measure.real volume (gridBox k L_C N_g α) = (L_C / (N_g : ℝ)) ^ (2 * k) := by
  rw [Measure.real, volume_gridBox k hL N_g α,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hL (Nat.cast_nonneg N_g)) _)]

lemma gridCell_disjoint {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g) {a b : Fin N_g}
    (hab : a ≠ b) : Disjoint (gridCell L_C N_g a) (gridCell L_C N_g b) := by
  have hh : 0 < L_C / (N_g : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  rw [Set.disjoint_left]
  intro x hxa hxb
  simp only [gridCell, Set.mem_Ico] at hxa hxb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hle : ((a : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : (((a : ℝ) + 1) * (L_C / (N_g : ℝ))) ≤ (b : ℝ) * (L_C / (N_g : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith
  · have hle : ((b : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have : (((b : ℝ) + 1) * (L_C / (N_g : ℝ))) ≤ (a : ℝ) * (L_C / (N_g : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith

lemma gridBox_disjoint (k : ℕ) {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g)
    {α β : Fin (2 * k) → Fin N_g} (hαβ : α ≠ β) :
    Disjoint (gridBox k L_C N_g α) (gridBox k L_C N_g β) := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp hαβ
  rw [Set.disjoint_left]
  intro x hxα hxβ
  exact Set.disjoint_left.mp (gridCell_disjoint hL hN hi)
    (hxα i (Set.mem_univ i)) (hxβ i (Set.mem_univ i))

lemma iUnion_gridCell {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g) :
    (⋃ a : Fin N_g, gridCell L_C N_g a) = Set.Ico 0 L_C := by
  have hh : 0 < L_C / (N_g : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  ext x
  simp only [Set.mem_iUnion, gridCell, Set.mem_Ico]
  constructor
  · rintro ⟨a, h1, h2⟩
    refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    have ha : ((a : ℝ) + 1) ≤ (N_g : ℝ) := by exact_mod_cast a.isLt
    calc ((a : ℝ) + 1) * (L_C / (N_g : ℝ)) ≤ (N_g : ℝ) * (L_C / (N_g : ℝ)) :=
          mul_le_mul_of_nonneg_right ha hh.le
      _ = L_C := by field_simp [Nat.cast_ne_zero.mpr hN.ne']
  · rintro ⟨hx0, hxL⟩
    have hNpos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hN
    set q : ℝ := x / (L_C / (N_g : ℝ))
    have hq0 : 0 ≤ q := div_nonneg hx0 hh.le
    have hqN : q < (N_g : ℝ) := by
      rw [show q = x * (N_g : ℝ) / L_C by simp only [q]; field_simp]
      rw [div_lt_iff₀ hL]
      nlinarith
    have hfl_lt : ⌊q⌋₊ < N_g := by
      have : (⌊q⌋₊ : ℝ) < (N_g : ℝ) := lt_of_le_of_lt (Nat.floor_le hq0) hqN
      exact_mod_cast this
    refine ⟨⟨⌊q⌋₊, hfl_lt⟩, ?_, ?_⟩
    · have h1 := Nat.floor_le hq0
      calc (⌊q⌋₊ : ℝ) * (L_C / (N_g : ℝ)) ≤ q * (L_C / (N_g : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hh.le
        _ = x := div_mul_cancel₀ x hh.ne'
    · have h2 := Nat.lt_floor_add_one q
      have h3 := mul_lt_mul_of_pos_right h2 hh
      simpa only [Fin.val_mk, q, div_mul_cancel₀ _ hh.ne'] using h3

lemma iUnion_gridBox (k : ℕ) {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g) :
    (⋃ α : Fin (2 * k) → Fin N_g, gridBox k L_C N_g α) = gridCube k L_C := by
  ext x
  simp only [Set.mem_iUnion, gridBox, gridCube, Set.mem_univ_pi]
  constructor
  · rintro ⟨α, hα⟩ i
    rw [← iUnion_gridCell hL hN]
    exact Set.mem_iUnion.mpr ⟨α i, hα i⟩
  · intro hx
    have h : ∀ i, ∃ a : Fin N_g, x i ∈ gridCell L_C N_g a := fun i => by
      have hi := hx i
      rw [← iUnion_gridCell hL hN] at hi
      exact Set.mem_iUnion.mp hi
    choose α hα using h
    exact ⟨α, hα⟩

lemma gridPt_mem_gridCell {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g) (a : Fin N_g) :
    gridPt L_C N_g a ∈ gridCell L_C N_g a := by
  have hh : 0 < L_C / (N_g : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  simp only [gridPt, gridCell, Set.mem_Ico]
  constructor <;> nlinarith

lemma gridBoxCenter_mem_gridBox (k : ℕ) {L_C : ℝ} (hL : 0 < L_C) {N_g : ℕ} (hN : 0 < N_g)
    (α : Fin (2 * k) → Fin N_g) :
    gridBoxCenter k L_C N_g α ∈ gridBox k L_C N_g α :=
  fun i _ => gridPt_mem_gridCell hL hN (α i)

lemma abs_sub_gridPt_le {L_C : ℝ} (hL : 0 ≤ L_C) (N_g : ℕ) (a : Fin N_g)
    {x : ℝ} (hx : x ∈ gridCell L_C N_g a) :
    |x - gridPt L_C N_g a| ≤ L_C / (N_g : ℝ) := by
  have hh : 0 ≤ L_C / (N_g : ℝ) := div_nonneg hL (Nat.cast_nonneg N_g)
  simp only [gridCell, Set.mem_Ico, gridPt] at hx ⊢
  rw [abs_le]
  constructor <;> nlinarith

lemma card_filter_eq_const {m N_g : ℕ} (i : Fin m) (c : Fin N_g) :
    (Finset.univ.filter fun α : Fin m → Fin N_g => α i = c).card = N_g ^ (m - 1) := by
  classical
  let e : {α : Fin m → Fin N_g // α i = c} ≃ ({j : Fin m // j ≠ i} → Fin N_g) :=
    { toFun := fun α j => α.1 j.1
      invFun := fun β =>
        ⟨fun j => if h : j = i then c else β ⟨j, h⟩, by simp⟩
      left_inv := fun α => by
        ext j
        by_cases h : j = i
        · subst h; simp [α.2]
        · simp [h]
      right_inv := fun β => by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

lemma card_filter_eq_pair {m N_g : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (Finset.univ.filter fun α : Fin m → Fin N_g => α i = α j).card = N_g ^ (m - 1) := by
  classical
  let e : {α : Fin m → Fin N_g // α i = α j} ≃ ({u : Fin m // u ≠ j} → Fin N_g) :=
    { toFun := fun α u => α.1 u.1
      invFun := fun β =>
        ⟨fun u => if h : u = j then β ⟨i, hij⟩ else β ⟨u, h⟩, by simp [hij]⟩
      left_inv := fun α => by
        ext u
        by_cases h : u = j
        · subst h; simp [α.2]
        · simp [h]
      right_inv := fun β => by
        ext ⟨u, hu⟩
        simp [hu] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card {u : Fin m // u ≠ j} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hc]

lemma card_coincident_le {k N_g : ℕ} (hk : 1 ≤ k) (a₁ a₂ : Fin N_g) :
    (Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card ≤
      (2 * k + 2) ^ 2 * N_g ^ (2 * k - 1) := by
  classical
  set S1 := Finset.univ.biUnion fun i : Fin (2 * k) =>
    Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α i = a₁
  set S2 := Finset.univ.biUnion fun i : Fin (2 * k) =>
    Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α i = a₂
  set S3 := (Finset.univ.filter fun p : Fin (2 * k) × Fin (2 * k) => p.1 ≠ p.2).biUnion fun p =>
    Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α p.1 = α p.2
  have hsub : Finset.univ.filter (IsCoincident (k := k) a₁ a₂) ⊆ S1 ∪ (S2 ∪ S3) := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCoincident] at hα
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases hα with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hij, heq⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr (Or.inl ⟨i, hi⟩)
    · exact Or.inr (Or.inr ⟨(i, j), hij, heq⟩)
  have hc1 : S1.card ≤ 2 * k * N_g ^ (2 * k - 1) := by
    calc S1.card ≤ ∑ i : Fin (2 * k),
          (Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α i = a₁).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin (2 * k), N_g ^ (2 * k - 1) := by
          refine Finset.sum_congr rfl fun i _ => card_filter_eq_const i a₁
      _ = 2 * k * N_g ^ (2 * k - 1) := by simp
  have hc2 : S2.card ≤ 2 * k * N_g ^ (2 * k - 1) := by
    calc S2.card ≤ ∑ i : Fin (2 * k),
          (Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α i = a₂).card :=
          Finset.card_biUnion_le
      _ = ∑ _i : Fin (2 * k), N_g ^ (2 * k - 1) := by
          refine Finset.sum_congr rfl fun i _ => card_filter_eq_const i a₂
      _ = 2 * k * N_g ^ (2 * k - 1) := by simp
  have hc3 : S3.card ≤ (2 * k) * (2 * k) * N_g ^ (2 * k - 1) := by
    calc S3.card ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1 ≠ p.2),
          (Finset.univ.filter fun α : Fin (2 * k) → Fin N_g => α p.1 = α p.2).card :=
          Finset.card_biUnion_le
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1 ≠ p.2),
          N_g ^ (2 * k - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact card_filter_eq_pair (Finset.mem_filter.mp hp).2
      _ = (Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1 ≠ p.2)).card *
          N_g ^ (2 * k - 1) := by simp
      _ ≤ (2 * k) * (2 * k) * N_g ^ (2 * k - 1) := by
          gcongr
          calc (Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) => p.1 ≠ p.2)).card
              ≤ (Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).card := Finset.card_filter_le _ _
            _ = (2 * k) * (2 * k) := by simp
  have hcomb : (Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card ≤
      S1.card + S2.card + S3.card := by
    calc (Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card
        ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hsub
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := by gcongr; exact Finset.card_union_le _ _
      _ = S1.card + S2.card + S3.card := by ring
  have hcoef : 2 * k + 2 * k + 2 * k * (2 * k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  calc (Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card
      ≤ S1.card + S2.card + S3.card := hcomb
    _ ≤ (2 * k + 2 * k + 2 * k * (2 * k)) * N_g ^ (2 * k - 1) := by
        calc S1.card + S2.card + S3.card
            ≤ 2 * k * N_g ^ (2 * k - 1) + 2 * k * N_g ^ (2 * k - 1) +
              (2 * k) * (2 * k) * N_g ^ (2 * k - 1) := by omega
          _ = (2 * k + 2 * k + 2 * k * (2 * k)) * N_g ^ (2 * k - 1) := by ring
    _ ≤ (2 * k + 2) ^ 2 * N_g ^ (2 * k - 1) := by gcongr

/-- **Exact coincidence measure bound on `[0, L_C]^{2k}`.**
    The Lebesgue measure of the union of all grid cells in `[0, L_C)^{2k}` where any two of the
    `2k + 2` contour coordinates fall in the same uniform grid cell of width `L_C / N_g` is at most
    `(2k + 2)^2 * L_C^{2k} / N_g`. -/
theorem grid_coincidence_measure_le (k N_g : ℕ) (hN : 0 < N_g) {L_C : ℝ} (hL : 0 ≤ L_C)
    (a₁ a₂ : Fin N_g) :
    Measure.real volume (coincidenceSet k L_C N_g a₁ a₂) ≤
      ((2 * (k : ℝ) + 2) ^ 2) * L_C ^ (2 * k) / (N_g : ℝ) := by
  have hNpos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hN
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : Finset.univ.filter (IsCoincident (k := 0) a₁ a₂) = ∅ := by
      ext α
      simp [IsCoincident]
    have hset : coincidenceSet 0 L_C N_g a₁ a₂ = ∅ := by
      unfold coincidenceSet
      rw [hempty]
      simp
    rw [hset, measureReal_empty]
    positivity
  · have hmeas_le : volume (coincidenceSet k L_C N_g a₁ a₂) ≤
        ∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), volume (gridBox k L_C N_g α) :=
      measure_biUnion_finset_le _ _
    have hsum_eq : (∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), volume (gridBox k L_C N_g α)) =
        ENNReal.ofReal (((Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card : ℝ) *
          (L_C / (N_g : ℝ)) ^ (2 * k)) := by
      simp_rw [volume_gridBox k hL N_g]
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hreal_le : Measure.real volume (coincidenceSet k L_C N_g a₁ a₂) ≤
        ((Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card : ℝ) *
          (L_C / (N_g : ℝ)) ^ (2 * k) := by
      rw [Measure.real]
      have h1 := ENNReal.toReal_mono (by rw [hsum_eq]; exact ENNReal.ofReal_ne_top) hmeas_le
      rw [hsum_eq, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hcard : ((Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card : ℝ) ≤
        (2 * (k : ℝ) + 2) ^ 2 * (N_g : ℝ) ^ (2 * k - 1) := by
      exact_mod_cast card_coincident_le hk a₁ a₂
    calc Measure.real volume (coincidenceSet k L_C N_g a₁ a₂)
        ≤ ((Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card : ℝ) *
            (L_C / (N_g : ℝ)) ^ (2 * k) := hreal_le
      _ ≤ ((2 * (k : ℝ) + 2) ^ 2 * (N_g : ℝ) ^ (2 * k - 1)) * (L_C / (N_g : ℝ)) ^ (2 * k) := by
          gcongr
      _ = ((2 * (k : ℝ) + 2) ^ 2) * L_C ^ (2 * k) / (N_g : ℝ) := by
          have hNpow : (N_g : ℝ) ^ (2 * k) = (N_g : ℝ) ^ (2 * k - 1) * (N_g : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [div_pow, hNpow]
          field_simp [hNpos.ne']

/-- **Off-diagonal Lipschitz Riemann-sum error bound on `[0, L_C)^{2k}`.**
    On the union of all non-coincident grid boxes, if `f` is `L_lip`-coordinate-Lipschitz on each
    box, the midpoint Riemann-sum error is at most `(2k * L_lip * L_C / N_g) * L_C^{2k}`. -/
theorem grid_off_diag_riemann_error_le (k N_g : ℕ) (hN : 0 < N_g) {L_C L_lip : ℝ}
    (hL : 0 < L_C) (hLip : 0 ≤ L_lip) (a₁ a₂ : Fin N_g)
    (f : (Fin (2 * k) → ℝ) → ℂ)
    (hf_int : IntegrableOn f (gridCube k L_C) volume)
    (hf_lip : ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖f x - f (gridBoxCenter k L_C N_g α)‖ ≤
          L_lip * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    ‖∑ α ∈ Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α),
        ((∫ x in gridBox k L_C N_g α, f x) -
          (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α))‖ ≤
      (2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * L_C ^ (2 * k) := by
  have hNpos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hN
  have hbox_sub : ∀ α : Fin (2 * k) → Fin N_g, gridBox k L_C N_g α ⊆ gridCube k L_C := fun α => by
    rw [← iUnion_gridBox k hL hN]
    exact Set.subset_iUnion _ α
  have hbox_err : ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ‖(∫ x in gridBox k L_C N_g α, f x) -
          (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α)‖ ≤
        (2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * (L_C / (N_g : ℝ)) ^ (2 * k) := by
    intro α hα
    have hfin : volume (gridBox k L_C N_g α) < ⊤ := by
      rw [volume_gridBox k hL.le N_g α]
      exact ENNReal.ofReal_lt_top
    have hint : IntegrableOn f (gridBox k L_C N_g α) volume := hf_int.mono_set (hbox_sub α)
    have hconst : IntegrableOn (fun _ => f (gridBoxCenter k L_C N_g α))
        (gridBox k L_C N_g α) volume := integrableOn_const hfin.ne
    have hconst_eq : (∫ _ in gridBox k L_C N_g α, f (gridBoxCenter k L_C N_g α)) =
        (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α) := by
      rw [setIntegral_const, volume_real_gridBox k hL.le N_g α, Complex.real_smul]
    rw [← hconst_eq, ← integral_sub hint hconst]
    have hpt : ∀ x ∈ gridBox k L_C N_g α,
        ‖f x - f (gridBoxCenter k L_C N_g α)‖ ≤ 2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ) := by
      intro x hx
      have h1 := hf_lip α hα x hx
      have hsum : (∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) ≤
          2 * (k : ℝ) * (L_C / (N_g : ℝ)) := by
        calc ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|
            ≤ ∑ _i : Fin (2 * k), (L_C / (N_g : ℝ)) :=
              Finset.sum_le_sum fun i _ => abs_sub_gridPt_le hL.le N_g (α i) (hx i (Set.mem_univ i))
          _ = 2 * (k : ℝ) * (L_C / (N_g : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      calc ‖f x - f (gridBoxCenter k L_C N_g α)‖
          ≤ L_lip * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i| := h1
        _ ≤ L_lip * (2 * (k : ℝ) * (L_C / (N_g : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum hLip
        _ = 2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ) := by ring
    have hbound := norm_setIntegral_le_of_norm_le_const hfin (C := 2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) hpt
    exact hbound.trans_eq (by rw [volume_real_gridBox k hL.le N_g α])
  calc ‖∑ α ∈ Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α),
          ((∫ x in gridBox k L_C N_g α, f x) -
            (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α))‖
      ≤ ∑ α ∈ Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α),
          ‖(∫ x in gridBox k L_C N_g α, f x) -
            (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _α ∈ Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α),
          (2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * (L_C / (N_g : ℝ)) ^ (2 * k) :=
        Finset.sum_le_sum fun α hα => hbox_err α (Finset.mem_filter.mp hα).2
    _ = ((Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α)).card : ℝ) *
          ((2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * (L_C / (N_g : ℝ)) ^ (2 * k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N_g : ℝ) ^ (2 * k)) *
          ((2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * (L_C / (N_g : ℝ)) ^ (2 * k)) := by
        gcongr
        have hc : (Finset.univ.filter (fun α : Fin (2 * k) → Fin N_g => ¬ IsCoincident a₁ a₂ α)).card ≤
            N_g ^ (2 * k) := by
          calc _ ≤ (Finset.univ : Finset (Fin (2 * k) → Fin N_g)).card := Finset.card_filter_le _ _
            _ = N_g ^ (2 * k) := by simp
        exact_mod_cast hc
    _ = (2 * (k : ℝ) * L_lip * L_C / (N_g : ℝ)) * L_C ^ (2 * k) := by
        rw [div_pow]
        field_simp [hNpos.ne']

/-- **Full order-`k` Riemann-sum error on `[0, L_C)^{2k}`.**
    Combines the coincident-cell measure bound (where `‖f‖ ≤ B_k`) and the off-diagonal
    Lipschitz bound (where `f` is `L_lip_k`-coordinate-Lipschitz). -/
theorem grid_order_k_riemann_error_le (k N_g : ℕ) (hN : 0 < N_g) {L_C B_k L_lip_k : ℝ}
    (hL : 0 < L_C) (hB : 0 ≤ B_k) (hLip : 0 ≤ L_lip_k) (a₁ a₂ : Fin N_g)
    (f : (Fin (2 * k) → ℝ) → ℂ)
    (hf_int : IntegrableOn f (gridCube k L_C) volume)
    (hf_bnd : ∀ x ∈ gridCube k L_C, ‖f x‖ ≤ B_k)
    (hf_lip : ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖f x - f (gridBoxCenter k L_C N_g α)‖ ≤
          L_lip_k * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    ‖(∫ x in gridCube k L_C, f x) - gridRiemannSum k L_C N_g f‖ ≤
      (2 * (2 * (k : ℝ) + 2) ^ 2 * B_k + 2 * (k : ℝ) * L_lip_k * L_C) *
        L_C ^ (2 * k) / (N_g : ℝ) := by
  have hNpos : (0 : ℝ) < (N_g : ℝ) := Nat.cast_pos.mpr hN
  have hbox_sub : ∀ α : Fin (2 * k) → Fin N_g, gridBox k L_C N_g α ⊆ gridCube k L_C := fun α => by
    rw [← iUnion_gridBox k hL hN]
    exact Set.subset_iUnion _ α
  have hdecomp : (∫ x in gridCube k L_C, f x) =
      ∑ α : Fin (2 * k) → Fin N_g, ∫ x in gridBox k L_C N_g α, f x := by
    have hcube : gridCube k L_C = ⋃ α ∈ (Finset.univ : Finset (Fin (2 * k) → Fin N_g)),
        gridBox k L_C N_g α := by
      simp [iUnion_gridBox k hL hN]
    rw [hcube, integral_biUnion_finset Finset.univ
      (fun α _ => measurableSet_gridBox k L_C N_g α)
      (fun α _ β _ hne => gridBox_disjoint k hL hN hne)
      (fun α _ => hf_int.mono_set (hbox_sub α))]
  rw [hdecomp, gridRiemannSum, ← Finset.sum_sub_distrib]
  set term : (Fin (2 * k) → Fin N_g) → ℂ := fun α =>
    (∫ x in gridBox k L_C N_g α, f x) -
      (((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α)
  have hsplit : (∑ α : Fin (2 * k) → Fin N_g, term α) =
      (∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), term α) +
      (∑ α ∈ Finset.univ.filter (fun α => ¬ IsCoincident a₁ a₂ α), term α) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hoff := grid_off_diag_riemann_error_le k N_g hN hL hLip a₁ a₂ f hf_int hf_lip
  have hcoinc : ‖∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), term α‖ ≤
      2 * (2 * (k : ℝ) + 2) ^ 2 * B_k * L_C ^ (2 * k) / (N_g : ℝ) := by
    have hbox_coinc : ∀ α : Fin (2 * k) → Fin N_g,
        ‖term α‖ ≤ 2 * B_k * (L_C / (N_g : ℝ)) ^ (2 * k) := fun α => by
      have hfin : volume (gridBox k L_C N_g α) < ⊤ := by
        rw [volume_gridBox k hL.le N_g α]
        exact ENNReal.ofReal_lt_top
      have h1 : ‖∫ x in gridBox k L_C N_g α, f x‖ ≤ B_k * (L_C / (N_g : ℝ)) ^ (2 * k) := by
        have h := norm_setIntegral_le_of_norm_le_const hfin
          (fun x hx => hf_bnd x (hbox_sub α hx))
        exact h.trans_eq (by rw [volume_real_gridBox k hL.le N_g α])
      have h2 : ‖(((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α)‖ ≤
          B_k * (L_C / (N_g : ℝ)) ^ (2 * k) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hfb := hf_bnd _ (hbox_sub α (gridBoxCenter_mem_gridBox k hL hN α))
        nlinarith [pow_nonneg (div_nonneg hL.le hNpos.le) (2 * k)]
      have htri := norm_sub_le (∫ x in gridBox k L_C N_g α, f x)
        ((((L_C / (N_g : ℝ)) ^ (2 * k) : ℝ) : ℂ) * f (gridBoxCenter k L_C N_g α))
      linarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hempty : Finset.univ.filter (IsCoincident (k := 0) a₁ a₂) = ∅ := by
        ext α; simp [IsCoincident]
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
    · calc ‖∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), term α‖
          ≤ ∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), ‖term α‖ := norm_sum_le _ _
        _ ≤ ∑ _α ∈ Finset.univ.filter (IsCoincident a₁ a₂),
              2 * B_k * (L_C / (N_g : ℝ)) ^ (2 * k) :=
            Finset.sum_le_sum fun α _ => hbox_coinc α
        _ = ((Finset.univ.filter (IsCoincident (k := k) a₁ a₂)).card : ℝ) *
              (2 * B_k * (L_C / (N_g : ℝ)) ^ (2 * k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (k : ℝ) + 2) ^ 2 * (N_g : ℝ) ^ (2 * k - 1)) *
              (2 * B_k * (L_C / (N_g : ℝ)) ^ (2 * k)) := by
            gcongr
            exact_mod_cast card_coincident_le hk a₁ a₂
        _ = 2 * (2 * (k : ℝ) + 2) ^ 2 * B_k * L_C ^ (2 * k) / (N_g : ℝ) := by
            have hNpow : (N_g : ℝ) ^ (2 * k) = (N_g : ℝ) ^ (2 * k - 1) * (N_g : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [div_pow, hNpow]
            field_simp [hNpos.ne']
  have htri := norm_add_le (∑ α ∈ Finset.univ.filter (IsCoincident a₁ a₂), term α)
    (∑ α ∈ Finset.univ.filter (fun α => ¬ IsCoincident a₁ a₂ α), term α)
  have hsum : 2 * (2 * (k : ℝ) + 2) ^ 2 * B_k * L_C ^ (2 * k) / (N_g : ℝ) +
      (2 * (k : ℝ) * L_lip_k * L_C / (N_g : ℝ)) * L_C ^ (2 * k) =
      (2 * (2 * (k : ℝ) + 2) ^ 2 * B_k + 2 * (k : ℝ) * L_lip_k * L_C) *
        L_C ^ (2 * k) / (N_g : ℝ) := by ring
  linarith

/-- Grid resolution `N_g = ⌈640 * (1 + L_lip * L_C) / η⌉₊`. -/
def gridSize (L_lip L_C η : ℝ) : ℕ :=
  ⌈640 * (1 + L_lip * L_C) / η⌉₊

lemma sum_k_mul_pow_div_factorial_le {A : ℝ} (hA : 0 ≤ A) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k / (k.factorial : ℝ) ≤ A * Real.exp A := by
  have hshift : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k / (k.factorial : ℝ) =
      A * ∑ j ∈ Finset.range K, A ^ j / (j.factorial : ℝ) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_div, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', Nat.factorial_succ]
    push_cast
    field_simp
  rw [hshift]
  gcongr
  exact sum_le_hasSum _ (fun j _ => by positivity) (Hyb.hasSum_exp A)

lemma sum_k_sq_mul_pow_div_factorial_le {A : ℝ} (hA : 0 ≤ A) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((k : ℝ) ^ 2) * A ^ k / (k.factorial : ℝ) ≤
      (A ^ 2 + A) * Real.exp A := by
  have h1 : ∀ k : ℕ, ((k : ℝ) ^ 2) * A ^ k / (k.factorial : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * A ^ k / (k.factorial : ℝ) +
        (k : ℝ) * A ^ k / (k.factorial : ℝ) := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * ((k : ℝ) - 1) * A ^ k / (k.factorial : ℝ) ≤
      A ^ 2 * Real.exp A := by
    cases K with
    | zero => simp; positivity
    | succ K' =>
      have hshift : ∑ k ∈ Finset.range (K' + 2),
          (k : ℝ) * ((k : ℝ) - 1) * A ^ k / (k.factorial : ℝ) =
          A ^ 2 * ∑ j ∈ Finset.range K', A ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, zero_add, Nat.cast_one, sub_self,
          mul_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show j + 1 + 1 = j + 2 from rfl, pow_add, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : ((j : ℝ) + 2) ≠ 0 := by positivity
        have hne3 : (j.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3]
        ring
      rw [hshift]
      gcongr
      exact sum_le_hasSum _ (fun j _ => by positivity) (Hyb.hasSum_exp A)
  have h3 := sum_k_mul_pow_div_factorial_le hA K
  linarith

lemma sum_coinc_weight_le {A : ℝ} (hA0 : 0 ≤ A) (hA4 : A ≤ 1 / 4) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ) ≤ 10 := by
  have hexp : Real.exp A ≤ 4 / 3 := (Real.exp_le_exp.mpr hA4).trans exp_quarter_le
  have hsplit : ∀ k : ℕ, (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ) =
      4 * (((k : ℝ) ^ 2) * A ^ k / (k.factorial : ℝ)) +
      8 * ((k : ℝ) * A ^ k / (k.factorial : ℝ)) +
      4 * (A ^ k / (k.factorial : ℝ)) := fun k => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ k ∈ Finset.range (K + 1), A ^ k / (k.factorial : ℝ) ≤ Real.exp A :=
    sum_le_hasSum _ (fun k _ => by positivity) (Hyb.hasSum_exp A)
  have h1 := sum_k_mul_pow_div_factorial_le hA0 K
  have h2 := sum_k_sq_mul_pow_div_factorial_le hA0 K
  have hA2 : A ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith [Real.exp_pos A]

/-- **Total grid Riemann-sum error for the `K`-truncated hybridization expansion.**
    When `B_Δ * L_C^2 ≤ 1/4` (e.g. `q / 4 ≤ 1/16`), choosing `N_g ≥ gridSize L_lip L_C η` bounds
    the total discretization error summed over `k = 0..K` with factorial weights `1/k!` by
    `η / 32` (and hence `≤ η / 2`). -/
theorem dmft_grid_riemann_error_le (K N_g : ℕ) {L_C L_lip B_Δ η : ℝ}
    (hL : 0 < L_C) (hLip : 0 ≤ L_lip) (hB : 0 ≤ B_Δ) (hA4 : B_Δ * L_C ^ 2 ≤ 1 / 4)
    (hη0 : 0 < η) (hN_ge : gridSize L_lip L_C η ≤ N_g) (a₁ a₂ : Fin N_g)
    (f : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ)
    (hf_int : ∀ k ≤ K, IntegrableOn (f k) (gridCube k L_C) volume)
    (hf_bnd : ∀ k ≤ K, ∀ x ∈ gridCube k L_C, ‖f k x‖ ≤ B_Δ ^ k)
    (hf_lip : ∀ k ≤ K, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖f k x - f k (gridBoxCenter k L_C N_g α)‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    ‖(∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, f k x)) -
      (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)))‖ ≤
      η / 32 := by
  have hNreal : 640 * (1 + L_lip * L_C) / η ≤ (N_g : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN_ge)
  have hNpos : (0 : ℝ) < (N_g : ℝ) := lt_of_lt_of_le (by positivity) hNreal
  have hN : 0 < N_g := by exact_mod_cast hNpos
  set A : ℝ := B_Δ * L_C ^ 2
  have hA0 : 0 ≤ A := by positivity
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (K + 1),
      ‖(k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
        (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)‖ ≤
      (2 * ((2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
        4 * L_lip * L_C * ((k : ℝ) * A ^ k / (k.factorial : ℝ))) / (N_g : ℝ) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have herr := grid_order_k_riemann_error_le k N_g hN hL (pow_nonneg hB k)
      (by positivity : 0 ≤ 2 * L_lip * B_Δ ^ k) a₁ a₂ (f k)
      (hf_int k hkK) (hf_bnd k hkK) (hf_lip k hkK)
    have hpow : B_Δ ^ k * L_C ^ (2 * k) = A ^ k := by
      rw [pow_mul, ← mul_pow]
    calc (k.factorial : ℝ)⁻¹ * ‖(∫ x in gridCube k L_C, f k x) - gridRiemannSum k L_C N_g (f k)‖
        ≤ (k.factorial : ℝ)⁻¹ *
            ((2 * (2 * (k : ℝ) + 2) ^ 2 * B_Δ ^ k + 2 * (k : ℝ) * (2 * L_lip * B_Δ ^ k) * L_C) *
              L_C ^ (2 * k) / (N_g : ℝ)) := by gcongr
      _ = (2 * ((2 * (k : ℝ) + 2) ^ 2 * (B_Δ ^ k * L_C ^ (2 * k)) / (k.factorial : ℝ)) +
            4 * L_lip * L_C * ((k : ℝ) * (B_Δ ^ k * L_C ^ (2 * k)) / (k.factorial : ℝ))) /
            (N_g : ℝ) := by ring
      _ = _ := by rw [hpow]
  have hsum1 := sum_coinc_weight_le hA0 hA4 K
  have hsum2 := sum_k_mul_pow_div_factorial_le hA0 K
  have hexp : Real.exp A ≤ 4 / 3 := (Real.exp_le_exp.mpr hA4).trans exp_quarter_le
  have hAexp : A * Real.exp A ≤ 1 / 3 := by nlinarith
  calc ‖∑ k ∈ Finset.range (K + 1),
          ((k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
            (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k))‖
      ≤ ∑ k ∈ Finset.range (K + 1),
          ‖(k.factorial : ℂ)⁻¹ * (∫ x in gridCube k L_C, f k x) -
            (k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (f k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          (2 * ((2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
            4 * L_lip * L_C * ((k : ℝ) * A ^ k / (k.factorial : ℝ))) / (N_g : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (2 * (∑ k ∈ Finset.range (K + 1), (2 * (k : ℝ) + 2) ^ 2 * A ^ k / (k.factorial : ℝ)) +
          4 * L_lip * L_C * (∑ k ∈ Finset.range (K + 1), (k : ℝ) * A ^ k / (k.factorial : ℝ))) /
          (N_g : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * 10 + 4 * L_lip * L_C * (1 / 3)) / (N_g : ℝ) := by
        gcongr
        exact hsum2.trans hAexp
    _ ≤ (20 * (1 + L_lip * L_C)) / (N_g : ℝ) := by
        gcongr
        nlinarith
    _ ≤ η / 32 := by
        rw [div_le_iff₀ hNpos]
        rw [div_le_iff₀ hη0] at hNreal
        linarith

/-- **Ratio grid discretization error bound (`≤ η / 2`).**
    Given normalized `K`-truncated numerator and denominator integrals (`fD 0 _ = 1`) and their
    grid Riemann sums, the discretized ratio differs from the continuous truncated ratio by at
    most `η / 2`. -/
theorem dmft_ratio_grid_error_le (K N_g : ℕ) {L_C L_lip B_Δ η : ℝ}
    (hL : 0 < L_C) (hLip : 0 ≤ L_lip) (hB : 0 ≤ B_Δ) (hA4 : B_Δ * L_C ^ 2 ≤ 1 / 4)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hN_ge : gridSize L_lip L_C η ≤ N_g) (a₁ a₂ : Fin N_g)
    (fN fD : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ)
    (hfN_int : ∀ k ≤ K, IntegrableOn (fN k) (gridCube k L_C) volume)
    (hfD_int : ∀ k ≤ K, IntegrableOn (fD k) (gridCube k L_C) volume)
    (hfD0 : ∀ x, fD 0 x = 1)
    (hfN_bnd : ∀ k ≤ K, ∀ x ∈ gridCube k L_C, ‖fN k x‖ ≤ B_Δ ^ k)
    (hfD_bnd : ∀ k ≤ K, ∀ x ∈ gridCube k L_C, ‖fD k x‖ ≤ B_Δ ^ k)
    (hfN_lip : ∀ k ≤ K, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖fN k x - fN k (gridBoxCenter k L_C N_g α)‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|)
    (hfD_lip : ∀ k ≤ K, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖fD k x - fD k (gridBoxCenter k L_C N_g α)‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    let NK := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, fN k x)
    let ZK := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, fD k x)
    let NKd := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (fN k))
    let ZKd := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (fD k))
    ZK ≠ 0 ∧ ZKd ≠ 0 ∧ ‖NK / ZK - NKd / ZKd‖ ≤ η / 2 := by
  intro NK ZK NKd ZKd
  set A : ℝ := B_Δ * L_C ^ 2
  have hA0 : 0 ≤ A := by positivity
  have hexp : Real.exp A ≤ 4 / 3 := (Real.exp_le_exp.mpr hA4).trans exp_quarter_le
  have hvol : ∀ k : ℕ, volume (gridCube k L_C) = ENNReal.ofReal (L_C ^ (2 * k)) := fun k => by
    unfold gridCube
    change Measure.pi (fun _ : Fin (2 * k) => (volume : Measure ℝ))
        (Set.univ.pi fun _ => Set.Ico 0 L_C) = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow hL.le (2 * k)).symm
  have hvol_real : ∀ k : ℕ, Measure.real volume (gridCube k L_C) = L_C ^ (2 * k) := fun k => by
    rw [Measure.real, hvol k, ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  have hint_bnd : ∀ (g : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ),
      (∀ k ≤ K, ∀ x ∈ gridCube k L_C, ‖g k x‖ ≤ B_Δ ^ k) →
      ∀ k ≤ K, ‖(k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, g k x‖ ≤ A ^ k / (k.factorial : ℝ) := by
    intro g hg k hk
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hfin : volume (gridCube k L_C) < ⊤ := by rw [hvol k]; exact ENNReal.ofReal_lt_top
    have h1 := norm_setIntegral_le_of_norm_le_const hfin (hg k hk)
    rw [hvol_real k] at h1
    have hpow : B_Δ ^ k * L_C ^ (2 * k) = A ^ k := by
      rw [pow_mul, ← mul_pow]
    rw [hpow] at h1
    calc (k.factorial : ℝ)⁻¹ * ‖∫ x in gridCube k L_C, g k x‖
        ≤ (k.factorial : ℝ)⁻¹ * A ^ k := by gcongr
      _ = A ^ k / (k.factorial : ℝ) := by ring
  have hNK_bnd : ‖NK‖ ≤ 4 / 3 := by
    calc ‖NK‖ ≤ ∑ k ∈ Finset.range (K + 1), ‖(k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, fN k x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), A ^ k / (k.factorial : ℝ) :=
          Finset.sum_le_sum fun k hk => hint_bnd fN hfN_bnd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ ≤ Real.exp A := sum_le_hasSum _ (fun k _ => by positivity) (Hyb.hasSum_exp A)
      _ ≤ 4 / 3 := hexp
  have hZK0 : ((0 : ℕ).factorial : ℂ)⁻¹ * (∫ x in gridCube 0 L_C, fD 0 x) = 1 := by
    simp_rw [hfD0]
    rw [setIntegral_const, hvol_real 0]
    simp
  have hZK_sub1 : ‖ZK - 1‖ ≤ 1 / 3 := by
    have heq : ZK - 1 = ∑ j ∈ Finset.range K,
        (((j + 1).factorial : ℂ)⁻¹ * ∫ x in gridCube (j + 1) L_C, fD (j + 1) x) := by
      simp only [ZK, Finset.sum_range_succ', hZK0, add_sub_cancel_right]
    rw [heq]
    have htail_exp : HasSum (fun j : ℕ => A ^ (j + 1) / ((j + 1).factorial : ℝ)) (Real.exp A - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr (Hyb.hasSum_exp A)
    calc ‖∑ j ∈ Finset.range K,
            (((j + 1).factorial : ℂ)⁻¹ * ∫ x in gridCube (j + 1) L_C, fD (j + 1) x)‖
        ≤ ∑ j ∈ Finset.range K,
            ‖(((j + 1).factorial : ℂ)⁻¹ * ∫ x in gridCube (j + 1) L_C, fD (j + 1) x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, A ^ (j + 1) / ((j + 1).factorial : ℝ) :=
          Finset.sum_le_sum fun j hj =>
            hint_bnd fD hfD_bnd (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      _ ≤ Real.exp A - 1 := sum_le_hasSum _ (fun j _ => by positivity) htail_exp
      _ ≤ 1 / 3 := by linarith
  have hZK_low : 2 / 3 ≤ ‖ZK‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ZK
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hNerr : ‖NK - NKd‖ ≤ η / 32 :=
    dmft_grid_riemann_error_le K N_g hL hLip hB hA4 hη0 hN_ge a₁ a₂ fN hfN_int hfN_bnd hfN_lip
  have hZerr : ‖ZK - ZKd‖ ≤ η / 32 :=
    dmft_grid_riemann_error_le K N_g hL hLip hB hA4 hη0 hN_ge a₁ a₂ fD hfD_int hfD_bnd hfD_lip
  have hZKd_low : 1 / 2 ≤ ‖ZKd‖ := by
    have h := norm_sub_norm_le ZK ZKd
    linarith
  have hZKne : ZK ≠ 0 := norm_pos_iff.mp (by linarith)
  have hZKdne : ZKd ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hZKne, hZKdne, ?_⟩
  have hid : NK / ZK - NKd / ZKd = (NK - NKd) / ZKd - (NK / ZK) * ((ZK - ZKd) / ZKd) := by
    field_simp [hZKne, hZKdne]
    ring
  rw [hid]
  have h1 : ‖(NK - NKd) / ZKd‖ ≤ η / 16 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZKdne)]
    nlinarith
  have h2 : ‖(ZK - ZKd) / ZKd‖ ≤ η / 16 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZKdne)]
    nlinarith
  have h3 : ‖NK / ZK‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZKne)]
    linarith
  have h4 : ‖(NK / ZK) * ((ZK - ZKd) / ZKd)‖ ≤ 2 * (η / 16) := by
    rw [norm_mul]
    exact mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)
  have htri := norm_sub_le ((NK - NKd) / ZKd) ((NK / ZK) * ((ZK - ZKd) / ZKd))
  linarith

/-- Map `2k` contour coordinates in `ℝ^{2k}` to `k` contour pairs in `(ℝ × ℝ)^k`. -/
def unpairCoords (k : ℕ) (x : Fin (2 * k) → ℝ) : Fin k → ℝ × ℝ :=
  fun j => (x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩)

/-- Map `k` contour pairs in `(ℝ × ℝ)^k` to `2k` contour coordinates in `ℝ^{2k}`. -/
def pairCoords (k : ℕ) (p : Fin k → ℝ × ℝ) : Fin (2 * k) → ℝ :=
  fun i => if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2

/-- Measurable equivalence `(Fin k → ℝ × ℝ) ≃ᵐ (Fin (2 * k) → ℝ)`. -/
def pairMeasEquiv (k : ℕ) : (Fin k → ℝ × ℝ) ≃ᵐ (Fin (2 * k) → ℝ) where
  toFun := pairCoords k
  invFun := unpairCoords k
  left_inv := fun p => by
    ext j
    · simp only [unpairCoords, pairCoords]
      have hmod : (2 * j.1) % 2 = 0 := by omega
      have hdiv : (2 * j.1) / 2 = j.1 := by omega
      simp [hmod, hdiv]
    · simp only [unpairCoords, pairCoords]
      have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [hdiv]
  right_inv := fun x => by
    ext i
    simp only [pairCoords, unpairCoords]
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun p : Fin k → ℝ × ℝ =>
      if i.1 % 2 = 0 then (p ⟨i.1 / 2, by omega⟩).1 else (p ⟨i.1 / 2, by omega⟩).2)
    split_ifs
    · exact measurable_fst.comp (measurable_pi_apply _)
    · exact measurable_snd.comp (measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)

lemma prod_fin_two_mul {α : Type*} [CommMonoid α] (k : ℕ) (f : Fin (2 * k) → α) :
    (∏ j : Fin k, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩) =
      ∏ i : Fin (2 * k), f i := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨j, hj⟩, ⟨b, hb⟩⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp; omega }
  rw [← e.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  rfl

lemma measure_restrict_gridCube (k : ℕ) (L_C : ℝ) :
    (volume : Measure (Fin (2 * k) → ℝ)).restrict (gridCube k L_C) =
      Measure.pi fun _ : Fin (2 * k) => (volume : Measure ℝ).restrict (Set.Ico 0 L_C) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ gridCube k L_C = Set.univ.pi fun i => s i ∩ Set.Ico 0 L_C := by
    ext x
    simp [gridCube, forall_and]
  rw [hinter]
  change Measure.pi (fun _ : Fin (2 * k) => (volume : Measure ℝ))
      (Set.univ.pi fun i => s i ∩ Set.Ico 0 L_C) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

lemma measurePreserving_pairMeasEquiv (k : ℕ) (L_C : ℝ) :
    MeasurePreserving (pairMeasEquiv k)
      (Hyb.pm ((volume : Measure ℝ).restrict (Set.Ico 0 L_C)) k)
      ((volume : Measure (Fin (2 * k) → ℝ)).restrict (gridCube k L_C)) := by
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ico 0 L_C)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  refine ⟨(pairMeasEquiv k).measurable, ?_⟩
  rw [measure_restrict_gridCube k L_C]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (pairMeasEquiv k).measurable (MeasurableSet.univ_pi hs)]
  have hpre : pairMeasEquiv k ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin k => s ⟨2 * j.1, by omega⟩ ×ˢ s ⟨2 * j.1 + 1, by omega⟩ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      pairMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, pairCoords]
    constructor
    · intro h j
      have h1 := h ⟨2 * j.1, by omega⟩
      have h2 := h ⟨2 * j.1 + 1, by omega⟩
      have hm1 : (2 * j.1) % 2 = 0 := by omega
      have hd1 : (2 * j.1) / 2 = j.1 := by omega
      have hm2 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      have hd2 : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp only [hm1, ite_true, hd1, Fin.eta] at h1
      simp only [hm2, ite_false, hd2, Fin.eta] at h2
      exact ⟨h1, h2⟩
    · intro h i
      split_ifs with hmod
      · have h1 := (h ⟨i.1 / 2, by omega⟩).1
        have hi : (⟨2 * (i.1 / 2), by omega⟩ : Fin (2 * k)) = i := by
          apply Fin.ext; dsimp; omega
        rwa [hi] at h1
      · have h2 := (h ⟨i.1 / 2, by omega⟩).2
        have hi : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin (2 * k)) = i := by
          apply Fin.ext; dsimp; omega
        rwa [hi] at h2
  rw [hpre, Hyb.pm, Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  exact prod_fin_two_mul k (fun i => μ₀ (s i))

/-- **End-to-end truncated + grid solver error bound (`≤ η`) for `Hyb.hyb` on `[0, L_C)`.**
    Combines Section 1 (`hyb_ratio_trunc_le_half`, error `≤ η / 2`) with Section 2
    (`dmft_ratio_grid_error_le`, error `≤ η / 2`) via the measure-preserving coordinate bridge
    `measurePreserving_pairMeasEquiv`. -/
theorem hyb_grid_total_error_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Hyb.Contour) {L_C L_lip B_Δ η : ℝ} (hL : 0 < L_C) (hLip : 0 ≤ L_lip) (hB : 0 ≤ B_Δ)
    (hA4 : B_Δ * L_C ^ 2 ≤ 1 / 4) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {Δ : ℝ × ℝ → ℂ} (hΔ_int : Integrable Δ (((volume : Measure ℝ).restrict (Set.Ico 0 L_C)).prod
        ((volume : Measure ℝ).restrict (Set.Ico 0 L_C))))
    (hΔ_bnd : ∀ u, u.1 ∈ Set.Ico 0 L_C → u.2 ∈ Set.Ico 0 L_C → ‖Δ u‖ ≤ B_Δ)
    {X : List (Hyb.Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {N_g : ℕ} (hN_ge : gridSize L_lip L_C η ≤ N_g) (a₁ a₂ : Fin N_g)
    (hN_lip : ∀ k ≤ truncOrder η, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖((∏ j : Fin k, Δ (unpairCoords k x j)) *
              Hyb.ctr C H (X ++ Hyb.pairs d (unpairCoords k x)) /
              ((heat H C.β).trace.re : ℂ)) -
            ((∏ j : Fin k, Δ (unpairCoords k (gridBoxCenter k L_C N_g α) j)) *
              Hyb.ctr C H (X ++ Hyb.pairs d (unpairCoords k (gridBoxCenter k L_C N_g α))) /
              ((heat H C.β).trace.re : ℂ))‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|)
    (hD_lip : ∀ k ≤ truncOrder η, ∀ α : Fin (2 * k) → Fin N_g, ¬ IsCoincident a₁ a₂ α →
      ∀ x ∈ gridBox k L_C N_g α,
        ‖((∏ j : Fin k, Δ (unpairCoords k x j)) *
              Hyb.ctr C H ([] ++ Hyb.pairs d (unpairCoords k x)) /
              ((heat H C.β).trace.re : ℂ)) -
            ((∏ j : Fin k, Δ (unpairCoords k (gridBoxCenter k L_C N_g α) j)) *
              Hyb.ctr C H ([] ++ Hyb.pairs d (unpairCoords k (gridBoxCenter k L_C N_g α))) /
              ((heat H C.β).trace.re : ℂ))‖ ≤
          (2 * L_lip * B_Δ ^ k) * ∑ i : Fin (2 * k), |x i - gridBoxCenter k L_C N_g α i|) :
    let μ := (volume : Measure ℝ).restrict (Set.Ico 0 L_C)
    let K := truncOrder η
    let fN : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ := fun k x =>
      (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H (X ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ)
    let fD : (k : ℕ) → (Fin (2 * k) → ℝ) → ℂ := fun k x =>
      (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H ([] ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ)
    let NKd := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (fN k))
    let ZKd := ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * gridRiemannSum k L_C N_g (fD k))
    Hyb.hyb C μ H d Δ [] ≠ 0 ∧ ZKd ≠ 0 ∧
      ‖Hyb.hyb C μ H d Δ X / Hyb.hyb C μ H d Δ [] - NKd / ZKd‖ ≤ η := by
  intro μ K fN fD NKd ZKd
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hZ0 : 0 < (heat H C.β).trace.re := trace_heat_re_pos hH C.β
  have hZ0c : ((heat H C.β).trace.re : ℂ) ≠ 0 := by exact_mod_cast hZ0.ne'
  have hKnorm : Hyb.knorm μ Δ ≤ 1 / 4 := by
    unfold Hyb.knorm
    have hae : ∀ᵐ u ∂(μ.prod μ), ‖Δ u‖ ≤ B_Δ := by
      rw [show μ.prod μ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.Ico 0 L_C ×ˢ Set.Ico 0 L_C) from Measure.prod_restrict _ _,
          ae_restrict_iff' (measurableSet_Ico.prod measurableSet_Ico)]
      exact Filter.Eventually.of_forall fun u hu => hΔ_bnd u hu.1 hu.2
    have h1 : ∫ u, ‖Δ u‖ ∂(μ.prod μ) ≤ ∫ _u, B_Δ ∂(μ.prod μ) :=
      integral_mono_ae hΔ_int.norm (integrable_const B_Δ) hae
    rw [integral_const] at h1
    have hvol : Measure.real (μ.prod μ) Set.univ = L_C ^ 2 := by
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_mul hL.le, ENNReal.toReal_ofReal (mul_nonneg hL.le hL.le), sq]
    rw [hvol, smul_eq_mul] at h1
    nlinarith
  obtain ⟨hZne, hZKne, htrunc_err⟩ :=
    hyb_ratio_trunc_le_half C μ hH hd hΔ_int hX hKnorm hη0 hη1
  have hterm_bridge : ∀ (Y : List (Hyb.Ins n)) (hY : ∀ x ∈ Y, ‖x.op‖ ≤ 1) (k : ℕ),
      IntegrableOn (fun x => (∏ j : Fin k, Δ (unpairCoords k x j)) *
          Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ))
        (gridCube k L_C) volume ∧
      Hyb.term C μ H d Δ Y k / ((heat H C.β).trace.re : ℂ) =
        (k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C,
          (∏ j : Fin k, Δ (unpairCoords k x j)) *
            Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ) := by
    intro Y hY k
    have hmp := measurePreserving_pairMeasEquiv k L_C
    have hint_pm : Integrable (fun p => (∏ j : Fin k, Δ (p j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d p) / ((heat H C.β).trace.re : ℂ)) (Hyb.pm μ k) :=
      (Hyb.integrable_term C μ hH hd hΔ_int hY k).div_const _
    have hcomp : (fun x => (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ)) ∘
        pairMeasEquiv k =
        fun p => (∏ j : Fin k, Δ (p j)) *
          Hyb.ctr C H (Y ++ Hyb.pairs d p) / ((heat H C.β).trace.re : ℂ) := by
      ext p
      simp only [Function.comp_apply]
      have hinv : unpairCoords k (pairMeasEquiv k p) = p := (pairMeasEquiv k).left_inv p
      rw [hinv]
    have hint_cube : IntegrableOn (fun x => (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ))
        (gridCube k L_C) volume := by
      unfold IntegrableOn
      rw [← hmp.integrable_comp_emb (pairMeasEquiv k).measurableEmbedding, hcomp]
      exact hint_pm
    refine ⟨hint_cube, ?_⟩
    have hint_eq := hmp.integral_comp (pairMeasEquiv k).measurableEmbedding
      (fun x => (∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ))
    have hint_eq' : ∫ p, ((∏ j : Fin k, Δ (p j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d p) / ((heat H C.β).trace.re : ℂ)) ∂Hyb.pm μ k =
        ∫ x in gridCube k L_C, (∏ j : Fin k, Δ (unpairCoords k x j)) *
          Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ) := by
      have hfun : (fun p : Fin k → ℝ × ℝ => (∏ j : Fin k, Δ (p j)) *
          Hyb.ctr C H (Y ++ Hyb.pairs d p) / ((heat H C.β).trace.re : ℂ)) =
          fun p => (∏ j : Fin k, Δ (unpairCoords k (pairMeasEquiv k p) j)) *
            Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k (pairMeasEquiv k p))) /
            ((heat H C.β).trace.re : ℂ) := by
        funext p
        rw [show unpairCoords k (pairMeasEquiv k p) = p from (pairMeasEquiv k).left_inv p]
      rw [hfun]
      exact hint_eq
    unfold Hyb.term
    rw [mul_div_assoc, ← integral_div, hint_eq']
  have hfN_int : ∀ k ≤ K, IntegrableOn (fN k) (gridCube k L_C) volume :=
    fun k _ => (hterm_bridge X hX k).1
  have hfD_int : ∀ k ≤ K, IntegrableOn (fD k) (gridCube k L_C) volume :=
    fun k _ => (hterm_bridge [] (by simp) k).1
  have hfD0 : ∀ x, fD 0 x = 1 := fun x => by
    simp only [fD, Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.nil_append]
    have hp : Hyb.pairs d (unpairCoords 0 x) = [] := by simp [Hyb.pairs]
    rw [hp]
    simp only [Hyb.ctr, Hyb.inv, pow_zero, one_mul, Hyb.tsort, List.insertionSort_nil,
      List.map_nil, List.prod_nil, mul_one]
    rw [trace_heat_eq_re hH C.β]
    exact div_self hZ0c
  have hf_bnd : ∀ (Y : List (Hyb.Ins n)) (hY : ∀ x ∈ Y, ‖x.op‖ ≤ 1) (k : ℕ)
      (x : Fin (2 * k) → ℝ), x ∈ gridCube k L_C →
      ‖(∏ j : Fin k, Δ (unpairCoords k x j)) *
        Hyb.ctr C H (Y ++ Hyb.pairs d (unpairCoords k x)) / ((heat H C.β).trace.re : ℂ)‖ ≤
      B_Δ ^ k := by
    intro Y hY k x hx
    rw [norm_div, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg hZ0.le]
    have hprod : (∏ j : Fin k, ‖Δ (unpairCoords k x j)‖) ≤ B_Δ ^ k := by
      calc ∏ j : Fin k, ‖Δ (unpairCoords k x j)‖
          ≤ ∏ _j : Fin k, B_Δ := by
            gcongr with j _
            exact hΔ_bnd _ (hx ⟨2 * j.1, by omega⟩ (Set.mem_univ _))
              (hx ⟨2 * j.1 + 1, by omega⟩ (Set.mem_univ _))
        _ = B_Δ ^ k := by simp
    have hctr := Hyb.norm_ctr_pairs_le C hH hd hY (unpairCoords k x)
    rw [div_le_iff₀ hZ0]
    exact mul_le_mul hprod hctr (norm_nonneg _) (pow_nonneg hB k)
  obtain ⟨hZK_ne', hZKd_ne, hgrid_err⟩ := dmft_ratio_grid_error_le K N_g hL hLip hB hA4 hη0 hη1
    hN_ge a₁ a₂ fN fD hfN_int hfD_int hfD0
    (fun k _ x hx => hf_bnd X hX k x hx)
    (fun k _ x hx => hf_bnd [] (by simp) k x hx)
    hN_lip hD_lip
  have hNK_eq : (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, fN k x)) =
      hybTrunc C μ H d Δ X K / ((heat H C.β).trace.re : ℂ) := by
    unfold hybTrunc
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ((hterm_bridge X hX k).2).symm
  have hZK_eq : (∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹ * ∫ x in gridCube k L_C, fD k x)) =
      hybTrunc C μ H d Δ [] K / ((heat H C.β).trace.re : ℂ) := by
    unfold hybTrunc
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ((hterm_bridge [] (by simp) k).2).symm
  rw [hNK_eq, hZK_eq, div_div_div_cancel_right₀ hZ0c] at hgrid_err
  refine ⟨hZne, hZKd_ne, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Hyb.hyb C μ H d Δ X / Hyb.hyb C μ H d Δ [])
    (hybTrunc C μ H d Δ X K / hybTrunc C μ H d Δ [] K)
    (NKd / ZKd)
  linarith

end GridDiscretization

/-! ## Section 3: Unconditional Contractive DMFT Convergence & Runtime Bound -/

section Runtime

/-- Number of self-consistent DMFT iterations `R = ⌈log(1/δ) / log(1/q)⌉₊`. -/
def dmftIterCount (q δ : ℝ) : ℕ :=
  ⌈Real.log (1 / δ) / Real.log (1 / q)⌉₊

/-- Total arithmetic operation count of `R` iterations of the `K`-truncated `N_g`-grid solver
    for an impurity Hilbert space of dimension `d_imp`. -/
def dmftOpCount (R N_g K d_imp : ℕ) : ℕ :=
  R * N_g ^ 2 * (∑ k ∈ Finset.range (K + 1), N_g ^ (2 * k) * (k + 1) * d_imp ^ 3)

/-- **Unconditional contractive DMFT convergence (zero sectoriality assumption).**
    In the contractive regime `0 < q = 4 * n_s * t_*^2 * L_C^2 ≤ 1/4`, starting from `Δ^{(0)} = 0`
    with per-iteration solver error `η ≤ δ / 2` (achievable unconditionally via the `K`-truncated
    `N_g`-grid hybridization solver of Sections 1–2), there is a unique fixed point `Δ^*` in the
    ball `n_s * ‖Δ‖ ≤ 1/8`, all approximate iterates stay inside the ball, and after
    `R ≥ ⌈log(1/δ) / log(1/q)⌉₊` iterations the Green's function error satisfies
    `‖G(Δ̃^{(R)}) - G(Δ^*)‖ ≤ δ`. -/
theorem dmft_unconditional_converges
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : F →ₗ[ℝ] E} {n_s tStar L_C δ η : ℝ} {G : E → F}
    (hJ : ∀ g, ‖J g‖ ≤ L_C ^ 2 * ‖g‖)
    (hns : 0 < n_s)
    (hG : ∀ Δ Δ', n_s * ‖Δ‖ ≤ 1 / 8 → n_s * ‖Δ'‖ ≤ 1 / 8 → ‖G Δ - G Δ'‖ ≤ 4 * n_s * ‖Δ - Δ'‖)
    (hG0 : ‖G 0‖ ≤ 1)
    (hq0 : 0 < dmftRate n_s tStar L_C)
    (hq : dmftRate n_s tStar L_C ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hη : η ≤ δ / 2)
    {Δt : ℕ → E} {Gt : ℕ → F} {R : ℕ}
    (hR : dmftIterCount (dmftRate n_s tStar L_C) δ ≤ R)
    (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = tStar ^ 2 • J (Gt r)) :
    ∃! Δs : E, (n_s * ‖Δs‖ ≤ 1 / 8 ∧ dmftMap J tStar G Δs = Δs) ∧
      (∀ r ≤ R, n_s * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖G (Δt R) - G Δs‖ ≤ δ := by
  obtain ⟨Δs, ⟨hs, hfix⟩, huniq⟩ := dmft_fixed_point hJ hns hG hG0 (t := tStar) (by linarith)
  have hη_adm : η ≤ min (1 / 2) ((1 - dmftRate n_s tStar L_C) * δ / (8 * n_s * tStar ^ 2 * L_C ^ 2)) := by
    refine le_min (by linarith) ?_
    have hden_eq : 8 * n_s * tStar ^ 2 * L_C ^ 2 = 2 * dmftRate n_s tStar L_C := by
      unfold dmftRate; ring
    rw [hden_eq, le_div_iff₀ (by linarith)]
    nlinarith
  have hball := (dmft_approx_fixed_point hJ hns hG hG0 hq hδ0.le hη_adm hs hfix h0 hGt hΔt).1
  have hconv := dmft_converges hJ hns hG hG0 hq0 hq hδ0 hη_adm hs hfix hR h0 hGt hΔt
  refine ⟨Δs, ⟨⟨hs, hfix⟩, hball, hconv⟩, fun Δ' h' => huniq Δ' h'.1⟩

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [log_two_gt_half]

/-- **Unconditional quasipolynomial runtime bound.**
    For any contractive rate `0 < q ≤ 1/4`, accuracy `0 < δ < 1/2`, Lipschitz scale `L_lip ≥ 0`,
    contour length `L_C ≥ 0`, and impurity Hilbert-space dimension `d_imp`, the total arithmetic
    operation count of `R = dmftIterCount q δ` iterations with `η = δ / 2`,
    `K = truncOrder (δ / 2)`, and `N_g = gridSize L_lip L_C (δ / 2)` is bounded by
    `d_imp^3 * ((1 + L_lip * L_C) / δ)^(1080 * log(1/δ) / log(2 + log(1/δ)))`. -/
theorem dmft_unconditional_runtime_bound {q δ L_lip L_C : ℝ} {d_imp : ℕ}
    (hq0 : 0 < q) (hq : q ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hLip : 0 ≤ L_lip) (hL : 0 ≤ L_C) :
    (dmftOpCount (dmftIterCount q δ) (gridSize L_lip L_C (δ / 2))
        (truncOrder (δ / 2)) d_imp : ℝ) ≤
      (d_imp : ℝ) ^ 3 *
        ((1 + L_lip * L_C) / δ) ^
          (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ))) := by
  set X : ℝ := (1 + L_lip * L_C) / δ
  have h1LL : 1 ≤ 1 + L_lip * L_C := by nlinarith
  have hX_gt2 : 2 < X := by
    have h1 : 2 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have h2 : 1 / δ ≤ X := div_le_div_of_nonneg_right h1LL hδ0.le
    linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  set L : ℝ := Real.log (1 / δ)
  have hinvδ_gt2 : 2 < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL_gt_half : (1 / 2 : ℝ) < L := by
    have h := Real.log_lt_log (by norm_num) hinvδ_gt2
    linarith [log_two_gt_half]
  have hL_pos : 0 < L := by linarith
  have h2L_pos : 0 < Real.log (2 + L) := Real.log_pos (by linarith)
  set E : ℝ := L / Real.log (2 + L)
  -- Lower bound `E ≥ 1 / 4`
  have hE_ge : (1 / 4 : ℝ) ≤ E := by
    have hsq : Real.log (2 + L) ≤ Real.sqrt (2 + L) := log_le_sqrt (by linarith)
    have h4L : Real.sqrt (2 + L) ≤ 4 * L := by
      have h1 : 2 + L ≤ (4 * L) ^ 2 := by nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith)] at h2
    have hle : Real.log (2 + L) ≤ 4 * L := hsq.trans h4L
    rw [show E = L / Real.log (2 + L) from rfl, le_div_iff₀ h2L_pos]
    linarith
  have hE_pos : 0 < E := by linarith
  -- Bound `R`
  set R : ℕ := dmftIterCount q δ
  have hR_le : (R : ℝ) ≤ X ^ 2 := by
    have hlogq : 1 < Real.log (1 / q) := by
      have h4 : (4 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
      exact lt_of_lt_of_le log_four_gt_one (Real.log_le_log (by norm_num) h4)
    have hratio : L / Real.log (1 / q) ≤ L := div_le_self hL_pos.le hlogq.le
    have hceil : (R : ℝ) < L / Real.log (1 / q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL_le_X : L ≤ X := by
      have h1 : L ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / δ ≤ X := div_le_div_of_nonneg_right h1LL hδ0.le
      linarith
    nlinarith
  -- Bound `K`
  set K : ℕ := truncOrder (δ / 2)
  have hK_le : (K : ℝ) ≤ 38 * E := by
    have harg : 32 / (δ / 2) = 64 * (1 / δ) := by ring
    have hlog64 : Real.log (32 / (δ / 2)) = Real.log 64 + L := by
      rw [harg, Real.log_mul (by norm_num) (by positivity)]
    have h64_lt : Real.log 64 < 6 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      push_cast
      linarith
    have hlog64_pos : 0 < Real.log 64 := Real.log_pos (by norm_num)
    have hnum_le : Real.log (32 / (δ / 2)) ≤ 13 * L := by linarith
    have hden_ge : Real.log (2 + L) ≤ Real.log (2 + Real.log (32 / (δ / 2))) :=
      Real.log_le_log (by linarith) (by linarith)
    have hfrac_le : 2 * Real.log (32 / (δ / 2)) / Real.log (2 + Real.log (32 / (δ / 2))) ≤ 26 * E := by
      have h1 : 2 * Real.log (32 / (δ / 2)) / Real.log (2 + Real.log (32 / (δ / 2))) ≤
          2 * (13 * L) / Real.log (2 + L) :=
        div_le_div₀ (by positivity) (by linarith) h2L_pos hden_ge
      linarith [show 2 * (13 * L) / Real.log (2 + L) = 26 * E by simp only [E]; ring]
    have hceil : (⌈2 * Real.log (32 / (δ / 2)) / Real.log (2 + Real.log (32 / (δ / 2)))⌉₊ : ℝ) <
        2 * Real.log (32 / (δ / 2)) / Real.log (2 + Real.log (32 / (δ / 2))) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) (lt_of_lt_of_le h2L_pos hden_ge).le)
    have hK_cast : (K : ℝ) =
        (⌈2 * Real.log (32 / (δ / 2)) / Real.log (2 + Real.log (32 / (δ / 2)))⌉₊ : ℝ) + 2 := by
      simp only [K, truncOrder]
      push_cast
      ring
    linarith
  -- Bound `(K + 1)^2 ≤ X^16`
  have hK1_sq : ((K : ℝ) + 1) ^ 2 ≤ X ^ 16 := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 + L) := by
      have h : Real.log 2 ≤ Real.log (2 + L) := Real.log_le_log (by norm_num) (by linarith)
      linarith [log_two_gt_half]
    have hE_le : E ≤ 2 * L := by
      rw [show E = L / Real.log (2 + L) from rfl, div_le_iff₀ h2L_pos]
      nlinarith
    have hL_le_X : L ≤ X := by
      have h1 : L ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 1 / δ ≤ X := div_le_div_of_nonneg_right h1LL hδ0.le
      linarith
    have hK1_le : (K : ℝ) + 1 ≤ 84 * X := by
      have : (K : ℝ) + 1 ≤ 42 * E := by linarith
      nlinarith
    have h84 : (84 : ℝ) ≤ X ^ 7 := by
      have h27 : (2 : ℝ) ^ 7 ≤ X ^ 7 := pow_le_pow_left₀ (by norm_num) hX_gt2.le 7
      norm_num at h27
      linarith
    have hK1_le_X8 : (K : ℝ) + 1 ≤ X ^ 8 := by
      calc (K : ℝ) + 1 ≤ 84 * X := hK1_le
        _ ≤ X ^ 7 * X := by gcongr
        _ = X ^ 8 := by ring
    calc ((K : ℝ) + 1) ^ 2 ≤ (X ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hK1_le_X8 2
      _ = X ^ 16 := by ring
  -- Bound `N_g ≤ X^12`
  set N_g : ℕ := gridSize L_lip L_C (δ / 2)
  have hNg_ge1 : (1 : ℝ) ≤ (N_g : ℝ) := by
    have h : 640 * (1 + L_lip * L_C) / (δ / 2) ≤ (N_g : ℝ) := Nat.le_ceil _
    have h1 : 1280 * X ≤ (N_g : ℝ) := by
      simpa only [X, show 640 * (1 + L_lip * L_C) / (δ / 2) = 1280 * ((1 + L_lip * L_C) / δ) by ring] using h
    linarith
  have hNg_le : (N_g : ℝ) ≤ X ^ 12 := by
    have hceil : (N_g : ℝ) < 640 * (1 + L_lip * L_C) / (δ / 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (N_g : ℝ) ≤ 1281 * X := by
      have : 640 * (1 + L_lip * L_C) / (δ / 2) = 1280 * X := by simp only [X]; ring
      linarith
    have h1281 : (1281 : ℝ) ≤ X ^ 11 := by
      have h211 : (2 : ℝ) ^ 11 ≤ X ^ 11 := pow_le_pow_left₀ (by norm_num) hX_gt2.le 11
      norm_num at h211
      linarith
    calc (N_g : ℝ) ≤ 1281 * X := h1
      _ ≤ X ^ 11 * X := by gcongr
      _ = X ^ 12 := by ring
  -- Combine into the operation count bound
  have hsum_le : (∑ k ∈ Finset.range (K + 1),
      ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)) ≤
      (d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K)) := by
    calc ∑ k ∈ Finset.range (K + 1), ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)
        ≤ ∑ _k ∈ Finset.range (K + 1),
            ((N_g : ℝ) ^ (2 * K) * ((K : ℝ) + 1) * (d_imp : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : (N_g : ℝ) ^ (2 * k) ≤ (N_g : ℝ) ^ (2 * K) :=
            pow_le_pow_right₀ hNg_ge1 (by omega)
          have hkcast : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
          gcongr
      _ = ((K : ℝ) + 1) * ((N_g : ℝ) ^ (2 * K) * ((K : ℝ) + 1) * (d_imp : ℝ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ = (d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K)) := by ring
  have hop_cast : (dmftOpCount R N_g K d_imp : ℝ) =
      (R : ℝ) * (N_g : ℝ) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3)) := by
    unfold dmftOpCount
    push_cast
    rfl
  have hexp_nat : (24 * K + 42 : ℝ) ≤ 1080 * E := by
    have : 24 * (K : ℝ) + 42 ≤ 24 * (38 * E) + 42 * (4 * E) := by linarith
    linarith
  have hpow_le : X ^ (24 * K + 42) ≤ X ^ (1080 * E) := by
    rw [← Real.rpow_natCast X (24 * K + 42)]
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    simpa [Nat.cast_add, Nat.cast_mul] using hexp_nat
  have hNg_pow : (N_g : ℝ) ^ (2 * K + 2) ≤ X ^ (24 * K + 24) := by
    calc (N_g : ℝ) ^ (2 * K + 2) ≤ (X ^ 12) ^ (2 * K + 2) :=
          pow_le_pow_left₀ (by positivity) hNg_le _
      _ = X ^ (24 * K + 24) := by rw [← pow_mul]; congr 1; ring
  have hmain : (R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2) ≤ X ^ (1080 * E) := by
    calc (R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2)
        ≤ X ^ 2 * X ^ 16 * X ^ (24 * K + 24) := by gcongr
      _ = X ^ (24 * K + 42) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ X ^ (1080 * E) := hpow_le
  have hrhs_eq : 1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ)) = 1080 * E := by
    simp only [E, L]; ring
  rw [hop_cast, hrhs_eq]
  calc (R : ℝ) * (N_g : ℝ) ^ 2 *
        (∑ k ∈ Finset.range (K + 1),
          ((N_g : ℝ) ^ (2 * k) * ((k : ℝ) + 1) * (d_imp : ℝ) ^ 3))
      ≤ (R : ℝ) * (N_g : ℝ) ^ 2 *
          ((d_imp : ℝ) ^ 3 * (((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K))) := by gcongr
    _ = (d_imp : ℝ) ^ 3 * ((R : ℝ) * ((K : ℝ) + 1) ^ 2 * (N_g : ℝ) ^ (2 * K + 2)) := by
          rw [pow_add]; ring
    _ ≤ (d_imp : ℝ) ^ 3 * X ^ (1080 * E) := by gcongr

/-- **Strict asymptotic speedup over `exp(c * log^2 X)` (i.e. `2^{O(log^2 X)}`).**
    For every `c > 0`, there exists `δ₀ > 0` such that uniformly for all `0 < δ < δ₀` and all
    `L_lip ≥ 0, L_C ≥ 0`, our quasipolynomial runtime factor is strictly smaller than
    `exp(c * (log((1 + L_lip * L_C) / δ))^2)` (and its exponent has zero `N_orb` dependence). -/
theorem dmft_runtime_strictly_faster_than_exp_log_sq {c : ℝ} (hc : 0 < c) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {δ L_lip L_C : ℝ}, 0 < δ → δ < δ₀ → 0 ≤ L_lip → 0 ≤ L_C →
        ((1 + L_lip * L_C) / δ) ^
            (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ))) <
          Real.exp (c * (Real.log ((1 + L_lip * L_C) / δ)) ^ 2) := by
  set M₀ : ℝ := max 2 (Real.exp (1080 / c))
  set δ₀ : ℝ := Real.exp (-M₀)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_ge_exp : Real.exp (1080 / c) ≤ M₀ := le_max_right _ _
  have hδ₀_pos : 0 < δ₀ := Real.exp_pos _
  have hδ₀_lt : δ₀ < 1 / 2 := by
    have h1 : Real.exp (2 : ℝ) > 2 := by
      have := Real.exp_one_gt_d9
      have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have h2 : Real.exp (-M₀) ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-2 : ℝ) = (Real.exp (2 : ℝ))⁻¹ := Real.exp_neg 2
    have h4 : (Real.exp (2 : ℝ))⁻¹ < 1 / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
      linarith
    linarith
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt, ?_⟩
  intro δ L_lip L_C hδ0 hδlt hLip hL
  set X : ℝ := (1 + L_lip * L_C) / δ
  have h1LL : 1 ≤ 1 + L_lip * L_C := by nlinarith
  have hX_pos : 0 < X := by positivity
  have hinvδ_ge : Real.exp M₀ < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    have h1 : δ * Real.exp M₀ < δ₀ * Real.exp M₀ :=
      mul_lt_mul_of_pos_right hδlt (Real.exp_pos M₀)
    have h2 : δ₀ * Real.exp M₀ = 1 := by
      simp only [δ₀, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hL_gt : M₀ < Real.log (1 / δ) := by
    have := Real.log_lt_log (Real.exp_pos M₀) hinvδ_ge
    rwa [Real.log_exp] at this
  have hL_pos : 0 < Real.log (1 / δ) := by linarith
  have hlogX_ge : Real.log (1 / δ) ≤ Real.log X :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h1LL hδ0.le)
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hL_pos hlogX_ge
  have hden_gt : 1080 / c < Real.log (2 + Real.log (1 / δ)) := by
    have h1 : Real.exp (1080 / c) < 2 + Real.log (1 / δ) := by linarith
    have h2 := Real.log_lt_log (Real.exp_pos (1080 / c)) h1
    rwa [Real.log_exp] at h2
  have hden_pos : 0 < Real.log (2 + Real.log (1 / δ)) :=
    lt_trans (by positivity) hden_gt
  rw [Real.rpow_def_of_pos hX_pos]
  apply Real.exp_lt_exp.mpr
  have hratio_lt : 1080 / Real.log (2 + Real.log (1 / δ)) < c := by
    rw [div_lt_iff₀ hden_pos]
    rw [div_lt_iff₀ hc] at hden_gt
    linarith
  calc Real.log X * (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ)))
      = (1080 / Real.log (2 + Real.log (1 / δ))) * (Real.log X * Real.log (1 / δ)) := by ring
    _ ≤ (1080 / Real.log (2 + Real.log (1 / δ))) * (Real.log X) ^ 2 := by
        rw [sq]
        gcongr
    _ < c * (Real.log X) ^ 2 := by
        exact mul_lt_mul_of_pos_right hratio_lt (sq_pos_of_pos hlogX_pos)

/-- The ratio of the quasipolynomial exponent to `log(1/δ)` vanishes as `δ → 0⁺`. -/
theorem dmft_runtime_exponent_tendsto_zero :
    Tendsto (fun δ : ℝ =>
        (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ))) / Real.log (1 / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_inv : Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h_log : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp h_inv
  have h_shift : Tendsto (fun δ : ℝ => 2 + Real.log (1 / δ)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.tendsto_atTop_add_const_left _ 2 h_log
  have h_loglog : Tendsto (fun δ : ℝ => Real.log (2 + Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp h_shift
  have h_div : Tendsto (fun δ : ℝ => (1080 : ℝ) / Real.log (2 + Real.log (1 / δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop h_loglog
  refine h_div.congr' ?_
  filter_upwards [h_log.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with δ hδ
  have hne : Real.log (1 / δ) ≠ 0 := hδ.ne'
  field_simp [hne]

end Runtime

/-! ## Section 4: Concrete Nonvacuous Witness Instance -/

section Witness

/-- Concrete `2 × 2` fermionic annihilator `d = !![0, 1; 0, 0]`. -/
def witnessD : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete flat contour of length `1` (`β = 1`, `z t = 0`). -/
def witnessContour : Hyb.Contour where
  β := 1
  z := fun _ => 0
  anti := fun _ _ _ => le_rfl
  width := fun _ _ => by norm_num
  cont := continuous_const

/-- Concrete finite measure `volume.restrict (Set.Ico 0 1)` of mass `1`. -/
def witnessMeasure : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsFiniteMeasure witnessMeasure := by
  unfold witnessMeasure
  exact ⟨by simp⟩

/-- **Concrete nonvacuous witness instance** at `N_orb = 1`, `n_s = 2`, `d_imp = 4^1 = 4`,
    `L_C = 1`, `t_* = 1/8`, `δ = 1/10`, `L_lip = 1`:
    1. Contractive rate `q = 4 * 2 * (1/8)^2 * 1^2 = 1/8 ∈ (0, 1/4]`.
    2. Concrete contractive DMFT map `G Δ = 1/2 + Δ` on `ℂ` with unique fixed point `Δ^* = 1/126`,
       converging to error `≤ 1/10` in `R = dmftIterCount (1/8) (1/10)` steps from `Δ^{(0)} = 0`
       with zero sectoriality assumption, and satisfying the explicit runtime bound.
    3. Concrete `2 × 2` fermionic impurity (`H = 0, d = !![0, 1; 0, 0]`) with constant kernel
       `Δ = 1/16` on `[0, 1]^2` (`‖Δ‖₁ = 1/16 ≤ 1/4`), achieving `Hyb.hyb` ratio truncation error
       `≤ 1/40 = η / 2` at order `K = truncOrder (1/20)`. -/
theorem dmft_unconditional_witness :
    let N_orb : ℕ := 1
    let n_s : ℝ := 2
    let d_imp : ℕ := 4 ^ N_orb
    let L_C : ℝ := 1
    let tStar : ℝ := 1 / 8
    let δ : ℝ := 1 / 10
    let L_lip : ℝ := 1
    let q : ℝ := dmftRate n_s tStar L_C
    let G : ℂ → ℂ := fun Δ => (1 / 2 : ℂ) + Δ
    let R : ℕ := dmftIterCount q δ
    let K : ℕ := truncOrder (δ / 2)
    let N_g : ℕ := gridSize L_lip L_C (δ / 2)
    let Δt : ℕ → ℂ := fun r => Nat.rec 0 (fun _ Δ => (tStar ^ 2 : ℝ) • G Δ) r
    q = 1 / 8 ∧
    (∃! Δs : ℂ, (n_s * ‖Δs‖ ≤ 1 / 8 ∧ dmftMap LinearMap.id tStar G Δs = Δs) ∧
      (∀ r ≤ R, n_s * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖G (Δt R) - G Δs‖ ≤ δ) ∧
    (dmftOpCount R N_g K d_imp : ℝ) ≤
      (d_imp : ℝ) ^ 3 *
        ((1 + L_lip * L_C) / δ) ^
          (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ))) ∧
    ‖Hyb.hyb witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [⟨0, witnessD, true⟩] /
      Hyb.hyb witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [] -
      hybTrunc witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [⟨0, witnessD, true⟩] K /
      hybTrunc witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [] K‖ ≤ (δ / 2) / 2 := by
  intro N_orb n_s d_imp L_C tStar δ L_lip q G R K N_g Δt
  have hq_eq : q = 1 / 8 := by
    simp only [q, dmftRate, n_s, tStar, L_C]
    norm_num
  have hconv : ∃! Δs : ℂ, (n_s * ‖Δs‖ ≤ 1 / 8 ∧ dmftMap LinearMap.id tStar G Δs = Δs) ∧
      (∀ r ≤ R, n_s * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖G (Δt R) - G Δs‖ ≤ δ := by
    refine dmft_unconditional_converges (J := LinearMap.id) (n_s := n_s) (tStar := tStar)
      (L_C := L_C) (δ := δ) (η := δ / 2) (G := G) (Δt := Δt) (Gt := fun r => G (Δt r))
      (R := R) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ le_rfl le_rfl rfl ?_ ?_
    · intro g; simp [L_C]
    · norm_num [n_s]
    · intro Δ Δ' _ _
      simp only [G, add_sub_add_left_eq_sub, n_s]
      linarith [norm_nonneg (Δ - Δ')]
    · simp only [G, add_zero]
      norm_num
    · rw [show dmftRate n_s tStar L_C = q from rfl, hq_eq]; norm_num
    · rw [show dmftRate n_s tStar L_C = q from rfl, hq_eq]; norm_num
    · norm_num [δ]
    · norm_num [δ]
    · intro r _; simp [δ]; norm_num
    · intro r _; rfl
  have hrt : (dmftOpCount R N_g K d_imp : ℝ) ≤
      (d_imp : ℝ) ^ 3 *
        ((1 + L_lip * L_C) / δ) ^
          (1080 * Real.log (1 / δ) / Real.log (2 + Real.log (1 / δ))) :=
    dmft_unconditional_runtime_bound (q := q) (δ := δ) (L_lip := L_lip) (L_C := L_C)
      (d_imp := d_imp) (by rw [hq_eq]; norm_num) (by rw [hq_eq]; norm_num)
      (by norm_num [δ]) (by norm_num [δ]) (by norm_num [L_lip]) (by norm_num [L_C])
  have htrunc : ‖Hyb.hyb witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [⟨0, witnessD, true⟩] /
      Hyb.hyb witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [] -
      hybTrunc witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [⟨0, witnessD, true⟩] K /
      hybTrunc witnessContour witnessMeasure (0 : Matrix (Fin 2) (Fin 2) ℂ) witnessD
        (fun _ => (1 / 16 : ℂ)) [] K‖ ≤ (δ / 2) / 2 := by
    have hd : ‖witnessD‖ ≤ 1 := by
      simpa [witnessD, OneSlice.d] using OneSlice.norm_d_le
    have hKint : Integrable (fun _ : ℝ × ℝ => (1 / 16 : ℂ)) (witnessMeasure.prod witnessMeasure) :=
      integrable_const _
    have hKnorm : Hyb.knorm witnessMeasure (fun _ => (1 / 16 : ℂ)) ≤ 1 / 4 := by
      unfold Hyb.knorm
      rw [integral_const]
      have hvol : Measure.real (witnessMeasure.prod witnessMeasure) Set.univ = 1 := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
        simp [witnessMeasure]
      rw [hvol]
      norm_num
    exact (hyb_ratio_trunc_le_half witnessContour witnessMeasure isHermitian_zero hd hKint
      (X := [⟨0, witnessD, true⟩]) (by simp [hd]) hKnorm
      (by norm_num [δ]) (by norm_num [δ])).2.2
  exact ⟨hq_eq, hconv, hrt, htrunc⟩

end Witness

end

end ImpurityComplexity.DMFTUnconditionalRuntime
