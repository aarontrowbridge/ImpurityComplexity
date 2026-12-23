import ImpurityComplexity.ExpLemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# A product formula

If `g 0 = 1` and `g` has derivative `G` at `0`, then `g (t/n) ^ n → exp (t G)`.
-/

namespace ImpurityComplexity

open NormedSpace Filter Topology

variable {A : Type*} [NormedRing A] [NormOneClass A]

lemma norm_pow_sub_pow_le {a b : A} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ (n - 1) * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have h1 : ‖b ^ n‖ ≤ M ^ n := (norm_pow_le _ _).trans (by gcongr)
    rw [e, Nat.add_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ M * (n * M ^ (n - 1) * ‖a - b‖) + ‖a - b‖ * M ^ n := by
          gcongr
          · exact (norm_mul_le _ _).trans (by gcongr)
          · exact (norm_mul_le _ _).trans (by gcongr)
      _ = _ := by
          rcases n with _ | n
          · simp
          · simp only [Nat.add_sub_cancel]; push_cast; ring

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem tendsto_pow_exp {g : ℝ → A} {G : A} (h0 : g 0 = 1) (hg : HasDerivAt g G 0) (t : ℝ) :
    Tendsto (fun n : ℕ => g (t / n) ^ n) atTop (𝓝 (exp ((t : ℂ) • G))) := by
  -- remainder of order `o(1/n)`
  let e : ℝ → A := fun s => exp ((s : ℂ) • G)
  have he : HasDerivAt e G 0 := by
    have h1 : HasDerivAt (fun u : ℂ => exp (u • G)) G (0 : ℂ) := by
      have := hasDerivAt_exp_smul_const (𝕂 := ℂ) G (0 : ℂ)
      simpa using this
    have h2 := (show HasDerivAt (fun u : ℂ => exp (u • G)) G ((0 : ℝ) : ℂ) by simpa using h1)
    have h3 := h2.scomp (0 : ℝ) Complex.ofRealCLM.hasDerivAt
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
    exact h3
  have he0 : e 0 = 1 := by simp [e]
  have hd : HasDerivAt (fun s => g s - e s) 0 0 := (hg.sub he).congr_deriv (sub_self G)
  have ht : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat t
  have ho : Tendsto (fun n : ℕ => (n : ℝ) * ‖g (t / n) - e (t / n)‖) atTop (𝓝 0) := by
    have h1 := (hasDerivAt_iff_isLittleO.mp hd).comp_tendsto ht
    have h2 : (fun n : ℕ => g (t / n) - e (t / n)) =o[atTop] fun n : ℕ => t / (n : ℝ) := by
      simpa [Function.comp_def, h0, he0] using h1
    have h3 : (fun n : ℕ => t / (n : ℝ)) =O[atTop] fun n : ℕ => ((n : ℝ))⁻¹ :=
      Asymptotics.IsBigO.of_bound |t| (Eventually.of_forall fun n => by
        rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs])
    have h4 := (h2.trans_isBigO h3).norm_left
    have h5 := h4.tendsto_div_nhds_zero
    refine h5.congr fun n => ?_
    rw [div_inv_eq_mul, mul_comm]
  -- norms
  set c := ‖G‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hnorm : ∀ f : ℝ → A, f 0 = 1 → HasDerivAt f G 0 →
      ∀ᶠ n : ℕ in atTop, ‖f (t / n)‖ ≤ Real.exp (c * |t| / n) := by
    intro f hf0 hf
    have h1 := (hasDerivAt_iff_isLittleO.mp hf).bound one_pos
    filter_upwards [ht.eventually h1] with n hn
    simp only [sub_zero, hf0, one_mul] at hn
    have h2 : ‖f (t / n)‖ ≤ 1 + ‖(t / n : ℝ) • G‖ + ‖t / (n : ℝ)‖ := by
      have : f (t / n) = 1 + (t / n : ℝ) • G + (f (t / n) - 1 - (t / n : ℝ) • G) := by abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hn)
      rw [norm_one]
    have h3 : ‖t / (n : ℝ)‖ = |t| / n := by rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
    rw [norm_smul, h3] at h2
    calc _ ≤ 1 + |t| / n * ‖G‖ + |t| / n := h2
      _ = c * |t| / n + 1 := by rw [hc]; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hfin : Tendsto (fun n : ℕ => g (t / n) ^ n - e (t / n) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ho.const_mul (Real.exp (c * |t|)))
    filter_upwards [hnorm g h0 hg, hnorm e he0 he, eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (norm_pow_sub_pow_le h1 h2 n).trans ?_
    have h3 : Real.exp (c * |t| / n) ^ (n - 1) ≤ Real.exp (c * |t|) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have h4 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      calc _ ≤ (n : ℝ) * (c * |t| / n) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ n * Real.exp (c * |t|) * ‖g (t / n) - e (t / n)‖ := by gcongr
      _ = _ := by ring
  have hexp : ∀ᶠ n : ℕ in atTop, e (t / n) ^ n = exp ((t : ℂ) • G) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hp : ∀ k : ℕ, e (t / n) ^ k = exp ((k : ℂ) • (((t / n : ℝ) : ℂ) • G)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, exp_add_commute]
        exact (Commute.refl _).smul_left _
    rw [hp, smul_smul]; congr 2; push_cast; field_simp
  have := hfin.add (tendsto_const_nhds.congr' (hexp.mono fun n hn => hn.symm))
  simpa using this

end ImpurityComplexity
