import ImpurityComplexity.BathValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Time-dependent Hamiltonians

`IsProp H t U`: `U` is the propagator over `[0, t]` of the Hamiltonian `H(s)`. It exists
(`exists_isProp`), is a contraction (`IsProp.norm_le`), and the product of `n` constant steps
approximates it (`IsProp.sub_prodE_le`).
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace Set
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `U` is the value at `t` of the solution of `V' = -i H(s) V`, `V(0) = 1`. -/
def IsProp (H : ℝ → Matrix n n ℂ) (t : ℝ) (U : Matrix n n ℂ) : Prop :=
  ∃ V : ℝ → Matrix n n ℂ, V 0 = 1 ∧ V t = U ∧
    ∀ s ∈ Icc 0 t, HasDerivWithinAt V ((-Complex.I) • (H s * V s)) (Icc 0 t) s

lemma norm_le_of_star_mul {V : Matrix n n ℂ} (h : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h1 : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self (x := V), star_eq_conjTranspose, h]
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  nlinarith [norm_nonneg V]

/-- Solutions stay unitary. -/
lemma sol_unitary {H : ℝ → Matrix n n ℂ} {t : ℝ} (hH : ∀ s ∈ Icc 0 t, (H s).IsHermitian)
    {V : ℝ → Matrix n n ℂ} (h0 : V 0 = 1)
    (hV : ∀ s ∈ Icc 0 t, HasDerivWithinAt V ((-Complex.I) • (H s * V s)) (Icc 0 t) s) :
    ∀ s ∈ Icc 0 t, (V s)ᴴ * V s = 1 := by
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => star (V s) * V s) 0 (Icc 0 t) s := by
    intro s hs
    have h1 := (HasDerivWithinAt.star (hV s hs)).mul (hV s hs)
    convert h1 using 1
    rw [star_smul, star_mul, star_eq_conjTranspose (H s), (hH s hs).eq]
    simp [Matrix.mul_assoc]
  intro s hs
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := 0) (by simp) s hs
  rw [zero_mul, h0, star_one, mul_one] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma IsProp.norm_le {H : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hH : ∀ s ∈ Icc 0 t, (H s).IsHermitian) {U : Matrix n n ℂ} (h : IsProp H t U) : ‖U‖ ≤ 1 := by
  obtain ⟨V, h0, rfl, hV⟩ := h
  exact norm_le_of_star_mul (sol_unitary hH h0 hV t ⟨ht, le_rfl⟩)

/-- Unitary evolution with a constant Hamiltonian. -/
noncomputable def stepE (K : Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ := exp ((-(Complex.I * τ)) • K)

lemma stepE_mul (K : Matrix n n ℂ) (τ : ℝ) :
    stepE K τ * exp ((Complex.I * τ) • K) = 1 := by
  rw [stepE, neg_smul]; exact exp_neg_mul_exp _

lemma norm_expI {K : Matrix n n ℂ} (hK : K.IsHermitian) (r : ℝ) :
    ‖exp ((Complex.I * r) • K)‖ ≤ 1 := by
  refine norm_le_of_star_mul ?_
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hK.eq]
  have : star (Complex.I * (r : ℂ)) = -(Complex.I * r) := by simp
  rw [this, neg_smul]; exact exp_neg_mul_exp _

lemma norm_stepE {K : Matrix n n ℂ} (hK : K.IsHermitian) (r : ℝ) : ‖stepE K r‖ ≤ 1 := by
  have := norm_expI hK (-r)
  have e : -(Complex.I * r) = Complex.I * ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [stepE, e]; exact this

/-- Duhamel's formula for one step. -/
lemma duhamel_step {H : ℝ → Matrix n n ℂ} {t : ℝ} (hH : ∀ s ∈ Icc 0 t, (H s).IsHermitian)
    {V : ℝ → Matrix n n ℂ} (h0 : V 0 = 1)
    (hV : ∀ s ∈ Icc 0 t, HasDerivWithinAt V ((-Complex.I) • (H s * V s)) (Icc 0 t) s)
    {a b κ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (hκ : ∀ s ∈ Icc a b, ‖H s - K‖ ≤ κ) : ‖V b - stepE K (b - a) * V a‖ ≤ κ * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 t := Icc_subset_Icc ha hb
  set W : ℝ → Matrix n n ℂ := fun s => exp ((Complex.I * (s - a : ℝ)) • K) * V s with hW
  have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp ((Complex.I * (s - a : ℝ)) • K))
      (exp ((Complex.I * (s - a : ℝ)) • K) * (Complex.I • K)) s := by
    intro s
    have e : (fun s : ℝ => exp ((Complex.I * (s - a : ℝ)) • K)) =
        fun s : ℝ => exp ((s - a) • (Complex.I • K)) := by
      funext s; congr 1; rw [← Complex.coe_smul, smul_smul, mul_comm]
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) (s - a)).scomp s
      ((hasDerivAt_id s).sub_const a)
    rw [one_smul] at h1
    rw [e]
    have e2 : exp ((Complex.I * (s - a : ℝ)) • K) = exp ((s - a) • (Complex.I • K)) := congrFun e s
    rw [e2]
    exact h1
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt W
      (exp ((Complex.I * (s - a : ℝ)) • K) * (Complex.I • ((K - H s) * V s))) (Icc a b) s := by
    intro s hs
    have h1 := (hE s).hasDerivWithinAt.mul ((hV s (hsub hs)).mono hsub)
    convert h1 using 1
    rw [Matrix.mul_assoc, ← Matrix.mul_add]; congr 1
    rw [Matrix.sub_mul, smul_mul_assoc, smul_sub, neg_smul, sub_eq_add_neg]
  have hbd : ∀ s ∈ Ico a b,
      ‖exp ((Complex.I * (s - a : ℝ)) • K) * (Complex.I • ((K - H s) * V s))‖ ≤ κ := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have h1 := norm_le_of_star_mul (sol_unitary hH h0 hV s (hsub hs'))
    have h2 := hκ s hs'
    rw [norm_sub_rev] at h2
    calc _ ≤ 1 * (1 * (κ * 1)) := by
          refine (norm_mul_le _ _).trans (mul_le_mul (norm_expI hK _) ?_ (norm_nonneg _) zero_le_one)
          rw [norm_smul, Complex.norm_I]
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) zero_le_one
          exact mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2)
      _ = κ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd b ⟨hab, le_rfl⟩
  have hWa : W a = V a := by simp [hW]
  rw [hWa] at key
  have e : V b - stepE K (b - a) * V a = stepE K (b - a) * (W b - V a) := by
    rw [Matrix.mul_sub, hW]
    show _ = stepE K (b - a) * (exp _ * V b) - _
    rw [← Matrix.mul_assoc, stepE_mul, Matrix.one_mul]
  rw [e]
  calc _ ≤ 1 * (κ * (b - a)) := (norm_mul_le _ _).trans
        (mul_le_mul (norm_stepE hK _) key (norm_nonneg _) zero_le_one)
    _ = _ := one_mul _

/-- `k` constant steps of length `τ`. -/
noncomputable def prodE (H : ℝ → Matrix n n ℂ) (τ : ℝ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => stepE (H (k * τ)) τ * prodE H τ k

lemma norm_prodE {H : ℝ → Matrix n n ℂ} {τ : ℝ} : ∀ k : ℕ, (∀ j < k, (H (j * τ)).IsHermitian) →
    ‖prodE H τ k‖ ≤ 1
  | 0, _ => norm_le_of_star_mul (by simp [prodE])
  | k + 1, h => (norm_mul_le _ _).trans ((mul_le_mul (norm_stepE (h k k.lt_succ_self) _)
      (norm_prodE k fun j hj => h j (hj.trans k.lt_succ_self)) (norm_nonneg _) zero_le_one).trans
        (one_mul 1).le)

/-- **Constant steps approximate the propagator.** -/
theorem IsProp.sub_prodE_le {H : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hH : ∀ s ∈ Icc 0 t, (H s).IsHermitian) {U : Matrix n n ℂ} (h : IsProp H t U) {ℓ : ℝ}
    (hℓ : ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ‖H s - H s'‖ ≤ ℓ * |s - s'|) (hℓ0 : 0 ≤ ℓ) {N : ℕ}
    (hN : N ≠ 0) : ‖U - prodE H (t / N) N‖ ≤ ℓ * t ^ 2 / N := by
  obtain ⟨V, h0, rfl, hV⟩ := h
  have hN0 : (0 : ℝ) < N := by positivity
  set τ := t / N with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hNτ : N * τ = t := by rw [hτ]; field_simp
  have hk : ∀ k : ℕ, k ≤ N → k * τ ∈ Icc 0 t := fun k hk =>
    ⟨by positivity, by rw [← hNτ]; gcongr⟩
  have main : ∀ k : ℕ, k ≤ N → ‖V (k * τ) - prodE H τ k‖ ≤ k * (ℓ * τ * τ) := by
    intro k
    induction k with
    | zero => intro _; simp [prodE, h0]
    | succ k ih =>
      intro hkN
      have hm := hk k (by omega)
      have hs := hk (k + 1) hkN
      have e1 : ((k + 1 : ℕ) : ℝ) * τ - k * τ = τ := by push_cast; ring
      have h1 := duhamel_step hH h0 hV hm.1 (b := (k + 1 : ℕ) * τ) (by linarith) hs.2
        (hH _ hm) (κ := ℓ * τ) (fun s hs' => by
          refine (hℓ s ⟨hm.1.trans hs'.1, hs'.2.trans hs.2⟩ _ hm).trans ?_
          rw [abs_of_nonneg (by linarith [hs'.1])]
          have := hs'.2
          gcongr; linarith)
      rw [e1] at h1
      have e : V ((k + 1 : ℕ) * τ) - prodE H τ (k + 1) =
          (V ((k + 1 : ℕ) * τ) - stepE (H (k * τ)) τ * V (k * τ)) +
            stepE (H (k * τ)) τ * (V (k * τ) - prodE H τ k) := by
        rw [prodE, Matrix.mul_sub]; abel
      rw [e]
      refine (norm_add_le_of_le h1 ((norm_mul_le _ _).trans (mul_le_mul (norm_stepE (hH _ hm) _)
        (ih (by omega)) (norm_nonneg _) zero_le_one))).trans_eq ?_
      push_cast; ring
  have := main N le_rfl
  rw [hNτ] at this
  refine this.trans_eq ?_
  rw [hτ]; field_simp

/-! ## Existence -/

lemma exists_local {H : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s ∈ Icc a b, ‖H s‖ ≤ M)
    (hs : 2 * M * (b - a) ≤ 1) : ∃ V : ℝ → Matrix n n ℂ, V a = 1 ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt V ((-Complex.I) • (H s * V s)) (Icc a b) s := by
  have hP : IsPicardLindelof (fun s X => (-Complex.I) • (H s * X)) (tmin := a) (tmax := b)
      ⟨a, le_rfl, hab⟩ (1 : Matrix n n ℂ) 1 0 (2 * M).toNNReal M.toNNReal := by
    refine ⟨fun s hs => ?_, fun X _ => ?_, fun s hs X hX => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun X _ Y _ => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← Matrix.mul_sub, norm_smul, norm_neg,
        Complex.norm_I, one_mul, Real.coe_toNNReal _ hM0]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
    · exact ContinuousOn.const_smul (hc.mul continuousOn_const) (-Complex.I)
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Real.coe_toNNReal _ (by positivity)]
      have h1 : ‖X‖ ≤ 2 := by
        have h2 : ‖X - 1‖ ≤ 1 := by simpa [dist_eq_norm] using hX
        have h3 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := norm_le_of_star_mul (by simp)
        calc ‖X‖ = ‖(X - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ 1 + 1 := norm_add_le_of_le h2 h3
          _ = 2 := by norm_num
      calc _ ≤ M * 2 := (norm_mul_le _ _).trans (mul_le_mul (hM s hs) h1 (norm_nonneg _) hM0)
        _ = _ := by ring
    · rw [Real.coe_toNNReal _ (by positivity)]
      show 2 * M * max (b - a) (a - a) ≤ (1 : ℝ) - 0
      rw [sub_self, max_eq_left (by linarith), sub_zero]; exact hs
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **The propagator exists.** -/
theorem exists_isProp {H : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn H (Icc 0 t)) :
    ∃ U, IsProp H t U := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M * t)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set τ := t / N with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hNτ : N * τ = t := by rw [hτ]; field_simp
  have hsm : 2 * M * τ ≤ 1 := by
    rw [hτ, mul_div_assoc', div_le_one hN0]; exact hN.le
  have main : ∀ k : ℕ, k ≤ N → ∃ V : ℝ → Matrix n n ℂ, V 0 = 1 ∧
      ∀ s ∈ Icc 0 (k * τ), HasDerivWithinAt V ((-Complex.I) • (H s * V s)) (Icc 0 (k * τ)) s := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, rfl, fun s hs => ?_⟩
      have : Icc (0 : ℝ) ((0 : ℕ) * τ) = {0} := by simp
      rw [this] at hs ⊢
      obtain rfl := hs
      exact HasFDerivWithinAt.singleton
    | succ k ih =>
      intro hkN
      obtain ⟨V, h0, hV⟩ := ih (by omega)
      have ha : (0 : ℝ) ≤ k * τ := by positivity
      have hab : k * τ ≤ (k + 1 : ℕ) * τ := by push_cast; linarith
      have hb : (k + 1 : ℕ) * τ ≤ t := by rw [← hNτ]; gcongr
      have hsub : Icc (k * τ) ((k + 1 : ℕ) * τ) ⊆ Icc 0 t := Icc_subset_Icc ha hb
      obtain ⟨W, hW0, hW⟩ := exists_local hab (hc.mono hsub) hM0 (fun s hs => hM s (hsub hs))
        (by push_cast; linarith)
      set F : ℝ → Matrix n n ℂ := fun s => if s ≤ k * τ then V s else W s * V (k * τ) with hF
      have hF1 : ∀ s ∈ Icc 0 (k * τ), F s = V s := fun s hs => ite_eq_left hs.2
      have hF2 : ∀ s ∈ Icc (k * τ) ((k + 1 : ℕ) * τ), F s = W s * V (k * τ) := by
        intro s hs
        rcases hs.1.eq_or_lt with h | h
        · rw [← h, hF1 _ ⟨ha, le_rfl⟩, hW0, Matrix.one_mul]
        · exact ite_eq_right (not_le.mpr h)
      refine ⟨F, (hF1 0 ⟨le_rfl, ha⟩).trans h0, fun s hs => ?_⟩
      have hU : Icc 0 (k * τ) ∪ Icc (k * τ) ((k + 1 : ℕ) * τ) = Icc 0 ((k + 1 : ℕ) * τ) :=
        Icc_union_Icc_eq_Icc ha hab
      rw [← hU]
      have d1 : HasDerivWithinAt F ((-Complex.I) • (H s * F s)) (Icc 0 (k * τ)) s := by
        by_cases h : s ∈ Icc 0 (k * τ)
        · rw [hF1 s h]; exact (hV s h).congr hF1 (hF1 s h)
        · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
      have d2 : HasDerivWithinAt F ((-Complex.I) • (H s * F s))
          (Icc (k * τ) ((k + 1 : ℕ) * τ)) s := by
        by_cases h : s ∈ Icc (k * τ) ((k + 1 : ℕ) * τ)
        · rw [hF2 s h]
          have := (hW s h).mul_const (V (k * τ))
          rw [smul_mul_assoc, Matrix.mul_assoc] at this
          exact this.congr hF2 (hF2 s h)
        · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
      exact d1.union d2
  obtain ⟨V, h0, hV⟩ := main N le_rfl
  rw [hNτ] at hV
  exact ⟨V t, V, h0, rfl, hV⟩

end ImpurityComplexity.Exchange
