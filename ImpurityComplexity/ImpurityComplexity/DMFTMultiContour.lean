import ImpurityComplexity.DMFTFullModel
import Mathlib.MeasureTheory.Function.Floor

/-!
# The contour with several folds

`multi T β P` is the contour with `P + 1` forward and backward folds of real time `T`, followed by
the imaginary leg. Its length is `2 (P + 1) T + β` (`arcLen_multi`). The point at the parameter `t`
is the point of the one-fold contour at the local parameter `loc T P t` of the fold that contains
`t` (`mz_loc`). The physical time at `t` depends only on the physical time of the one-fold contour
of length `(P + 1) T` (`mz_re_fold`), whose two branches are traversed in opposite directions
(`sgn_symm`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The parameter relative to the start of its fold; the last fold continues into the imaginary
    leg. -/
def loc (T : ℝ) (P : ℕ) (t : ℝ) : ℝ := t - 2 * T * (min P ⌊t / (2 * T)⌋₊ : ℕ)

/-- The complex time at the parameter `t` on `P + 1` folds. -/
def mz (T β : ℝ) (P : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range P, kz T 0 (t - 2 * T * k) + kz T β (t - 2 * T * P)

section
variable {T β : ℝ} {P : ℕ}

lemma kz_zero_of {s : ℝ} (h : s ≤ 0 ∨ 2 * T ≤ s) : kz T 0 s = 0 := by
  have h1 : max 0 (min s (2 * T - s)) = 0 := by
    refine max_eq_left ?_
    rcases h with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [kz, h1, min_eq_left (le_max_left _ _)]
  simp

lemma kz_beta_eq (hβ : 0 ≤ β) {s : ℝ} (h : s ≤ 2 * T) : kz T β s = kz T 0 s := by
  rw [kz, kz, max_eq_left (by linarith : s - 2 * T ≤ 0), min_eq_right hβ, min_eq_right le_rfl]

lemma kz_neg (hβ : 0 ≤ β) (hT : 0 < T) {s : ℝ} (h : s ≤ 0) : kz T β s = 0 := by
  rw [kz_beta_eq hβ (by linarith), kz_zero_of (Or.inl h)]

/-- The number of completed folds. -/
def fnum (T : ℝ) (P : ℕ) (t : ℝ) : ℕ := min P ⌊t / (2 * T)⌋₊

lemma loc_eq (t : ℝ) : loc T P t = t - 2 * T * fnum T P t := rfl

/-- A fold before the last. -/
lemma fnum_lt (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) (h : fnum T P t < P) :
    2 * T * fnum T P t ≤ t ∧ t < 2 * T * (fnum T P t + 1) := by
  have h1 : fnum T P t = ⌊t / (2 * T)⌋₊ := by
    unfold fnum at h ⊢; omega
  have h2 : 0 < 2 * T := by linarith
  have h3 := Nat.floor_le (div_nonneg ht h2.le)
  have h4 := Nat.lt_floor_add_one (t / (2 * T))
  rw [← h1] at h3 h4
  rw [le_div_iff₀ h2] at h3
  rw [div_lt_iff₀ h2] at h4
  constructor <;> linarith

lemma fnum_last (hT : 0 < T) {t : ℝ} (h : fnum T P t = P) (hP : 0 < P) : 2 * T * P ≤ t := by
  have h1 : P ≤ ⌊t / (2 * T)⌋₊ := by unfold fnum at h; omega
  have h2 : 0 < 2 * T := by linarith
  have h3 := (Nat.le_floor_iff' (by omega)).mp h1
  rw [le_div_iff₀ h2] at h3
  linarith

lemma fnum_le (t : ℝ) : fnum T P t ≤ P := min_le_left _ _

lemma fnum_of_neg (hT : 0 < T) {t : ℝ} (h : t < 0) : fnum T P t = 0 := by
  have : ⌊t / (2 * T)⌋₊ = 0 :=
    Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le (by linarith))
  rw [fnum, this]; simp

/-- **On the fold that contains `t` the contour is the one-fold contour.** -/
lemma mz_loc (hT : 0 < T) (hβ : 0 ≤ β) (t : ℝ) : mz T β P t = kz T β (loc T P t) := by
  rw [loc_eq]
  set n := fnum T P t with hn
  have hnP : n ≤ P := fnum_le t
  rcases lt_or_ge t 0 with ht | ht
  · have h0 : n = 0 := fnum_of_neg hT ht
    rw [h0, mz, kz_neg hβ hT (by have : (0 : ℝ) ≤ 2 * T * P := by positivity
                                 linarith), add_zero, Finset.sum_eq_zero]
    · rw [Nat.cast_zero, mul_zero, sub_zero, kz_neg hβ hT ht.le]
    · intro k _
      refine kz_zero_of (Or.inl ?_)
      have : (0 : ℝ) ≤ 2 * T * k := by positivity
      linarith
  · rcases hnP.lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := fnum_lt hT ht h
      rw [← hn] at h1 h2
      have h3 : t - 2 * T * P ≤ 0 := by
        have : ((n : ℝ) + 1) ≤ P := by exact_mod_cast h
        nlinarith
      rw [mz, kz_neg hβ hT h3, add_zero, Finset.sum_eq_single n]
      · rw [kz_beta_eq hβ (by linarith)]
      · intro k hk hkn
        refine kz_zero_of ?_
        rcases lt_or_gt_of_ne hkn with h4 | h4
        · right
          have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast h4
          nlinarith
        · left
          have : ((n : ℝ) + 1) ≤ k := by exact_mod_cast h4
          nlinarith
      · intro h4; exact absurd (Finset.mem_range.mpr h) h4
    · rw [mz, h, Finset.sum_eq_zero, zero_add]
      intro k hk
      refine kz_zero_of (Or.inr ?_)
      have hkP := Finset.mem_range.mp hk
      have h1 := fnum_last hT (hn ▸ h) (by omega)
      have : ((k : ℝ) + 1) ≤ P := by exact_mod_cast hkP
      nlinarith

lemma kz_cont (T β : ℝ) : Continuous (kz T β) := by unfold kz; fun_prop

lemma mz_cont (T β : ℝ) (P : ℕ) : Continuous (mz T β P) := by
  refine (continuous_finsetSum _ fun k _ => ?_).add ?_
  · exact (kz_cont T 0).comp (continuous_id.sub continuous_const)
  · exact (kz_cont T β).comp (continuous_id.sub continuous_const)

lemma mz_im (T β : ℝ) (P : ℕ) (t : ℝ) :
    (mz T β P t).im = -min β (max 0 (t - 2 * T * P - 2 * T)) := by
  rw [mz, Complex.add_im, Complex.im_sum, Finset.sum_eq_zero, zero_add, kz_im]
  intro k _
  rw [kz_im, min_eq_left (le_max_left _ _), neg_zero]

lemma measurable_loc (T : ℝ) (P : ℕ) : Measurable (loc T P) := by
  have h1 : Measurable fun t : ℝ => ⌊t / (2 * T)⌋₊ :=
    Nat.measurable_floor.comp (measurable_id.div_const _)
  have h2 : Measurable fun t : ℝ => ((min P ⌊t / (2 * T)⌋₊ : ℕ) : ℝ) :=
    (measurable_from_nat (f := fun n : ℕ => ((min P n : ℕ) : ℝ))).comp h1
  exact measurable_id.sub (h2.const_mul _)

lemma loc_nonneg (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ loc T P t := by
  rw [loc_eq]
  rcases (fnum_le (T := T) (P := P) t).lt_or_eq with h | h
  · linarith [(fnum_lt hT ht h).1]
  · rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h, h0]; simpa using ht
    · rw [h]; linarith [fnum_last hT h h0]

/-- The derivative of the contour off the turning points. -/
lemma hasDerivAt_mz (hT : 0 < T) (hβ : 0 ≤ β) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (2 * ((P + 1) * T) + β) \ Set.range fun k : ℕ => k * T) :
    HasDerivAt (mz T β P) (kdz T (loc T P t)) t := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := ht
  set n := fnum T P t with hn
  have hoff : ∀ k : ℕ, t ≠ k * T := fun k hk => h2 ⟨k, hk.symm⟩
  have hlo : loc T P t ∈ Set.Ioo 0 (2 * T + β) \ {T, 2 * T} := by
    have hl : loc T P t = t - 2 * T * n := rfl
    refine ⟨⟨lt_of_le_of_ne (loc_nonneg hT h0.le) fun h => ?_, ?_⟩, ?_⟩
    · exact hoff (2 * n) (by push_cast; linarith)
    · rcases (fnum_le (T := T) (P := P) t).lt_or_eq with h | h
      · rw [hl]; linarith [(fnum_lt hT h0.le h).2]
      · rw [hl, hn, h]; linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · intro h; exact hoff (2 * n + 1) (by push_cast; linarith)
      · intro h; exact hoff (2 * n + 2) (by push_cast; linarith)
  have hd := hasDerivAt_kz hT.le hβ hlo
  have hd2 : HasDerivAt (fun s => kz T β (s - 2 * T * n)) (kdz T (loc T P t)) t := by
    have h3 : HasDerivAt (fun s : ℝ => s - 2 * T * n) 1 t := (hasDerivAt_id t).sub_const _
    have h4 := HasDerivAt.scomp t (h := fun s : ℝ => s - 2 * T * n) (g₁ := kz T β) hd h3
    rw [one_smul] at h4
    exact h4
  refine hd2.congr_of_eventuallyEq ?_
  -- near `t` the number of completed folds is constant
  have hnbhd : ∀ᶠ s in 𝓝 t, 0 < s ∧ (n < P → 2 * T * n < s ∧ s < 2 * T * (n + 1)) ∧
      (n = P → 2 * T * P < s) := by
    refine (lt_mem_nhds h0).and ((?_ : ∀ᶠ s in 𝓝 t, _).and ?_)
    · by_cases h : n < P
      · obtain ⟨h5, h6⟩ := fnum_lt hT h0.le h
        have h5' : 2 * T * n < t := lt_of_le_of_ne h5 fun h => hoff (2 * n) (by push_cast; linarith)
        filter_upwards [lt_mem_nhds h5', gt_mem_nhds h6] with s a b _ using ⟨a, b⟩
      · exact Eventually.of_forall fun s h' => absurd h' h
    · by_cases h : n = P
      · have h7 : 2 * T * P < t := by
          rcases Nat.eq_zero_or_pos P with h8 | h8
          · rw [h8]; simpa using h0
          · exact lt_of_le_of_ne (fnum_last hT h h8) fun h => hoff (2 * P) (by push_cast; linarith)
        filter_upwards [lt_mem_nhds h7] with s a _ using a
      · exact Eventually.of_forall fun s h' => absurd h' h
  filter_upwards [hnbhd] with s ⟨hs0, hs1, hs2⟩
  rw [mz_loc hT hβ, loc_eq]
  have h2T : 0 < 2 * T := by linarith
  have : fnum T P s = n := by
    rcases (fnum_le (T := T) (P := P) t).lt_or_eq with h | h
    · obtain ⟨h5, h6⟩ := hs1 h
      have hf : ⌊s / (2 * T)⌋₊ = n := by
        rw [Nat.floor_eq_iff (by positivity)]
        rw [le_div_iff₀ h2T, div_lt_iff₀ h2T]
        constructor <;> linarith
      rw [fnum, hf]; omega
    · have h5 := hs2 h
      have hf : P ≤ ⌊s / (2 * T)⌋₊ := by
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ h2T]; linarith
      rw [fnum, min_eq_left hf, hn, h]
  rw [this]

end

/-! ### Several folds as one fold

With `T' = (P + 1) T`, the one-fold contour of length `T'` has the same parameters. At its physical
time `x` both branches are at the same physical time `Re z(x)` of the contour with `P + 1` folds,
since every fold is symmetric. -/

section
variable {T β : ℝ} {P : ℕ}

lemma mz_re (t : ℝ) : (mz T β P t).re =
    ∑ k ∈ Finset.range (P + 1), max 0 (min (t - 2 * T * k) (2 * T - (t - 2 * T * k))) := by
  rw [Finset.sum_range_succ, mz, Complex.add_re, Complex.re_sum, kz_re]
  congr 1
  exact Finset.sum_congr rfl fun k _ => kz_re _ _ _

/-- **The contour is symmetric** on its real part. -/
lemma mz_re_symm (t : ℝ) : (mz T β P (2 * ((P + 1) * T) - t)).re = (mz T β P t).re := by
  rw [mz_re, mz_re, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P := by have := Finset.mem_range.mp hk; omega
  have e : ((P + 1 - 1 - k : ℕ) : ℝ) = P - k := by
    rw [Nat.add_sub_cancel, Nat.cast_sub hk']
  rw [e, min_comm]
  congr 2 <;> ring

lemma mz_re_neg (hT : 0 < T) {t : ℝ} (ht : t ≤ 0) : (mz T β P t).re = 0 := by
  rw [mz_re]
  refine Finset.sum_eq_zero fun k _ => max_eq_left ((min_le_left _ _).trans ?_)
  have : (0 : ℝ) ≤ 2 * T * k := by positivity
  linarith

/-- **The physical time** at `t` depends only on that of the one-fold contour of length `T'`. -/
lemma mz_re_fold (hT : 0 < T) (t : ℝ) :
    (mz T β P (kz ((P + 1) * T) β t).re).re = (mz T β P t).re := by
  have hT' : 0 < (P + 1) * T := by positivity
  rw [kz_re]
  rcases le_total t 0 with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), mz_re_neg hT h, mz_re_neg hT le_rfl]
  · rcases le_total (2 * ((P + 1) * T)) t with h' | h'
    · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), ← mz_re_symm t,
        mz_re_neg hT le_rfl, mz_re_neg hT (by linarith)]
    · rw [max_eq_right (le_min h (by linarith))]
      rcases le_total t (2 * ((P + 1) * T) - t) with h2 | h2
      · rw [min_eq_left h2]
      · rw [min_eq_right h2, mz_re_symm]

lemma mz_im_fold (t : ℝ) : (mz T β P t).im = (kz ((P + 1) * T) β t).im := by
  rw [mz_im, kz_im]
  congr 3
  ring

/-- The derivative `±1` of the contour on the real folds. -/
def sgn (T : ℝ) (P : ℕ) (t : ℝ) : ℝ := if loc T P t < T then 1 else -1

lemma loc_lt (hT : 0 < T) {t : ℝ} (h0 : 0 ≤ t) (h : t < 2 * ((P + 1) * T)) :
    loc T P t < 2 * T := by
  rcases (fnum_le (T := T) (P := P) t).lt_or_eq with h1 | h1
  · rw [loc_eq]; linarith [(fnum_lt hT h0 h1).2]
  · rw [loc_eq, h1]; linarith

lemma kdz_loc (hT : 0 < T) {t : ℝ} (h0 : 0 ≤ t) (h : t < 2 * ((P + 1) * T)) :
    kdz T (loc T P t) = (sgn T P t : ℂ) := by
  have := loc_lt hT h0 h
  rw [kdz, sgn]
  split_ifs <;> simp

lemma kdz_loc_imag (hT : 0 < T) {t : ℝ} (h : 2 * ((P + 1) * T) ≤ t) :
    kdz T (loc T P t) = -I := by
  have h0 : 0 < t := lt_of_lt_of_le (by positivity) h
  have hn : fnum T P t = P := by
    have h2T : 0 < 2 * T := by linarith
    have hf : P ≤ ⌊t / (2 * T)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), le_div_iff₀ h2T]; linarith
    rw [fnum, min_eq_left hf]
  have h1 : 2 * T ≤ loc T P t := by rw [loc_eq, hn]; linarith
  rw [kdz, ite_eq_right (by linarith), ite_eq_right (by linarith)]

lemma hasDerivAt_mz_re (hT : 0 < T) (hβ : 0 ≤ β) {t : ℝ} (h0 : 0 < t)
    (h : t < 2 * ((P + 1) * T)) (hg : ∀ k : ℕ, t ≠ k * T) :
    HasDerivAt (fun s => (mz T β P s).re) (sgn T P t) t := by
  have h1 := hasDerivAt_mz (P := P) hT hβ (t := t)
    ⟨⟨h0, by linarith⟩, by rintro ⟨k, hk⟩; exact hg k hk.symm⟩
  rw [kdz_loc hT h0.le h] at h1
  have h2 := (Complex.reCLM.hasFDerivAt (x := mz T β P t)).comp_hasDerivAt t h1
  simpa [Function.comp_def] using h2

/-- The branches are traversed in opposite directions. -/
lemma sgn_symm (hT : 0 < T) {t : ℝ} (h0 : 0 < t) (h : t < 2 * ((P + 1) * T))
    (hg : ∀ k : ℕ, t ≠ k * T) : sgn T P (2 * ((P + 1) * T) - t) = -sgn T P t := by
  have hg' : ∀ k : ℕ, 2 * ((P + 1) * T) - t ≠ k * T := by
    intro k hk
    have hk1 : (k : ℝ) < ((2 * (P + 1) : ℕ) : ℝ) := by
      push_cast
      refine lt_of_mul_lt_mul_right ?_ hT.le
      linarith
    have hk2 : k ≤ 2 * (P + 1) := by exact_mod_cast hk1.le
    refine hg (2 * (P + 1) - k) ?_
    rw [Nat.cast_sub hk2]
    push_cast
    linarith
  have h1 := hasDerivAt_mz_re (β := 0) hT le_rfl (P := P) (t := 2 * ((P + 1) * T) - t)
    (by linarith) (by linarith) hg'
  have h2 : HasDerivAt (fun s : ℝ => 2 * ((P + 1) * T) - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (2 * ((P + 1) * T))
  have h3 := h1.scomp t (h := fun s : ℝ => 2 * ((P + 1) * T) - s) h2
  have h4 : ((fun s => (mz T 0 P s).re) ∘ fun s : ℝ => 2 * ((P + 1) * T) - s) =
      fun s => (mz T 0 P s).re := by
    funext s; exact mz_re_symm s
  rw [h4] at h3
  have h5 := h3.unique (hasDerivAt_mz_re (β := 0) hT le_rfl h0 h hg)
  rw [neg_one_smul] at h5
  linarith

/-- Continuous functions with values in `[-1, 1]` that converge to `sgn`. -/
def sgnN (T : ℝ) (P n : ℕ) (x : ℝ) : ℝ :=
  max (-1) (min 1 ((1 / ((n : ℝ) + 1))⁻¹ *
    ((mz T 0 P (x + 1 / ((n : ℝ) + 1))).re - (mz T 0 P x).re)))

lemma continuous_sgnN (n : ℕ) : Continuous (sgnN T P n) := by
  have h := Complex.continuous_re.comp (mz_cont T 0 P)
  exact continuous_const.max (continuous_const.min (continuous_const.mul
    ((h.comp (continuous_id.add continuous_const)).sub h)))

lemma abs_sgnN_le (n : ℕ) (x : ℝ) : |sgnN T P n x| ≤ 1 := by
  rw [abs_le, sgnN]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma sgnN_tendsto (hT : 0 < T) {t : ℝ} (h0 : 0 < t) (h : t < 2 * ((P + 1) * T))
    (hg : ∀ k : ℕ, t ≠ k * T) :
    Tendsto (fun n => sgnN T P n t) atTop (𝓝 (sgn T P t)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_mz_re (β := 0) hT le_rfl (P := P) h0 h hg))
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  have h3 := h1.comp h2
  have h4 : Tendsto (fun n => sgnN T P n t) atTop (𝓝 (max (-1) (min 1 (sgn T P t)))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min h3)
  have h5 : max (-1) (min 1 (sgn T P t)) = sgn T P t := by
    unfold sgn; split_ifs <;> norm_num
  rwa [h5] at h4

end

/-- **The contour with `P + 1` folds** of real time `T` at the inverse temperature `β`. -/
def multi (T β : ℝ) (P : ℕ) (hT : 0 < T) (hβ : 0 ≤ β) : Closed where
  β := β
  z := mz T β P
  anti s s' hs := by
    simp only [mz_im]
    exact neg_le_neg (min_le_min_left _ (max_le_max_left _ (by linarith)))
  width s s' := by
    simp only [mz_im]
    have h1 : min β (max 0 (s' - 2 * T * P - 2 * T)) ≤ β := min_le_left _ _
    have h2 : 0 ≤ min β (max 0 (s - 2 * T * P - 2 * T)) := le_min hβ (le_max_left _ _)
    linarith
  cont := mz_cont T β P
  a := 0
  b := 2 * ((P + 1) * T) + β
  hab := by positivity
  za := by
    rw [mz_loc hT hβ, loc]
    simp [kz_neg hβ hT le_rfl]
  zb := by
    have h0 : (0 : ℝ) ≤ 2 * T * P := by positivity
    have e : 2 * ((P + 1) * T) + β - 2 * T * P = 2 * T + β := by ring
    rw [mz, Finset.sum_eq_zero, zero_add, e]
    · exact (keldysh T β hT.le hβ (by linarith)).zb
    · intro k hk
      refine kz_zero_of (Or.inr ?_)
      have : ((k : ℝ) + 1) ≤ P := by exact_mod_cast Finset.mem_range.mp hk
      nlinarith
  dz t := kdz T (loc T P t)
  S := Set.range fun k : ℕ => k * T
  hS := Set.countable_range _
  hdz s hs := hasDerivAt_mz hT hβ hs
  dz_meas := (keldysh T β hT.le hβ (by linarith)).dz_meas.comp (measurable_loc T P)
  M := 1
  dz_le s := (norm_kdz T _).le

/-- **The length of the contour** is `L_C = 2 (P + 1) T + β`. -/
theorem arcLen_multi {T β : ℝ} {P : ℕ} (hT : 0 < T) (hβ : 0 ≤ β) :
    arcLen (multi T β P hT hβ) = 2 * (P + 1) * T + β := by
  have e : ∀ s, ‖(multi T β P hT hβ).dz s‖ = 1 := fun s => norm_kdz T _
  simp only [arcLen, e]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, cm, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  change (ENNReal.ofReal (2 * ((P + 1) * T) + β - 0)).toReal = _
  rw [sub_zero, ENNReal.toReal_ofReal (by positivity)]
  ring

end

end ImpurityComplexity.Hyb
