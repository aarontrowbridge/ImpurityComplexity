import ImpurityComplexity.DMFTLengthsMove

/-!
# The contour with folds of different lengths

`lengths t β P` is the contour with `P + 1` forward and backward folds of the real times
`t 0, …, t P ≥ 0`, followed by the imaginary leg. Its length is `2 (t 0 + ⋯ + t P) + β`
(`arcLen_lengths`). `excFold`: if the fold `k` is made longer, the new contour is the old one with
an excursion at the tip of the fold. `excMulti`: if all folds have the length `T`, it is the
contour `multi T β P`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### One fold and the imaginary leg -/

/-- The derivative of one fold. -/
def gd (T s : ℝ) : ℂ := if 0 ≤ s ∧ s < T then 1 else if T ≤ s ∧ s < 2 * T then -1 else 0

lemma measurable_gd (T : ℝ) : Measurable (gd T) :=
  Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

lemma norm_gd_le (T s : ℝ) : ‖gd T s‖ ≤ 1 := by unfold gd; split_ifs <;> simp

lemma gd_zero_of {T s : ℝ} (h : s < 0 ∨ 2 * T ≤ s) : gd T s = 0 := by
  rw [gd, ite_eq_right (fun h' => ?_), ite_eq_right (fun h' => ?_)]
  · rcases h with h | h
    · linarith [h'.1]
    · linarith [h'.2]
  · rcases h with h | h
    · linarith [h'.1]
    · linarith [h'.2]

lemma hasDerivAt_tent {T s : ℝ} (hT : 0 ≤ T) (h0 : s ≠ 0) (h1 : s ≠ T) (h2 : s ≠ 2 * T) :
    HasDerivAt (kz T 0) (gd T s) s := by
  have hz : ∀ U : Set ℝ, IsOpen U → s ∈ U → (∀ q ∈ U, q ≤ 0 ∨ 2 * T ≤ q) →
      HasDerivAt (kz T 0) 0 s := by
    intro U hU hs hq
    refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hs] with q h using kz_zero_of (hq q h)
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [gd_zero_of (Or.inl h)]
    exact hz _ isOpen_Iio h fun q hq => Or.inl (le_of_lt hq)
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · have h3 := hasDerivAt_kz (T := T) (β := 0) (s := s) hT le_rfl
        ⟨⟨h, by linarith⟩, by simp [h1, h2]⟩
      have e : gd T s = kdz T s := by
        rw [gd, kdz]
        by_cases h4 : s < T
        · rw [ite_eq_left ⟨h.le, h4⟩, ite_eq_left h4]
        · rw [ite_eq_right (fun h5 => h4 h5.2), ite_eq_right h4,
            ite_eq_left ⟨not_lt.mp h4, h'⟩, ite_eq_left h']
      rwa [e]
    · rw [gd_zero_of (Or.inr h'.le)]
      exact hz _ isOpen_Ioi h' fun q hq => Or.inr (le_of_lt hq)

lemma kz0_eq (β s : ℝ) : kz 0 β s = -I * ((min β (max 0 s) : ℝ) : ℂ) := by
  have h : max 0 (min s (2 * 0 - s)) = 0 := by
    refine max_eq_left ?_
    rcases le_total s 0 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [kz, h]
  simp

lemma kz0_zero_of {β s : ℝ} (hβ : 0 ≤ β) (h : s ≤ 0) : kz 0 β s = 0 := by
  rw [kz0_eq, max_eq_left h, min_eq_right hβ]; simp

lemma hasDerivAt_leg {β s : ℝ} (hβ : 0 ≤ β) (h0 : s ≠ 0) (h1 : s < β) :
    HasDerivAt (kz 0 β) (if 0 ≤ s then -I else 0) s := by
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_right (not_le.mpr h)]
    refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds h] with q hq using kz0_zero_of hβ (le_of_lt hq)
  · rw [ite_eq_left h.le]
    have h3 := hasDerivAt_kz (T := 0) (β := β) (s := s) le_rfl hβ
      ⟨⟨h, by linarith⟩, by simp [h.ne']⟩
    have e : kdz 0 s = -I := by
      rw [kdz, ite_eq_right (not_lt.mpr h.le), ite_eq_right (by linarith)]
    rwa [e] at h3

lemma kz_tent (T s : ℝ) : kz T 0 s = ((max 0 (min s (2 * T - s)) : ℝ) : ℂ) := by
  rw [kz, min_eq_left (le_max_left _ _)]; simp

lemma kz_tent_im (T s : ℝ) : (kz T 0 s).im = 0 := by
  rw [kz_im, min_eq_left (le_max_left _ _), neg_zero]

lemma kz0_im (β s : ℝ) : (kz 0 β s).im = -min β (max 0 s) := by
  rw [kz_im]; congr 3; ring

/-! ### The contour -/

/-- Half the parameter at which the fold `k` starts: `t 0 + ⋯ + t (k - 1)`. -/
def Ap (t : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, t j

/-- The complex time at the parameter `s` on folds of the lengths `t 0, …, t P`. -/
def lz (t : ℕ → ℝ) (β : ℝ) (P : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P + 1), kz (t k) 0 (s - 2 * Ap t k) + kz 0 β (s - 2 * Ap t (P + 1))

/-- The derivative: `1` forward, `-1` backward, `-i` on the imaginary leg. -/
def ldz (t : ℕ → ℝ) (P : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P + 1), gd (t k) (s - 2 * Ap t k) +
    if 0 ≤ s - 2 * Ap t (P + 1) then -I else 0

section
variable {t : ℕ → ℝ} {β : ℝ} {P : ℕ}

lemma Ap_succ (t : ℕ → ℝ) (k : ℕ) : Ap t (k + 1) = Ap t k + t k := Finset.sum_range_succ _ _

lemma Ap_mono (ht : ∀ k, 0 ≤ t k) {k k' : ℕ} (h : k ≤ k') : Ap t k ≤ Ap t k' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => ht _

lemma Ap_nonneg (ht : ∀ k, 0 ≤ t k) (k : ℕ) : 0 ≤ Ap t k := Finset.sum_nonneg fun _ _ => ht _

lemma Ap_lt (ht : ∀ k, 0 ≤ t k) {k k' : ℕ} (h : k < k') : Ap t k + t k ≤ Ap t k' := by
  rw [← Ap_succ]; exact Ap_mono ht h

/-- The turning points. -/
def brks (t : ℕ → ℝ) : Set ℝ :=
  (Set.range fun k => 2 * Ap t k) ∪ (Set.range fun k => 2 * Ap t k + t k)

lemma brks_countable (t : ℕ → ℝ) : (brks t).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

lemma lz_im (t : ℕ → ℝ) (β : ℝ) (P : ℕ) (s : ℝ) :
    (lz t β P s).im = -min β (max 0 (s - 2 * Ap t (P + 1))) := by
  rw [lz, Complex.add_im, Complex.im_sum, Finset.sum_eq_zero fun k _ => kz_tent_im _ _, zero_add,
    kz0_im]

lemma lz_cont (t : ℕ → ℝ) (β : ℝ) (P : ℕ) : Continuous (lz t β P) := by
  refine (continuous_finsetSum _ fun k _ => ?_).add ?_
  · exact (kz_cont (t k) 0).comp (continuous_id.sub continuous_const)
  · exact (kz_cont 0 β).comp (continuous_id.sub continuous_const)

lemma hasDerivAt_lz (ht : ∀ k, 0 ≤ t k) (hβ : 0 ≤ β) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (2 * Ap t (P + 1) + β) \ brks t) : HasDerivAt (lz t β P) (ldz t P s) s := by
  obtain ⟨⟨-, h1⟩, h2⟩ := hs
  have ha : ∀ k, s ≠ 2 * Ap t k := fun k h => h2 (Or.inl ⟨k, h.symm⟩)
  have hb : ∀ k, s ≠ 2 * Ap t k + t k := fun k h => h2 (Or.inr ⟨k, h.symm⟩)
  have hc : ∀ (c : ℝ) {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' (s - c) →
      HasDerivAt (fun q => f (q - c)) f' s := fun c f f' h => by
    have h4 := HasDerivAt.scomp s (h := fun q : ℝ => q - c) (g₁ := f) h
      ((hasDerivAt_id s).sub_const c)
    rw [one_smul] at h4
    exact h4
  refine (HasDerivAt.fun_sum fun k _ => hc _ (hasDerivAt_tent (ht k) ?_ ?_ ?_)).add
    (hc _ (hasDerivAt_leg hβ ?_ (by linarith)))
  · intro h; exact ha k (by linarith)
  · intro h; exact hb k (by linarith)
  · intro h; exact ha (k + 1) (by rw [Ap_succ]; linarith)
  · intro h; exact ha (P + 1) (by linarith)

/-- **The contour with folds of the lengths `t 0, …, t P ≥ 0`** at the inverse temperature `β`.
    The numbers `t k` for `k > P` do not enter. A contour of positive length is asked for. -/
def lengths (t : ℕ → ℝ) (β : ℝ) (P : ℕ) (ht : ∀ k, 0 ≤ t k) (hβ : 0 ≤ β)
    (hL : 0 < 2 * Ap t (P + 1) + β) : Closed where
  β := β
  z := lz t β P
  anti s s' hs := by
    simp only [lz_im]
    exact neg_le_neg (min_le_min_left _ (max_le_max_left _ (by linarith)))
  width s s' := by
    simp only [lz_im]
    have h1 : min β (max 0 (s' - 2 * Ap t (P + 1))) ≤ β := min_le_left _ _
    have h2 : 0 ≤ min β (max 0 (s - 2 * Ap t (P + 1))) := le_min hβ (le_max_left _ _)
    linarith
  cont := lz_cont t β P
  a := 0
  b := 2 * Ap t (P + 1) + β
  hab := hL
  za := by
    rw [lz, Finset.sum_eq_zero fun k _ => kz_zero_of (Or.inl (by linarith [Ap_nonneg ht k])),
      kz0_zero_of hβ (by linarith [Ap_nonneg ht (P + 1)]), add_zero]
  zb := by
    rw [lz, Finset.sum_eq_zero, zero_add, kz0_eq]
    · have e : 2 * Ap t (P + 1) + β - 2 * Ap t (P + 1) = β := by ring
      rw [e, max_eq_right hβ, min_self]; ring
    · intro k hk
      refine kz_zero_of (Or.inr ?_)
      linarith [Ap_lt ht (Finset.mem_range.mp hk)]
  dz := ldz t P
  S := brks t
  hS := brks_countable t
  hdz s hs := hasDerivAt_lz ht hβ hs
  dz_meas := (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_gd (t k)).comp (measurable_id.sub measurable_const)).add
      (Measurable.ite (measurableSet_le measurable_const (measurable_id.sub measurable_const))
        measurable_const measurable_const)
  M := (P + 1 : ℕ) + 1
  dz_le s := by
    refine norm_add_le_of_le ((norm_sum_le_of_le _ fun k _ => norm_gd_le _ _).trans ?_) ?_
    · simp
    · split_ifs <;> simp

end

/-! ### A longer fold -/

section longer
variable {t : ℕ → ℝ} {β T : ℝ} {P k : ℕ}

/-- The parameter on the contour with the fold `k` of length `T`. -/
def ga (t : ℕ → ℝ) (k : ℕ) (T s : ℝ) : ℝ := s + if 2 * Ap t k + t k < s then 2 * (T - t k) else 0

lemma Ap_update_le {j : ℕ} (h : j ≤ k) : Ap (Function.update t k T) j = Ap t j :=
  Finset.sum_congr rfl fun i hi =>
    Function.update_of_ne (by have := Finset.mem_range.mp hi; omega) _ _

lemma Ap_update_lt {j : ℕ} (h : k < j) : Ap (Function.update t k T) j = Ap t j + (T - t k) := by
  unfold Ap
  rw [Finset.sum_update_of_mem (Finset.mem_range.mpr h),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr h), Finset.sdiff_singleton_eq_erase]
  ring

variable (ht : ∀ j, 0 ≤ t j) (hT : t k ≤ T)
include ht hT

lemma ga_mono : StrictMono (ga t k T) := by
  intro a b h
  unfold ga
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · linarith
  · linarith

/-- The complex times agree. -/
lemma lz_ga (hk : k ≤ P) (hβ : 0 ≤ β) (s : ℝ) :
    lz (Function.update t k T) β P (ga t k T s) = lz t β P s := by
  have hkt := ht k
  -- a function of `s` that vanishes before its start is moved by the added length
  have hlate : ∀ {f : ℝ → ℂ}, (∀ q ≤ 0, f q = 0) → ∀ j, k < j →
      f (ga t k T s - 2 * Ap (Function.update t k T) j) = f (s - 2 * Ap t j) := by
    intro f hf j hj
    have h1 := Ap_lt ht hj
    rw [Ap_update_lt hj, ga]
    by_cases h : 2 * Ap t k + t k < s
    · rw [ite_eq_left h]; congr 1; ring
    · rw [ite_eq_right h, hf _ (by linarith), hf _ (by linarith)]
  unfold lz
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_trichotomy j k with h | h | h
    · rw [Function.update_of_ne h.ne, Ap_update_le h.le, ga]
      by_cases h1 : 2 * Ap t k + t k < s
      · have h2 := Ap_lt ht h
        rw [ite_eq_left h1, kz_zero_of (Or.inr (by linarith)), kz_zero_of (Or.inr (by linarith))]
      · rw [ite_eq_right h1, add_zero]
    · subst h
      rw [Function.update_self, Ap_update_le le_rfl, ga]
      set u := s - 2 * Ap t j with hu
      have hT0 : 0 ≤ T := hkt.trans hT
      by_cases h1 : 2 * Ap t j + t j < s
      · rw [ite_eq_left h1]
        have e : s + 2 * (T - t j) - 2 * Ap t j = u + 2 * (T - t j) := by rw [hu]; ring
        have h2 : t j < u := by rw [hu]; linarith
        have e2 : 2 * T - (u + 2 * (T - t j)) = 2 * t j - u := by ring
        rw [e, kz_tent, kz_tent, e2, min_eq_right (by linarith : 2 * t j - u ≤ u + 2 * (T - t j)),
          min_eq_right (by linarith : 2 * t j - u ≤ u)]
      · rw [ite_eq_right h1, add_zero, ← hu]
        have h2 : u ≤ t j := by rw [hu]; linarith
        rw [kz_tent, kz_tent, min_eq_left (by linarith : u ≤ 2 * T - u),
          min_eq_left (by linarith : u ≤ 2 * t j - u)]
    · rw [Function.update_of_ne h.ne']
      exact hlate (fun q hq => kz_zero_of (Or.inl hq)) j h
  · exact hlate (fun q hq => kz0_zero_of hβ hq) (P + 1) (by omega)

/-- The long fold is symmetric about its tip. -/
lemma lz_sym (hk : k ≤ P) (hβ : 0 ≤ β) {s : ℝ}
    (hs : s ∈ Set.Ioo (2 * Ap t k + T - (T - t k)) (2 * Ap t k + T + (T - t k))) :
    lz (Function.update t k T) β P (2 * (2 * Ap t k + T) - s) =
      lz (Function.update t k T) β P s := by
  have hkt := ht k
  have hs1 : 2 * Ap t k + t k < s := by linarith [hs.1]
  have hs2 : s < 2 * Ap t k + 2 * T - t k := by linarith [hs.2]
  unfold lz
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_trichotomy j k with h | h | h
    · have h2 := Ap_lt ht h
      rw [Function.update_of_ne h.ne, Ap_update_le h.le, kz_zero_of (Or.inr (by linarith)),
        kz_zero_of (Or.inr (by linarith))]
    · subst h
      have e : 2 * (2 * Ap t j + T) - s - 2 * Ap t j = 2 * T - (s - 2 * Ap t j) := by ring
      rw [Function.update_self, Ap_update_le le_rfl, kz_tent, kz_tent, e, sub_sub_cancel, min_comm]
    · have h2 := Ap_lt ht h
      rw [Function.update_of_ne h.ne', Ap_update_lt h, kz_zero_of (Or.inl (by linarith)),
        kz_zero_of (Or.inl (by linarith))]
  · have h2 := Ap_lt ht (show k < P + 1 by omega)
    rw [Ap_update_lt (by omega), kz0_zero_of hβ (by linarith), kz0_zero_of hβ (by linarith)]

lemma update_nonneg : ∀ j, 0 ≤ Function.update t k T j := fun j => by
  by_cases h : j = k
  · subst h; rw [Function.update_self]; exact (ht j).trans hT
  · rw [Function.update_of_ne h]; exact ht j

lemma update_pos (hk : k ≤ P) (hL : 0 < 2 * Ap t (P + 1) + β) :
    0 < 2 * Ap (Function.update t k T) (P + 1) + β := by
  rw [Ap_update_lt (by omega)]; linarith

/-- The parameters of the longer contour off the added part. -/
lemma ga_push {b : ℝ} (hb : 2 * Ap t k + t k ≤ b) :
    MeasurePreserving (ga t k T) (volume.restrict (Set.Ioc 0 b))
      ((volume.restrict (Set.Ioc 0 (b + 2 * (T - t k)))).restrict
        (Set.Ioo (2 * Ap t k + T - (T - t k)) (2 * Ap t k + T + (T - t k)))ᶜ) := by
  set p := 2 * Ap t k + t k with hp
  set d := 2 * (T - t k) with hd
  have hp0 : 0 ≤ p := by have := Ap_nonneg ht k; have := ht k; rw [hp]; linarith
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have e0 : Set.Ioo (2 * Ap t k + T - (T - t k)) (2 * Ap t k + T + (T - t k)) =
      Set.Ioo p (p + d) := by rw [hp, hd]; congr 1 <;> ring
  rw [e0]
  have hm : Measurable (ga t k T) := measurable_id.add
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine ⟨hm, ?_⟩
  -- the two parts of the short contour
  have h1 : volume.restrict (Set.Ioc 0 b) =
      volume.restrict (Set.Ioc 0 p) + volume.restrict (Set.Ioc p b) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hp0 hb]
    exact Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
  have m1 : (volume.restrict (Set.Ioc 0 p)).map (ga t k T) = volume.restrict (Set.Ioc 0 p) := by
    have h2 : ga t k T =ᵐ[volume.restrict (Set.Ioc 0 p)] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [ga, ite_eq_right (not_lt.mpr hs.2), add_zero]; rfl
    rw [Measure.map_congr h2, Measure.map_id]
  have m2 : (volume.restrict (Set.Ioc p b)).map (ga t k T) =
      volume.restrict (Set.Ioc (p + d) (b + d)) := by
    have h2 : ga t k T =ᵐ[volume.restrict (Set.Ioc p b)] fun s => s + d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [ga, ite_eq_left hs.1]
    have h3 := (measurePreserving_add_right volume d).restrict_preimage
      (measurableSet_Ioc (a := p + d) (b := b + d))
    have e : (fun s => s + d) ⁻¹' Set.Ioc (p + d) (b + d) = Set.Ioc p b := by
      ext s; simp
    rw [e] at h3
    rw [Measure.map_congr h2, h3.map_eq]
  rw [h1, Measure.map_add _ _ hm, m1, m2, Measure.restrict_restrict measurableSet_Ioo.compl]
  -- up to one point these are the parameters off the added part
  have h4 : ((Set.Ioo p (p + d))ᶜ ∩ Set.Ioc 0 (b + d) : Set ℝ) =ᵐ[volume]
      (Set.Ioc 0 p ∪ Set.Ioc (p + d) (b + d) : Set ℝ) := by
    have h5 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ p + d := by rw [ae_iff]; simp
    filter_upwards [h5] with s hs
    refine ⟨?_, ?_⟩
    · rintro ⟨h6, h7, h8⟩
      by_cases h9 : s ≤ p
      · exact Or.inl ⟨h7, h9⟩
      · refine Or.inr ⟨lt_of_le_of_ne ?_ (Ne.symm hs), h8⟩
        exact not_lt.mp fun h10 => h6 ⟨not_le.mp h9, h10⟩
    · rintro (⟨h6, h7⟩ | ⟨h6, h7⟩)
      · exact ⟨fun h8 => absurd h8.1 (not_lt.mpr h7), h6, by linarith⟩
      · exact ⟨fun h8 => absurd h8.2 (not_lt.mpr h6.le), by linarith, h7⟩
  rw [Measure.restrict_congr_set h4, Measure.restrict_union
    (Set.Ioc_disjoint_Ioc_of_le (by linarith)) measurableSet_Ioc]

/-- **A longer fold is an excursion** at the tip of the fold. -/
def excFold (hk : k ≤ P) (hβ : 0 ≤ β) (hL : 0 < 2 * Ap t (P + 1) + β) :
    Exc (lengths t β P ht hβ hL)
      (lengths (Function.update t k T) β P (update_nonneg ht hT) hβ (update_pos ht hT hk hL)) where
  g := ga t k T
  c := 2 * Ap t k + T
  r := T - t k
  β_eq := rfl
  mono := ga_mono ht hT
  z_eq s _ := lz_ga ht hT hk hβ s
  maps s hs := by
    have h1 : (0 : ℝ) ≤ s := hs.1
    have h2 : s ≤ 2 * Ap t (P + 1) + β := hs.2
    have h3 : 2 * Ap (Function.update t k T) (P + 1) + β =
        2 * Ap t (P + 1) + β + 2 * (T - t k) := by rw [Ap_update_lt (by omega)]; ring
    refine ⟨?_, ?_⟩
    · show ga t k T s ∈ Set.Icc 0 (2 * Ap (Function.update t k T) (P + 1) + β)
      rw [h3, ga]
      split_ifs <;> constructor <;> linarith
    · rw [ga]
      split_ifs with h
      · intro h4; linarith [h4.2]
      · intro h4; linarith [h4.1]
  push := by
    have h1 := Ap_lt ht (show k < P + 1 by omega)
    have h2 := Ap_nonneg ht k
    have h3 : 2 * Ap (Function.update t k T) (P + 1) + β =
        2 * Ap t (P + 1) + β + 2 * (T - t k) := by rw [Ap_update_lt (by omega)]; ring
    have h4 := ga_push ht hT (b := 2 * Ap t (P + 1) + β) (by have := ht k; linarith)
    rw [← h3] at h4
    exact h4
  inside s hs := by
    have h1 := Ap_lt ht (show k < P + 1 by omega)
    have h2 := Ap_nonneg ht k
    have h3 := ht k
    show s ∈ Set.Ioc 0 (2 * Ap (Function.update t k T) (P + 1) + β)
    rw [Ap_update_lt (by omega)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  sym s hs := lz_sym ht hT hk hβ hs
  slope := by
    filter_upwards [Exc.ae_countable _ (Set.countable_singleton (2 * Ap t k + t k))] with s hs
    rcases lt_or_gt_of_ne (show s ≠ 2 * Ap t k + t k from hs) with h | h
    · refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds h] with q hq
      rw [ga, ite_eq_right (not_lt.mpr (le_of_lt hq)), add_zero]; rfl
    · refine ((hasDerivAt_id s).add_const (2 * (T - t k))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds h] with q hq
      rw [ga, ite_eq_left (show 2 * Ap t k + t k < q from hq)]; rfl

end longer

/-! ### Folds of equal length -/

section equal
variable {t : ℕ → ℝ} {T β : ℝ} {P : ℕ}

lemma Ap_const (h : ∀ k ≤ P, t k = T) {k : ℕ} (hk : k ≤ P + 1) : Ap t k = k * T := by
  rw [Ap, Finset.sum_congr rfl fun j hj => h j (by have := Finset.mem_range.mp hj; omega)]
  simp

/-- **Folds of equal length** give the contour `multi`. -/
lemma lz_const (h : ∀ k ≤ P, t k = T) : lz t β P = mz T β P := by
  funext s
  have e : ∀ u : ℝ, kz T 0 u + kz 0 β (u - 2 * T) = kz T β u := fun u => by
    rw [kz0_eq, kz_tent, kz]; ring
  rw [lz, Finset.sum_range_succ, mz, add_assoc, h P le_rfl, Ap_const h (Nat.le_succ P),
    Ap_const h le_rfl]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [h k hk'.le, Ap_const h (by omega)]
    congr 1; ring
  · rw [← e]
    congr 2 <;> push_cast <;> ring

/-- The contour with folds of equal length and `multi` agree. -/
def excMulti (hT : 0 < T) (hβ : 0 ≤ β) (ht : ∀ k, 0 ≤ t k) (h : ∀ k ≤ P, t k = T)
    (hL : 0 < 2 * Ap t (P + 1) + β) : Exc (lengths t β P ht hβ hL) (multi T β P hT hβ) where
  g := id
  c := 0
  r := 0
  β_eq := rfl
  mono := strictMono_id
  z_eq s _ := (congrFun (lz_const h) s).symm
  maps s hs := by
    refine ⟨?_, by simp⟩
    have h2 : s ≤ 2 * Ap t (P + 1) + β := hs.2
    refine ⟨hs.1, ?_⟩
    show s ≤ 2 * ((P + 1) * T) + β
    rw [Ap_const h le_rfl] at h2; push_cast at h2; exact h2
  push := by
    have e : 2 * Ap t (P + 1) + β = 2 * ((P + 1) * T) + β := by
      rw [Ap_const h le_rfl]; push_cast; ring
    have h1 : cm (lengths t β P ht hβ hL) = cm (multi T β P hT hβ) := by
      show volume.restrict (Set.Ioc 0 (2 * Ap t (P + 1) + β)) =
        volume.restrict (Set.Ioc 0 (2 * ((P + 1) * T) + β))
      rw [e]
    rw [h1]
    simp only [sub_zero, add_zero, Set.Ioo_self, Set.compl_empty, Measure.restrict_univ]
    exact MeasurePreserving.id _
  inside := by simp
  sym s hs := by simp at hs
  slope := Eventually.of_forall fun s => hasDerivAt_id s

end equal

/-! ### The length of the contour -/

/-- For almost all parameters the direction has modulus one. -/
lemma norm_ldz {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) : ∀ (P : ℕ) {s : ℝ}, 0 < s → ‖ldz t P s‖ = 1 := by
  have key : ∀ (P : ℕ) {s : ℝ}, 0 < s → (s < 2 * Ap t P →
      ‖∑ k ∈ Finset.range P, gd (t k) (s - 2 * Ap t k)‖ = 1) ∧ (2 * Ap t P ≤ s →
        ∑ k ∈ Finset.range P, gd (t k) (s - 2 * Ap t k) = 0) := by
    intro P s hs
    induction P with
    | zero =>
      refine ⟨fun h => ?_, fun _ => by simp⟩
      simp [Ap] at h; linarith
    | succ P ih =>
      have h0 := ht P
      constructor
      · intro h
        rw [Finset.sum_range_succ]
        by_cases h1 : s < 2 * Ap t P
        · rw [gd_zero_of (Or.inl (by linarith)), add_zero]; exact ih.1 h1
        · rw [ih.2 (not_lt.mp h1), zero_add, gd]
          rw [Ap_succ] at h
          by_cases h2 : s - 2 * Ap t P < t P
          · rw [ite_eq_left ⟨by linarith, h2⟩, norm_one]
          · rw [ite_eq_right (fun h3 => h2 h3.2), ite_eq_left ⟨not_lt.mp h2, by linarith⟩,
              norm_neg, norm_one]
      · intro h
        rw [Ap_succ] at h
        rw [Finset.sum_range_succ, ih.2 (by linarith), gd_zero_of (Or.inr (by linarith)),
          add_zero]
  intro P s hs
  obtain ⟨h1, h2⟩ := key (P + 1) hs
  rw [ldz]
  by_cases h : s < 2 * Ap t (P + 1)
  · rw [ite_eq_right (by linarith), add_zero]; exact h1 h
  · rw [h2 (not_lt.mp h), ite_eq_left (by linarith), zero_add, norm_neg, Complex.norm_I]

/-- **The length of the contour** is `L_C = 2 (t 0 + ⋯ + t P) + β`. -/
theorem arcLen_lengths {t : ℕ → ℝ} {β : ℝ} {P : ℕ} (ht : ∀ k, 0 ≤ t k) (hβ : 0 ≤ β)
    (hL : 0 < 2 * Ap t (P + 1) + β) :
    arcLen (lengths t β P ht hβ hL) = 2 * ∑ k ∈ Finset.range (P + 1), t k + β := by
  have h1 : ∀ᵐ s ∂cm (lengths t β P ht hβ hL), ‖(lengths t β P ht hβ hL).dz s‖ = 1 := by
    filter_upwards [Exc.ae_mem (lengths t β P ht hβ hL)] with s hs
    exact norm_ldz ht P hs.1
  rw [arcLen, integral_congr_ae h1, integral_const, smul_eq_mul, mul_one, Measure.real, cm,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  change (ENNReal.ofReal (2 * Ap t (P + 1) + β - 0)).toReal = _
  rw [sub_zero, ENNReal.toReal_ofReal hL.le]
  rfl

end

end ImpurityComplexity.Hyb
