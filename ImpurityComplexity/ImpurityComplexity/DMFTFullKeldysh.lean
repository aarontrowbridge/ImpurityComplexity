import ImpurityComplexity.DMFTFullSpace

/-!
# The contour of one fold

`keldysh T β` runs from `0` to `T`, back to `0`, and then to `-iβ`: the contour `C` of the paper for
one fold (`p = 1`), with the imaginary leg placed at the end by cyclicity of the trace. Its length
is `L_C = 2T + β` (`arcLen_keldysh`).
-/

namespace ImpurityComplexity.Hyb

noncomputable section

open MeasureTheory Complex Filter Topology

/-- The complex time at the parameter `s`: forward, backward, and imaginary leg. -/
def kz (T β s : ℝ) : ℂ :=
  ((max 0 (min s (2 * T - s)) : ℝ) : ℂ) - I * ((min β (max 0 (s - 2 * T)) : ℝ) : ℂ)

/-- The derivative of `kz`: `1`, `-1`, `-i` on the three legs. -/
def kdz (T s : ℝ) : ℂ := if s < T then 1 else if s < 2 * T then -1 else -I

lemma norm_kdz (T s : ℝ) : ‖kdz T s‖ = 1 := by unfold kdz; split_ifs <;> simp

lemma kz_im (T β s : ℝ) : (kz T β s).im = -min β (max 0 (s - 2 * T)) := by simp [kz]

lemma kz_re (T β s : ℝ) : (kz T β s).re = max 0 (min s (2 * T - s)) := by simp [kz]

lemma hasDerivAt_kz {T β s : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hs : s ∈ Set.Ioo 0 (2 * T + β) \ {T, 2 * T}) : HasDerivAt (kz T β) (kdz T s) s := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  rcases lt_or_gt_of_ne h2.1 with h | h
  · have e : kz T β =ᶠ[𝓝 s] fun s => (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h⟩] with x hx
      have hx0 := hx.1
      have hx1 := hx.2
      rw [kz, min_eq_left (by linarith), max_eq_right hx0.le, max_eq_left (by linarith),
        min_eq_right hβ]
      simp
    rw [kdz, ite_eq_left h]
    exact hid.congr_of_eventuallyEq e
  · rcases lt_or_gt_of_ne h2.2 with h' | h'
    · have e : kz T β =ᶠ[𝓝 s] fun s => ((2 * T : ℝ) : ℂ) - (s : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h, h'⟩] with x hx
        have hx0 := hx.1
        have hx1 := hx.2
        rw [kz, min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
          min_eq_right hβ]
        simp
      rw [kdz, ite_eq_right (by linarith), ite_eq_left h']
      exact (hid.const_sub _).congr_of_eventuallyEq e
    · have e : kz T β =ᶠ[𝓝 s] fun s => -I * ((s : ℂ) - ((2 * T : ℝ) : ℂ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h', h1⟩] with x hx
        have hx0 := hx.1
        have hx1 := hx.2
        rw [kz, min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]
        push_cast; ring
      rw [kdz, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have := (hid.sub_const (((2 * T : ℝ) : ℂ))).const_mul (-I)
      rw [mul_one] at this
      exact this.congr_of_eventuallyEq e

/-- **The one-fold contour** of real time `T` and inverse temperature `β`. -/
def keldysh (T β : ℝ) (hT : 0 ≤ T) (hβ : 0 ≤ β) (h : 0 < 2 * T + β) : Closed where
  β := β
  z := kz T β
  anti s s' hs := by
    simp only [kz_im]
    exact neg_le_neg (min_le_min_left _ (max_le_max_left _ (by linarith)))
  width s s' := by
    simp only [kz_im]
    have h1 : min β (max 0 (s' - 2 * T)) ≤ β := min_le_left _ _
    have h2 : 0 ≤ min β (max 0 (s - 2 * T)) := le_min hβ (le_max_left _ _)
    linarith
  cont := by unfold kz; fun_prop
  a := 0
  b := 2 * T + β
  hab := h
  za := by
    rw [kz, min_eq_left (by linarith), max_eq_left le_rfl, max_eq_left (by linarith),
      min_eq_right hβ]
    simp
  zb := by
    rw [kz, min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith)]
    simp
  dz := kdz T
  S := {T, 2 * T}
  hS := (Set.toFinite _).countable
  hdz s hs := hasDerivAt_kz hT hβ hs
  dz_meas := Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  M := 1
  dz_le s := (norm_kdz T s).le

/-- **The length of the contour** is `L_C = 2T + β`. -/
theorem arcLen_keldysh (T β : ℝ) (hT : 0 ≤ T) (hβ : 0 ≤ β) (h : 0 < 2 * T + β) :
    arcLen (keldysh T β hT hβ h) = 2 * T + β := by
  have e : ∀ s, ‖(keldysh T β hT hβ h).dz s‖ = 1 := norm_kdz T
  simp only [arcLen, e]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, cm, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  change (ENNReal.ofReal (2 * T + β - 0)).toReal = _
  rw [sub_zero, ENNReal.toReal_ofReal h.le]

end

end ImpurityComplexity.Hyb
