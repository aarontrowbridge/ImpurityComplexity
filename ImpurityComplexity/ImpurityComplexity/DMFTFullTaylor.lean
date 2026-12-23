import ImpurityComplexity.DMFTFullKron
import Mathlib.Analysis.ODE.Gronwall

/-!
# Second-order expansion of a contour-ordered trace in a coupling

For `H(u) = H₀ + u B` with `‖B‖ ≤ 1`, the partition function grows at most like `e^{ℓ u}` with
`ℓ = M (b - a)` (`zf_le`), and a contour-ordered trace of contractions agrees with its expansion to
second order up to `ℓ³ u³ Tr e^{-βH₀} e^{ℓ u}` (`ctr_taylor`). The constant does not depend on the
number of insertions.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] (Cl : Closed)

/-- The bound `M (b - a)` of the length of the contour. -/
def len : ℝ := Cl.M * (Cl.b - Cl.a)

lemma len_nonneg : 0 ≤ len Cl := mul_nonneg (M_nonneg Cl) (sub_nonneg.mpr Cl.hab.le)

lemma ctr_nil (C : Contour) (H : Matrix n n ℂ) : ctr C H [] = (heat H C.β).trace := by
  simp [ctr, inv, tsort]

variable {Cl} {H₀ B : Matrix n n ℂ}

/-- An integral over the contour of a function bounded by `c` is at most `ℓ c`. -/
lemma norm_contour_integral_le {f : ℝ → ℂ} {c : ℝ} (hc : ∀ τ ∈ Set.Icc Cl.a Cl.b, ‖f τ‖ ≤ c) :
    ‖-I * ∫ τ in Cl.a..Cl.b, Cl.dz τ * f τ‖ ≤ len Cl * c := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Cl.M * c)
    fun τ hτ => ?_).trans ?_
  · rw [Set.uIoc_of_le Cl.hab.le] at hτ
    rw [norm_mul]
    exact mul_le_mul (Cl.dz_le τ) (hc τ ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _) (M_nonneg Cl)
  · rw [abs_of_pos (sub_pos.2 Cl.hab), len]
    exact le_of_eq (by ring)

lemma intervalIntegrable_bdd {f : ℝ → ℂ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ τ ∈ Set.Icc Cl.a Cl.b, ‖f τ‖ ≤ c) :
    IntervalIntegrable (fun τ => Cl.dz τ * f τ) volume Cl.a Cl.b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Cl.hab.le]
  refine Measure.integrableOn_of_bounded (M := Cl.M * c) measure_Ioc_lt_top.ne
    (Cl.dz_meas.mul hf).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
  rw [norm_mul]
  exact mul_le_mul (Cl.dz_le τ) (hc τ ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _) (M_nonneg Cl)

/-- Contractions at points of the contour. -/
def Ok (Cl : Closed) (Y : List (Ins n)) : Prop :=
  ∀ x ∈ Y, ‖x.op‖ ≤ 1 ∧ x.t ∈ Set.Icc Cl.a Cl.b

lemma Ok.snoc {Y : List (Ins n)} (h : Ok Cl Y) (hB : ‖B‖ ≤ 1) {τ : ℝ}
    (hτ : τ ∈ Set.Icc Cl.a Cl.b) : Ok Cl (Y ++ [⟨τ, B, false⟩]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton] at hx; subst hx; exact ⟨hB, hτ⟩

lemma measurable_ctr_snoc (H : Matrix n n ℂ) (Y : List (Ins n)) :
    Measurable fun τ : ℝ => ctr Cl.toContour H (Y ++ [⟨τ, B, false⟩]) := by
  have h := measurable_ctr (Ω := ℝ) Cl.toContour H
    (Y.map (fun x => (fun _ => x.t, x.op, x.odd)) ++ [(fun τ => τ, B, false)]) (by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with ⟨x, -, rfl⟩ | rfl
      · exact measurable_const
      · exact measurable_id)
  refine (congrArg Measurable (funext fun τ => ?_)).mp h
  congr 1
  rw [List.map_append, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id Y]
  rfl

lemma measurable_ctr_snoc2 (H : Matrix n n ℂ) (Y : List (Ins n)) :
    Measurable fun p : ℝ × ℝ =>
      ctr Cl.toContour H (Y ++ [⟨p.1, B, false⟩] ++ [⟨p.2, B, false⟩]) := by
  have h := measurable_ctr (Ω := ℝ × ℝ) Cl.toContour H
    (Y.map (fun x => (fun _ => x.t, x.op, x.odd)) ++ [(fun p => p.1, B, false)] ++
      [(fun p => p.2, B, false)]) (by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨x, -, rfl⟩ | rfl) | rfl
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_snd)
  refine (congrArg Measurable (funext fun τ => ?_)).mp h
  congr 1
  rw [List.map_append, List.map_append, List.map_map]
  congr 2
  conv_rhs => rw [← List.map_id Y]
  rfl

variable (hH₀ : H₀.IsHermitian) (hB : B.IsHermitian) (hB1 : ‖B‖ ≤ 1)
include hH₀ hB hB1

lemma norm_ctr_hl_le {Y : List (Ins n)} (hY : Ok Cl Y) (u : ℝ) :
    ‖ctr Cl.toContour (Hl H₀ B u) Y‖ ≤ zf Cl H₀ B u :=
  norm_ctr_le Cl.toContour (isHermitian_hl H₀ B hH₀ hB u) Y fun x hx => (hY x hx).1

/-- **Growth of the partition function in the coupling.** -/
lemma zf_le {u : ℝ} (hu : 0 ≤ u) : zf Cl H₀ B u ≤ zf Cl H₀ B 0 * Real.exp (len Cl * u) := by
  have hnil : Ok Cl ([] : List (Ins n)) := by simp [Ok]
  have hd : ∀ v, HasDerivAt (fun v => ctr Cl.toContour (Hl H₀ B v) [])
      (dctr Cl H₀ B v []) v := fun v => hasDerivAt_ctr Cl H₀ B v [] (by simp)
  have hz : ∀ v, ‖ctr Cl.toContour (Hl H₀ B v) []‖ = zf Cl H₀ B v := by
    intro v
    refine le_antisymm (norm_ctr_hl_le hH₀ hB hB1 hnil v) ?_
    rw [ctr_nil]
    exact Complex.re_le_norm _
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := zf Cl H₀ B 0) (K := len Cl) (ε := 0)
    (f := fun v => ctr Cl.toContour (Hl H₀ B v) []) (f' := fun v => dctr Cl H₀ B v [])
    (a := 0) (b := u) (fun v _ => (hd v).continuousAt.continuousWithinAt)
    (fun v _ => (hd v).hasDerivWithinAt) (hz 0).le (fun v _ => by
      rw [add_zero, hz v, dctr]
      exact norm_contour_integral_le fun _ hτ => norm_ctr_hl_le hH₀ hB hB1 (hnil.snoc hB1 hτ) v)
    u ⟨hu, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero, hz] at h

lemma zf_nonneg (u : ℝ) : 0 ≤ zf Cl H₀ B u :=
  (norm_nonneg _).trans (norm_ctr_hl_le (Cl := Cl) hH₀ hB hB1 (Y := []) (by simp [Ok]) u)

lemma zf_le_max {u g : ℝ} (hu : 0 ≤ u) (hug : u ≤ g) :
    zf Cl H₀ B u ≤ zf Cl H₀ B 0 * Real.exp (len Cl * g) :=
  (zf_le hH₀ hB hB1 hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hug (len_nonneg Cl))) (zf_nonneg hH₀ hB hB1 0))

omit hH₀ hB hB1 in
/-- A function with a derivative bounded by `c` on `[0, v]` moves by at most `c v`. -/
lemma mean_value {f f' : ℝ → ℂ} (hd : ∀ u, HasDerivAt f (f' u) u) {c v : ℝ} (hv : 0 ≤ v)
    (hc : ∀ u ∈ Set.Icc 0 v, ‖f' u‖ ≤ c) : ‖f v - f 0‖ ≤ c * v := by
  have h := (convex_Icc (0 : ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (fun u _ => (hd u).hasDerivWithinAt) hc (Set.left_mem_Icc.mpr hv) (Set.right_mem_Icc.mpr hv)
  rwa [sub_zero, Real.norm_of_nonneg hv] at h

/-- First step: the trace moves by `ℓ W v`. -/
lemma ctr_taylor0 {Y : List (Ins n)} (hY : Ok Cl Y) {g v : ℝ} (hv : 0 ≤ v) (hvg : v ≤ g) :
    ‖ctr Cl.toContour (Hl H₀ B v) Y - ctr Cl.toContour (Hl H₀ B 0) Y‖ ≤
      len Cl * (zf Cl H₀ B 0 * Real.exp (len Cl * g)) * v := by
  refine mean_value (fun u => hasDerivAt_ctr Cl H₀ B u Y fun x hx => (hY x hx).2) hv
    fun u hu => norm_contour_integral_le fun τ hτ => ?_
  exact (norm_ctr_hl_le hH₀ hB hB1 (hY.snoc hB1 hτ) u).trans
    (zf_le_max hH₀ hB hB1 hu.1 (hu.2.trans hvg))

lemma intervalIntegrable_snoc {Y : List (Ins n)} (hY : Ok Cl Y) (u : ℝ) :
    IntervalIntegrable (fun τ => Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]))
      volume Cl.a Cl.b :=
  intervalIntegrable_bdd (measurable_ctr_snoc _ Y) fun _ hτ =>
    norm_ctr_hl_le hH₀ hB hB1 (hY.snoc hB1 hτ) u

/-- Second step: to first order in the coupling. -/
lemma ctr_taylor1 {Y : List (Ins n)} (hY : Ok Cl Y) {g v : ℝ} (hv : 0 ≤ v) (hvg : v ≤ g) :
    ‖ctr Cl.toContour (Hl H₀ B v) Y - ctr Cl.toContour (Hl H₀ B 0) Y - v * dctr Cl H₀ B 0 Y‖ ≤
      len Cl ^ 2 * (zf Cl H₀ B 0 * Real.exp (len Cl * g)) * v ^ 2 := by
  have hW : 0 ≤ zf Cl H₀ B 0 * Real.exp (len Cl * g) :=
    mul_nonneg (zf_nonneg hH₀ hB hB1 0) (Real.exp_pos _).le
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ => ctr Cl.toContour (Hl H₀ B u) Y - (u : ℂ) * dctr Cl H₀ B 0 Y)
      (dctr Cl H₀ B u Y - dctr Cl H₀ B 0 Y) u := fun u => by
    have h1 := hasDerivAt_ctr Cl H₀ B u Y fun x hx => (hY x hx).2
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (dctr Cl H₀ B 0 Y)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h2
    exact h1.sub h2
  have h := mean_value hd hv (c := len Cl ^ 2 * (zf Cl H₀ B 0 * Real.exp (len Cl * g)) * v)
    fun u hu => by
      have he : dctr Cl H₀ B u Y - dctr Cl H₀ B 0 Y = -I * ∫ τ in Cl.a..Cl.b, Cl.dz τ *
          (ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]) -
            ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩])) := by
        rw [dctr, dctr, ← mul_sub, ← intervalIntegral.integral_sub
          (intervalIntegrable_snoc hH₀ hB hB1 hY u) (intervalIntegrable_snoc hH₀ hB hB1 hY 0)]
        simp only [mul_sub]
      rw [he]
      refine (norm_contour_integral_le fun τ hτ =>
        ctr_taylor0 hH₀ hB hB1 (hY.snoc hB1 hτ) hu.1 (hu.2.trans hvg)).trans ?_
      calc len Cl * (len Cl * (zf Cl H₀ B 0 * Real.exp (len Cl * g)) * u)
          = len Cl ^ 2 * (zf Cl H₀ B 0 * Real.exp (len Cl * g)) * u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (sq_nonneg _) hW)
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h
  calc _ = ‖ctr Cl.toContour (Hl H₀ B v) Y - (v : ℂ) * dctr Cl H₀ B 0 Y -
        ctr Cl.toContour (Hl H₀ B 0) Y‖ := by congr 1; ring
    _ ≤ _ := h
    _ = _ := by ring

omit hH₀ hB hB1 in
/-- The second derivative at `u = 0`. -/
def ddctr (Cl : Closed) (H₀ B : Matrix n n ℂ) (Y : List (Ins n)) : ℂ :=
  -I * ∫ τ in Cl.a..Cl.b, Cl.dz τ * dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩])

omit hH₀ hB hB1 in
lemma measurable_dctr_snoc (Y : List (Ins n)) :
    Measurable fun τ : ℝ => dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩]) := by
  have h : Measurable fun p : ℝ × ℝ =>
      Cl.dz p.2 * ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨p.1, B, false⟩] ++ [⟨p.2, B, false⟩]) :=
    (Cl.dz_meas.comp measurable_snd).mul (measurable_ctr_snoc2 _ Y)
  have h2 : Measurable fun τ : ℝ => ∫ τ' in Set.Ioc Cl.a Cl.b, Cl.dz τ' *
      ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩] ++ [⟨τ', B, false⟩]) :=
    (h.stronglyMeasurable.integral_prod_right').measurable
  simp only [dctr, intervalIntegral.integral_of_le Cl.hab.le]
  exact h2.const_mul _

omit hH₀ hB hB1 in
lemma sub_reorder (a b c d : ℂ) : a - b - c - d = a - c - d - b := by ring

omit hH₀ hB hB1 in
lemma taylor_arith {l W x y : ℝ} (hl : 0 ≤ l) (hW : 0 ≤ W) (h : x ≤ y) :
    l * (l ^ 2 * W * x) ≤ l ^ 3 * W * y := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg hl 3) hW)
  linarith

/-- **Expansion to second order in the coupling.** The remainder is `ℓ³ v³ Tr e^{-βH₀} e^{ℓ v}`,
    whatever the number of insertions. -/
theorem ctr_taylor {Y : List (Ins n)} (hY : Ok Cl Y) {v : ℝ} (hv : 0 ≤ v) :
    ‖ctr Cl.toContour (Hl H₀ B v) Y - ctr Cl.toContour (Hl H₀ B 0) Y - v * dctr Cl H₀ B 0 Y -
        v ^ 2 / 2 * ddctr Cl H₀ B Y‖ ≤
      len Cl ^ 3 * (zf Cl H₀ B 0 * Real.exp (len Cl * v)) * v ^ 3 := by
  have hW : 0 ≤ zf Cl H₀ B 0 * Real.exp (len Cl * v) :=
    mul_nonneg (zf_nonneg hH₀ hB hB1 0) (Real.exp_pos _).le
  have hℓ := len_nonneg Cl
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ => ctr Cl.toContour (Hl H₀ B u) Y - (u : ℂ) * dctr Cl H₀ B 0 Y -
        (u : ℂ) ^ 2 / 2 * ddctr Cl H₀ B Y)
      (dctr Cl H₀ B u Y - dctr Cl H₀ B 0 Y - (u : ℂ) * ddctr Cl H₀ B Y) u := fun u => by
    have h1 : HasDerivAt (fun u => ctr Cl.toContour (Hl H₀ B u) Y) (dctr Cl H₀ B u Y) u :=
      hasDerivAt_ctr Cl H₀ B u Y fun x hx => (hY x hx).2
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have h2 := h0.mul_const (dctr Cl H₀ B 0 Y)
    have h3 := ((h0.pow 2).div_const 2).mul_const (ddctr Cl H₀ B Y)
    rw [one_mul] at h2
    have h4 := (h1.sub h2).sub h3
    refine h4.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have h := mean_value hd hv (c := len Cl ^ 3 * (zf Cl H₀ B 0 * Real.exp (len Cl * v)) * v ^ 2)
    fun u hu => by
      have hpow : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
      have hi0 : IntervalIntegrable (fun τ => Cl.dz τ * dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩]))
          volume Cl.a Cl.b :=
        intervalIntegrable_bdd (measurable_dctr_snoc Y) fun τ hτ => by
          rw [dctr]
          exact norm_contour_integral_le fun τ' hτ' =>
            norm_ctr_hl_le hH₀ hB hB1 ((hY.snoc hB1 hτ).snoc hB1 hτ') 0
      have he : dctr Cl H₀ B u Y - dctr Cl H₀ B 0 Y - (u : ℂ) * ddctr Cl H₀ B Y =
          -I * ∫ τ in Cl.a..Cl.b, Cl.dz τ *
            (ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]) -
              ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩]) -
              u * dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩])) := by
        have e1 : ∀ τ, Cl.dz τ * (ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]) -
              ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩]) -
              u * dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩])) =
            Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]) -
              Cl.dz τ * ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩]) -
              u * (Cl.dz τ * dctr Cl H₀ B 0 (Y ++ [⟨τ, B, false⟩])) := fun τ => by ring
        simp only [e1]
        rw [intervalIntegral.integral_sub ((intervalIntegrable_snoc hH₀ hB hB1 hY u).sub
          (intervalIntegrable_snoc hH₀ hB hB1 hY 0)) (hi0.const_mul _),
          intervalIntegral.integral_sub (intervalIntegrable_snoc hH₀ hB hB1 hY u)
          (intervalIntegrable_snoc hH₀ hB hB1 hY 0), intervalIntegral.integral_const_mul, ddctr]
        rw [show dctr Cl H₀ B u Y = -I * ∫ τ in Cl.a..Cl.b,
            Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) (Y ++ [⟨τ, B, false⟩]) from rfl,
          show dctr Cl H₀ B 0 Y = -I * ∫ τ in Cl.a..Cl.b,
            Cl.dz τ * ctr Cl.toContour (Hl H₀ B 0) (Y ++ [⟨τ, B, false⟩]) from rfl]
        ring
      rw [he]
      refine (norm_contour_integral_le fun τ hτ =>
        ctr_taylor1 hH₀ hB hB1 (hY.snoc hB1 hτ) hu.1 hu.2).trans ?_
      exact taylor_arith hℓ hW hpow
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h
  rw [sub_reorder]
  exact h.trans_eq (by ring)

end

end ImpurityComplexity.Hyb
