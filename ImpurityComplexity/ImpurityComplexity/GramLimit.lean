import ImpurityComplexity.GroundIso
import ImpurityComplexity.QuenchExists

/-!
# Overlaps of the orbitals of a continuous bath

The multipliers `(ω - iE)^{-j}` of the channels are multipliers in the sense of `Mult` (`mult_gφ`).
`gramΓ` and `emomΓ` are the overlaps and the energies of the orbitals for the density `Γ`; those of a
discrete bath close to `Γ` are close to them (`gram_close`, `emom_close`). So both are positive.
`norm_swap_sub_le`: the swap steps of two rows `U`, `U'` differ by the distance of the rows.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel ComplexConjugate MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {m L M n₀ : ℕ} {Δ E : ℝ}

/-! ## The multipliers -/

lemma norm_sub_IE_ge (hE : 0 < E) {z : ℂ} (hz : |z.im| ≤ z.re) :
    E / 2 ≤ ‖z - Complex.I * E‖ := by
  have h1 : (z - Complex.I * E).re = z.re := by simp
  have h2 : (z - Complex.I * E).im = z.im - E := by simp
  have h3 : z.im ^ 2 ≤ z.re ^ 2 := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have h4 : (E / 2) ^ 2 ≤ ‖z - Complex.I * E‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
    nlinarith [sq_nonneg (2 * z.im - E)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h4

/-- **The multipliers of the channels.** -/
lemma mult_gφ (hΔ : 0 < Δ) (hE : 0 < E) (c : Fin (Nch m n₀)) :
    Mult Δ E ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) (gφ E c) (gφ' E c) := by
  have e : gφ' E c = fun z => conj (gφ E c (conj z)) := by
    funext z
    simp only [gφ', gφ, map_pow, map_inv₀, map_sub, Complex.conj_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, sub_neg_eq_add]
  rw [e]
  refine mult_reflect hΔ ?_ fun z h0 hz => ?_
  · intro z hz
    have hz' : |z.im| < z.re := hz
    have hz0 : z - Complex.I * E ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith [abs_nonneg z.im]
    show DifferentiableWithinAt ℂ (fun z => ((z - Complex.I * E)⁻¹) ^ (chp c).2.val) _ z
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact hz0))
  · have h1 := norm_sub_IE_ge hE hz
    have h2 : ‖(z - Complex.I * E)⁻¹‖ ≤ 1 + 2 / E := by
      rw [norm_inv]
      calc ‖z - Complex.I * E‖⁻¹ ≤ (E / 2)⁻¹ := inv_anti₀ (by positivity) h1
        _ ≤ 1 + 2 / E := by rw [inv_div]; linarith
    rw [gφ, norm_pow]
    calc ‖(z - Complex.I * E)⁻¹‖ ^ (chp c).2.val ≤ (1 + 2 / E) ^ (chp c).2.val :=
          pow_le_pow_left₀ (norm_nonneg _) h2 _
      _ ≤ (1 + 2 / E) ^ n₀ := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
          (Nat.lt_succ_iff.mp (chp c).2.isLt)

/-! ## The overlaps for the density -/

/-- The factor `w(|x|) f(|x|) conj g(|x|)` on the positive (`t`) or non-positive axis. -/
noncomputable def side (t : Bool) (w : ℝ → ℝ) (f g : ℂ → ℂ) (x : ℝ) : ℂ :=
  if decide (0 < x) = t then (w |x| : ℂ) * (f (|x| : ℝ) * conj (g (|x| : ℝ))) else 0

/-- Matrix elements of `w(|ω|)` between the orbitals of a discrete bath. -/
noncomputable def momD (D : DiscreteModel m L) (w : ℝ → ℝ) (E : ℝ) (n₀ : ℕ) :
    Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ :=
  fun c c' => ∑ p, (w |D.ε p| : ℂ) * (gamp D E n₀ c p * conj (gamp D E n₀ c' p))

/-- Matrix elements of `w(|ω|)` between the orbitals for the density `Γ`. Particle channels see
    `ω > 0`; hole channels `ω ≤ 0`, complex conjugated as for the amplitudes `amp`. -/
noncomputable def momΓ (w : ℝ → ℝ) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (E : ℝ)
    (n₀ : ℕ) : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := fun c c' =>
  if (gch c).1 = (gch c').1 then
    (if (gch c).1 then (∫ x : ℝ, side true w (gφ E c) (gφ E c') x • Γ x) (gch c).2 (gch c').2
      else conj ((∫ x : ℝ, side false w (gφ E c') (gφ E c) x • Γ x) (gch c).2 (gch c').2))
  else 0

/-- The overlaps of the orbitals for the density `Γ`. -/
noncomputable abbrev gramΓ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (E : ℝ) (n₀ : ℕ) :
    Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := momΓ (fun _ => 1) Γ E n₀

/-- The energies of the orbitals for the density `Γ`. -/
noncomputable abbrev emomΓ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (E : ℝ) (n₀ : ℕ) :
    Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := momΓ (fun x => x) Γ E n₀

lemma gram_eq_momD (D : DiscreteModel m L) : gram D E n₀ = momD D (fun _ => 1) E n₀ := by
  ext c c'; simp [gram, momD]

lemma emom_eq_momD (D : DiscreteModel m L) : emom D E n₀ = momD D (fun x => x) E n₀ := rfl

/-- The discrete sums in the form of `momΓ`. -/
lemma momD_eq (D : DiscreteModel m L) (w : ℝ → ℝ) (c c' : Fin (Nch m n₀)) :
    momD D w E n₀ c c' =
    if (gch c).1 = (gch c').1 then
      (if (gch c).1 then
        ∑ p, D.V (gch c).2 p * conj (D.V (gch c').2 p) * side true w (gφ E c) (gφ E c') (D.ε p)
      else conj (∑ p, D.V (gch c).2 p * conj (D.V (gch c').2 p) *
        side false w (gφ E c') (gφ E c) (D.ε p)))
    else 0 := by
  rw [momD]
  cases h1 : (gch c).1 <;> cases h2 : (gch c').1 <;> simp only [Bool.false_eq_true, ite_true, ite_false,
    reduceCtorEq, map_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : 0 < D.ε p
    · simp [gamp, amp, side, h1, h2, hp]
    · simp [gamp, amp, side, h1, h2, hp]; ring
  · exact Finset.sum_eq_zero fun p _ => by by_cases hp : 0 < D.ε p <;> simp [gamp, amp, h1, h2, hp]
  · exact Finset.sum_eq_zero fun p _ => by by_cases hp : 0 < D.ε p <;> simp [gamp, amp, h1, h2, hp]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : 0 < D.ε p
    · simp [gamp, amp, side, h1, h2, hp]; ring
    · simp [gamp, amp, side, h1, h2, hp]

/-! ## Closeness -/

section close
variable {B Mf W l : ℝ} {f f' g g' : ℂ → ℂ} {w : ℝ → ℝ}

/-- Opposite halves of the band are `2Δ` apart. -/
lemma band_far {x y : ℝ} (hx : Band Δ E x) (h : 0 < x) (h' : ¬ 0 < y) :
    Δ ≤ |x - y| := by
  have h1 := hx.1
  rw [abs_of_pos h] at h1
  rw [abs_of_pos (by linarith [not_lt.mp h'])]
  linarith [not_lt.mp h']

lemma mult_real {B Mf : ℝ} {f f' : ℂ → ℂ} (hf : Mult Δ E B Mf f f') (hΔ : 0 < Δ) {x : ℝ}
    (hx : Band Δ E x) : ‖f (|x| : ℝ)‖ ≤ B :=
  hf.bound _ (by simpa using hΔ.trans_le hx.1) (by simp)

variable (hΔ : 0 < Δ) (hf : Mult Δ E B Mf f f') (hg : Mult Δ E B Mf g g')
  (hw : ∀ x, Δ ≤ x → x ≤ E → |w x| ≤ W)
  (hl : ∀ x y, Δ ≤ x → x ≤ E → Δ ≤ y → y ≤ E → |w x - w y| ≤ l * |x - y|)

include hΔ hf hg hw in
lemma side_bound (t : Bool) {x : ℝ} (hx : Band Δ E x) : ‖side t w f g x‖ ≤ W * B ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (mult_real hf hΔ hx)
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw _ hx.1 hx.2)
  unfold side
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have := hw _ hx.1 hx.2
    calc _ ≤ W * (B * B) := by
          gcongr
          · exact mult_real hf hΔ hx
          · exact mult_real hg hΔ hx
      _ = _ := by ring
  · rw [norm_zero]; positivity

include hΔ hf hg hw hl in
lemma side_lip (t : Bool) (hl0 : 0 ≤ l) (hM0 : 0 ≤ Mf) {x y : ℝ} (hx : Band Δ E x)
    (hy : Band Δ E y) :
    ‖side t w f g x - side t w f g y‖ ≤ (B ^ 2 * (l + W + W / Δ) + 2 * W * B * Mf) * |x - y| := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (mult_real hf hΔ hx)
  have hW : 0 ≤ W := (abs_nonneg _).trans (hw _ hx.1 hx.2)
  have hxy : abs (|x| - |y|) ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have far : ∀ z : ℂ, ‖z‖ ≤ W * B ^ 2 → Δ ≤ |x - y| →
      ‖z‖ ≤ (B ^ 2 * (l + W + W / Δ) + 2 * W * B * Mf) * |x - y| := by
    intro z hz h
    calc ‖z‖ ≤ W * B ^ 2 / Δ * Δ := by rw [div_mul_cancel₀ _ hΔ.ne']; exact hz
      _ ≤ (B ^ 2 * (l + W + W / Δ) + 2 * W * B * Mf) * |x - y| := by
        have : W * B ^ 2 / Δ ≤ B ^ 2 * (l + W + W / Δ) + 2 * W * B * Mf := by
          have : W * B ^ 2 / Δ = B ^ 2 * (W / Δ) := by ring
          rw [this]
          have : 0 ≤ B ^ 2 * (l + W) + 2 * W * B * Mf := by positivity
          nlinarith
        gcongr
  have sx := side_bound hΔ hf hg hw t hx
  have sy := side_bound hΔ hf hg hw t hy
  unfold side at sx sy ⊢
  by_cases h1 : decide (0 < x) = t <;> by_cases h2 : decide (0 < y) = t
  · rw [ite_eq_left h1, ite_eq_left h2]
    have x1 := hx.1; have x2 := hx.2; have y1 := hy.1; have y2 := hy.2
    have l1 := hf.lip _ _ x1 x2 y1 y2
    have l2 := hg.lip _ _ x1 x2 y1 y2
    have l3 := hl _ _ x1 x2 y1 y2
    have b1 := mult_real hf hΔ hx
    have b2 := mult_real hg hΔ hx
    have b3 := mult_real hg hΔ hy
    have b4 := hw _ y1 y2
    have b5 := mult_real hf hΔ hy
    generalize f (|x| : ℝ) = fx at l1 b1 ⊢
    generalize f (|y| : ℝ) = fy at l1 b5 ⊢
    generalize g (|x| : ℝ) = gx at l2 b2 ⊢
    generalize g (|y| : ℝ) = gy at l2 b3 ⊢
    have e1 : (w |x| : ℂ) * (fx * conj gx) - (w |y| : ℂ) * (fy * conj gy) =
        ((w |x| - w |y| : ℝ) : ℂ) * (fx * conj gx) + (w |y| : ℂ) * ((fx - fy) * conj gx) +
          (w |y| : ℂ) * (fy * conj (gx - gy)) := by push_cast; rw [map_sub]; ring
    rw [e1]
    have t1 : ‖((w |x| - w |y| : ℝ) : ℂ) * (fx * conj gx)‖ ≤ l * |x - y| * (B * B) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (l3.trans (by gcongr)) (mul_le_mul b1 b2 (norm_nonneg _) hB)
        (by positivity) (by positivity)
    have t2 : ‖(w |y| : ℂ) * ((fx - fy) * conj gx)‖ ≤ W * (Mf * |x - y| * B) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul b4 (mul_le_mul (l1.trans (by gcongr)) b2 (norm_nonneg _) (by positivity))
        (by positivity) hW
    have t3 : ‖(w |y| : ℂ) * (fy * conj (gx - gy))‖ ≤ W * (B * (Mf * |x - y|)) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul b4 (mul_le_mul b5 (l2.trans (by gcongr)) (norm_nonneg _) hB)
        (by positivity) hW
    refine (norm_add₃_le).trans ((add_le_add_three t1 t2 t3).trans ?_)
    have : 0 ≤ B ^ 2 * (W + W / Δ) * |x - y| := by positivity
    nlinarith
  · have hd : Δ ≤ |x - y| := by
      cases t
      · simp at h1 h2; rw [abs_sub_comm]; exact band_far hy h2 (not_lt.mpr h1)
      · simp at h1 h2; exact band_far hx h1 (not_lt.mpr h2)
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    rw [ite_eq_left h1] at sx
    exact far _ sx hd
  · have hd : Δ ≤ |x - y| := by
      cases t
      · simp at h1 h2; exact band_far hx h1 (not_lt.mpr h2)
      · simp at h1 h2; rw [abs_sub_comm]; exact band_far hy h2 (not_lt.mpr h1)
    rw [ite_eq_right h1, ite_eq_left h2, zero_sub, norm_neg]
    rw [ite_eq_left h2] at sy
    exact far _ sy hd
  · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, norm_zero]
    have : 0 ≤ B ^ 2 * (l + W + W / Δ) + 2 * W * B * Mf := by positivity
    positivity

end close

/-- **Discrete baths close to `Γ` have matrix elements close to those of `Γ`.** -/
theorem momD_close {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε' : ℝ}
    (hD : Approx D Γ Δ E ε') (hΔ : 0 < Δ) (hE : 0 < E) {w : ℝ → ℝ} {W l : ℝ}
    (hw : ∀ x, Δ ≤ x → x ≤ E → |w x| ≤ W)
    (hl : ∀ x y, Δ ≤ x → x ≤ E → Δ ≤ y → y ≤ E → |w x - w y| ≤ l * |x - y|) (hW : 0 ≤ W)
    (hl0 : 0 ≤ l) (c c' : Fin (Nch m n₀)) :
    ‖momD D w E n₀ c c' - momΓ w Γ E n₀ c c'‖ ≤
      (1 + 2 / E) ^ (2 * n₀) * (l + W + 5 * W / Δ) * ε' := by
  set B := (1 + 2 / E) ^ n₀ with hB
  have hB0 : 0 ≤ B := by positivity
  have hC : B ^ 2 * (l + W + W / Δ) + 2 * W * B * (2 * B / Δ) =
      (1 + 2 / E) ^ (2 * n₀) * (l + W + 5 * W / Δ) := by
    rw [hB, ← pow_mul, mul_comm n₀ 2]; ring
  have hC0 : 0 ≤ B ^ 2 * (l + W + W / Δ) + 2 * W * B * (2 * B / Δ) := by positivity
  have hM0 : 0 ≤ 2 * B / Δ := by positivity
  have key : ∀ (t : Bool) (a b : Fin (Nch m n₀)) (α α' : Fin m),
      ‖∑ p, D.V α p * conj (D.V α' p) * side t w (gφ E a) (gφ E b) (D.ε p) -
        (∫ x : ℝ, side t w (gφ E a) (gφ E b) x • Γ x) α α'‖ ≤
        (B ^ 2 * (l + W + W / Δ) + 2 * W * B * (2 * B / Δ)) * ε' := by
    intro t a b α α'
    refine hD.scale hC0
      (fun x hx => (side_bound hΔ (mult_gφ hΔ hE a) (mult_gφ hΔ hE b) hw t hx).trans ?_)
      (fun x y hx hy => side_lip hΔ (mult_gφ hΔ hE a) (mult_gφ hΔ hE b) hw hl t hl0 hM0 hx hy) α α'
    have : 0 ≤ B ^ 2 * (l + W / Δ) + 2 * W * B * (2 * B / Δ) := by positivity
    nlinarith
  rw [← hC, momD_eq]
  unfold momΓ
  split_ifs with h1 h2
  · exact key true c c' _ _
  · rw [← map_sub, Complex.norm_conj]; exact key false c' c _ _
  · rw [sub_zero, norm_zero]
    exact mul_nonneg hC0 ((norm_nonneg _).trans (hD.2 _ Test.one (gch c).2 (gch c).2))

/-- **The overlaps of a discrete bath close to `Γ` are close to `gramΓ`.** -/
theorem gram_close {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε' : ℝ}
    (hD : Approx D Γ Δ E ε') (hΔ : 0 < Δ) (hE : 0 < E) (c c' : Fin (Nch m n₀)) :
    ‖gram D E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤ (1 + 2 / E) ^ (2 * n₀) * (1 + 5 / Δ) * ε' := by
  have h := momD_close (n₀ := n₀) hD hΔ hE (w := fun _ => 1) (W := 1) (l := 0)
    (fun _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp) zero_le_one le_rfl c c'
  rw [gram_eq_momD]
  convert h using 3; ring

/-- **The energies of a discrete bath close to `Γ` are close to `emomΓ`.** -/
theorem emom_close {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε' : ℝ}
    (hD : Approx D Γ Δ E ε') (hΔ : 0 < Δ) (hE : 0 < E) (c c' : Fin (Nch m n₀)) :
    ‖emom D E n₀ c c' - emomΓ Γ E n₀ c c'‖ ≤
      (1 + 2 / E) ^ (2 * n₀) * (1 + E + 5 * E / Δ) * ε' := by
  have h := momD_close (n₀ := n₀) hD hΔ hE (w := fun x => x) (W := E) (l := 1)
    (fun x h1 h2 => by rw [abs_of_nonneg (hΔ.le.trans h1)]; exact h2)
    (fun _ _ _ _ _ _ => by rw [one_mul]) hE.le zero_le_one c c'
  rw [emom_eq_momD]
  convert h using 3

/-! ## Bounds and positivity -/

lemma norm_gamp_le {D : DiscreteModel m L} (hb : ∀ p, Band Δ E (D.ε p)) (hΔ : 0 < Δ) (hE : 0 < E)
    (c : Fin (Nch m n₀)) (p : Fin L) :
    ‖gamp D E n₀ c p‖ ≤ (1 + 2 / E) ^ n₀ * ‖D.V (gch c).2 p‖ := by
  have h1 := mult_real (mult_gφ (n₀ := n₀) hΔ hE c) hΔ (hb p)
  have h2 : ‖(if (gch c).1 then (if 0 < D.ε p then D.V (gch c).2 p else 0)
      else (if 0 < D.ε p then 0 else conj (D.V (gch c).2 p)))‖ ≤ ‖D.V (gch c).2 p‖ := by
    split_ifs <;> simp
  show ‖_ * gφ E c (|D.ε p| : ℝ)‖ ≤ _
  rw [norm_mul, mul_comm]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

lemma vsq_le_v (D : DiscreteModel m L) (α : Fin m) : D.vsq α ≤ D.v ^ 2 := by
  have h0 : 0 ≤ D.vsq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : √(D.vsq α) ≤ D.v :=
    Finset.single_le_sum (f := fun α => √(D.vsq α)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ α)
  calc D.vsq α = √(D.vsq α) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ D.v ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

/-- Matrix elements of a discrete bath are bounded by its coupling strength. -/
lemma norm_momD_le {D : DiscreteModel m L} (hb : ∀ p, Band Δ E (D.ε p)) (hΔ : 0 < Δ) (hE : 0 < E)
    {w : ℝ → ℝ} {W : ℝ} (hw : ∀ x, Δ ≤ x → x ≤ E → |w x| ≤ W) (hW : 0 ≤ W)
    (c c' : Fin (Nch m n₀)) :
    ‖momD D w E n₀ c c'‖ ≤ W * (1 + 2 / E) ^ (2 * n₀) * D.v ^ 2 := by
  set B := (1 + 2 / E) ^ n₀ with hB
  have hB0 : 0 ≤ B := by positivity
  set a := fun p => ‖D.V (gch c).2 p‖ with ha
  set b := fun p => ‖D.V (gch c').2 p‖ with hb'
  have h1 : ∀ p, ‖(w |D.ε p| : ℂ) * (gamp D E n₀ c p * conj (gamp D E n₀ c' p))‖ ≤
      W * B ^ 2 * ((a p ^ 2 + b p ^ 2) / 2) := by
    intro p
    have hx := hb p
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have g1 := norm_gamp_le hb hΔ hE c p
    have g2 := norm_gamp_le hb hΔ hE c' p
    have hw' := hw _ hx.1 hx.2
    calc _ ≤ W * ((B * a p) * (B * b p)) :=
          mul_le_mul hw' (mul_le_mul g1 g2 (norm_nonneg _) (by positivity)) (by positivity) hW
      _ ≤ W * B ^ 2 * ((a p ^ 2 + b p ^ 2) / 2) := by
          have : a p * b p ≤ (a p ^ 2 + b p ^ 2) / 2 := by nlinarith [sq_nonneg (a p - b p)]
          calc W * ((B * a p) * (B * b p)) = W * B ^ 2 * (a p * b p) := by ring
            _ ≤ _ := by gcongr
  have h2 : ∑ p, (a p ^ 2 + b p ^ 2) / 2 ≤ D.v ^ 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have e1 : ∑ p, a p ^ 2 = D.vsq (gch c).2 := rfl
    have e2 : ∑ p, b p ^ 2 = D.vsq (gch c').2 := rfl
    rw [e1, e2]
    have := vsq_le_v D (gch c).2
    have := vsq_le_v D (gch c').2
    linarith
  calc ‖momD D w E n₀ c c'‖ ≤ ∑ p, W * B ^ 2 * ((a p ^ 2 + b p ^ 2) / 2) :=
        norm_sum_le_of_le _ fun p _ => h1 p
    _ = W * B ^ 2 * ∑ p, (a p ^ 2 + b p ^ 2) / 2 := by rw [Finset.mul_sum]
    _ ≤ W * B ^ 2 * D.v ^ 2 := by gcongr
    _ = _ := by rw [hB, ← pow_mul, mul_comm n₀ 2]

/-- Matrix elements of a positive weight between the orbitals of a discrete bath are positive. -/
lemma momD_posSemidef (D : DiscreteModel m L) {w : ℝ → ℝ} (hw : ∀ p, 0 ≤ w |D.ε p|) :
    (momD D w E n₀).PosSemidef := by
  have e : momD D w E n₀ = (Matrix.of fun c p => gamp D E n₀ c p) *
      diagonal (fun p => (w |D.ε p| : ℂ)) * (Matrix.of fun c p => gamp D E n₀ c p)ᴴ := by
    ext c c'
    rw [Matrix.mul_apply]
    simp only [momD, mul_diagonal, conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  exact PosSemidef.diagonal fun p => by simpa using hw p

lemma v_le_vΓ {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ}
    (hD : Approx D Γ Δ E ε) (hε : ε ≤ 1) : D.v ≤ vΓ Γ := by
  refine (approx_v_le hD).trans ?_
  have : ∑ α, √(((∫ x : ℝ, Γ x) α α).re + ε) ≤
      ∑ α, √(((∫ x : ℝ, Γ x) α α).re + 1) := Finset.sum_le_sum fun α _ => Real.sqrt_le_sqrt (by linarith)
  rw [vΓ]; linarith

section limit
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
  (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
  (hE : Δ ≤ E) {w : ℝ → ℝ} {W l : ℝ} (hw : ∀ x, Δ ≤ x → x ≤ E → |w x| ≤ W)
  (hl : ∀ x y, Δ ≤ x → x ≤ E → Δ ≤ y → y ≤ E → |w x - w y| ≤ l * |x - y|) (hW : 0 ≤ W)
  (hl0 : 0 ≤ l)

include hi hp h0 hΔ hE hw hl hW hl0 in
/-- Matrix elements of a weight between the orbitals for `Γ` are bounded by `vΓ`. -/
theorem norm_momΓ_le (c c' : Fin (Nch m n₀)) :
    ‖momΓ w Γ E n₀ c c'‖ ≤ W * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set C := (1 + 2 / E) ^ (2 * n₀) * (l + W + 5 * W / Δ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨L, D, -, hD⟩ := exists_approx hi hp h0 hΔ hE
    (lt_min one_pos (div_pos hη (by linarith : (0 : ℝ) < C + 1))) 0
  have h1 := momD_close (n₀ := n₀) hD hΔ hE0 hw hl hW hl0 c c'
  have h2 := norm_momD_le (n₀ := n₀) hD.1 hΔ hE0 hw hW c c'
  have h3 : D.v ^ 2 ≤ vΓ Γ ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (v_le_vΓ hD (min_le_left _ _)) 2
  have h4 : C * min 1 (η / (C + 1)) ≤ η := by
    calc C * min 1 (η / (C + 1)) ≤ C * (η / (C + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  calc ‖momΓ w Γ E n₀ c c'‖ ≤
        ‖momD D w E n₀ c c'‖ + ‖momD D w E n₀ c c' - momΓ w Γ E n₀ c c'‖ := by
        have := norm_sub_le (momD D w E n₀ c c') (momD D w E n₀ c c' - momΓ w Γ E n₀ c c')
        rwa [sub_sub_cancel] at this
    _ ≤ W * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 + η := by
        have : W * (1 + 2 / E) ^ (2 * n₀) * D.v ^ 2 ≤ W * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
          gcongr
        linarith

include hi hp h0 hΔ hE hw hl hW hl0 in
/-- Matrix elements of a positive weight between the orbitals for `Γ` are positive. -/
theorem momΓ_posSemidef (hw0 : ∀ x, Δ ≤ x → x ≤ E → 0 ≤ w x) :
    (momΓ w Γ E n₀).PosSemidef := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set C := (1 + 2 / E) ^ (2 * n₀) * (l + W + 5 * W / Δ) with hC
  choose L D _ hD using fun k : ℕ => exists_approx hi hp h0 hΔ hE
    (show (0 : ℝ) < 1 / (k + 1) by positivity) 0
  have hT : Tendsto (fun k => momD (D k) w E n₀) atTop (𝓝 (momΓ w Γ E n₀)) := by
    refine tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mpr fun c' => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (fun k => (norm_norm _).trans_le
      (momD_close (n₀ := n₀) (hD k) hΔ hE0 hw hl hW hl0 c c')) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hT (Eventually.of_forall fun k => ?_)
  exact momD_posSemidef (D k) fun p => hw0 _ ((hD k).1 p).1 ((hD k).1 p).2

end limit

/-- **The overlaps for `Γ` are positive.** -/
theorem gramΓ_posSemidef {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) : (gramΓ Γ E n₀).PosSemidef :=
  momΓ_posSemidef hi hp h0 hΔ hE (W := 1) (l := 0) (fun _ _ _ => by simp)
    (fun _ _ _ _ _ _ => by simp) zero_le_one le_rfl fun _ _ _ => zero_le_one

/-- **The energies for `Γ` are positive.** -/
theorem emomΓ_posSemidef {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) : (emomΓ Γ E n₀).PosSemidef :=
  momΓ_posSemidef hi hp h0 hΔ hE (W := E) (l := 1)
    (fun x h1 h2 => by rw [abs_of_nonneg (hΔ.le.trans h1)]; exact h2)
    (fun _ _ _ _ _ _ => by rw [one_mul]) (hΔ.le.trans hE) zero_le_one fun x h1 _ => hΔ.le.trans h1

lemma emomΓ_isHermitian {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) : (emomΓ Γ E n₀).IsHermitian := (emomΓ_posSemidef hi hp h0 hΔ hE).1

/-- Bound on the overlaps for `Γ`. -/
theorem norm_gramΓ_le {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (c c' : Fin (Nch m n₀)) :
    ‖gramΓ Γ E n₀ c c'‖ ≤ (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
  have := norm_momΓ_le hi hp h0 hΔ hE (W := 1) (l := 0) (w := fun _ => 1) (fun _ _ _ => by simp)
    (fun _ _ _ _ _ _ => by simp) zero_le_one le_rfl c c'
  rwa [one_mul] at this

/-- Bound on the energies for `Γ`. -/
theorem norm_emomΓ_le {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (c c' : Fin (Nch m n₀)) :
    ‖emomΓ Γ E n₀ c c'‖ ≤ E * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 :=
  norm_momΓ_le hi hp h0 hΔ hE (W := E) (l := 1) (w := fun x => x)
    (fun x h1 h2 => by rw [abs_of_nonneg (hΔ.le.trans h1)]; exact h2)
    (fun _ _ _ _ _ _ => by rw [one_mul]) (hΔ.le.trans hE) zero_le_one c c'

/-- Bound on the overlaps of a discrete bath close to `Γ`. -/
lemma norm_gram_le {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ}
    (hD : Approx D Γ Δ E ε) (hε : ε ≤ 1) (hΔ : 0 < Δ) (hE : 0 < E) (c c' : Fin (Nch m n₀)) :
    ‖gram D E n₀ c c'‖ ≤ (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
  have h1 := norm_momD_le (n₀ := n₀) (w := fun _ => 1) hD.1 hΔ hE (fun _ _ _ => by simp)
    zero_le_one c c'
  have h2 : D.v ^ 2 ≤ vΓ Γ ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (v_le_vΓ hD hε) 2
  rw [gram_eq_momD]
  refine h1.trans ?_
  rw [one_mul]; gcongr

/-- Bound on the energies of a discrete bath close to `Γ`. -/
lemma norm_emom_le {D : DiscreteModel m L} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ}
    (hD : Approx D Γ Δ E ε) (hε : ε ≤ 1) (hΔ : 0 < Δ) (hE : 0 < E) (c c' : Fin (Nch m n₀)) :
    ‖emom D E n₀ c c'‖ ≤ E * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
  have h1 := norm_momD_le (n₀ := n₀) (w := fun x => x) hD.1 hΔ hE
    (fun x h1 h2 => by rw [abs_of_nonneg (hΔ.le.trans h1)]; exact h2) hE.le c c'
  have h2 : D.v ^ 2 ≤ vΓ Γ ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (v_le_vΓ hD hε) 2
  rw [emom_eq_momD]
  refine h1.trans ?_
  gcongr

/-! ## The swap step -/

section swap
variable {i : Type*} [Fintype i] [DecidableEq i] {n : ℕ} {P : Matrix i i ℂ}

/-- A fermionic mode `∑ f_p b_p` has norm `(∑ |f_p|²)^{1/2}`. -/
lemma norm_bf_le (hP : Par P) (f : Fin n → Fin L → ℂ) (c : Fin n) :
    ‖bf P f c‖ ≤ √(∑ p, ‖f c p‖ ^ 2) := by
  set b := bf P f c with hb
  set s := ∑ p, ‖f c p‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : bᴴ * b + b * bᴴ = (s : ℂ) • 1 := by
    rw [hb, bfH, bf, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ) (f := fun x y => f c x • ef P x * conj (f c y) • (ef P y)ᴴ),
      ← Finset.sum_add_distrib]
    have e : ∀ p q : Fin L, conj (f c p) • (ef P p)ᴴ * f c q • ef P q + f c q • ef P q *
        conj (f c p) • (ef P p)ᴴ = if q = p then ((‖f c p‖ ^ 2 : ℝ) : ℂ) • 1 else 0 := by
      intro p q
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (f c q), ← smul_add, efd_eq hP, add_comm,
        ef_car hP.sq]
      split_ifs with h
      · subst h
        rw [Complex.conj_mul', Complex.ofReal_pow]
      · rw [smul_zero]
    simp_rw [← Finset.sum_add_distrib, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_smul]
    rw [hs]; push_cast; rfl
  have h2 : (bᴴ * b).PosSemidef := posSemidef_conjTranspose_mul_self b
  have h3 : ((s : ℂ) • 1 - bᴴ * b).PosSemidef := by
    rw [← h1, add_sub_cancel_left]; exact posSemidef_self_mul_conjTranspose b
  have h4 : ‖bᴴ * b‖ ≤ s := by
    refine (CStarAlgebra.norm_le_iff_le_algebraMap (bᴴ * b) hs0
      (Matrix.nonneg_iff_posSemidef.mpr h2)).mpr ?_
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    convert h3 using 2
  rw [l2_opNorm_conjTranspose_mul_self] at h4
  exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma ext_sub (X Y : Matrix i i ℂ) : ext (Fin L) X - ext (Fin L) Y = ext (Fin L) (X - Y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ext_add, ← neg_one_smul ℂ Y, ext_smul, neg_one_smul]

end swap

/-- **The swap steps of two rows `U`, `U'` are close.** -/
lemma norm_swap_sub_le (e : Fin L → ℝ) (f : Fin (Nch m n₀) → Fin L → ℂ)
    {U U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {u : ℝ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {B B' : IOp m} {o o' : Bool}
    (hB : HasPar (parity (Fin m)) B o) (hB' : HasPar (parity (Fin m)) B' o') :
    ‖HS e f (swapStep U hu hU B o hB) - HS e f (swapStep U' hu hU' B' o' hB')‖ ≤
      2 * u⁻¹ * ∑ c, ∑ a, ‖U a c - U' a c‖ * √(∑ p, ‖f c p‖ ^ 2) := by
  set P := aP m M
  have hO : ∀ c, ‖swapO U u c - swapO U' u c‖ ≤ u⁻¹ * ∑ a, ‖U a c - U' a c‖ := by
    intro c
    have e1 : swapO U u c - swapO U' u c = ∑ a, ((u : ℂ)⁻¹ * conj (U a c - U' a c)) •
        ef (parity (Fin m)) a := by
      rw [swapO, swapO, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← sub_smul, map_sub, mul_sub]
    rw [e1, Finset.mul_sum]
    refine (norm_comb_le _ fun a => norm_ef_le norm_parity_le a).trans_eq
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_conj]
  have e2 : HS e f (swapStep U hu hU B o hB) - HS e f (swapStep U' hu hU' B' o' hB') =
      ∑ c, ((ext (Fin L) (swapO U u c - swapO U' u c))ᴴ * bf P f c +
        (bf P f c)ᴴ * ext (Fin L) (swapO U u c - swapO U' u c)) := by
    simp only [HS, swapStep, Bool.false_eq_true, ite_false, add_zero, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ext_sub, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e2, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun c _ => ?_
  have hb := norm_bf_le (L := L) (aP_par (m := m) (M := M)) f c
  have hx := (Exchange.norm_ext_le (κ := Fin L) (swapO U u c - swapO U' u c)).trans (hO c)
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖(ext (Fin L) (swapO U u c - swapO U' u c))ᴴ * bf P f c‖ ≤
      u⁻¹ * ∑ a, ‖U a c - U' a c‖ * √(∑ p, ‖f c p‖ ^ 2) := by
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul hx hb (norm_nonneg _) (by positivity)
  have b2 : ‖(bf P f c)ᴴ * ext (Fin L) (swapO U u c - swapO U' u c)‖ ≤
      u⁻¹ * ∑ a, ‖U a c - U' a c‖ * √(∑ p, ‖f c p‖ ^ 2) := by
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose, ← Finset.sum_mul, ← mul_assoc, mul_comm]
    exact mul_le_mul hx hb (norm_nonneg _) (by positivity)
  linarith [b1, b2]

end ImpurityComplexity.Quench
