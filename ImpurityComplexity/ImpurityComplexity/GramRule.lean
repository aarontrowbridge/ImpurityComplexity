import ImpurityComplexity.OrbCompute
import ImpurityComplexity.GramLimit
import ImpurityComplexity.QuenchCostThree

/-!
# Overlaps and energies of the orbitals by the quench rule

The nodes of `quench_rule_adm` also give the overlaps `gramΓ` and the energies `emomΓ` of the
orbitals. The weight `|ω|` of the energies is not admissible near `ω = 0`; `wR R ω = R² ω/(R² + ω²)`
replaces it, at a cost `E³/R²` on the band. `ruleGram_close`, `ruleEmom_close`: the errors, through
discrete baths. `cost_ruleGram`, `cost_ruleEmom`: the operations from the nodes, weights, values of
`Γ` and `E`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange Sectorial DiscreteModel ComplexConjugate MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {m n₀ : ℕ} {Δ E : ℝ}

/-! ## The weight `ω` -/

lemma Mult.mono {B M B' M' : ℝ} {f f' : ℂ → ℂ} (h : Mult Δ E B M f f') (hB : B ≤ B') (hM : M ≤ M') :
    Mult Δ E B' M' f f' where
  diff := h.diff
  diff' := h.diff'
  bound z h1 h2 := (h.bound z h1 h2).trans hB
  bound' z h1 h2 := (h.bound' z h1 h2).trans hB
  conj_eq := h.conj_eq
  lip x y h1 h2 h3 h4 :=
    (h.lip x y h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

/-- The weight `R² z / (R² + z²)`: it is `z` up to `z³/R²` on the band and at most `R` in the
    sector. -/
noncomputable def wR (R : ℝ) (z : ℂ) : ℂ := R ^ 2 * z / (R ^ 2 + z ^ 2)

lemma wR_ne {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : |z.im| ≤ z.re) : (R : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.zero_re] at h1
  have : z.im * z.im ≤ z.re * z.re := by
    have := abs_le.mp hz
    nlinarith [abs_nonneg z.im]
  nlinarith [mul_pos hR hR]

lemma norm_wR_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : |z.im| ≤ z.re) :
    ‖wR R z‖ ≤ R := by
  have hw := wR_ne hR hz
  have hn : 0 < ‖(R : ℂ) ^ 2 + z ^ 2‖ := norm_pos_iff.mpr hw
  rw [wR, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_iff₀ hn]
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 : ‖(R : ℂ) ^ 2 + z ^ 2‖ ^ 2 =
      (R ^ 2 + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hyx : z.im ^ 2 ≤ z.re ^ 2 := by
    have := abs_le.mp hz
    nlinarith [abs_nonneg z.im]
  have h3 : (R * ‖z‖) ^ 2 ≤ ‖(R : ℂ) ^ 2 + z ^ 2‖ ^ 2 := by
    rw [mul_pow, h1, h2]
    nlinarith [sq_nonneg (R ^ 2 - z.re ^ 2 - z.im ^ 2),
      mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hyx)]
  have h4 : R * ‖z‖ ≤ ‖(R : ℂ) ^ 2 + z ^ 2‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h3
  nlinarith

lemma wR_diff {R : ℝ} (hR : 0 < R) : DifferentiableOn ℂ (wR R) {z | |z.im| < z.re} := by
  intro z hz
  have hz' : |z.im| < z.re := hz
  have h0 := wR_ne hR hz'.le
  have h : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) ^ 2 * z * ((R : ℂ) ^ 2 + z ^ 2)⁻¹) z := by
    fun_prop (disch := exact h0)
  have e : wR R = fun z : ℂ => (R : ℂ) ^ 2 * z * ((R : ℂ) ^ 2 + z ^ 2)⁻¹ := by
    funext w; rw [wR, div_eq_mul_inv]
  rw [e]
  exact h.differentiableWithinAt

lemma wR_err {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : 0 ≤ x) (hxE : x ≤ E) :
    ‖wR R x - x‖ ≤ E ^ 3 / R ^ 2 := by
  have e : wR R x - x = ((-(x ^ 3 / (R ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
    have h1 : (R : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 + x ^ 2 ≠ 0)
    rw [wR]; push_cast; field_simp; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  calc x ^ 3 / (R ^ 2 + x ^ 2) ≤ x ^ 3 / R ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ ≤ E ^ 3 / R ^ 2 := by gcongr

/-- `wR R · gφ` is a multiplier, bounded by `R (1 + 2/E)^n₀`. -/
lemma mult_wR (hΔ : 0 < Δ) (hE : 0 < E) {R : ℝ} (hR : 0 < R) (c : Fin (Nch m n₀)) :
    Mult Δ E (R * (1 + 2 / E) ^ n₀) (2 * (R * (1 + 2 / E) ^ n₀) / Δ)
      (fun z => wR R z * gφ E c z) fun z => conj (wR R (conj z) * gφ E c (conj z)) := by
  have hg := mult_gφ (m := m) hΔ hE c
  refine mult_reflect hΔ ((wR_diff hR).mul hg.diff) fun z h0 hz => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_wR_le hR hz) (hg.bound z h0 hz) (norm_nonneg _) hR.le

/-! ## Overlaps and energies by the rule -/

/-- Matrix elements of a weight `F` between the orbitals, by the rule `q`, in the form of `momΓ`. -/
noncomputable def momQ (F : ℂ → ℂ) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ)
    (n₀ : ℕ) : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := fun c c' =>
  if (gch c).1 = (gch c').1 then
    (if (gch c).1 then
      ruleSum q (fun z => half 1 (fun z => F z * gφ E c z) (gφ' E c') 0 z • Γ z)
        (gch c).2 (gch c').2
    else conj (ruleSum q (fun z => half (-1) (fun z => F z * gφ E c' z) (gφ' E c) 0 z • Γ z)
      (gch c).2 (gch c').2))
  else 0

/-- The overlaps by the rule. -/
noncomputable abbrev ruleGram (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ)
    (n₀ : ℕ) : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := momQ (fun _ => 1) Γ q E n₀

/-- The energies by the rule, with the weight `wR R`. -/
noncomputable abbrev ruleEmom (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ)
    (n₀ : ℕ) (R : ℝ) : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ := momQ (wR R) Γ q E n₀

section close
variable {F : ℂ → ℂ} {w : ℝ → ℝ} {η : ℝ}

lemma half_side_true (hΔ : 0 < Δ) (hE : 0 < E)
    (hη : ∀ x : ℝ, Δ ≤ x → x ≤ E → ‖F x - w x‖ ≤ η) (c c' : Fin (Nch m n₀)) {x : ℝ}
    (hx : Band Δ E x) :
    ‖half 1 (fun z => F z * gφ E c z) (gφ' E c') 0 x - side true w (gφ E c) (gφ E c') x‖ ≤
      η * (1 + 2 / E) ^ (2 * n₀) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη Δ le_rfl (hx.1.trans hx.2))
  simp only [half, side, Complex.ofReal_one, one_mul, Complex.ofReal_re, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, decide_eq_true_eq]
  by_cases h : 0 < x
  · have hx' := hx
    rw [Band, abs_of_pos h] at hx'
    rw [ite_eq_left h, ite_eq_left h, abs_of_pos h,
      (mult_gφ (m := m) hΔ hE c').conj_eq x hx'.1 hx'.2]
    have e : F x * gφ E c x * conj (gφ E c' x) - (w x : ℂ) * (gφ E c x * conj (gφ E c' x)) =
        (F x - w x) * gφ E c x * conj (gφ E c' x) := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_conj]
    have b1 := mult_real (mult_gφ (m := m) hΔ hE c) hΔ hx
    have b2 := mult_real (mult_gφ (m := m) hΔ hE c') hΔ hx
    rw [abs_of_pos h] at b1 b2
    calc ‖F x - w x‖ * ‖gφ E c x‖ * ‖gφ E c' x‖ ≤ η * (1 + 2 / E) ^ n₀ * (1 + 2 / E) ^ n₀ := by
          gcongr
          exact hη x hx'.1 hx'.2
      _ = η * (1 + 2 / E) ^ (2 * n₀) := by rw [mul_assoc, ← pow_add, two_mul]
  · rw [ite_eq_right h, ite_eq_right h, sub_zero, norm_zero]; positivity

lemma half_side_false (hΔ : 0 < Δ) (hE : 0 < E)
    (hη : ∀ x : ℝ, Δ ≤ x → x ≤ E → ‖F x - w x‖ ≤ η) (c c' : Fin (Nch m n₀)) {x : ℝ}
    (hx : Band Δ E x) :
    ‖half (-1) (fun z => F z * gφ E c' z) (gφ' E c) 0 x - side false w (gφ E c') (gφ E c) x‖ ≤
      η * (1 + 2 / E) ^ (2 * n₀) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη Δ le_rfl (hx.1.trans hx.2))
  simp only [half, side, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.ofReal_re,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_pos, decide_eq_false_iff_not,
    not_lt]
  by_cases h : x < 0
  · have hx' := hx
    rw [Band, abs_of_neg h] at hx'
    rw [ite_eq_left h, ite_eq_left h.le, abs_of_neg h, ← Complex.ofReal_neg,
      (mult_gφ (m := m) hΔ hE c).conj_eq (-x) hx'.1 hx'.2]
    have e : F ((-x : ℝ) : ℂ) * gφ E c' (-x : ℝ) * conj (gφ E c (-x : ℝ)) -
        (w (-x) : ℂ) * (gφ E c' (-x : ℝ) * conj (gφ E c (-x : ℝ))) =
        (F ((-x : ℝ) : ℂ) - w (-x)) * gφ E c' (-x : ℝ) * conj (gφ E c (-x : ℝ)) := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_conj]
    have b1 := mult_real (mult_gφ (m := m) hΔ hE c) hΔ hx
    have b2 := mult_real (mult_gφ (m := m) hΔ hE c') hΔ hx
    rw [abs_of_neg h] at b1 b2
    calc ‖F ((-x : ℝ) : ℂ) - w (-x)‖ * ‖gφ E c' (-x : ℝ)‖ * ‖gφ E c (-x : ℝ)‖ ≤
          η * (1 + 2 / E) ^ n₀ * (1 + 2 / E) ^ n₀ := by
          gcongr
          exact hη (-x) hx'.1 hx'.2
      _ = η * (1 + 2 / E) ^ (2 * n₀) := by rw [mul_assoc, ← pow_add, two_mul]
  · have h' : 0 < x := by
      rcases (not_lt.mp h).lt_or_eq with h1 | h1
      · exact h1
      · have := hx.1; rw [← h1, abs_zero] at this; linarith
    rw [ite_eq_right h, ite_eq_right (not_le.mpr h'), sub_zero, norm_zero]; positivity

lemma sum_V_le {L : ℕ} (D : DiscreteModel m L) (α α' : Fin m) :
    ∑ p, ‖D.V α p‖ * ‖D.V α' p‖ ≤ D.v ^ 2 := by
  have h1 : ∀ p, ‖D.V α p‖ * ‖D.V α' p‖ ≤ (‖D.V α p‖ ^ 2 + ‖D.V α' p‖ ^ 2) / 2 := fun p => by
    nlinarith [sq_nonneg (‖D.V α p‖ - ‖D.V α' p‖)]
  calc _ ≤ ∑ p, (‖D.V α p‖ ^ 2 + ‖D.V α' p‖ ^ 2) / 2 := Finset.sum_le_sum fun p _ => h1 p
    _ = (D.vsq α + D.vsq α') / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
    _ ≤ D.v ^ 2 := by have := vsq_le_v D α; have := vsq_le_v D α'; linarith

/-- **The rule reproduces the matrix elements of a weight**, through discrete baths: the error is
    `B² ε` from the rule and `η (1 + 2/E)^(2 n₀) vΓ²` from the weight. -/
theorem momQ_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {ε : ℝ}
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    {F : ℂ → ℂ} {w : ℝ → ℝ} {B Mf W l η : ℝ} (hB : 0 < B) (hMf : 0 ≤ Mf)
    (hf : ∀ c : Fin (Nch m n₀), ∃ f', Mult Δ E B Mf (fun z => F z * gφ E c z) f')
    (hg : ∀ c : Fin (Nch m n₀), Mult Δ E B Mf (gφ' E c) (gφ E c))
    (hw : ∀ x, Δ ≤ x → x ≤ E → |w x| ≤ W)
    (hl : ∀ x y, Δ ≤ x → x ≤ E → Δ ≤ y → y ≤ E → |w x - w y| ≤ l * |x - y|) (hW : 0 ≤ W)
    (hl0 : 0 ≤ l) (hη : ∀ x : ℝ, Δ ≤ x → x ≤ E → ‖F x - w x‖ ≤ η) (c c' : Fin (Nch m n₀)) :
    ‖momQ F Γ q E n₀ c c' - momΓ w Γ E n₀ c c'‖ ≤
      B ^ 2 * ε + η * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη Δ le_rfl hE)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hq (fun _ => 0) ⟨differentiableOn_const _,
    fun _ _ _ => by simp⟩)
  set C₁ := Cq B Mf Δ 0 with hC₁
  set C₂ := (1 + 2 / E) ^ (2 * n₀) * (l + W + 5 * W / Δ) with hC₂
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁, Cq]; positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set e₀ := η * (1 + 2 / E) ^ (2 * n₀) with he₀
  have he₀0 : 0 ≤ e₀ := by positivity
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  set ε' := min 1 (ζ / (C₁ + C₂ + 1)) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'ζ : (C₁ + C₂) * ε' ≤ ζ := by
    calc (C₁ + C₂) * ε' ≤ (C₁ + C₂ + 1) * (ζ / (C₁ + C₂ + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hε'0.le (by positivity)
      _ = ζ := by field_simp
  obtain ⟨L, D, -, hD⟩ := exists_approx hi hp h0 hΔ hE hε'0 0
  have hv : D.v ≤ vΓ Γ := v_le_vΓ hD hε'1
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h3 := momD_close (n₀ := n₀) hD hΔ hE0 hw hl hW hl0 c c'
  have key : ∀ (f f' g g' : ℂ → ℂ), Mult Δ E B Mf f f' → Mult Δ E B Mf g g' → ∀ e : ℝ, |e| = 1 →
      ∀ s : ℝ → ℂ, (∀ x, Band Δ E x → ‖half e f g 0 x - s x‖ ≤ e₀) → ∀ α α',
      ‖ruleSum q (fun z => half e f g 0 z • Γ z) α α' -
        ∑ p, D.V α p * conj (D.V α' p) * s (D.ε p)‖ ≤ B ^ 2 * ε + C₁ * ε' + e₀ * D.v ^ 2 := by
    intro f f' g g' hf hg e he s hs α α'
    have k1 := half_close hq hD hΔ hB hMf he hf hg le_rfl le_rfl α α'
    have k2 : ‖∑ p, D.V α p * conj (D.V α' p) * half e f g 0 (D.ε p) -
        ∑ p, D.V α p * conj (D.V α' p) * s (D.ε p)‖ ≤ e₀ * D.v ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p, ‖D.V α p * conj (D.V α' p) * half e f g 0 (D.ε p) -
            D.V α p * conj (D.V α' p) * s (D.ε p)‖ ≤ ∑ p, ‖D.V α p‖ * ‖D.V α' p‖ * e₀ := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_left (hs _ (hD.1 p)) (by positivity)
        _ = e₀ * ∑ p, ‖D.V α p‖ * ‖D.V α' p‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ e₀ * D.v ^ 2 := mul_le_mul_of_nonneg_left (sum_V_le D α α') he₀0
    calc _ ≤ ‖ruleSum q (fun z => half e f g 0 z • Γ z) α α' -
          ∑ p, D.V α p * conj (D.V α' p) * half e f g 0 (D.ε p)‖ +
        ‖∑ p, D.V α p * conj (D.V α' p) * half e f g 0 (D.ε p) -
          ∑ p, D.V α p * conj (D.V α' p) * s (D.ε p)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B ^ 2 * ε + Cq B Mf Δ 0 * ε' + e₀ * D.v ^ 2 := add_le_add k1 k2
  have hmain : ‖momQ F Γ q E n₀ c c' - momD D w E n₀ c c'‖ ≤
      B ^ 2 * ε + C₁ * ε' + e₀ * D.v ^ 2 := by
    rw [momD_eq]
    unfold momQ
    split_ifs with h1 h2
    · obtain ⟨f', hf'⟩ := hf c
      exact key _ f' _ _ hf' (hg c') 1 (by simp) _
        (fun x hx => half_side_true hΔ hE0 hη c c' hx) _ _
    · obtain ⟨f', hf'⟩ := hf c'
      rw [← map_sub, Complex.norm_conj]
      exact key _ f' _ _ hf' (hg c) (-1) (by simp) _
        (fun x hx => half_side_false hΔ hE0 hη c c' hx) _ _
    · rw [sub_zero, norm_zero]
      have : 0 ≤ Cq B Mf Δ 0 := hC₁0
      positivity
  have hv2 : e₀ * D.v ^ 2 ≤ e₀ * vΓ Γ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) he₀0
  calc ‖momQ F Γ q E n₀ c c' - momΓ w Γ E n₀ c c'‖ ≤
        ‖momQ F Γ q E n₀ c c' - momD D w E n₀ c c'‖ + ‖momD D w E n₀ c c' - momΓ w Γ E n₀ c c'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B ^ 2 * ε + η * (1 + 2 / E) ^ (2 * n₀) * vΓ Γ ^ 2 + ζ := by
        rw [← he₀]; nlinarith

/-- **Overlaps by the rule**: `‖ruleGram - gramΓ‖ ≤ (1 + 2/E)^(2 n₀) ε` entrywise. -/
theorem ruleGram_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {ε : ℝ}
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    (c c' : Fin (Nch m n₀)) :
    ‖ruleGram Γ q E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤ (1 + 2 / E) ^ (2 * n₀) * ε := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have h := momQ_close (n₀ := n₀) (F := fun _ => 1) (w := fun _ => 1) (W := 1) (l := 0) (η := 0)
    hi hp h0 hΔ hE hq (by positivity) (by positivity)
    (fun c => ⟨gφ' E c, by simpa using mult_gφ (m := m) (n₀ := n₀) hΔ hE0 c⟩)
    (fun c => (mult_gφ hΔ hE0 c).symm) (fun _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp)
    zero_le_one le_rfl (fun _ _ _ => by simp) c c'
  rwa [zero_mul, zero_mul, add_zero, ← pow_mul, mul_comm n₀ 2] at h

/-- **Energies by the rule**: with the weight `wR R`, `R ≥ 1`,
    `‖ruleEmom - emomΓ‖ ≤ (1 + 2/E)^(2 n₀) (R² ε + E³ vΓ² / R²)` entrywise. -/
theorem ruleEmom_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {ε : ℝ}
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    {R : ℝ} (hR : 1 ≤ R) (c c' : Fin (Nch m n₀)) :
    ‖ruleEmom Γ q E n₀ R c c' - emomΓ Γ E n₀ c c'‖ ≤
      (1 + 2 / E) ^ (2 * n₀) * (R ^ 2 * ε + E ^ 3 * vΓ Γ ^ 2 / R ^ 2) := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set B₀ := (1 + 2 / E) ^ n₀ with hB₀
  have hB₀1 : 1 ≤ B₀ := one_le_pow₀ (by linarith [show 0 < 2 / E by positivity])
  have hB : B₀ ≤ R * B₀ := le_mul_of_one_le_left (by linarith) hR
  have h := momQ_close (n₀ := n₀) (F := wR R) (w := fun x => x) (W := E) (l := 1)
    (η := E ^ 3 / R ^ 2) (B := R * B₀) (Mf := 2 * (R * B₀) / Δ)
    hi hp h0 hΔ hE hq (by positivity) (by positivity)
    (fun c => ⟨_, mult_wR hΔ hE0 hR0 c⟩)
    (fun c => (mult_gφ hΔ hE0 c).symm.mono hB (by gcongr))
    (fun x h1 h2 => by rw [abs_of_nonneg (hΔ.le.trans h1)]; exact h2)
    (fun _ _ _ _ _ _ => by rw [one_mul]) hE0.le zero_le_one
    (fun x h1 h2 => wR_err hR0 (hΔ.le.trans h1) h2) c c'
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, mul_comm n₀ 2]
  ring

end close

/-- **`quench_rule` with the error for admissible functions**, so that the same nodes also give
    the overlaps and energies of the orbitals. -/
theorem quench_rule_adm {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧ (∀ p ∈ q, p.1.im < 0 ∧ p.1.re ≠ 0) ∧
      (∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε) ∧
      ∀ (n : ℕ) (ch : Fin n → Bool × Fin m) (φ φ' : Fin n → ℂ → ℂ),
        (∀ k, ((quenchFam Γ q ch φ φ').w k).im < 0) ∧
        ∀ Δ E B M T ε' : ℝ, 0 < Δ → 0 < B → 0 ≤ M → (∀ c, Mult Δ E B M (φ c) (φ' c)) →
          ∀ (L : ℕ) (D : DiscreteModel m L), Approx D Γ Δ E ε' →
            Close0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) (quenchFam Γ q ch φ φ') T
              (B ^ 2 * ε + Cq B M Δ T * ε') := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨K, hK, fun ε hε hε2 => ?_⟩
  obtain ⟨q, h1, h2, -, h4⟩ := hq ε hε hε2
  refine ⟨q, h1, fun p hp => ⟨(h2 p hp).2.1, fun h0 => ?_⟩, fun F hF => (h4 F hF).2,
    fun n ch φ φ' => ⟨quenchFam_im fun p hp => (h2 p hp).2.1,
      fun Δ E B M T ε' hΔ hB hM hφ L D hD => ?_⟩⟩
  · have := dom_sub G.zero_mem G.σ_pos G.σ_le (h2 p hp).1
    rw [h0, abs_zero] at this
    exact absurd this (not_lt.mpr (abs_nonneg _))
  · exact quench_close (fun F hF => (h4 F hF).2) hD hΔ hB hM hφ T

/-! ## Number of operations -/

section cost
open Arith

variable {Ω : Type*} {S : Set (Ω → ℂ)}

lemma cost_inv' {a : ℂ} {k : ℕ} (h : Computes S {fun _ => a} k) :
    Computes S {fun _ => a⁻¹} (k + 2) := by
  by_cases ha : a = 0
  · rw [ha, _root_.inv_zero]; exact cost_zero.le (by omega)
  · refine h.bind fun S' _ h2 => ((cost_rat (S := S') 1).bind (k' := 1) fun S'' h3 h4 => ?_).le
      (by omega)
    have := Computes.op (Op.div (S := S'') (sub_single.mp h4) (h3 (sub_single.mp h2)) fun _ => ha)
    simpa [one_div] using this

lemma cost_div' {a b : ℂ} {k k' : ℕ} (ha : Computes S {fun _ => a} k)
    (hb : Computes S {fun _ => b} k') : Computes S {fun _ => a / b} (k + (k' + 1)) := by
  by_cases h : b = 0
  · rw [h, div_zero]; exact cost_zero.le (by omega)
  · exact ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl).bind fun _ h3 h4 =>
      .op (.div (h3 (sub_single.mp h2)) (sub_single.mp h4) fun _ => h)

lemma cost_pow' {a : ℂ} {k : ℕ} (h : Computes S {fun _ => a} k) (j : ℕ) :
    Computes S {fun _ => a ^ j} (k + (j + 1)) := by
  refine h.bind fun S' _ h2 => ?_
  induction j with
  | zero => simpa using cost_rat (S := S') 1
  | succ j ih =>
    simp only [pow_succ]
    exact (ih.mul (comp_mem (sub_single.mp h2))).le (by omega)

lemma cost_gφ {E : ℝ} (hE : (fun _ => (E : ℂ)) ∈ S) {z : ℂ} (hz : (fun _ => z) ∈ S)
    (c : Fin (Nch m n₀)) : Computes S {fun _ => gφ E c z} (n₀ + 6) := by
  have h1 := (cost_gauss (S := S) I_mem_gauss).mul (comp_mem hE)
  have h2 := cost_pow' (cost_inv' (comp_sub (comp_mem hz) h1)) (chp c).2.val
  exact h2.le (by have := (chp c).2.isLt; omega)

lemma cost_gφ' {E : ℝ} (hE : (fun _ => (E : ℂ)) ∈ S) {z : ℂ} (hz : (fun _ => z) ∈ S)
    (c : Fin (Nch m n₀)) : Computes S {fun _ => gφ' E c z} (n₀ + 6) := by
  have h1 := (cost_gauss (S := S) I_mem_gauss).mul (comp_mem hE)
  have h2 := cost_pow' (cost_inv' (comp_add (comp_mem hz) h1)) (chp c).2.val
  exact h2.le (by have := (chp c).2.isLt; omega)

/-- A weight computed in `cF` operations from any argument. -/
def CostFn (S : Set (Ω → ℂ)) (F : ℂ → ℂ) (cF : ℕ) : Prop :=
  ∀ S', S ⊆ S' → ∀ z : ℂ, (fun _ => z) ∈ S' → Computes S' {fun _ => F z} cF

lemma costFn_one : CostFn S (fun _ => 1) 1 := fun S' _ _ _ => by simpa using cost_rat (S := S') 1

lemma costFn_wR (R : ℕ) : CostFn S (wR R) 6 := by
  intro S' _ z hz
  have hK : Computes S' {fun _ => ((R : ℝ) : ℂ) ^ 2} 1 := by
    have := cost_rat (S := S') ((R : ℚ) ^ 2)
    simpa using this
  have := cost_div' (hK.mul (comp_mem hz)) (comp_add hK ((comp_mem hz).mul (comp_mem hz)))
  rw [wR]
  simpa [sq] using this

lemma cost_node {E : ℝ} (hE : (fun _ => (E : ℂ)) ∈ S) {F : ℂ → ℂ} {cF : ℕ} (hF : CostFn S F cF)
    {e : ℝ} (he : e = 1 ∨ e = -1) (c c' : Fin (Nch m n₀)) {z w γ : ℂ} (hz : (fun _ => z) ∈ S)
    (hw : (fun _ => w) ∈ S) (hγ : (fun _ => γ) ∈ S) :
    Computes S {fun _ => w * (half e (fun z => F z * gφ E c z) (gφ' E c') 0 z * γ)}
      (cF + 2 * n₀ + 20) := by
  unfold half
  split_ifs with h
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hu : Computes S {fun _ => (e : ℂ) * z} 2 := by
      rcases he with rfl | rfl
      · simpa using (comp_mem hz).le (by omega)
      · simpa using (comp_mem hz).neg
    refine (hu.bind (k' := cF + 2 * n₀ + 18) fun S' h1 h2 => ?_).le (by omega)
    have hu' := sub_single.mp h2
    have k1 := ((((hF S' h1 _ hu').mul (cost_gφ (h1 hE) hu' c)).mul
      (cost_gφ' (h1 hE) hu' c')).mul (comp_mem (h1 hγ)))
    exact ((comp_mem (h1 hw)).mul k1).le (by omega)
  · simpa using (cost_zero (S := S)).le (by omega)

lemma cost_momQ_ent {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) {F : ℂ → ℂ} {cF : ℕ}
    (hF : CostFn S F cF) (c c' : Fin (Nch m n₀)) :
    Computes S {fun _ => momQ F Γ q E n₀ c c'} (q.length * (cF + 2 * n₀ + 21) + 2) := by
  have hz : ∀ i : Fin q.length, (fun _ : Ω => (q.get i).1) ∈ S :=
    fun i => hS ⟨_, List.get_mem _ _, .inl rfl⟩
  have hw : ∀ i : Fin q.length, (fun _ : Ω => (q.get i).2) ∈ S :=
    fun i => hS ⟨_, List.get_mem _ _, .inr (.inl rfl)⟩
  have hγ : ∀ (i : Fin q.length) α α', (fun _ : Ω => Γ (q.get i).1 α α') ∈ S :=
    fun i α α' => hS ⟨_, List.get_mem _ _, .inr (.inr ⟨α, α', rfl⟩)⟩
  have hsum : ∀ (e : ℝ), (e = 1 ∨ e = -1) → ∀ (d d' : Fin (Nch m n₀)) (α α' : Fin m),
      Computes S (singleton fun _ : Ω => ruleSum q
        (fun z => half e (fun z => F z * gφ E d z) (gφ' E d') 0 z • Γ z) α α')
        (q.length * (cF + 2 * n₀ + 21) + 1) := by
    intro e he d d' α α'
    have := cost_sum (S := S) Finset.univ fun i _ =>
      cost_node hE hF he d d' (hz i) (hw i) (hγ i α α')
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [ruleSum_apply]
    exact this
  unfold momQ
  split_ifs
  · exact (hsum 1 (.inl rfl) c c' _ _).le (by omega)
  · have := (hsum (-1) (.inr rfl) c' c (gch c).2 (gch c').2).star
    simp only [Complex.star_def] at this
    exact this
  · exact (cost_zero (S := S)).le (by omega)

/-- **Operations for the matrix elements by the rule**: from the nodes, weights and values of `Γ`
    and the number `E`, `momQ F` takes `Nch² (|q| (cF + 2 n₀ + 21) + 2)` operations. -/
theorem cost_momQ {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) {F : ℂ → ℂ} {cF : ℕ}
    (hF : CostFn S F cF) :
    Computes S (mEnt fun _ : Ω => momQ F Γ q E n₀)
      (Nch m n₀ * Nch m n₀ * (q.length * (cF + 2 * n₀ + 21) + 2)) := by
  have := cost_ent (X := fun _ : Ω => momQ F Γ q E n₀) fun c c' => cost_momQ_ent hS hE hF c c'
  simpa using this

/-- **Operations for the overlaps by the rule.** -/
theorem cost_ruleGram {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) :
    Computes S (mEnt fun _ : Ω => ruleGram Γ q E n₀)
      (Nch m n₀ * Nch m n₀ * (q.length * (2 * n₀ + 22) + 2)) :=
  (cost_momQ hS hE costFn_one).le (by ring_nf; omega)

/-- **Operations for the energies by the rule**, with `R ∈ ℕ`. -/
theorem cost_ruleEmom {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (R : ℕ) :
    Computes S (mEnt fun _ : Ω => ruleEmom Γ q E n₀ R)
      (Nch m n₀ * Nch m n₀ * (q.length * (2 * n₀ + 27) + 2)) :=
  (cost_momQ hS hE (costFn_wR R)).le (by ring_nf; omega)

end cost

end ImpurityComplexity.Quench
