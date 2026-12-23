import ImpurityComplexity.QuenchSize
import ImpurityComplexity.GroundSetup

/-!
# Choice of the parameters for Theorem 2

`X = (2 + T + 1/g)/δ` measures all sizes. The cutoff `ℓ`, the number `n₀` of powers of `ξ`, the size
`s` of the dropped orbitals and the error `εq` of the rule are functions of `T`, `g`, `δ` (`ellP`,
`n0P`, `sP`, `eqP`). `small_params`: they make the errors of `ground_error` small. `PowX` and `LogX`
mean bounds by a power of `X` and by a multiple of `log X`; `size_params`: all sizes of the model
obey them.
-/

namespace ImpurityComplexity.Quench

variable {T g δ : ℝ}

/-- `X = (2 + T + 1/g)/δ`. -/
noncomputable def gX (T g δ : ℝ) : ℝ := (2 + T + 1 / g) / δ

/-- `x = log X`. -/
noncomputable def lxg (T g δ : ℝ) : ℝ := Real.log (gX T g δ)

/-- The admissible parameters. -/
def Dom (T g δ : ℝ) : Prop := 0 ≤ T ∧ 0 < g ∧ 0 < δ ∧ δ < 1 / 2

lemma Dom.four_le (h : Dom T g δ) : 4 ≤ gX T g δ := by
  obtain ⟨hT, hg, hδ, hδ2⟩ := h
  have : 0 ≤ 1 / g := by positivity
  rw [gX, le_div_iff₀ hδ]; linarith

lemma Dom.one_le (h : Dom T g δ) : 1 ≤ lxg T g δ :=
  (one_le_log_of le_rfl).trans (Real.log_le_log (by norm_num) h.four_le)

lemma Dom.exp_lxg (h : Dom T g δ) : Real.exp (lxg T g δ) = gX T g δ :=
  Real.exp_log (by linarith [h.four_le])

lemma Dom.T_le (h : Dom T g δ) : T ≤ gX T g δ := by
  obtain ⟨hT, hg, hδ, hδ2⟩ := h
  have : 0 ≤ 1 / g := by positivity
  rw [gX, le_div_iff₀ hδ]; nlinarith

lemma Dom.inv_le (h : Dom T g δ) : 1 / δ ≤ gX T g δ := by
  obtain ⟨hT, hg, hδ, hδ2⟩ := h
  have : 0 ≤ 1 / g := by positivity
  rw [gX]; exact div_le_div_of_nonneg_right (by linarith) hδ.le

/-! ## Powers of `X` and multiples of `log X` -/

/-- `f` is at most a power of `X`. -/
def PowX (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c, ∀ T g δ, Dom T g δ → f T g δ ≤ Real.exp (c * lxg T g δ)

/-- `f` is at most a multiple of `log X`. -/
def LogX (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ c, ∀ T g δ, Dom T g δ → f T g δ ≤ c * lxg T g δ

variable {f f' h : ℝ → ℝ → ℝ → ℝ}

lemma PowX.mono (hf : PowX f) (h : ∀ T g δ, Dom T g δ → f' T g δ ≤ f T g δ) : PowX f' := by
  obtain ⟨c, hc⟩ := hf; exact ⟨c, fun T g δ hd => (h T g δ hd).trans (hc T g δ hd)⟩

lemma LogX.mono (hf : LogX f) (h : ∀ T g δ, Dom T g δ → f' T g δ ≤ f T g δ) : LogX f' := by
  obtain ⟨c, hc⟩ := hf; exact ⟨c, fun T g δ hd => (h T g δ hd).trans (hc T g δ hd)⟩

lemma powX_const (a : ℝ) : PowX fun _ _ _ => a := by
  refine ⟨|a|, fun T g δ hd => ?_⟩
  have h1 : |a| ≤ |a| * lxg T g δ := le_mul_of_one_le_right (abs_nonneg a) hd.one_le
  linarith [le_abs_self a, Real.add_one_le_exp (|a| * lxg T g δ)]

lemma powX_X : PowX gX := ⟨1, fun T g δ hd => by rw [one_mul, hd.exp_lxg]⟩

lemma PowX.mul (hf : PowX f) (hh : PowX h) (h0 : ∀ T g δ, Dom T g δ → 0 ≤ h T g δ) :
    PowX fun T g δ => f T g δ * h T g δ := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hh
  refine ⟨a + b, fun T g δ hd => ?_⟩
  rw [add_mul, Real.exp_add]
  exact mul_le_mul (ha T g δ hd) (hb T g δ hd) (h0 T g δ hd) (Real.exp_pos _).le

lemma PowX.add (hf : PowX f) (hh : PowX h) : PowX fun T g δ => f T g δ + h T g δ := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hh
  refine ⟨|a| + |b| + 1, fun T g δ hd => ?_⟩
  have hx := hd.one_le
  set x := lxg T g δ
  have h1 : Real.exp (a * x) ≤ Real.exp ((|a| + |b|) * x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self a, abs_nonneg b]) (by linarith))
  have h2 : Real.exp (b * x) ≤ Real.exp ((|a| + |b|) * x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b, abs_nonneg a]) (by linarith))
  have h3 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have e : Real.exp ((|a| + |b| + 1) * x) = Real.exp ((|a| + |b|) * x) * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos ((|a| + |b|) * x)
  nlinarith [ha T g δ hd, hb T g δ hd]

lemma LogX.powX (hf : LogX f) : PowX f := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun T g δ hd => (hc T g δ hd).trans (by linarith [Real.add_one_le_exp (c * lxg T g δ)])⟩

lemma logX_const (a : ℝ) : LogX fun _ _ _ => a :=
  ⟨|a|, fun _ _ _ hd => (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) hd.one_le)⟩

lemma LogX.add (hf : LogX f) (hh : LogX h) : LogX fun T g δ => f T g δ + h T g δ := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hh
  exact ⟨a + b, fun T g δ hd => by rw [add_mul]; exact add_le_add (ha T g δ hd) (hb T g δ hd)⟩

lemma LogX.const_mul (hf : LogX f) {a : ℝ} (ha : 0 ≤ a) : LogX fun T g δ => a * f T g δ := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨a * c, fun T g δ hd => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc T g δ hd) ha⟩

lemma PowX.log (hf : PowX f) (h0 : ∀ T g δ, Dom T g δ → 0 < f T g δ) :
    LogX fun T g δ => Real.log (f T g δ) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun T g δ hd => (Real.log_le_log (h0 T g δ hd) (hc T g δ hd)).trans_eq (Real.log_exp _)⟩

lemma LogX.pow {n : ℝ → ℝ → ℝ → ℕ} (hn : LogX fun T g δ => (n T g δ : ℝ)) {r : ℝ} (hr : 1 ≤ r) :
    PowX fun T g δ => r ^ n T g δ := by
  obtain ⟨c, hc⟩ := hn
  refine ⟨Real.log r * c, fun T g δ hd => ?_⟩
  have e : r ^ n T g δ = Real.exp (n T g δ * Real.log r) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  show r ^ n T g δ ≤ _
  rw [e]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right (hc T g δ hd) (Real.log_nonneg hr)
  linarith

/-! ## The parameters -/

section params
variable (m : ℕ) (Δ E Λ v : ℝ)

/-- The constant in `W ≤ cA ℓ (2 + T + 1/g)`. -/
noncomputable def cA : ℝ := 1 + v + Λ + E * (cutoffConst Δ E Λ v + 1)

/-- The cutoff parameter `ℓ = 2 log (192 cA X) + 4`. -/
noncomputable def ellP (T g δ : ℝ) : ℝ := 2 * Real.log (192 * cA Δ E Λ v * gX T g δ) + 4

/-- The cutoff. -/
noncomputable def kP (T g δ : ℝ) : ℕ :=
  ⌈cutoffConst Δ E Λ v * (ellP Δ E Λ v T g δ / Real.log (ellP Δ E Λ v T g δ))⌉₊

/-- The target for each of the two parts of the error `θ` of the orbitals. -/
noncomputable def thP (T g δ : ℝ) : ℝ := 1 / (192 * cA Δ E Λ v * ellP Δ E Λ v T g δ * gX T g δ)

/-- The number of powers of `ξ`. -/
noncomputable def n0P (T g δ : ℝ) : ℕ :=
  ⌈2 * E ^ 2 / Δ ^ 2 * Real.log (1 + 8 * v / Δ / thP Δ E Λ v T g δ)⌉₊

/-- The size `s = √ϑ` of the dropped orbitals. -/
noncomputable def sP (T g δ : ℝ) : ℝ := min 1 (thP Δ E Λ v T g δ * E /
  (2 * (Nch m (n0P Δ E Λ v T g δ) + 1) * (4 ^ (n0P Δ E Λ v T g δ + 1) * max 1 Δ ^ n0P Δ E Λ v T g δ)))

/-- The bound on the column sums of the rows. -/
noncomputable def uP (T g δ : ℝ) : ℝ := 2 * (Nch m (n0P Δ E Λ v T g δ) + 1) / sP m Δ E Λ v T g δ

/-- The time scale of the exchange. -/
noncomputable def zP (T g δ : ℝ) : ℝ :=
  (4 * Nch m (n0P Δ E Λ v T g δ) * (T + Real.pi / 2 * uP m Δ E Λ v T g δ)) ^ 2

/-- The error of the rule. -/
noncomputable def eqP (T g δ : ℝ) : ℝ :=
  δ / (128 * (1 + ((1 + 2 / E) ^ n0P Δ E Λ v T g δ) ^ 2 * zP m Δ E Λ v T g δ))

end params

/-- The error `θ` of the orbitals for `n₀` powers and dropped orbitals of size `s`. -/
noncomputable def thErr (m n₀ : ℕ) (Δ E v s : ℝ) : ℝ :=
  2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) +
    Nch m n₀ * √(2 * s ^ 2) * (4 ^ (n₀ + 1) * max 1 Δ ^ n₀ / E)

/-! ## The errors are small -/

lemma le_exp_half {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.exp (y / 2) := by
  have h1 := Real.add_one_le_exp (y / 4)
  have h2 : Real.exp (y / 2) = Real.exp (y / 4) ^ 2 := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have h3 : (y / 4 + 1) ^ 2 ≤ Real.exp (y / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [h2]; nlinarith [sq_nonneg (y / 4 - 1)]

/-- The part `e^{-ℓ}` of the error. -/
lemma energy_part {c X Y : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X) (hY : 0 ≤ Y) :
    c * (2 * Real.log (192 * c * X) + 4) * Y * Real.exp (-(2 * Real.log (192 * c * X) + 4)) ≤
      Y / (192 * X) := by
  set l := 2 * Real.log (192 * c * X) + 4 with hl
  have hp : 0 < 192 * c * X := by positivity
  have hl0 : 0 ≤ l := by
    have := Real.log_nonneg (show 1 ≤ 192 * c * X by nlinarith); linarith
  have h1 : l * Real.exp (-l) ≤ Real.exp (-(l / 2)) := by
    calc l * Real.exp (-l) ≤ Real.exp (l / 2) * Real.exp (-l) :=
          mul_le_mul_of_nonneg_right (le_exp_half hl0) (Real.exp_pos _).le
      _ = Real.exp (-(l / 2)) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(l / 2)) ≤ (192 * c * X)⁻¹ := by
    have : Real.exp (-(l / 2)) ≤ Real.exp (-Real.log (192 * c * X)) :=
      Real.exp_le_exp.mpr (by rw [hl]; linarith)
    rwa [Real.exp_neg (Real.log _), Real.exp_log hp] at this
  calc c * l * Y * Real.exp (-l) = c * Y * (l * Real.exp (-l)) := by ring
    _ ≤ c * Y * (192 * c * X)⁻¹ := by gcongr; exact h1.trans h2
    _ = Y / (192 * X) := by field_simp

/-- `μ^{n+1} ≤ e^{-L}` for `μ = √(1 - Δ²/E²)` and `n ≥ 2E²L/Δ²`. -/
lemma mu_pow_le {Δ E L : ℝ} (hΔ : 0 < Δ) (hE : Δ ≤ E) {n : ℕ} (hn : 2 * E ^ 2 / Δ ^ 2 * L ≤ n) :
    √(1 - Δ ^ 2 / E ^ 2) ^ (n + 1) ≤ Real.exp (-L) := by
  have hE0 : 0 < E := hΔ.trans_le hE
  set y := Δ ^ 2 / E ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have h1 : √(1 - y) ≤ Real.exp (-(y / 2)) := by
    have h2 : 1 - y ≤ Real.exp (-(y / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; push_cast
      linarith [Real.add_one_le_exp (2 * -(y / 2))]
    calc √(1 - y) ≤ √(Real.exp (-(y / 2)) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  have h3 : L ≤ n * (y / 2) := by
    have e : 2 * E ^ 2 / Δ ^ 2 * L * (y / 2) = L := by rw [hy]; field_simp
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ y / 2 by positivity)
    linarith
  calc √(1 - y) ^ (n + 1) ≤ Real.exp (-(y / 2)) ^ (n + 1) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _
    _ = Real.exp (((n + 1 : ℕ) : ℝ) * -(y / 2)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-L) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith

lemma th_one {Δ E v t : ℝ} (hΔ : 0 < Δ) (hE : Δ ≤ E) (hv : 0 ≤ v) (ht : 0 < t) :
    2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^
      (⌈2 * E ^ 2 / Δ ^ 2 * Real.log (1 + 8 * v / Δ / t)⌉₊ + 1)) ≤ t := by
  have ha0 : 0 ≤ 8 * v / Δ := by positivity
  have h1 := mu_pow_le hΔ hE (L := Real.log (1 + 8 * v / Δ / t)) (Nat.le_ceil _)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
  calc _ = 8 * v / Δ * √(1 - Δ ^ 2 / E ^ 2) ^
        (⌈2 * E ^ 2 / Δ ^ 2 * Real.log (1 + 8 * v / Δ / t)⌉₊ + 1) := by ring
    _ ≤ 8 * v / Δ * (1 + 8 * v / Δ / t)⁻¹ := mul_le_mul_of_nonneg_left h1 ha0
    _ ≤ t := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ ht.ne']
        linarith

lemma th_two {N P E s t : ℝ} (hN : 0 ≤ N) (hP : 0 < P) (hE : 0 < E) (hs : 0 ≤ s)
    (h : s ≤ t * E / (2 * (N + 1) * P)) : N * √(2 * s ^ 2) * (P / E) ≤ t := by
  have h1 : √(2 * s ^ 2) ≤ 2 * s := by
    calc √(2 * s ^ 2) ≤ √((2 * s) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * s := Real.sqrt_sq (by positivity)
  have h2 : s * (2 * (N + 1) * P) ≤ t * E := (le_div_iff₀ (by positivity)).mp h
  calc N * √(2 * s ^ 2) * (P / E) ≤ (N + 1) * (2 * s) * (P / E) := by
        gcongr
        · linarith
    _ = s * (2 * (N + 1) * P) / E := by ring
    _ ≤ t * E / E := by gcongr
    _ = t := by field_simp

lemma k_le {C l : ℝ} (hC : 0 ≤ C) (hl : 4 ≤ l) : (⌈C * (l / Real.log l)⌉₊ : ℝ) ≤ (C + 1) * l := by
  have hlog := one_le_log_of hl
  have h1 : 0 ≤ l / Real.log l := by positivity
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ C * (l / Real.log l) by positivity)
  have h3 : l / Real.log l ≤ l := div_le_self (by linarith) hlog
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  linarith

/-- The energy scale of the bounds of `ground_error`. -/
lemma W_le {v T Λ E C k l g : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hg : 0 < g) (hl : 1 ≤ l) (hk : k ≤ (C + 1) * l) :
    (1 + v * T) + (Λ + E * k + v) / g ≤ (1 + v + Λ + E * (C + 1)) * l * (2 + T + 1 / g) := by
  set c := 1 + v + Λ + E * (C + 1) with hc
  have hEC : 0 ≤ E * (C + 1) := by positivity
  have hc1 : 1 ≤ c := by linarith
  have hcl : c ≤ c * l := le_mul_of_one_le_right (by linarith) hl
  have h1 : 1 + v * T ≤ c * l * (1 + T) := by
    have : 1 + v * T ≤ c * (1 + T) := by nlinarith
    nlinarith
  have h2 : Λ + E * k + v ≤ c * l := by
    have h3 : E * k ≤ E * (C + 1) * l := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hE
    have h4 : Λ + v ≤ (Λ + v) * l := le_mul_of_one_le_right (by linarith) hl
    nlinarith
  have h3 : (Λ + E * k + v) / g ≤ c * l * (1 / g) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 hg.le
  have h4 : 0 ≤ c * l := by positivity
  nlinarith

lemma cutoffConst_nonneg {Δ E Λ v : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E) (hv : 0 ≤ v) :
    0 ≤ cutoffConst Δ E Λ v := by
  rw [cutoffConst]; positivity

lemma one_le_cA {Δ E Λ v : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v) :
    1 ≤ cA Δ E Λ v := by
  have := cutoffConst_nonneg (Λ := Λ) hΔ hE hv
  have : 0 ≤ E * (cutoffConst Δ E Λ v + 1) := by positivity
  rw [cA]; linarith

lemma four_le_ellP {Δ E Λ v : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v)
    (hd : Dom T g δ) : 4 ≤ ellP Δ E Λ v T g δ ∧ lxg T g δ ≤ ellP Δ E Λ v T g δ := by
  have hc := one_le_cA hΔ hE hΛ hv
  have hX := hd.four_le
  have h1 : Real.log (192 * cA Δ E Λ v * gX T g δ) =
      Real.log (192 * cA Δ E Λ v) + lxg T g δ := Real.log_mul (by positivity) (by linarith)
  have h2 : 0 ≤ Real.log (192 * cA Δ E Λ v) := Real.log_nonneg (by linarith)
  have h3 := hd.one_le
  rw [ellP, h1]; constructor <;> linarith

/-- **The errors of `ground_error` are small** for the chosen parameters. -/
theorem small_params {m : ℕ} {Δ E Λ v : ℝ} (hΔ : 0 < Δ) (hE : Δ ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v)
    (hd : Dom T g δ) :
    4 ≤ ellP Δ E Λ v T g δ ∧ 0 < sP m Δ E Λ v T g δ ∧ sP m Δ E Λ v T g δ ≤ 1 ∧
      0 < eqP m Δ E Λ v T g δ ∧ eqP m Δ E Λ v T g δ < 1 / 2 ∧
      ((1 + v * T) + (Λ + E * kP Δ E Λ v T g δ + v) / g) * (Real.exp (-ellP Δ E Λ v T g δ) +
        thErr m (n0P Δ E Λ v T g δ) Δ E v (sP m Δ E Λ v T g δ)) ≤ δ / 64 ∧
      ((1 + 2 / E) ^ n0P Δ E Λ v T g δ) ^ 2 * eqP m Δ E Λ v T g δ * zP m Δ E Λ v T g δ ≤ δ / 128 := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have hC0 := cutoffConst_nonneg (Λ := Λ) hΔ hE0.le hv
  have hc1 := one_le_cA hΔ hE0.le hΛ hv
  have hX4 := hd.four_le
  obtain ⟨hℓ4, -⟩ := four_le_ellP hΔ hE0.le hΛ hv hd
  obtain ⟨hT, hg, hδ, hδ2⟩ := hd
  set C := cutoffConst Δ E Λ v
  set c := cA Δ E Λ v
  set X := gX T g δ with hX
  set ℓ := ellP Δ E Λ v T g δ with hℓ
  set n₀ := n0P Δ E Λ v T g δ
  set t := thP Δ E Λ v T g δ with ht
  have ht0 : 0 < t := by rw [ht, thP]; positivity
  set P : ℝ := 4 ^ (n₀ + 1) * max 1 Δ ^ n₀ with hP
  have hP0 : 0 < P := by positivity
  set N : ℝ := ((Nch m n₀ : ℕ) : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hy0 : 0 < t * E / (2 * (N + 1) * P) := by positivity
  have hs0 : 0 < sP m Δ E Λ v T g δ := lt_min one_pos hy0
  set s := sP m Δ E Λ v T g δ with hs
  set z := zP m Δ E Λ v T g δ
  have hz : 0 ≤ z := sq_nonneg _
  have hz0 : 0 ≤ ((1 + 2 / E) ^ n₀) ^ 2 * z := mul_nonneg (by positivity) hz
  set w := ((1 + 2 / E) ^ n₀) ^ 2 * z with hw
  have heq : eqP m Δ E Λ v T g δ = δ / (128 * (1 + w)) := rfl
  refine ⟨hℓ4, hs0, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [heq]; positivity
  · rw [heq, div_lt_iff₀ (by positivity)]; nlinarith
  · have hY : 2 + T + 1 / g = δ * X := by rw [hX, gX]; field_simp
    have hk := k_le (l := ℓ) hC0 hℓ4
    have hW := W_le hv hT hΛ hE0.le hC0 hg (by linarith) hk
    have hθ1 : 2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) ≤ t := th_one hΔ hE hv ht0
    have hθ2 : N * √(2 * s ^ 2) * (P / E) ≤ t := th_two hN0 hP0 hE0 hs0.le (min_le_right _ _)
    have hθ : thErr m n₀ Δ E v s ≤ 2 * t := by
      have e : thErr m n₀ Δ E v s =
          2 * v * (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1)) + N * √(2 * s ^ 2) * (P / E) := rfl
      rw [e]; linarith
    have hθ0 : 0 ≤ thErr m n₀ Δ E v s := by rw [thErr]; positivity
    have hen : c * ℓ * (2 + T + 1 / g) * Real.exp (-ℓ) ≤ (2 + T + 1 / g) / (192 * X) :=
      energy_part hc1 (by linarith) (by positivity)
    have key : c * ℓ * (2 + T + 1 / g) * t = (2 + T + 1 / g) / (192 * X) := by
      have ht' : t = 1 / (192 * c * ℓ * X) := rfl
      rw [ht']; field_simp
    have hcl : 0 ≤ c * ℓ * (2 + T + 1 / g) := by positivity
    calc _ ≤ c * ℓ * (2 + T + 1 / g) * (Real.exp (-ℓ) + thErr m n₀ Δ E v s) :=
          mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ c * ℓ * (2 + T + 1 / g) * Real.exp (-ℓ) + c * ℓ * (2 + T + 1 / g) * (2 * t) := by
          rw [mul_add]; gcongr
      _ ≤ (2 + T + 1 / g) / (192 * X) + 2 * ((2 + T + 1 / g) / (192 * X)) := by
          linarith [hen, key]
      _ = δ / 64 := by rw [hY]; field_simp; ring
  · rw [heq]
    have e : ((1 + 2 / E) ^ n₀) ^ 2 * (δ / (128 * (1 + w))) * z = δ / 128 * (w / (1 + w)) := by
      rw [hw]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

/-! ## The sizes are powers of `X` -/

lemma inv_min_le {y : ℝ} (hy : 0 < y) : 1 / min 1 y ≤ 1 + 1 / y := by
  have : 0 ≤ 1 / y := by positivity
  rcases le_total 1 y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

section sizes
variable {m : ℕ} {Δ E Λ v : ℝ} (hΔ : 0 < Δ) (hE : Δ ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v)
include hΔ hE hΛ hv

set_option linter.unusedSectionVars false

lemma thP_pos (hd : Dom T g δ) : 0 < thP Δ E Λ v T g δ := by
  have := one_le_cA hΔ (hΔ.le.trans hE) hΛ hv
  have := (four_le_ellP hΔ (hΔ.le.trans hE) hΛ hv hd).1
  have := hd.four_le
  rw [thP]; positivity

lemma logX_ellP : LogX (ellP Δ E Λ v) := by
  have hc := one_le_cA hΔ (hΔ.le.trans hE) hΛ hv
  have h1 : PowX fun T g δ => 192 * cA Δ E Λ v * gX T g δ :=
    (powX_const _).mul powX_X fun T g δ hd => by linarith [hd.four_le]
  have h2 := (h1.log fun T g δ hd => by have := hd.four_le; positivity).const_mul
    (a := 2) (by norm_num)
  exact h2.add (logX_const 4)

lemma powX_inv_thP : PowX fun T g δ => 1 / thP Δ E Λ v T g δ := by
  have hc := one_le_cA hΔ (hΔ.le.trans hE) hΛ hv
  have h1 : PowX fun T g δ => 192 * cA Δ E Λ v * ellP Δ E Λ v T g δ * gX T g δ :=
    ((powX_const _).mul (logX_ellP hΔ hE hΛ hv).powX fun T g δ hd => by
      linarith [(four_le_ellP hΔ (hΔ.le.trans hE) hΛ hv hd).1]).mul powX_X
      fun T g δ hd => by linarith [hd.four_le]
  exact h1.mono fun T g δ _ => by rw [thP, one_div_one_div]

lemma logX_n0P : LogX fun T g δ => (n0P Δ E Λ v T g δ : ℝ) := by
  have ha : 0 ≤ 8 * v / Δ := by positivity
  have h1 : PowX fun T g δ => 1 + 8 * v / Δ / thP Δ E Λ v T g δ :=
    (powX_const 1).add (((powX_const (8 * v / Δ)).mul (powX_inv_thP hΔ hE hΛ hv) fun T g δ hd =>
      (one_div_pos.mpr (thP_pos hΔ hE hΛ hv hd)).le).mono fun T g δ _ =>
        (div_eq_mul_one_div _ _).le)
  have h2 := ((h1.log fun T g δ hd => by
    have := thP_pos hΔ hE hΛ hv hd; positivity).const_mul (a := 2 * E ^ 2 / Δ ^ 2)
      (by positivity)).add (logX_const 1)
  refine h2.mono fun T g δ hd => (Nat.ceil_lt_add_one ?_).le
  have := thP_pos hΔ hE hΛ hv hd
  have : 0 ≤ Real.log (1 + 8 * v / Δ / thP Δ E Λ v T g δ) :=
    Real.log_nonneg (by have : 0 ≤ 8 * v / Δ / thP Δ E Λ v T g δ := by positivity
                        linarith)
  positivity

lemma logX_kP : LogX fun T g δ => (kP Δ E Λ v T g δ : ℝ) := by
  have hC := cutoffConst_nonneg (Λ := Λ) hΔ (hΔ.le.trans hE) hv
  exact ((logX_ellP hΔ hE hΛ hv).const_mul (a := cutoffConst Δ E Λ v + 1) (by linarith)).mono
    fun T g δ hd => k_le hC (four_le_ellP hΔ (hΔ.le.trans hE) hΛ hv hd).1

lemma logX_N : LogX fun T g δ => ((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) + 1 := by
  have h := (((logX_n0P hΔ hE hΛ hv).add (logX_const 1)).const_mul (a := (m + m : ℝ))
    (by positivity)).add (logX_const 1)
  refine h.mono fun T g δ _ => le_of_eq ?_
  push_cast [Nch]; ring

lemma powX_P : PowX fun T g δ =>
    (4 : ℝ) ^ (n0P Δ E Λ v T g δ + 1) * max 1 Δ ^ n0P Δ E Λ v T g δ := by
  have h1 : PowX fun T g δ => (4 : ℝ) ^ (n0P Δ E Λ v T g δ + 1) :=
    LogX.pow (n := fun T g δ => n0P Δ E Λ v T g δ + 1)
      (((logX_n0P hΔ hE hΛ hv).add (logX_const 1)).mono fun _ _ _ _ => by push_cast; exact le_rfl)
      (by norm_num)
  exact h1.mul (LogX.pow (logX_n0P hΔ hE hΛ hv) (le_max_left _ _)) fun _ _ _ _ => by positivity

lemma powX_inv_sP : PowX fun T g δ => 1 / sP m Δ E Λ v T g δ := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have h1 : PowX fun T g δ => 2 * (((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) + 1) *
      ((4 : ℝ) ^ (n0P Δ E Λ v T g δ + 1) * max 1 Δ ^ n0P Δ E Λ v T g δ) *
      (1 / thP Δ E Λ v T g δ) * (1 / E) :=
    ((((powX_const 2).mul (logX_N hΔ hE hΛ hv).powX fun _ _ _ _ => by positivity).mul
      (powX_P hΔ hE hΛ hv) fun _ _ _ _ => by positivity).mul (powX_inv_thP hΔ hE hΛ hv)
      fun T g δ hd => (one_div_pos.mpr (thP_pos hΔ hE hΛ hv hd)).le).mul (powX_const (1 / E))
      fun _ _ _ _ => by positivity
  refine ((powX_const 1).add h1).mono fun T g δ hd => ?_
  have ht := thP_pos hΔ hE hΛ hv hd
  refine (inv_min_le (by positivity)).trans (le_of_eq ?_)
  field_simp

lemma sP_pos (hd : Dom T g δ) : 0 < sP m Δ E Λ v T g δ := by
  have := thP_pos hΔ hE hΛ hv hd
  have : 0 < E := hΔ.trans_le hE
  exact lt_min one_pos (by positivity)

lemma powX_uP : PowX (uP m Δ E Λ v) := by
  have h := ((powX_const 2).mul (logX_N (m := m) hΔ hE hΛ hv).powX fun _ _ _ _ => by
    positivity).mul (powX_inv_sP (m := m) hΔ hE hΛ hv) fun T g δ hd =>
      (one_div_pos.mpr (sP_pos hΔ hE hΛ hv hd)).le
  exact h.mono fun T g δ _ => (div_eq_mul_one_div _ _).le

lemma powX_zP : PowX (zP m Δ E Λ v) := by
  have hu : ∀ T g δ, Dom T g δ → 0 ≤ uP m Δ E Λ v T g δ := fun T g δ hd => by
    have := sP_pos (m := m) hΔ hE hΛ hv hd; rw [uP]; positivity
  have h1 : PowX fun T g δ => 4 * (((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) + 1) *
      (gX T g δ + 2 * uP m Δ E Λ v T g δ) :=
    ((powX_const 4).mul (logX_N hΔ hE hΛ hv).powX fun _ _ _ _ => by positivity).mul
      (powX_X.add ((powX_const 2).mul (powX_uP hΔ hE hΛ hv) hu)) fun T g δ hd => by
        have := hd.four_le; have := hu T g δ hd; positivity
  refine (h1.mul h1 fun T g δ hd => by
    have := hd.four_le; have := hu T g δ hd; positivity).mono fun T g δ hd => ?_
  have h2 := hu T g δ hd
  have h3 := hd.T_le
  have h4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have h5 : 0 ≤ ((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : 0 ≤ 4 * ((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) * (T + Real.pi / 2 * uP m Δ E Λ v T g δ) := by
    have := hd.1; positivity
  have h7 : 4 * ((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) * (T + Real.pi / 2 * uP m Δ E Λ v T g δ) ≤
      4 * (((Nch m (n0P Δ E Λ v T g δ) : ℕ) : ℝ) + 1) * (gX T g δ + 2 * uP m Δ E Λ v T g δ) := by
    have := mul_le_mul_of_nonneg_right h4 h2
    have := hd.1
    have : 0 ≤ Real.pi / 2 * uP m Δ E Λ v T g δ := by positivity
    gcongr; linarith
  rw [zP, sq]
  exact mul_le_mul h7 h7 h6 (h6.trans h7)

lemma logX_log_eqP : LogX fun T g δ => Real.log (1 / eqP m Δ E Λ v T g δ) := by
  have hE0 : 0 < E := hΔ.trans_le hE
  have hz : ∀ T g δ, Dom T g δ → 0 ≤ zP m Δ E Λ v T g δ := fun _ _ _ _ => sq_nonneg _
  have hB : PowX fun T g δ => (1 + 2 / E) ^ n0P Δ E Λ v T g δ :=
    LogX.pow (logX_n0P hΔ hE hΛ hv) (by have : 0 ≤ 2 / E := by positivity
                                        linarith)
  have h1 : PowX fun T g δ => 128 * (1 + (1 + 2 / E) ^ n0P Δ E Λ v T g δ *
      (1 + 2 / E) ^ n0P Δ E Λ v T g δ * zP m Δ E Λ v T g δ) * gX T g δ :=
    ((powX_const 128).mul ((powX_const 1).add ((hB.mul hB fun _ _ _ _ => by positivity).mul
      (powX_zP hΔ hE hΛ hv) hz)) fun T g δ hd => by have := hz T g δ hd; positivity).mul powX_X
      fun T g δ hd => by linarith [hd.four_le]
  refine h1.log (fun T g δ hd => by have := hz T g δ hd; have := hd.four_le; positivity) |>.mono
    fun T g δ hd => ?_
  have hz' := hz T g δ hd
  have hδ := hd.2.2.1
  have h2 : 0 < 128 * (1 + ((1 + 2 / E) ^ n0P Δ E Λ v T g δ) ^ 2 * zP m Δ E Λ v T g δ) := by
    positivity
  refine Real.log_le_log (by rw [eqP]; positivity) ?_
  rw [eqP, one_div_div, div_eq_mul_one_div, sq]
  exact mul_le_mul_of_nonneg_left hd.inv_le (by rw [← sq]; positivity)

lemma powX_four_N : PowX fun T g δ => (4 : ℝ) ^ Nch m (n0P Δ E Λ v T g δ) :=
  LogX.pow (n := fun T g δ => Nch m (n0P Δ E Λ v T g δ))
    ((logX_N hΔ hE hΛ hv).mono fun _ _ _ _ => by linarith) (by norm_num)

lemma one_le_cutoffConst : 1 ≤ cutoffConst Δ E Λ v := by
  have h1 : 1 ≤ E / Δ := (one_le_div hΔ).mpr hE
  have h2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (v / Δ) * (E / Δ) := by
    have := hΔ.le.trans hE; positivity
  have h3 : 0 ≤ 2 * (|Λ| / Δ) := by positivity
  rw [cutoffConst]; linarith

/-- **The sizes of the model** are multiples of `log X` or of `log² X`, or powers of `X`. -/
theorem size_params {Kq : ℝ} (hKq : 0 ≤ Kq) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ, Dom T g δ →
      (n0P Δ E Λ v T g δ : ℝ) ≤ K * lxg T g δ ∧ (kP Δ E Λ v T g δ : ℝ) ≤ K * lxg T g δ ∧
      Kq * Real.log (1 / eqP m Δ E Λ v T g δ) ^ 2 ≤ K * lxg T g δ ^ 2 ∧
      uP m Δ E Λ v T g δ ≤ Real.exp (K * lxg T g δ) ∧
      ∀ M Q : ℕ, M ≤ Nch m (n0P Δ E Λ v T g δ) →
        (Q : ℝ) ≤ Kq * Real.log (1 / eqP m Δ E Λ v T g δ) ^ 2 →
        (((2 ^ m * 2 ^ M) ^ 2 * kP Δ E Λ v T g δ ^ 2 * (Q * m + 1) ^ (2 * kP Δ E Λ v T g δ) : ℕ) : ℝ) ≤
          Real.exp (K * lxg T g δ) := by
  obtain ⟨c₁, hc₁⟩ := logX_n0P hΔ hE hΛ hv
  obtain ⟨c₂, hc₂⟩ := logX_kP hΔ hE hΛ hv
  obtain ⟨c₃, hc₃⟩ := logX_log_eqP (m := m) hΔ hE hΛ hv
  obtain ⟨c₄, hc₄⟩ := powX_uP (m := m) hΔ hE hΛ hv
  obtain ⟨c₅, hc₅⟩ := logX_ellP hΔ hE hΛ hv
  obtain ⟨c₆, hc₆⟩ := powX_four_N (m := m) hΔ hE hΛ hv
  obtain ⟨c₇, hc₇0, hc₇⟩ := poly_count (2 ^ m) Nat.one_le_two_pow (a := m * Kq * c₃ ^ 2)
    (by positivity) (one_le_cutoffConst hΔ hE hΛ hv) (b := |c₅| + 1) (by linarith [abs_nonneg c₅])
  set K := |c₁| + |c₂| + Kq * c₃ ^ 2 + |c₄| + |c₆| + c₇ + 1 with hK
  have hKq3 : 0 ≤ Kq * c₃ ^ 2 := by positivity
  refine ⟨K, by positivity, fun T g δ hd => ?_⟩
  have hx := hd.one_le
  set x := lxg T g δ with hxdef
  have hle : ∀ a : ℝ, a ≤ K → a * x ≤ K * x := fun a ha =>
    mul_le_mul_of_nonneg_right ha (by linarith)
  have hexp : ∀ a : ℝ, a ≤ K → Real.exp (a * x) ≤ Real.exp (K * x) := fun a ha =>
    Real.exp_le_exp.mpr (hle a ha)
  obtain ⟨-, -, -, hq0, hq1, -, -⟩ := small_params (m := m) hΔ hE hΛ hv hd
  have hL0 : 0 ≤ Real.log (1 / eqP m Δ E Λ v T g δ) :=
    Real.log_nonneg ((one_le_div hq0).mpr (by linarith))
  have hL : Real.log (1 / eqP m Δ E Λ v T g δ) ^ 2 ≤ (c₃ * x) ^ 2 :=
    pow_le_pow_left₀ hL0 (hc₃ T g δ hd) 2
  have hKL : Kq * Real.log (1 / eqP m Δ E Λ v T g δ) ^ 2 ≤ Kq * c₃ ^ 2 * x ^ 2 := by
    calc _ ≤ Kq * (c₃ * x) ^ 2 := mul_le_mul_of_nonneg_left hL hKq
      _ = _ := by ring
  have a1 := le_abs_self c₁; have a2 := le_abs_self c₂; have a4 := le_abs_self c₄
  have a6 := le_abs_self c₆; have b1 := abs_nonneg c₁; have b2 := abs_nonneg c₂
  have b4 := abs_nonneg c₄; have b6 := abs_nonneg c₆
  have k1 : c₁ ≤ K := by linarith
  have k2 : c₂ ≤ K := by linarith
  have k3 : Kq * c₃ ^ 2 ≤ K := by linarith
  have k4 : c₄ ≤ K := by linarith
  have k6 : c₇ + c₆ ≤ K := by linarith
  refine ⟨(hc₁ T g δ hd).trans (hle _ k1), (hc₂ T g δ hd).trans (hle _ k2),
    hKL.trans (mul_le_mul_of_nonneg_right k3 (sq_nonneg x)), (hc₄ T g δ hd).trans (hexp _ k4),
    fun M Q hM hQ => ?_⟩
  obtain ⟨hl4, hxl⟩ := four_le_ellP hΔ (hΔ.le.trans hE) hΛ hv hd
  have hlb : ellP Δ E Λ v T g δ ≤ (|c₅| + 1) * x := by
    have := hc₅ T g δ hd
    nlinarith [le_abs_self c₅]
  have hQm : ((Q * m : ℕ) : ℝ) ≤ m * Kq * c₃ ^ 2 * x ^ 2 := by
    push_cast
    have := mul_le_mul_of_nonneg_right (hQ.trans hKL) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have h1 : ((((2 ^ m) ^ 2 * kP Δ E Λ v T g δ ^ 2 * (Q * m + 1) ^ (2 * kP Δ E Λ v T g δ) : ℕ) : ℝ)) ≤
      Real.exp (c₇ * x) := hc₇ x _ hx hl4 hxl hlb (Q * m) hQm
  have h2 : ((2 ^ M : ℕ) : ℝ) ^ 2 ≤ Real.exp (c₆ * x) := by
    refine le_trans ?_ (hc₆ T g δ hd)
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) hM
  have e : (((2 ^ m * 2 ^ M) ^ 2 * kP Δ E Λ v T g δ ^ 2 * (Q * m + 1) ^ (2 * kP Δ E Λ v T g δ) : ℕ) : ℝ)
      = ((((2 ^ m) ^ 2 * kP Δ E Λ v T g δ ^ 2 * (Q * m + 1) ^ (2 * kP Δ E Λ v T g δ) : ℕ) : ℝ)) *
        ((2 ^ M : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  rw [e]
  calc _ ≤ Real.exp (c₇ * x) * Real.exp (c₆ * x) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((c₇ + c₆) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := hexp _ k6

end sizes

end ImpurityComplexity.Quench
