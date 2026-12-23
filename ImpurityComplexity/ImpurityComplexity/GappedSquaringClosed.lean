import ImpurityComplexity.GappedSquaringCount
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# The count for gapped discrete baths in closed form

`gapped_closed_all`: for `W ≤ a Δ`, `v ≤ b Δ`, `Λ ≤ c Δ` there is a constant `C`, depending only on
`m`, `a`, `b`, `c`, such that the ground-state correlator of every gapped discrete bath with `L`
levels is computed up to `δ/2` with at most `(L+2)^{C ℓ*/log ℓ*} (1 + log(2 + TΔ + Δ/g))^C`
operations, `ℓ* = 4 + log((1 + vT + v/g)/δ)`. The second factor is polynomial in the number of
input bits. The number of bits after the point obeys the same bound with the logarithm of all
input magnitudes. The proof bounds the dimension, the number of data, the cutoff and `ℓ*` by powers
of `Y = (L+2)^{ℓ*/log ℓ*}` and absorbs the constants, since `Y ≥ 2`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ## The quantity `(L+2)^{ℓ/log ℓ}` -/

section scale

lemma le_two_rpow (x : ℝ) : x ≤ (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (Real.rpow_pos_of_pos two_pos x).le
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div h.ne' two_ne_zero] at h1
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_two_gt_d9
  rw [← Real.log_le_log_iff h (Real.rpow_pos_of_pos two_pos x), Real.log_rpow two_pos]
  nlinarith

/-- A constant is a power of any `Y ≥ 2`. -/
lemma le_rpow_self {x Y : ℝ} (hY : 2 ≤ Y) (hx : 0 ≤ x) : x ≤ Y ^ x :=
  (le_two_rpow x).trans (Real.rpow_le_rpow two_pos.le hY hx)

lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ √x := by
  have h0 := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (show 0 < √x / 2 by positivity)
  rw [Real.log_div h0.ne' two_ne_zero, Real.log_sqrt hx.le] at h1
  have h2 := Real.log_two_lt_d9
  linarith

variable {ℓ X : ℝ}

/-- `Y = X^{ℓ/log ℓ}` with `X ≥ 2` bounds `X`, `ℓ/log ℓ` and, squared, `ℓ`. -/
lemma scale_facts (hℓ : 4 ≤ ℓ) (hX : 2 ≤ X) :
    X ≤ X ^ (ℓ / Real.log ℓ) ∧ ℓ / Real.log ℓ ≤ X ^ (ℓ / Real.log ℓ) ∧
      ℓ ≤ (X ^ (ℓ / Real.log ℓ)) ^ 2 := by
  have hy := one_le_div_log hℓ
  have hl0 : 0 < Real.log ℓ := Real.log_pos (by linarith)
  set y := ℓ / Real.log ℓ with hydef
  have h1 : y ≤ X ^ y := le_rpow_self hX (by linarith)
  refine ⟨?_, h1, ?_⟩
  · calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ X ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hy
  · have h2 := log_le_sqrt (show 0 < ℓ by linarith)
    have h3 : ℓ ≤ y ^ 2 := by
      rw [hydef, div_pow, le_div_iff₀ (by positivity)]
      have : Real.log ℓ ^ 2 ≤ ℓ := by
        calc Real.log ℓ ^ 2 ≤ √ℓ ^ 2 := pow_le_pow_left₀ hl0.le h2 2
          _ = ℓ := Real.sq_sqrt (by linarith)
      nlinarith
    exact h3.trans (pow_le_pow_left₀ (by linarith) h1 2)

/-- `x/log x` is monotone from `4` on. -/
lemma div_log_mono {x x' : ℝ} (hx : 4 ≤ x) (h : x ≤ x') : x / Real.log x ≤ x' / Real.log x' := by
  have he := Real.exp_one_lt_d9
  have h1 := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ x by linarith)
    (show Real.exp 1 ≤ x' by linarith) h
  have l1 : 0 < Real.log x := Real.log_pos (by linarith)
  have l2 : 0 < Real.log x' := Real.log_pos (by linarith)
  have h2 : Real.log x' / x' ≤ Real.log x / x := h1
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h2
  rw [div_le_div_iff₀ l1 l2]; linarith

end scale

/-! ## The sizes that enter the count -/

variable {m L : ℕ}

/-- The constant of the cutoff for the ratios `W/Δ ≤ a`, `v/Δ ≤ b`, `Λ/Δ ≤ c`. -/
noncomputable def cutRatio (a b c : ℝ) : ℝ := 4 * a + 2 * Real.exp 1 ^ 2 * b * a + 2 * c

lemma cutoffConst_le {Δ W Λ v a b c : ℝ} (hΔ : 0 < Δ) (hW : W ≤ a * Δ) (hW0 : 0 ≤ W)
    (hv : v ≤ b * Δ) (hv0 : 0 ≤ v) (hΛ : Λ ≤ c * Δ) (hΛ0 : 0 ≤ Λ) :
    cutoffConst Δ W Λ v ≤ cutRatio a b c := by
  have h1 : W / Δ ≤ a := by rwa [div_le_iff₀ hΔ]
  have h2 : v / Δ ≤ b := by rwa [div_le_iff₀ hΔ]
  have h3 : |Λ| / Δ ≤ c := by rw [abs_of_nonneg hΛ0]; rwa [div_le_iff₀ hΔ]
  have h4 : 0 ≤ W / Δ := by positivity
  have h5 : 0 ≤ v / Δ := by positivity
  unfold cutoffConst cutRatio
  have h6 : 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) ≤ 2 * Real.exp 1 ^ 2 * b * a :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 h4
      (mul_nonneg (by positivity) (h5.trans h2))
  linarith

lemma card_Ix (m L : ℕ) : Fintype.card (Ix m L) =
    Fintype.card (Finset (Fin m)) * Fintype.card (Finset (Fin m)) + (m * L + (m * L + L)) := by
  simp only [Ix, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- The number of data per level. -/
def ixC (m : ℕ) : ℕ := 2 ^ m * 2 ^ m + 2 * m + 1

/-- The exponent of the dimension. -/
noncomputable def dimE (m : ℕ) (a b c : ℝ) : ℕ := m + ⌈cutRatio a b c⌉₊ + 1

/-- Cutoff, dimension and number of data in terms of `Y = (L+2)^{ℓ/log ℓ}`. -/
lemma sizes_le {Δ W Λ v a b c ℓ : ℝ} (hΔ : 0 < Δ) (hW : W ≤ a * Δ) (hW0 : Δ ≤ W)
    (hv : v ≤ b * Δ) (hv0 : 0 < v) (hΛ : Λ ≤ c * Δ) (hΛ0 : 0 ≤ Λ) (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : K = ⌈cutoffConst Δ W Λ v * (ℓ / Real.log ℓ)⌉₊) {Y : ℝ}
    (hY : Y = ((L : ℝ) + 2) ^ (ℓ / Real.log ℓ)) :
    (K : ℝ) + 1 ≤ (cutRatio a b c + 2) * Y ∧
      (Fintype.card (Kept m L K) : ℝ) ≤ Y ^ dimE m a b c ∧
      (Fintype.card (Ix m L) : ℝ) ≤ ixC m * Y := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨f1, f2, -⟩ := scale_facts (X := (L : ℝ) + 2) hℓ (by linarith)
  rw [← hY] at f1 f2
  have hy := one_le_div_log hℓ
  set y := ℓ / Real.log ℓ with hydef
  have hC := cutoffConst_le hΔ hW (hΔ.le.trans hW0) hv hv0.le hΛ hΛ0
  have hC0 := cutoffConst_pos (Λ := Λ) hΔ hW0 hv0.le
  set C₁ := cutRatio a b c with hC₁
  have hK1 : (K : ℝ) ≤ (C₁ + 1) * y := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ cutoffConst Δ W Λ v * y by positivity)).le
    rw [← hK] at h1
    have h2 : cutoffConst Δ W Λ v * y ≤ C₁ * y := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith
  have hC₁0 : 0 < C₁ := hC0.trans_le hC
  have hY2 : 2 ≤ Y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (C₁ + 1) * y ≤ (C₁ + 1) * Y := mul_le_mul_of_nonneg_left f2 (by linarith)
    linarith
  · have h1 : (Fintype.card (Kept m L K) : ℝ) ≤ 2 ^ m * ((L : ℝ) + 1) ^ K := by
      exact_mod_cast card_kept_le m L K
    have h2 : (2 : ℝ) ^ m ≤ Y ^ m := pow_le_pow_left₀ two_pos.le hY2 m
    have h3 : ((L : ℝ) + 1) ^ K ≤ Y ^ (⌈C₁⌉₊ + 1) := by
      calc ((L : ℝ) + 1) ^ K ≤ ((L : ℝ) + 2) ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
        _ = ((L : ℝ) + 2) ^ (K : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((L : ℝ) + 2) ^ (y * ((⌈C₁⌉₊ + 1 : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) (hK1.trans ?_)
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            push_cast; linarith [Nat.le_ceil C₁]
        _ = Y ^ (⌈C₁⌉₊ + 1) := by rw [Real.rpow_mul (by linarith), ← hY, Real.rpow_natCast]
    calc _ ≤ (2 : ℝ) ^ m * ((L : ℝ) + 1) ^ K := h1
      _ ≤ Y ^ m * Y ^ (⌈C₁⌉₊ + 1) := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = Y ^ dimE m a b c := by rw [← pow_add]; congr 1
  · rw [card_Ix, Fintype.card_finset, Fintype.card_fin, ixC]
    push_cast
    have h1 : (0 : ℝ) ≤ 2 ^ m * 2 ^ m := by positivity
    have h2 : (L : ℝ) ≤ Y := by linarith
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Y by linarith) h1
    nlinarith

/-- The Hamiltonian in units of `Δ`. -/
lemma ham_size {Δ W Λ v a b c h : ℝ} {K : ℕ} (hΔ : 0 < Δ) (hW : W ≤ a * Δ) (hv : v ≤ b * Δ)
    (hΛ : Λ ≤ c * Δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : h = Λ + W * K + v) :
    h ≤ (1 + a + b + c) * (K + 1) * Δ := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 := mul_le_mul_of_nonneg_right hW hK
  have h2 : 0 ≤ (1 + b + c) * K * Δ := by positivity
  have h3 : 0 ≤ (1 + a) * Δ := by positivity
  rw [hh]; nlinarith

/-- The constant in the number of operations. -/
noncomputable def opsC (m : ℕ) (a b c : ℝ) : ℝ :=
  5 + ixC m + 2 ^ m + 4 * (1 + a + b + c) + 27 + 4 * (cutRatio a b c + 2) + 4

/-- The bracket of the count in terms of `Y` and `log(2 + TΔ + Δ/g)`. -/
lemma bracket_le {Δ W Λ v g T δ a b c ℓ h : ℝ} (hΔ : 0 < Δ) (hW : W ≤ a * Δ) (hW0 : Δ ≤ W)
    (hv : v ≤ b * Δ) (hv0 : 0 < v) (hΛ : Λ ≤ c * Δ) (hΛ0 : 0 ≤ Λ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hℓ : 4 ≤ ℓ) (hδℓ : Real.log (1 / δ) ≤ ℓ)
    {K : ℕ} (hK : K = ⌈cutoffConst Δ W Λ v * (ℓ / Real.log ℓ)⌉₊) (hh : h = Λ + W * K + v) {Y : ℝ}
    (hY : Y = ((L : ℝ) + 2) ^ (ℓ / Real.log ℓ)) (hd1 : (1 : ℝ) ≤ Fintype.card (Kept m L K)) :
    (Fintype.card (Kept m L K) : ℝ) + Fintype.card (Ix m L) + Fintype.card (Finset (Fin m)) +
      4 * Real.log (Fintype.card (Kept m L K) * (1 + T * h + h / g) / δ) + 27 ≤
        opsC m a b c * Y ^ (dimE m a b c + 2) * (1 + Real.log (2 + T * Δ + Δ / g)) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨f1, -, f3⟩ := scale_facts (X := (L : ℝ) + 2) hℓ (by linarith)
  rw [← hY] at f1 f3
  obtain ⟨g1, g2, g3⟩ := sizes_le (m := m) hΔ hW hW0 hv hv0 hΛ hΛ0 hℓ hK hY
  have g4 := ham_size hΔ hW hv hΛ ha hb hc hh
  set d : ℝ := (Fintype.card (Kept m L K) : ℝ) with hd
  set E := dimE m a b c
  set C₁ := cutRatio a b c with hC₁
  set c₂ := 1 + a + b + c with hc₂
  have hY1 : 1 ≤ Y := by linarith
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁, cutRatio]; positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh0 : 0 ≤ h := by
    have : 0 ≤ W := hΔ.le.trans hW0
    rw [hh]; positivity
  have hE : ∀ j ≤ E + 2, Y ^ j ≤ Y ^ (E + 2) := fun j hj => pow_le_pow_right₀ hY1 hj
  have e0 : 1 ≤ Y ^ (E + 2) := one_le_pow₀ hY1
  have e1 : Y ≤ Y ^ (E + 2) := by simpa using hE 1 (by omega)
  have e2 := hE 2 (by omega)
  have e3 := hE E (by omega)
  -- the logarithm
  set G := 2 + T * Δ + Δ / g with hG
  have hTΔ : 0 ≤ T * Δ := by positivity
  have hΔg : 0 ≤ Δ / g := by positivity
  have hG2 : 2 ≤ G := by linarith
  have hlG : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have hc₂1 : 1 ≤ c₂ := by rw [hc₂]; linarith
  have hu : 1 + T * h + h / g ≤ G * (c₂ * (K + 1)) := by
    have a1 : T * h ≤ T * Δ * (c₂ * (K + 1)) := by
      calc T * h ≤ T * (c₂ * (K + 1) * Δ) := mul_le_mul_of_nonneg_left g4 hT
        _ = _ := by ring
    have a2 : h / g ≤ Δ / g * (c₂ * (K + 1)) := by
      calc h / g ≤ c₂ * (K + 1) * Δ / g := div_le_div_of_nonneg_right g4 hg.le
        _ = _ := by ring
    have a3 : 1 ≤ c₂ * (K + 1) := one_le_mul_of_one_le_of_one_le hc₂1 (by linarith)
    rw [hG]; nlinarith
  have hu0 : 0 < 1 + T * h + h / g := by positivity
  have hlog : Real.log (d * (1 + T * h + h / g) / δ) ≤ d + Real.log G + c₂ + (K + 1) + ℓ := by
    have e : d * (1 + T * h + h / g) / δ = d * (1 + T * h + h / g) * (1 / δ) := by ring
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by linarith) hu0.ne']
    have b1 := Real.log_le_sub_one_of_pos (show 0 < d by linarith)
    have b2 := Real.log_le_log hu0 hu
    rw [Real.log_mul (by linarith) (by positivity),
      Real.log_mul (by linarith) (by positivity)] at b2
    have b3 := Real.log_le_sub_one_of_pos (show 0 < c₂ by linarith)
    have b4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < K + 1 by linarith)
    linarith
  have hF : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; rfl
  set Z := Y ^ (E + 2) with hZ
  have hF0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hI0 : (0 : ℝ) ≤ ixC m := Nat.cast_nonneg _
  have t1 : (Fintype.card (Ix m L) : ℝ) ≤ ixC m * Z := g3.trans (by gcongr)
  have t2 : (2 : ℝ) ^ m ≤ 2 ^ m * Z := le_mul_of_one_le_right hF0 e0
  have t3 : (K : ℝ) + 1 ≤ (C₁ + 2) * Z := g1.trans (by gcongr)
  have t4 : c₂ ≤ c₂ * Z := le_mul_of_one_le_right (by linarith) e0
  have t5 : Real.log G ≤ Real.log G * Z := le_mul_of_one_le_right hlG e0
  have hops : opsC m a b c = 5 + ixC m + 2 ^ m + 4 * c₂ + 27 + 4 * (C₁ + 2) + 4 := rfl
  have h4 : 4 ≤ opsC m a b c := by rw [hops]; linarith
  have t6 : 4 * (Real.log G * Z) ≤ opsC m a b c * (Real.log G * Z) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [hF]
  calc _ ≤ opsC m a b c * Z + 4 * (Real.log G * Z) := by rw [hops]; linarith
    _ ≤ opsC m a b c * Z + opsC m a b c * (Real.log G * Z) := by linarith
    _ = _ := by ring

/-! ## The size of the values -/

/-- The magnitudes of the input numbers. -/
noncomputable def inSize (Δ T g : ℝ) : ℝ := 2 + Δ + Δ⁻¹ + T + g + g⁻¹

/-- The constant in the logarithm of the values. -/
noncomputable def bitC (m : ℕ) (a b c : ℝ) : ℝ :=
  26 + 4 * (ixC m + 1) * (1 + a + b + c) + 2 ^ m * 2 ^ m +
    4 * ((1 + a + b + c) * (cutRatio a b c + 2) + 3) + 3

lemma values_le {Δ W Λ v g T δ a b c ℓ h : ℝ} (hΔ : 0 < Δ) (hW : W ≤ a * Δ) (hW0 : Δ ≤ W)
    (hv : v ≤ b * Δ) (hv0 : 0 < v) (hΛ : Λ ≤ c * Δ) (hΛ0 : 0 ≤ Λ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hℓ : 4 ≤ ℓ) (hδℓ : Real.log (1 / δ) ≤ ℓ)
    {K : ℕ} (hK : K = ⌈cutoffConst Δ W Λ v * (ℓ / Real.log ℓ)⌉₊) (hh : h = Λ + W * K + v) {Y : ℝ}
    (hY : Y = ((L : ℝ) + 2) ^ (ℓ / Real.log ℓ)) (hd1 : (1 : ℝ) ≤ Fintype.card (Kept m L K)) :
    Real.log (20 * (Fintype.card (Kept m L K) : ℝ) ^ 3 * gapVal (Fintype.card (Ix m L))
      (Fintype.card (Finset (Fin m))) (Fintype.card (Kept m L K)) (Λ + v + W) h g T /
        (min g 1 ^ 3 * δ)) ≤
      bitC m a b c * Y ^ (2 * dimE m a b c + 2) * (1 + Real.log (inSize Δ T g)) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨f1, -, f3⟩ := scale_facts (X := (L : ℝ) + 2) hℓ (by linarith)
  rw [← hY] at f1 f3
  obtain ⟨g1, g2, g3⟩ := sizes_le (m := m) hΔ hW hW0 hv hv0 hΛ hΛ0 hℓ hK hY
  have g4 := ham_size hΔ hW hv hΛ ha hb hc hh
  have hF : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; rfl
  set d : ℝ := (Fintype.card (Kept m L K) : ℝ) with hd
  set I : ℝ := (Fintype.card (Ix m L) : ℝ) with hI
  set E := dimE m a b c
  set C₁ := cutRatio a b c with hC₁
  set c₂ := 1 + a + b + c with hc₂
  have hc₂1 : 1 ≤ c₂ := by rw [hc₂]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁, cutRatio]; positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hI0 : 0 ≤ I := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  -- the magnitudes
  set G := inSize Δ T g with hG
  have hGe : G = 2 + Δ + Δ⁻¹ + T + g + g⁻¹ := rfl
  have i1 : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have i2 : 0 < g⁻¹ := inv_pos.mpr hg
  have hG2 : 2 ≤ G := by linarith
  have hmg0 : 0 < min g 1 := lt_min hg one_pos
  have hmG : 1 / min g 1 ≤ G := by
    rcases le_total g 1 with h1 | h1
    · rw [min_eq_left h1, one_div]; linarith
    · rw [min_eq_right h1]; linarith
  set R'' := 4 * (I + 1) * c₂ + 2 ^ m * 2 ^ m + 4 * d ^ 2 * (c₂ * (K + 1) + 3) + 2 with hR''
  have hR : gapVal (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
      (Fintype.card (Kept m L K)) (Λ + v + W) h g T ≤ R'' * G := by
    rw [gapVal, hF, ← hd, ← hI]
    have a1 : Λ + v + W ≤ c₂ * G := by
      have : Λ + v + W ≤ c₂ * Δ := by rw [hc₂]; linarith
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have a2 : h + g + 4 ≤ (c₂ * (K + 1) + 3) * G := by
      have b1 : c₂ * (K + 1) * Δ ≤ c₂ * (K + 1) * G :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4 * (I + 1) by positivity)
    have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 4 * d ^ 2 by positivity)
    have a5 : (2 : ℝ) ^ m * 2 ^ m ≤ 2 ^ m * 2 ^ m * G :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    rw [hR'']
    calc _ ≤ 4 * (I + 1) * (c₂ * G) + 2 ^ m * 2 ^ m * G + 4 * d ^ 2 * ((c₂ * (K + 1) + 3) * G) +
          G + G := by linarith
      _ = _ := by ring
  have hR''1 : 1 ≤ R'' := by
    have : 0 ≤ 4 * (I + 1) * c₂ := by positivity
    have : (0 : ℝ) ≤ 2 ^ m * 2 ^ m := by positivity
    have : 0 ≤ 4 * d ^ 2 * (c₂ * (K + 1) + 3) := by positivity
    linarith
  have hβ : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have hR0 : 0 < gapVal (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
      (Fintype.card (Kept m L K)) (Λ + v + W) h g T := by
    have : 0 ≤ W := hΔ.le.trans hW0
    have hh0 : 0 ≤ h := by rw [hh]; positivity
    unfold gapVal; positivity
  have hd0 : 0 < d := by linarith
  have hx : 20 * d ^ 3 * gapVal (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
      (Fintype.card (Kept m L K)) (Λ + v + W) h g T / (min g 1 ^ 3 * δ) ≤
        20 * d ^ 3 * R'' * (1 / δ) * G ^ 4 := by
    have e : ∀ R : ℝ, 20 * d ^ 3 * R / (min g 1 ^ 3 * δ) =
        20 * d ^ 3 * (1 / δ) * (R * (1 / min g 1) ^ 3) := fun R => by field_simp
    rw [e]
    calc _ ≤ 20 * d ^ 3 * (1 / δ) * (R'' * G * G ^ 3) := by gcongr
      _ = _ := by ring
  have hlog : Real.log (20 * d ^ 3 * R'' * (1 / δ) * G ^ 4) ≤
      20 + 3 * d + R'' + ℓ + 4 * Real.log G := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    have b1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)
    have b2 := Real.log_le_sub_one_of_pos hd0
    have b3 := Real.log_le_sub_one_of_pos (show 0 < R'' by linarith)
    push_cast; linarith
  refine (Real.log_le_log (by positivity) hx).trans (hlog.trans ?_)
  -- in terms of `Y`
  set Z := Y ^ (2 * E + 2) with hZ
  have hE : ∀ j ≤ 2 * E + 2, Y ^ j ≤ Z := fun j hj => pow_le_pow_right₀ hY1 hj
  have e0 : 1 ≤ Z := one_le_pow₀ hY1
  have e1 : Y ≤ Z := by simpa using hE 1 (by omega)
  have e2 := hE 2 (by omega)
  have e3 := hE E (by omega)
  have hd2 : d ^ 2 ≤ Y ^ (2 * E) := by
    calc d ^ 2 ≤ (Y ^ E) ^ 2 := pow_le_pow_left₀ hd0.le g2 2
      _ = _ := by rw [← pow_mul, mul_comm]
  have hZd : d ^ 2 * (c₂ * (K + 1) + 3) ≤ (c₂ * (C₁ + 2) + 3) * Z := by
    have b1 : c₂ * (K + 1) + 3 ≤ (c₂ * (C₁ + 2) + 3) * Y := by
      have := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ c₂)
      calc c₂ * (K + 1) + 3 ≤ c₂ * ((C₁ + 2) * Y) + 3 * Y := by linarith
        _ = _ := by ring
    calc _ ≤ Y ^ (2 * E) * ((c₂ * (C₁ + 2) + 3) * Y) :=
          mul_le_mul hd2 b1 (by positivity) (by positivity)
      _ = (c₂ * (C₁ + 2) + 3) * Y ^ (2 * E + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hE _ (by omega)) (by positivity)
  have hI1 : (I + 1) * c₂ ≤ (ixC m + 1) * c₂ * Z := by
    have b0 : (0 : ℝ) ≤ ixC m := Nat.cast_nonneg _
    have b1 : I ≤ ixC m * Z := g3.trans (by gcongr)
    calc (I + 1) * c₂ ≤ (ixC m * Z + Z) * c₂ := by gcongr
      _ = _ := by ring
  have t2 : (2 : ℝ) ^ m * 2 ^ m ≤ 2 ^ m * 2 ^ m * Z := le_mul_of_one_le_right (by positivity) e0
  have t5 : Real.log G ≤ Real.log G * Z := le_mul_of_one_le_right hβ e0
  have hbit : bitC m a b c = 26 + 4 * (ixC m + 1) * c₂ + 2 ^ m * 2 ^ m +
      4 * (c₂ * (C₁ + 2) + 3) + 3 := rfl
  have h4 : 4 ≤ bitC m a b c := by
    have b0 : (0 : ℝ) ≤ ixC m := Nat.cast_nonneg _
    have : 0 ≤ 4 * ((ixC m : ℝ) + 1) * c₂ := by positivity
    have : (0 : ℝ) ≤ 2 ^ m * 2 ^ m := by positivity
    have : 0 ≤ 4 * (c₂ * (C₁ + 2) + 3) := by positivity
    rw [hbit]; linarith
  have t6 : 4 * (Real.log G * Z) ≤ bitC m a b c * (Real.log G * Z) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  calc _ ≤ bitC m a b c * Z + 4 * (Real.log G * Z) := by rw [hbit, hR'']; linarith
    _ ≤ bitC m a b c * Z + bitC m a b c * (Real.log G * Z) := by linarith
    _ = _ := by ring

/-! ## Absorbing the constants -/

lemma absorb {A X y C Y : ℝ} {e : ℕ} (hA : 0 ≤ A) (hX : 0 < X) (hY : Y = X ^ y) (hY2 : 2 ≤ Y)
    (hC : A + e ≤ C) : A * Y ^ e ≤ X ^ (C * y) := by
  have h0 : 0 < Y := by linarith
  calc A * Y ^ e ≤ Y ^ A * Y ^ (e : ℝ) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (le_rpow_self hY2 hA) (by positivity)
    _ = Y ^ (A + e) := (Real.rpow_add h0 _ _).symm
    _ ≤ Y ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
    _ = X ^ (C * y) := by rw [hY, ← Real.rpow_mul hX.le, mul_comm y]

lemma pow_le_rpow {B C : ℝ} {k : ℕ} (hB : 1 ≤ B) (hC : k ≤ C) : B ^ k ≤ B ^ C := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB hC

universe u

/-- The hypotheses on the bounds of a family: ratios to the bath gap `Δ`, ground-state gap `g`,
    times up to `T`, error `δ`. -/
structure GapParams (a b c Δ W Λ v g T δ : ℝ) : Prop where
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ W
  W_le : W ≤ a * Δ
  Λ_nonneg : 0 ≤ Λ
  Λ_le : Λ ≤ c * Δ
  v_pos : 0 < v
  v_le : v ≤ b * Δ
  g_pos : 0 < g
  T_nonneg : 0 ≤ T
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2

/-- One program computes the ground-state correlators of the family `D`, `A`, `B`, `t` up to
    `δ/2` with `n` operations, and up to `δ` if all inputs and steps are rounded to `2^{-b}`. All
    values and inputs have modulus at most `2^b`. -/
def Solves {m L : ℕ} {Ω : Type u} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ)
    (g δ : ℝ) (n b : ℕ) : Prop :=
  ∃ z : Ω → ℂ, Computes (gapInS D A B t) {z} n ∧ BitComputes (gapInS D A B t) {z} n b (δ / 2) ∧
    (∀ x ∈ gapInS D A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
    ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
      ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ / 2

set_option maxHeartbeats 1000000 in
/-- The closed form with the base `L + 2`, for every number of levels. -/
theorem gapped_closed_all (m : ℕ) {a b c : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) {Δ W Λ v g T δ : ℝ}, GapParams a b c Δ W Λ v g T δ →
      ∀ {Ω : Type u} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ),
        (∀ ω, (D ω).Bounds Δ W Λ v) → (∀ ω, ‖A ω‖ ≤ 1) → (∀ ω, ‖B ω‖ ≤ 1) → (∀ ω, |t ω| ≤ T) →
        ∃ n β : ℕ, Solves D A B t g δ n β ∧
          (n : ℝ) ≤ ((L : ℝ) + 2) ^ (C * (ellStar v T g δ / Real.log (ellStar v T g δ))) *
            (1 + Real.log (2 + T * Δ + Δ / g)) ^ C ∧
          (β : ℝ) ≤ ((L : ℝ) + 2) ^ (C * (ellStar v T g δ / Real.log (ellStar v T g δ))) *
            (1 + Real.log (inSize Δ T g)) ^ C := by
  have ha0 : 0 ≤ a := by linarith
  set E := dimE m a b c with hE
  set A₁ := opsC m a b c with hA₁
  set A₂ := bitC m a b c with hA₂
  have hC₁0 : 0 ≤ cutRatio a b c := by rw [cutRatio]; positivity
  have hA₁1 : 1 ≤ A₁ := by
    have b0 : (0 : ℝ) ≤ ixC m := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    rw [hA₁, opsC]; linarith
  have hA₂1 : 1 ≤ A₂ := by
    have b0 : (0 : ℝ) ≤ ixC m := Nat.cast_nonneg _
    have : 0 ≤ 4 * ((ixC m : ℝ) + 1) * (1 + a + b + c) := by positivity
    have : (0 : ℝ) ≤ 2 ^ m * 2 ^ m := by positivity
    have : 0 ≤ 4 * ((1 + a + b + c) * (cutRatio a b c + 2) + 3) := by positivity
    rw [hA₂, bitC]; linarith
  set e₁ := (E + 2) * 4 with he₁
  set e₂ := (E + 2) * 4 + (2 * E + 2) with he₂
  set M₁ := 108 * A₁ ^ 4 with hM₁
  set M₂ := 3888 * A₁ ^ 4 * A₂ with hM₂
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₂0 : 0 ≤ M₂ := by positivity
  refine ⟨M₁ + e₁ + (M₂ + e₂) + 5, by positivity, fun L Δ W Λ v g T δ h Ω D A B t hD hA hB ht => ?_⟩
  obtain ⟨hΔ, hΔW, hW, hΛ0, hΛ, hv0, hv, hg, hT, hδ, hδ1⟩ := h
  set C := M₁ + e₁ + (M₂ + e₂) + 5 with hC
  have hn1 : (0 : ℝ) ≤ e₁ := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
  have hℓ := ellStar_four_le (T := T) hv0.le hg hδ hδ1
  have hδℓ : Real.log (1 / δ) ≤ ellStar v T g δ := by
    have h1 : 0 ≤ v * |T| := by positivity
    have h2 : 0 ≤ v / g := by positivity
    have h3 : Real.log (1 / δ) ≤ Real.log ((1 + v * |T| + v / g) / δ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
    rw [ellStar]; linarith
  set K := ⌈cutoffConst Δ W Λ v * (ellStar v T g δ / Real.log (ellStar v T g δ))⌉₊ with hK
  obtain ⟨z, n, β, c1, c2, c3, c4, c5, c6⟩ := gapped_sq_count hΔ hΔW hΛ0 hv0 hg hT hδ hδ1 hK rfl
    D A B t hD hA hB ht
  set ℓ := ellStar v T g δ
  refine ⟨n, β, ⟨z, c1, c2, c5, c6⟩, ?_⟩
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact Nat.ceil_pos.mpr (mul_pos (cutoffConst_pos hΔ hΔW hv0.le) hl)
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card (Kept m L K) := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((L : ℝ) + 2) ^ (ℓ / Real.log ℓ) := ⟨_, rfl⟩
  obtain ⟨f1, -, -⟩ := scale_facts (X := (L : ℝ) + 2) hℓ (by linarith)
  rw [← hY] at f1
  have hY2 : 2 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have b1 := bracket_le (m := m) hΔ hW hΔW hv hv0 hΛ hΛ0 ha0 hb hc hg hT hδ hℓ hδℓ hK rfl hY hd1
  have b2 := values_le (m := m) hΔ hW hΔW hv hv0 hΛ hΛ0 ha0 hb hc hg hT hδ hℓ hδℓ hK rfl hY hd1
  have hTΔ : 0 ≤ T * Δ := by positivity
  have hΔg : 0 ≤ Δ / g := by positivity
  have i1 : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have i2 : 0 < g⁻¹ := inv_pos.mpr hg
  set B₁ := 1 + Real.log (2 + T * Δ + Δ / g) with hB₁
  set B₂ := 1 + Real.log (inSize Δ T g) with hB₂
  have hB₁1 : 1 ≤ B₁ := by
    have := Real.log_nonneg (show 1 ≤ 2 + T * Δ + Δ / g by linarith); linarith
  have hG2 : 2 ≤ inSize Δ T g := by unfold inSize; linarith
  have hB₂1 : 1 ≤ B₂ := by
    have := Real.log_nonneg (show 1 ≤ inSize Δ T g by linarith); linarith
  have hB₁₂ : B₁ ≤ 2 * B₂ := by
    have h1 : 2 + T * Δ + Δ / g ≤ inSize Δ T g ^ 2 := by
      have a1 : T * Δ ≤ T * inSize Δ T g :=
        mul_le_mul_of_nonneg_left (by unfold inSize; linarith) hT
      have a2 : Δ / g ≤ g⁻¹ * inSize Δ T g := by
        rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by unfold inSize; linarith) i2.le
      have a3 : (T + g⁻¹ + 2) * inSize Δ T g ≤ inSize Δ T g * inSize Δ T g :=
        mul_le_mul_of_nonneg_right (by unfold inSize; linarith) (by linarith)
      have a4 : (T + g⁻¹ + 2) * inSize Δ T g =
          T * inSize Δ T g + g⁻¹ * inSize Δ T g + 2 * inSize Δ T g := by ring
      rw [sq]; linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    push_cast at h2; rw [hB₁, hB₂]; linarith
  have hn : (n : ℝ) ≤ M₁ * Y ^ e₁ * B₁ ^ 4 := by
    refine c3.trans ?_
    calc _ ≤ 108 * (A₁ * Y ^ (E + 2) * B₁) ^ 4 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ b1 4) (by norm_num)
          have : 0 ≤ Real.log (Fintype.card (Kept m L K) * (1 + T * (Λ + W * K + v) +
              (Λ + W * K + v) / g) / δ) := by
            have : 0 ≤ W := hΔ.le.trans hΔW
            have h5 : 0 ≤ T * (Λ + W * K + v) := by positivity
            have h6 : 0 ≤ (Λ + W * K + v) / g := by positivity
            refine Real.log_nonneg ?_
            rw [le_div_iff₀ hδ]
            have := one_le_mul_of_one_le_of_one_le hd1
              (show 1 ≤ 1 + T * (Λ + W * K + v) + (Λ + W * K + v) / g by linarith)
            linarith
          positivity
      _ = _ := by rw [hM₁, he₁, pow_mul]; ring
  constructor
  · -- operations
    refine hn.trans (mul_le_mul (absorb hM₁0 (by linarith) hY hY2 ?_) (pow_le_rpow hB₁1 ?_)
      (by positivity) (by positivity))
    · rw [hC]; linarith
    · rw [hC]; push_cast; linarith
  · -- bits
    have hYe : 1 ≤ Y ^ e₁ := one_le_pow₀ hY1
    have hM₁1 : 1 ≤ M₁ := by
      have := one_le_pow₀ (n := 4) hA₁1; rw [hM₁]; linarith
    have hB4 : B₁ ^ 4 ≤ 16 * B₂ ^ 4 := by
      calc B₁ ^ 4 ≤ (2 * B₂) ^ 4 := pow_le_pow_left₀ (by linarith) hB₁₂ 4
        _ = _ := by ring
    set N := M₁ * Y ^ e₁ * (16 * B₂ ^ 4) with hN
    have hnN : (n : ℝ) ≤ N := hn.trans (mul_le_mul_of_nonneg_left hB4 (by positivity))
    have hN1 : 16 ≤ N := by
      have h1 : 1 ≤ M₁ * Y ^ e₁ := one_le_mul_of_one_le_of_one_le hM₁1 hYe
      have h2 : (16 : ℝ) ≤ 16 * B₂ ^ 4 := by have := one_le_pow₀ (n := 4) hB₂1; linarith
      calc (16 : ℝ) = 1 * 16 := by norm_num
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
    set V := A₂ * Y ^ (2 * E + 2) * B₂ with hV
    have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA₂1 (one_le_pow₀ hY1)) hB₂1
    have hβ : (β : ℝ) ≤ 9 / 4 * (N * V) := by
      refine c4.trans ?_
      have h1 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 2 * (n + 1) by positivity)
      have h2 : 2 * ((n : ℝ) + 1) * V ≤ 2 * (N + 1) * V := by gcongr
      have h3 := mul_le_mul_of_nonneg_right hN1 (show 0 ≤ V by linarith)
      have h4 : 2 * (N + 1) * V = 2 * (N * V) + 2 * V := by ring
      linarith
    have hB5 : N * V = 1728 * A₁ ^ 4 * A₂ * Y ^ e₂ * B₂ ^ 5 := by
      rw [hN, hV, hM₁, he₂, pow_add]; ring
    rw [hB5] at hβ
    have hβ' : (β : ℝ) ≤ M₂ * Y ^ e₂ * B₂ ^ 5 := hβ.trans (le_of_eq (by rw [hM₂]; ring))
    refine hβ'.trans (mul_le_mul (absorb hM₂0 (by linarith) hY hY2 ?_) (pow_le_rpow hB₂1 ?_)
      (by positivity) (by positivity))
    · rw [hC]; linarith
    · rw [hC]; push_cast; linarith

end ImpurityComplexity.Quench
