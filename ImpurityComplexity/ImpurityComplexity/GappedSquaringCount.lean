import ImpurityComplexity.GappedSquaringMain

/-!
# Counts for gapped discrete baths: polynomial in the dimension and in logarithms

`gapped_sq_count`: with `ℓ* = 4 + log((1 + vT + v/g)/δ)` and `K = ⌈C ℓ*/log ℓ*⌉` as in the paper,
the program has at most `108 (d + I + F + 4 𝓛 + 27)^4` operations, `𝓛 = log(d (1 + T h + h/g)/δ)`,
where `d` is the dimension of the kept space, `I` the number of data, `F = 2^m` and
`h = Λ + W K + v ≥ ‖H_K‖`. It needs `b ≤ 2 (n + 1) log(20 d³ R/(min(g,1)³ δ)) + 1` bits, with `R`
polynomial in the data and `d`. Neither depends on `T h` other than through its logarithm.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ## The count in terms of its parameters -/

/-- The number of operations is at most `108 M⁴` if all parameters are at most `M`. -/
lemma gapSteps_le {I F d k N s R' M : ℕ} (hI : I ≤ M) (hF : F ≤ M) (hd : d ≤ M) (hk : k ≤ M)
    (hN : N ≤ M) (hs : s ≤ M) (hR : R' ≤ M) (hM : 1 ≤ M) :
    gapSteps I F d k N s R' ≤ 108 * M ^ 4 := by
  have h1 : gapSteps I F d k N s R' ≤ gapSteps M M M M M M M := by
    unfold gapSteps hamCost lowCost evCost bpowCost
    gcongr
  refine h1.trans ?_
  have e : gapSteps M M M M M M M = 16 * M ^ 4 + 34 * M ^ 3 + 29 * M ^ 2 + 17 * M + 12 := by
    unfold gapSteps hamCost lowCost evCost bpowCost; ring
  have a3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
  have a2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by norm_num)
  have a1 : M ≤ M ^ 4 := by simpa using Nat.pow_le_pow_right (n := M) hM (show 1 ≤ 4 by norm_num)
  have a0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM
  rw [e]; omega

/-! ## The numbers of squarings -/

/-- A power of two above `x` with exponent at most `2 log x + 1`. -/
lemma exists_two_pow {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (k : ℝ) ≤ 2 * Real.log x + 1 := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx (one_lt_two (α := ℝ))
  refine ⟨n + 1, h2.le, ?_⟩
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast; nlinarith

/-- `x e^{-x} ≤ 1`, scaled. -/
lemma exp_neg_le_of_le {a x y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) (hx : a / y ≤ x) (hx0 : 0 < x) :
    a * Real.exp (-x) ≤ y := by
  have h1 : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hx0 (by linarith [Real.add_one_le_exp x])
  refine (mul_le_mul_of_nonneg_left h1 ha).trans ?_
  rw [div_le_iff₀ hy] at hx
  rw [mul_one_div, div_le_iff₀ hx0]; linarith

lemma log_two_pow_le (n : ℕ) : Real.log (2 ^ n) ≤ 0.7 * n := by
  rw [Real.log_pow]
  have := Real.log_two_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **The numbers of squarings are logarithmic.** -/
theorem gapped_sq_params {d h g T δ : ℝ} (hd : 1 ≤ d) (hh : 0 ≤ h) (hg : 0 < g) (hT : 0 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2) : ∃ k N s R' : ℕ,
    d * Real.exp (-(2 ^ k * (g / (48 * (h + g))))) ≤ g / (48 * (h + g)) ∧
    2 * d * Real.exp (-(2 ^ N * (g / (64 * (h + g))) ^ 2)) ≤ δ / 8 ∧
    T * h ≤ 2 ^ s ∧ 2 * 3 ^ (s + 1) ≤ δ / 24 * 2 ^ R' ∧
    (k : ℝ) ≤ 4 * Real.log (d * (1 + T * h + h / g) / δ) + 26 ∧
    (N : ℝ) ≤ 4 * Real.log (d * (1 + T * h + h / g) / δ) + 26 ∧
    (s : ℝ) ≤ 4 * Real.log (d * (1 + T * h + h / g) / δ) + 26 ∧
    (R' : ℝ) ≤ 4 * Real.log (d * (1 + T * h + h / g) / δ) + 26 := by
  have hTh : 0 ≤ T * h := mul_nonneg hT hh
  have hhg : 0 ≤ h / g := div_nonneg hh hg.le
  set u := 1 + T * h + h / g with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hd0 : 0 < d := by linarith
  have hδi : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  set ld := Real.log d with hld
  set lu := Real.log u with hlu
  set le := Real.log (1 / δ) with hle
  have h1 : 0 ≤ ld := Real.log_nonneg hd
  have h2 : 0 ≤ lu := Real.log_nonneg hu1
  have h3 : 0 ≤ le := Real.log_nonneg hδi
  have eL : Real.log (d * u / δ) = ld + lu + le := by
    rw [show d * u / δ = d * u * (1 / δ) by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hd0.ne' hu0.ne']
  have hr : g / (h + g) = 1 / (1 + h / g) := by field_simp; ring
  have hrpos : 0 < g / (h + g) := by positivity
  have hrle : 1 / u ≤ g / (h + g) := by
    rw [hr]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have l6 := log_two_pow_le 6
  have l12 := log_two_pow_le 12
  have l16 := log_two_pow_le 16
  norm_num at l6 l12 l16
  -- the squarings for the energy
  obtain ⟨k, k1, k2⟩ := exists_two_pow (x := 2 ^ 12 * (d * u ^ 2)) (by
    have : 1 ≤ d * u ^ 2 := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hu1)
    linarith)
  obtain ⟨N, n1, n2⟩ := exists_two_pow (x := 2 ^ 16 * (d * u ^ 2 * (1 / δ))) (by
    have : 1 ≤ d * u ^ 2 * (1 / δ) := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hu1)) hδi
    linarith)
  obtain ⟨s, s1, s2⟩ := exists_two_pow (x := u) hu1
  obtain ⟨r, r1, r2⟩ := exists_two_pow (x := 2 ^ 6 * (1 / δ)) (by linarith)
  have lk : Real.log (2 ^ 12 * (d * u ^ 2)) = Real.log (2 ^ 12) + (ld + 2 * lu) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hd0.ne' (by positivity),
      Real.log_pow u]; push_cast; ring
  have lN : Real.log (2 ^ 16 * (d * u ^ 2 * (1 / δ))) = Real.log (2 ^ 16) + (ld + 2 * lu + le) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hd0.ne' (by positivity), Real.log_pow u]; push_cast; ring
  have lr : Real.log (2 ^ 6 * (1 / δ)) = Real.log (2 ^ 6) + le := by
    rw [Real.log_mul (by positivity) (by positivity)]
  rw [lk] at k2; rw [lN] at n2; rw [lr] at r2
  norm_num at k2 n2 r2
  refine ⟨k, N, s, 2 * (s + 1) + r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the energy
    set κ := g / (48 * (h + g)) with hκ
    have e : κ = g / (h + g) / 48 := by rw [hκ]; field_simp
    have hκ0 : 0 < κ := by rw [e]; positivity
    have hκu : 1 / (48 * u) ≤ κ := by
      rw [e, show 1 / (48 * u) = 1 / u / 48 by field_simp]
      exact div_le_div_of_nonneg_right hrle (by norm_num)
    refine exp_neg_le_of_le hd0.le hκ0 ?_ (by positivity)
    rw [div_le_iff₀ hκ0]
    have a1 : (1 / (48 * u)) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hκu 2
    calc d = 48 ^ 2 * (d * u ^ 2) * (1 / (48 * u)) ^ 2 := by field_simp
      _ ≤ 2 ^ k * κ ^ 2 := by
          refine mul_le_mul (le_trans ?_ k1) a1 (by positivity) (by positivity)
          have : 0 ≤ d * u ^ 2 := by positivity
          linarith
      _ = 2 ^ k * κ * κ := by ring
  · set ε := g / (64 * (h + g)) with hε
    have e : ε = g / (h + g) / 64 := by rw [hε]; field_simp
    have hε0 : 0 < ε := by rw [e]; positivity
    have hεu : 1 / (64 * u) ≤ ε := by
      rw [e, show 1 / (64 * u) = 1 / u / 64 by field_simp]
      exact div_le_div_of_nonneg_right hrle (by norm_num)
    refine exp_neg_le_of_le (by positivity) (by positivity) ?_ (by positivity)
    have a1 : (1 / (64 * u)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hεu 2
    calc 2 * d / (δ / 8) = 2 ^ 16 * (d * u ^ 2 * (1 / δ)) * (1 / (64 * u)) ^ 2 := by
          field_simp; norm_num
      _ ≤ 2 ^ N * ε ^ 2 := mul_le_mul n1 a1 (by positivity) (by positivity)
  · linarith
  · have a1 : (3 : ℝ) ^ (s + 1) ≤ 4 ^ (s + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have a2 : (2 : ℝ) ^ (2 * (s + 1) + r) = 4 ^ (s + 1) * 2 ^ r := by
      rw [pow_add, pow_mul]; norm_num
    rw [a2]
    have a3 : 2 ≤ δ / 24 * 2 ^ r := by
      calc (2 : ℝ) ≤ δ / 24 * (2 ^ 6 * (1 / δ)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    calc 2 * (3 : ℝ) ^ (s + 1) ≤ (δ / 24 * 2 ^ r) * 4 ^ (s + 1) :=
          mul_le_mul a3 a1 (by positivity) (by positivity)
      _ = _ := by ring
  all_goals rw [eL]
  · linarith
  · linarith
  · linarith
  · push_cast; linarith

/-! ## The count and the bits -/

universe u

variable {m L : ℕ}

lemma ellStar_four_le {v T g δ : ℝ} (hv : 0 ≤ v) (hg : 0 < g) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    4 ≤ ellStar v T g δ := by
  have : 0 ≤ v * |T| := by positivity
  have : 0 ≤ v / g := by positivity
  have : 0 ≤ Real.log ((1 + v * |T| + v / g) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  rw [ellStar]; linarith

lemma ellStar_tail {v T g δ : ℝ} (hv : 0 ≤ v) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) :
    (1 + v * T + v / g) * Real.exp (-ellStar v T g δ) ≤ δ / 54 := by
  have h1 : 0 < 1 + v * T + v / g := by positivity
  rw [ellStar, abs_of_nonneg hT, neg_add, Real.exp_add, ← Real.log_inv,
    Real.exp_log (by positivity), inv_div]
  have e : (1 + v * T + v / g) * (Real.exp (-4) * (δ / (1 + v * T + v / g))) =
      δ * Real.exp (-4) := by field_simp
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    have h2 := Real.exp_one_gt_d9
    calc (54 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [e, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hδ.le (by norm_num) h4

/-- **Operations and bits for gapped discrete baths.** The cutoff `K = ⌈C ℓ*/log ℓ*⌉` is that of
    the paper, `ℓ* = 4 + log((1 + vT + v/g)/δ)`. One program computes the ground-state correlator
    of every family of models with `0 ≤ H_imp ≤ Λ` and levels of any signs up to `δ/2`, with a
    number of operations polynomial in the dimension `d` and in `log(d (1 + T h + h/g)/δ)`,
    `h = Λ + W K + v`. If every input and every step is rounded to `2^{-b}`, the result is within
    another `δ/2`, with `b` at most linear in the number of operations times the logarithm of a
    polynomial in the data. -/
theorem gapped_sq_count {Δ W Λ v g T δ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ) (hv : 0 < v)
    (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) {K : ℕ}
    (hK : K = ⌈cutoffConst Δ W Λ v * (ellStar v T g δ / Real.log (ellStar v T g δ))⌉₊) {h : ℝ}
    (hh : h = Λ + W * K + v) {Ω : Type u} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ)
    (hD : ∀ ω, (D ω).Bounds Δ W Λ v) (hA : ∀ ω, ‖A ω‖ ≤ 1) (hB : ∀ ω, ‖B ω‖ ≤ 1)
    (ht : ∀ ω, |t ω| ≤ T) :
    ∃ (z : Ω → ℂ) (n b : ℕ), Computes (gapInS D A B t) {z} n ∧
      BitComputes (gapInS D A B t) {z} n b (δ / 2) ∧
      (n : ℝ) ≤ 108 * (Fintype.card (Kept m L K) + Fintype.card (Ix m L) +
        Fintype.card (Finset (Fin m)) +
          4 * Real.log (Fintype.card (Kept m L K) * (1 + T * h + h / g) / δ) + 27) ^ 4 ∧
      (b : ℝ) ≤ 2 * (n + 1) * Real.log (20 * (Fintype.card (Kept m L K) : ℝ) ^ 3 *
        gapVal (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
          (Fintype.card (Kept m L K)) (Λ + v + W) h g T / (min g 1 ^ 3 * δ)) + 1 ∧
      (∀ x ∈ gapInS D A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
      ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
        ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ / 2 := by
  have hℓ := ellStar_four_le (T := T) hv.le hg hδ hδ1
  have hτ := ellStar_tail hv.le hg hT hδ
  set ℓ := ellStar v T g δ
  have hKc : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K := hK ▸ Nat.le_ceil _
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos hΔ hΔW hv.le) hl).trans_le hKc
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  set d := Fintype.card (Kept m L K) with hd
  set F := Fintype.card (Finset (Fin m)) with hF
  set I := Fintype.card (Ix m L) with hI
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  obtain ⟨k, N, s, R', p1, p2, p3, p4, q1, q2, q3, q4⟩ :=
    gapped_sq_params hd1 hh0 hg hT hδ hδ1
  obtain ⟨z, cB, hin, herr⟩ := gapped_sq_bcost hΔ hΔW hΛ hv hg hT hδ hδ1 hℓ hKc hτ hh p1 p2 p3 p4
    D A B t hD hA hB ht
  set n := gapSteps I F d k N s R' with hn
  set R := gapVal I F d (Λ + v + W) h g T with hR
  set 𝓛 := Real.log (d * (1 + T * h + h / g) / δ) with h𝓛
  have h𝓛0 : 0 ≤ 𝓛 := by
    refine Real.log_nonneg ?_
    have : 0 ≤ T * h := by positivity
    have : 0 ≤ h / g := by positivity
    rw [le_div_iff₀ hδ]
    have : 1 ≤ (d : ℝ) * (1 + T * h + h / g) := one_le_mul_of_one_le_of_one_le hd1 (by linarith)
    linarith
  have hmg0 : 0 < min g 1 := lt_min hg one_pos
  have hmg1 : min g 1 ≤ 1 := min_le_right _ _
  have hμ : 0 < min g 1 / d := by positivity
  have hμ1 : min g 1 / d ≤ 1 := (div_le_one (by linarith)).mpr (hmg1.trans hd1)
  have hR1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ 1 / min g 1 := by rw [le_div_iff₀ hmg0]; linarith
    have h2 : 0 ≤ 4 * ((I : ℝ) + 1) * (Λ + v + W) := by positivity
    have h3 : (0 : ℝ) ≤ F * F := by positivity
    have h4 : 0 ≤ 4 * (d : ℝ) ^ 2 * (h + g + 4) := by positivity
    rw [hR, gapVal]; linarith
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ3 : δ / 2 ≤ 1 := by linarith
  have hn0 : n ≠ 0 := by rw [hn, gapSteps]; omega
  have hBit := cB.bitComputes hin hR1 hμ hμ1 hδ2 hδ3
  obtain ⟨-, hpow⟩ := bits_spec n hR1 hμ hμ1 hδ2 hδ3
  refine ⟨z, n, _, cB.computes hμ, hBit, ?_, ?_, fun x hx ω => (hin x hx ω).trans (hpow hn0),
    herr⟩
  · -- the number of operations
    set M := d + I + F + ⌈4 * 𝓛⌉₊ + 26 with hM
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * 𝓛 by positivity)
    have hle := Nat.le_ceil (4 * 𝓛)
    have hx : ∀ x : ℕ, (x : ℝ) ≤ 4 * 𝓛 + 26 → x ≤ M := fun x hx => by
      have : (x : ℝ) ≤ ((⌈4 * 𝓛⌉₊ + 26 : ℕ) : ℝ) := by push_cast; linarith
      have : x ≤ ⌈4 * 𝓛⌉₊ + 26 := by exact_mod_cast this
      omega
    have h1 := gapSteps_le (I := I) (F := F) (d := d) (M := M) (by omega) (by omega) (by omega)
      (hx k q1) (hx N q2) (hx s q3) (hx R' q4) (by omega)
    have h2 : (n : ℝ) ≤ 108 * (M : ℝ) ^ 4 := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 : (M : ℝ) ≤ d + I + F + 4 * 𝓛 + 27 := by rw [hM]; push_cast; linarith
    gcongr
  · -- the number of bits
    have hb := bits_le n hR1 hμ hμ1 hδ2 hδ3
    set μ := min g 1 / d with hμdef
    have hA1 : 1 ≤ 5 * R / μ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : μ ^ 2 ≤ 1 := pow_le_one₀ hμ.le hμ1
      linarith
    have hB1 : 1 ≤ 2 / (μ * (δ / 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have : μ * (δ / 2) ≤ 1 * 1 := mul_le_mul hμ1 hδ3 hδ2.le zero_le_one
      linarith
    set C := 5 * R / μ ^ 2 * (2 / (μ * (δ / 2))) with hC
    have l1 : Real.log (5 * R / μ ^ 2) ≤ Real.log C :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) hB1)
    have l2 : Real.log (2 / (μ * (δ / 2))) ≤ Real.log C :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hA1)
    have eC : C = 20 * (d : ℝ) ^ 3 * R / (min g 1 ^ 3 * δ) := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      rw [hC, hμdef]; field_simp; ring
    rw [← eC]
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc (bits n R μ (δ / 2) : ℝ) ≤
          2 * (n * Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * (δ / 2)))) + 1 := hb
      _ ≤ 2 * (n * Real.log C + Real.log C) + 1 := by gcongr
      _ = _ := by ring

end ImpurityComplexity.Quench
