import ImpurityComplexity.JiangTheoremFiveCost
import ImpurityComplexity.TheoremOneCost

/-!
# Parameters of the statics algorithm in Theorem 5

`Par` holds the bounds that a family of instances shares: the number `L` of bath modes, `X ≥ βΛ`,
`κ ≥ κ(t)`, the accuracy `δ` and the failure probability `η`. All parameters of the algorithm are
explicit functions of these and of the number `m` of orbitals: the order `N`, the accuracy `ε` of
one monomial, the bath frequency `freq`, the cutoffs `τ` and `Tc`, the expansion order `K`, the
number `Ms` of configurations and the bound `d` on the bright dimension. They satisfy the hypotheses
of the compression and of CT-QMC (`le_Tc`, `le_K`, `le_Ms`, `card_cut_le`). Every parameter is at
most `Q ^ C` with `Q = (L + 2) (2 + X) (2 + log (1/η)) (16 κ / δ) ^ κ` and `C` depending on `m` only
(`Par.poly_params`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Real DepthModel CTQMC DiscreteModel Majorana Folds

/-- The bounds shared by a family of instances: `L` bath modes, `β Λ ≤ X`, `κ(t) ≤ κ`, accuracy
    `δ` and failure probability `η`. -/
structure Par where
  L : ℕ
  X : ℝ
  κ : ℝ
  δ : ℝ
  η : ℝ
  X_nonneg : 0 ≤ X
  one_le_κ : 1 ≤ κ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  η_pos : 0 < η
  η_le : η ≤ 1

/-- The lowest bath frequency `9 log (L + 2) / β` that is treated as a band. -/
noncomputable def freq (L : ℕ) (β : ℝ) : ℝ := 9 * log (L + 2) / β

namespace Par

variable (θ : Par) (m : ℕ)

/-- The order `⌈2 κ log (16 κ / δ)⌉` of the continuation. -/
noncomputable def N : ℕ := ⌈2 * θ.κ * log (16 * θ.κ / θ.δ)⌉₊

/-- The accuracy of one monomial, `δ / (4 √2 (4^m 6)^(N+1))`. -/
noncomputable def ε : ℝ := θ.δ / (4 * √2 * (4 ^ m * 6) ^ (θ.N + 1))

/-- The cap of the depth weight. -/
noncomputable def τ : ℝ := log (θ.L + 1) / 8

/-- An upper bound on the number of energy bands. -/
noncomputable def bands : ℝ := logb 2 (1 + θ.X) + 2

/-- The cutoff of the capped depth. -/
noncomputable def Tc : ℝ :=
  4 * log (2 * (8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m) ^ 4) + 2 * log 2 + 128 * m * θ.bands

/-- A lower bound on the mean of the denominator samples. -/
noncomputable def g : ℝ := 15 / 16 * exp (-(72 * m * log (θ.L + 2)))

/-- The order of the expansion in the residual coupling. -/
noncomputable def K : ℕ := ⌈4 * exp 1 * (36 * m * log (θ.L + 2)) + logb 2 (32 / θ.ε m)⌉₊

/-- The number of configurations of one run. -/
noncomputable def Ms : ℕ :=
  ⌈128 / (θ.ε m / 2 * θ.g m) ^ 2 * log (4 * 4 ^ (m * (θ.N + 1)) / θ.η)⌉₊

/-- An upper bound on the dimension of the compressed bright space. -/
noncomputable def d : ℕ := ⌈exp (8 * θ.Tc m + 3 * (m + 4 * m * (θ.bands + 1) + 1))⌉₊

/-- The quantity in which all parameters are polynomial. -/
noncomputable def Q : ℝ :=
  (θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) * (16 * θ.κ / θ.δ) ^ θ.κ

/-! ## Elementary bounds -/

lemma log_two_le : log 2 ≤ log ((θ.L : ℝ) + 2) :=
  log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) θ.L])

lemma log_L_pos : 0 < log ((θ.L : ℝ) + 2) := (log_pos (by norm_num)).trans_le θ.log_two_le

lemma sixteen_le : 16 ≤ 16 * θ.κ / θ.δ := by
  rw [le_div_iff₀ θ.δ_pos]; nlinarith [θ.one_le_κ, θ.δ_le, θ.δ_pos]

lemma inv_δ_le : 1 / θ.δ ≤ 16 * θ.κ / θ.δ :=
  div_le_div_of_nonneg_right (by linarith [θ.one_le_κ]) θ.δ_pos.le

lemma base_le : 16 * θ.κ / θ.δ ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by
  conv_lhs => rw [← rpow_one (16 * θ.κ / θ.δ)]
  exact rpow_le_rpow_of_exponent_le (by linarith [θ.sixteen_le]) θ.one_le_κ

lemma log_η_nonneg : 0 ≤ log (1 / θ.η) :=
  log_nonneg (by rw [le_div_iff₀ θ.η_pos]; linarith [θ.η_le])

lemma two_le_log : 2 ≤ θ.κ * log (16 * θ.κ / θ.δ) := by
  have h1 : (2 : ℝ) ≤ log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    have := log_two_gt_d9
    push_cast; linarith
  have h2 := log_le_log (by norm_num) θ.sixteen_le
  nlinarith [θ.one_le_κ]

lemma N_le : ((θ.N : ℝ) + 1) ≤ 3 * (θ.κ * log (16 * θ.κ / θ.δ)) := by
  have h := θ.two_le_log
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * θ.κ * log (16 * θ.κ / θ.δ) by nlinarith)
  have : (θ.N : ℝ) < 2 * θ.κ * log (16 * θ.κ / θ.δ) + 1 := h1
  linarith

lemma ε_pos : 0 < θ.ε m := by have := θ.δ_pos; unfold ε; positivity

lemma ε_le : θ.ε m ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √2 := by rw [one_le_sqrt]; norm_num
  have h2 : (1 : ℝ) ≤ (4 ^ m * 6) ^ (θ.N + 1) :=
    one_le_pow₀ (by have := one_le_pow₀ (M₀ := ℝ) (a := 4) (n := m) (by norm_num); linarith)
  unfold ε
  rw [div_le_one (by positivity)]
  nlinarith [θ.δ_le, mul_le_mul h1 h2 zero_le_one (by positivity)]

/-- The error budget: accuracy `2 ε` of every monomial is enough. -/
lemma budget : 4 ^ (m * (θ.N + 1)) * (√2 * (2 * θ.ε m)) * 6 ^ (θ.N + 1) ≤ θ.δ / 2 := by
  have h : (0 : ℝ) < √2 := by positivity
  rw [ε, mul_pow, ← pow_mul]
  refine le_of_eq ?_
  field_simp
  ring

lemma bands_nonneg : 0 ≤ θ.bands := by
  have := logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ 1 + θ.X by linarith [θ.X_nonneg])
  unfold bands; linarith

lemma g_pos : 0 < θ.g m := by unfold g; positivity

lemma g_le : θ.g m ≤ 1 := by
  have : exp (-(72 * m * log ((θ.L : ℝ) + 2))) ≤ 1 :=
    exp_le_one_iff.mpr (by have := θ.log_L_pos; simp only [Left.neg_nonpos_iff]; positivity)
  unfold g; linarith

/-! ## Growth -/

lemma two_le_Q : 2 ≤ θ.Q := by
  have h1 : (2 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 2 + log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  have h4 : 1 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by linarith [θ.base_le, θ.sixteen_le]
  unfold Q
  calc (2 : ℝ) = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

lemma poly_L : PolyLe Q fun θ => (θ.L : ℝ) + 2 := .of_le fun θ => by
  have h1 : (0 : ℝ) ≤ θ.L + 2 := by positivity
  have h2 : 1 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 2 + log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  have h4 : 1 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by linarith [θ.base_le, θ.sixteen_le]
  refine ⟨h1, ?_⟩
  unfold Q
  calc (θ.L : ℝ) + 2 = (θ.L + 2) * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_X : PolyLe Q fun θ => 2 + θ.X := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 0 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 2 + log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  have h4 : 1 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by linarith [θ.base_le, θ.sixteen_le]
  refine ⟨h2, ?_⟩
  unfold Q
  calc 2 + θ.X = 1 * (2 + θ.X) * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_η : PolyLe Q fun θ => log (1 / θ.η) := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 0 ≤ log (1 / θ.η) := θ.log_η_nonneg
  have h4 : 1 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by linarith [θ.base_le, θ.sixteen_le]
  refine ⟨h3, ?_⟩
  unfold Q
  calc log (1 / θ.η) ≤ 1 * 1 * (2 + log (1 / θ.η)) * 1 := by linarith
    _ ≤ _ := by gcongr

lemma poly_base : PolyLe Q fun θ => (16 * θ.κ / θ.δ) ^ θ.κ := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 2 + log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  have h4 : 1 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := by linarith [θ.base_le, θ.sixteen_le]
  refine ⟨by linarith, ?_⟩
  unfold Q
  calc (16 * θ.κ / θ.δ) ^ θ.κ = 1 * 1 * 1 * (16 * θ.κ / θ.δ) ^ θ.κ := by ring
    _ ≤ _ := by gcongr

lemma poly_const {c : ℝ} (hc : 0 ≤ c) : PolyLe Q fun _ => c := .const two_le_Q hc

lemma poly_pow {f : Par → ℝ} (hf : PolyLe Q f) (n : ℕ) : PolyLe Q fun θ => f θ ^ n := by
  induction n with
  | zero => simpa using poly_const zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul two_le_Q hf

/-- A power with the order `N` in the exponent. -/
lemma poly_powN {a : ℝ} (ha : 1 ≤ a) : PolyLe Q fun θ => a ^ (θ.N + 1) := by
  refine (poly_pow poly_base ⌈3 * log a⌉₊).mono fun θ => ⟨by positivity, ?_⟩
  have hy : 0 < 16 * θ.κ / θ.δ := by linarith [θ.sixteen_le]
  have hl : 0 ≤ log a := log_nonneg ha
  have h0 : 0 ≤ θ.κ * log (16 * θ.κ / θ.δ) := by linarith [θ.two_le_log]
  calc a ^ (θ.N + 1) = exp ((θ.N + 1) * log a) := by
        rw [← Nat.cast_add_one, exp_natCast_mul, exp_log (by linarith)]
    _ ≤ exp (3 * (θ.κ * log (16 * θ.κ / θ.δ)) * log a) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_right θ.N_le hl)
    _ ≤ exp (⌈3 * log a⌉₊ * (log (16 * θ.κ / θ.δ) * θ.κ)) := by
        refine exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (3 * log a)) h0
        linarith
    _ = _ := by rw [exp_natCast_mul, ← rpow_def_of_pos hy]

lemma poly_N : PolyLe Q fun θ => (θ.N : ℝ) + 1 :=
  (poly_powN (a := 2) (by norm_num)).mono fun θ => ⟨by positivity, by
    exact_mod_cast (Nat.lt_two_pow_self (n := θ.N + 1)).le⟩

lemma poly_pow4 : PolyLe Q fun θ => (4 : ℝ) ^ (m * (θ.N + 1)) := by
  simpa only [pow_mul] using poly_powN (a := 4 ^ m) (one_le_pow₀ (by norm_num))

lemma poly_ε : PolyLe Q fun θ => 1 / θ.ε m := by
  have h1 : (1 : ℝ) ≤ 4 ^ m * 6 := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 4) (n := m) (by norm_num); linarith
  refine ((poly_const (c := 4 * √2) (by positivity)).mul two_le_Q ((poly_powN h1).mul two_le_Q
    poly_base)).mono fun θ => ⟨(one_div_pos.mpr (θ.ε_pos m)).le, ?_⟩
  have h2 := θ.inv_δ_le.trans θ.base_le
  have e : 1 / θ.ε m = 4 * √2 * ((4 ^ m * 6) ^ (θ.N + 1) * (1 / θ.δ)) := by
    unfold ε; have := θ.δ_pos; field_simp
  rw [e]
  gcongr

/-- An exponential of the number of bands. -/
lemma poly_bands (c : ℕ) : PolyLe Q fun θ => exp (c * θ.bands) := by
  refine ((poly_pow poly_X (2 * c)).mul two_le_Q
    (poly_const (c := exp (2 * c)) (exp_pos _).le)).mono fun θ => ⟨(exp_pos _).le, ?_⟩
  have hX : 0 < 1 + θ.X := by linarith [θ.X_nonneg]
  have hl : 0 ≤ log (1 + θ.X) := log_nonneg (by linarith [θ.X_nonneg])
  have h2 : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h3 : logb 2 (1 + θ.X) ≤ 2 * log (1 + θ.X) := by
    rw [logb, div_le_iff₀ (by linarith)]; nlinarith
  calc exp (c * θ.bands) ≤ exp ((2 * c : ℕ) * log (1 + θ.X) + 2 * c) := by
        refine exp_le_exp.mpr ?_
        unfold bands; push_cast
        nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) c)]
    _ = (1 + θ.X) ^ (2 * c) * exp (2 * c) := by rw [exp_add, exp_natCast_mul, exp_log hX]
    _ ≤ _ := by gcongr; linarith

lemma poly_ceil {f : Par → ℝ} (hf : PolyLe Q f) : PolyLe Q fun θ => (⌈f θ⌉₊ : ℝ) := by
  obtain ⟨k, hk⟩ := hf
  exact (PolyLe.add two_le_Q ⟨k, hk⟩ (poly_const zero_le_one)).mono fun θ =>
    ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hk θ).1).le⟩

lemma one_le_inner : 1 ≤ 8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m := by
  have h : 0 ≤ (θ.L : ℝ) ^ 2 * θ.X := mul_nonneg (by positivity) θ.X_nonneg
  rw [le_div_iff₀ (θ.ε_pos m)]; linarith [θ.ε_le m]

lemma poly_Tc : PolyLe Q fun θ => exp (8 * θ.Tc m) := by
  have h1 : PolyLe Q fun θ => 8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m :=
    ((poly_const (c := 8) (by norm_num)).mul two_le_Q (((poly_pow poly_L 2).mul two_le_Q
      poly_X).mul two_le_Q (poly_ε m))).mono fun θ => by
      have hL := Nat.cast_nonneg (α := ℝ) θ.L
      have hX := θ.X_nonneg
      have hε := θ.ε_pos m
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc, div_eq_mul_one_div (1 + _)]
      gcongr
      nlinarith [mul_nonneg hL hX, mul_nonneg (mul_nonneg hL hL) hX]
  refine (((poly_pow ((poly_const (c := 2) (by norm_num)).mul two_le_Q (poly_pow h1 4)) 32).mul
    two_le_Q (poly_const (c := 2 ^ 16) (by norm_num))).mul two_le_Q
      (poly_bands (1024 * m))).mono fun θ => ⟨(exp_pos _).le, le_of_eq ?_⟩
  have h2 : 0 < 2 * (8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m) ^ 4 := by
    have := θ.one_le_inner m; positivity
  rw [show 8 * θ.Tc m = (32 : ℕ) * log (2 * (8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m) ^ 4) +
      (16 : ℕ) * log 2 + (1024 * m : ℕ) * θ.bands by unfold Tc; push_cast; ring,
    exp_add, exp_add, exp_natCast_mul, exp_natCast_mul, exp_log h2, exp_log (by norm_num)]

lemma poly_d : PolyLe Q fun θ => (θ.d m : ℝ) := by
  refine poly_ceil (((poly_Tc m).mul two_le_Q ((poly_bands (12 * m)).mul two_le_Q
    (poly_const (c := exp (15 * m + 3)) (exp_pos _).le))).mono fun θ =>
      ⟨(exp_pos _).le, le_of_eq ?_⟩)
  rw [← exp_add, ← exp_add]
  congr 1; push_cast; ring

lemma poly_logL : PolyLe Q fun θ => log ((θ.L : ℝ) + 2) :=
  poly_L.mono fun θ => ⟨θ.log_L_pos.le, (log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩

lemma poly_K : PolyLe Q fun θ => (θ.K m : ℝ) := by
  refine poly_ceil (((poly_const (c := 4 * exp 1 * (36 * m)) (by positivity)).mul two_le_Q
    poly_logL |>.add two_le_Q ((poly_const (c := 64) (by norm_num)).mul two_le_Q
      (poly_ε m))).mono fun θ => ?_)
  have hε := θ.ε_pos m
  have h1 : 1 ≤ 32 / θ.ε m := by rw [le_div_iff₀ hε]; linarith [θ.ε_le m]
  have h2 : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h3 : logb 2 (32 / θ.ε m) ≤ 64 * (1 / θ.ε m) := by
    rw [logb, div_le_iff₀ (by linarith)]
    have h4 := log_le_sub_one_of_pos (show 0 < 32 / θ.ε m by positivity)
    have h5 : 0 < 1 / θ.ε m := by positivity
    have e : 32 / θ.ε m = 32 * (1 / θ.ε m) := by ring
    rw [e] at h4 ⊢
    nlinarith
  have h4 := logb_nonneg (b := 2) (by norm_num) h1
  have h5 := θ.log_L_pos.le
  exact ⟨by positivity, by linarith⟩

lemma poly_g : PolyLe Q fun θ => 1 / θ.g m := by
  refine ((poly_const (c := 16 / 15) (by norm_num)).mul two_le_Q (poly_pow poly_L (72 * m))).mono
    fun θ => ⟨(one_div_pos.mpr (θ.g_pos m)).le, le_of_eq ?_⟩
  have h : ((θ.L : ℝ) + 2) ^ (72 * m) = exp (72 * m * log (θ.L + 2)) := by
    rw [show 72 * (m : ℝ) * log (θ.L + 2) = (72 * m : ℕ) * log (θ.L + 2) by push_cast; ring,
      exp_natCast_mul, exp_log (by positivity)]
  rw [h, g, exp_neg]
  field_simp

lemma log_count_nonneg : 0 ≤ log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) := by
  refine log_nonneg ?_
  have := one_le_pow₀ (M₀ := ℝ) (a := 4) (n := m * (θ.N + 1)) (by norm_num)
  rw [le_div_iff₀ θ.η_pos]; linarith [θ.η_le]

lemma poly_Ms : PolyLe Q fun θ => (θ.Ms m : ℝ) := by
  have h1 : PolyLe Q fun θ => log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) := by
    refine (((poly_const (c := 4) (by norm_num)).mul two_le_Q (poly_pow4 m)).add two_le_Q
      poly_η).mono fun θ => ⟨θ.log_count_nonneg m, ?_⟩
    rw [div_eq_mul_one_div, log_mul (by positivity) (by have := θ.η_pos; positivity)]
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 * 4 ^ (m * (θ.N + 1)) by positivity)
    linarith
  refine poly_ceil ((((poly_const (c := 512) (by norm_num)).mul two_le_Q
    ((poly_pow (poly_ε m) 2).mul two_le_Q (poly_pow (poly_g m) 2))).mul two_le_Q h1).mono
      fun θ => ⟨mul_nonneg (by positivity) (θ.log_count_nonneg m), le_of_eq ?_⟩)
  have := θ.ε_pos m
  have := θ.g_pos m
  field_simp
  ring

/-- **All parameters are polynomial in `Q`**, with an exponent that depends on `m` only. -/
theorem poly_params : ∃ C : ℕ, ∀ θ : Par, (θ.N : ℝ) + 1 ≤ θ.Q ^ C ∧
    (4 : ℝ) ^ (m * (θ.N + 1)) ≤ θ.Q ^ C ∧ 1 / θ.ε m ≤ θ.Q ^ C ∧ (θ.K m : ℝ) ≤ θ.Q ^ C ∧
    1 / θ.g m ≤ θ.Q ^ C ∧ (θ.Ms m : ℝ) ≤ θ.Q ^ C ∧ (θ.d m : ℝ) ≤ θ.Q ^ C := by
  obtain ⟨c₁, h₁⟩ := poly_N
  obtain ⟨c₂, h₂⟩ := poly_pow4 m
  obtain ⟨c₃, h₃⟩ := poly_ε m
  obtain ⟨c₄, h₄⟩ := poly_K m
  obtain ⟨c₅, h₅⟩ := poly_g m
  obtain ⟨c₆, h₆⟩ := poly_Ms m
  obtain ⟨c₇, h₇⟩ := poly_d m
  have key : ∀ (θ : Par) {a : ℝ} {c : ℕ}, 0 ≤ a ∧ a ≤ θ.Q ^ c →
      c ≤ c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ → a ≤ θ.Q ^ (c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇) :=
    fun θ _ _ h hc => h.2.trans (pow_le_pow_right₀ (by linarith [θ.two_le_Q]) hc)
  exact ⟨c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇, fun θ => ⟨key θ (h₁ θ) (by omega),
    key θ (h₂ θ) (by omega), key θ (h₃ θ) (by omega), key θ (h₄ θ) (by omega),
    key θ (h₅ θ) (by omega), key θ (h₆ θ) (by omega), key θ (h₇ θ) (by omega)⟩⟩

/-! ## The hypotheses of the algorithm -/

section Hyps

variable {L : ℕ} {β E : ℝ}

lemma freq_pos (hβ : 0 < β) : 0 < freq L β := by
  have : 0 < log ((L : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) L])
  unfold freq; positivity

lemma mul_freq (hβ : 0 < β) : β * freq L β = 9 * log (L + 2) := by
  unfold freq; field_simp

variable {θ : Par} {m : ℕ} {D : DiscreteModel m θ.L} (hβ : 0 < β) (T : DarkForm D (freq θ.L β))
  (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E) (hh : D.Himp.IsHermitian)
  (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) (hX : β * E ≤ θ.X)

include hβ hX hE0 in
lemma nlev_le : (nlev (freq θ.L β) E : ℝ) + 1 ≤ θ.bands := by
  have hf := freq_pos (L := θ.L) hβ
  have h1 : 1 ≤ β * freq θ.L β := by
    rw [mul_freq hβ]; linarith [θ.log_two_le, log_two_gt_d9]
  have h2 : E / freq θ.L β ≤ 1 + θ.X := by
    rw [div_le_iff₀ hf]
    have h3 : 0 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
    have h4 : β * E ≤ β * ((1 + θ.X) * freq θ.L β) := by nlinarith
    exact le_of_mul_le_mul_left h4 hβ
  have h3 := logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ 1 + θ.X by linarith [θ.X_nonneg])
  have h4 : logb 2 (E / freq θ.L β) ≤ logb 2 (1 + θ.X) := by
    rcases (div_nonneg hE0 hf.le).eq_or_lt with h | h
    · rw [← h, logb_zero]; exact h3
    · exact logb_le_logb_of_le (by norm_num) h h2
  have h5 := Nat.ceil_lt_add_one (h3)
  have h6 : (nlev (freq θ.L β) E : ℝ) ≤ ⌈logb 2 (1 + θ.X)⌉₊ := by
    exact_mod_cast Nat.ceil_mono h4
  unfold bands; linarith

lemma card_res_le : (Fintype.card T.K.Res : ℝ) ≤ θ.L := by
  have h := Fintype.card_subtype_le fun k : Fin θ.L => 1 ≤ T.K.depth k
  rw [Fintype.card_fin] at h
  exact_mod_cast h

lemma τ_nonneg : 0 ≤ θ.τ := by
  have := log_nonneg (show (1 : ℝ) ≤ θ.L + 1 by linarith [Nat.cast_nonneg (α := ℝ) θ.L])
  unfold τ; positivity

lemma card_mul_exp_le : (Fintype.card T.K.Res : ℝ) * exp (-(8 * θ.τ)) ≤ 1 := by
  have hL := Nat.cast_nonneg (α := ℝ) θ.L
  rw [show -(8 * θ.τ) = -log (θ.L + 1) by unfold τ; ring, exp_neg, exp_log (by positivity),
    ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith [card_res_le T]

/-- The thermal weight of the residual bath is at most one. -/
lemma eta_le_one : (T.depthModel (freq_pos hβ) hE0 hE hh hev).η (hcap θ.τ) β ≤ 1 := by
  have hL := Nat.cast_nonneg (α := ℝ) θ.L
  set M := T.depthModel (freq_pos hβ) hE0 hE hh hev
  have hterm : ∀ i : T.K.Res, exp (-(β * M.ωl (M.band i) / 8) + hcap θ.τ (M.depth i) / 2) ≤
      1 / (θ.L + 2) := fun i => by
    have h1 : freq θ.L β ≤ M.ωl (M.band i) := by
      have : (1 : ℝ) ≤ 2 ^ ((M.band i : ℕ)) := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (freq_pos hβ).le this
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    rw [mul_freq hβ] at h2
    have h3 : hcap θ.τ (M.depth i) ≤ θ.τ := min_le_right _ _
    have h4 : log ((θ.L : ℝ) + 1) ≤ log (θ.L + 2) := log_le_log (by positivity) (by linarith)
    rw [one_div, ← exp_log (show (0 : ℝ) < θ.L + 2 by positivity), ← exp_neg]
    refine exp_le_exp.mpr ?_
    have h5 : hcap θ.τ (M.depth i) ≤ log (θ.L + 1) / 8 := h3
    have := θ.log_L_pos
    linarith
  calc M.η (hcap θ.τ) β ≤ ∑ _i : T.K.Res, 1 / ((θ.L : ℝ) + 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card T.K.Res * (1 / ((θ.L : ℝ) + 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith [card_res_le T]

include hX in
/-- The cutoff `Tc` satisfies the hypothesis of the compression. -/
lemma le_Tc : 4 * log (2 / (θ.ε m / 2 / (4 * (1 + β * (θ.L ^ 2 * E)))) ^ 4) +
      2 * log (exp (8 * (T.depthModel (freq_pos hβ) hE0 hE hh hev).κ) *
        (1 + 4 * (T.depthModel (freq_pos hβ) hE0 hE hh hev).η (hcap θ.τ) β *
          exp ((T.depthModel (freq_pos hβ) hE0 hE hh hev).η (hcap θ.τ) β) /
            (exp 1 * β * freq θ.L β))) ≤ θ.Tc m := by
  have hη := eta_le_one hβ T hE0 hE hh hev
  have hη0 : 0 ≤ (T.depthModel (freq_pos hβ) hE0 hE hh hev).η (hcap θ.τ) β :=
    Finset.sum_nonneg fun i _ => (exp_pos _).le
  have hκ := T.depthModel_kappa (freq_pos hβ) hE0 hE hh hev
  set η := (T.depthModel (freq_pos hβ) hE0 hE hh hev).η (hcap θ.τ) β
  set κ := (T.depthModel (freq_pos hβ) hE0 hE hh hev).κ
  have hε := θ.ε_pos m
  have hL := Nat.cast_nonneg (α := ℝ) θ.L
  have hβE : 0 ≤ β * (θ.L ^ 2 * E) := by positivity
  have h1 : 2 / (θ.ε m / 2 / (4 * (1 + β * (θ.L ^ 2 * E)))) ^ 4 ≤
      2 * (8 * (1 + θ.L ^ 2 * θ.X) / θ.ε m) ^ 4 := by
    have e : 2 / (θ.ε m / 2 / (4 * (1 + β * (θ.L ^ 2 * E)))) ^ 4 =
        2 * (8 * (1 + θ.L ^ 2 * (β * E)) / θ.ε m) ^ 4 := by field_simp; ring
    rw [e]
    gcongr
  have h2 := log_le_log (by positivity) h1
  have h3 : 1 + 4 * η * exp η / (exp 1 * β * freq θ.L β) ≤ 2 := by
    have h4 : 4 * exp 1 ≤ exp 1 * β * freq θ.L β := by
      rw [mul_assoc, mul_freq hβ]
      nlinarith [exp_pos 1, θ.log_two_le, log_two_gt_d9]
    have h5 : 4 * η * exp η ≤ 4 * exp 1 := by
      calc 4 * η * exp η ≤ 4 * 1 * exp 1 := by gcongr
        _ = _ := by ring
    have : 4 * η * exp η / (exp 1 * β * freq θ.L β) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le (by positivity) h4)]; exact h5.trans h4
    linarith
  have h0 : 0 < 1 + 4 * η * exp η / (exp 1 * β * freq θ.L β) := by
    have := freq_pos (L := θ.L) hβ; positivity
  rw [log_mul (exp_pos _).ne' h0.ne', log_exp]
  have h4 := log_le_log h0 h3
  have h5 := nlev_le hβ hE0 hX
  have h6 : κ ≤ 8 * m * θ.bands := hκ.trans (by gcongr)
  unfold Tc
  linarith

include hβ in
/-- The total weight of the residual coupling. -/
lemma weight_le : β * totalWeight T.vw ≤ 36 * m * log (θ.L + 2) := by
  obtain ⟨-, -, -, h⟩ := T.vres_split (freq_pos hβ)
  have h1 := mul_le_mul_of_nonneg_left h hβ.le
  calc β * totalWeight T.vw ≤ β * (4 * m * freq θ.L β) := h1
    _ = 4 * m * (β * freq θ.L β) := by ring
    _ = 36 * m * log (θ.L + 2) := by rw [mul_freq hβ]; ring

include hβ in
/-- The bound `g` on the mean of the denominators. -/
lemma g_le_gap : θ.g m ≤ gap β T.vw := by
  have := weight_le hβ T
  unfold g gap
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

include hβ in
lemma le_K : 4 * exp 1 * (β * totalWeight T.vw) + logb 2 (16 / (θ.ε m / 2)) ≤ θ.K m := by
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show 16 / (θ.ε m / 2) = 32 / θ.ε m by ring]
  have := mul_le_mul_of_nonneg_left (weight_le hβ T) (show 0 ≤ 4 * exp 1 by positivity)
  linarith

include hβ in
lemma le_Ms {n : ℕ} (hn : n ≤ 2 * (m * (θ.N + 1))) :
    128 / (θ.ε m / 2 * gap β T.vw) ^ 2 * log (4 * 2 ^ n / θ.η) ≤ θ.Ms m := by
  refine le_trans ?_ (Nat.le_ceil _)
  have hε := θ.ε_pos m
  have hg := θ.g_pos m
  have hη := θ.η_pos
  have h1 : (2 : ℝ) ^ n ≤ 4 ^ (m * (θ.N + 1)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hn
  have h2 := g_le_gap hβ T
  have h3 : log (4 * 2 ^ n / θ.η) ≤ log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) :=
    log_le_log (by positivity) (by gcongr)
  have h4 := θ.log_count_nonneg m
  calc _ ≤ 128 / (θ.ε m / 2 * gap β T.vw) ^ 2 * log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) := by gcongr
    _ ≤ _ := by gcongr

include hX in
/-- The dimension of the compressed bright space is at most `d`. -/
lemma card_cut_le :
    Fintype.card ((T.split (freq_pos hβ) hE0 hE hh hev).Cut θ.τ (θ.Tc m)) ≤ θ.d m := by
  have hε := θ.ε_pos m
  have h := (T.card_cut_darkForm_le (freq_pos hβ) hE0 hE hh hev hβ τ_nonneg (half_pos hε)
    (by linarith [θ.ε_le m]) (Θ := θ.L ^ 2 * E) (by have := card_res_le T; gcongr)
    (le_Tc hβ T hE0 hE hh hev hX) (card_mul_exp_le T)).1
  have h2 := nlev_le hβ hE0 hX
  have h3 : (Fintype.card ((T.split (freq_pos hβ) hE0 hE hh hev).Cut θ.τ (θ.Tc m)) : ℝ) ≤
      θ.d m := by
    refine h.trans (le_trans (exp_le_exp.mpr ?_) (Nat.le_ceil _))
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 12 * m by positivity)
    linarith
  exact_mod_cast h3

end Hyps

end Par

end ImpurityComplexity.Jiang
