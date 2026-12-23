import ImpurityComplexity.JiangParams
import ImpurityComplexity.JiangFamilyCost

/-!
# Growth of the operation count of one run

The operation count `famCost` of one Monte Carlo run from the entries of the model, for the
parameters of `JiangParams`, is at most `Q ^ C` with `C` depending on the number `m` of orbitals
only (`poly_famCost`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Real Folds Par

/-- Closure of `PolyLe Q` under sums, products and powers. -/
local macro "poly" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact poly_const (by positivity)
  | with_reducible apply PolyLe.add two_le_Q
  | with_reducible apply PolyLe.mul two_le_Q
  | with_reducible apply poly_pow)

lemma prepCost_mono {m L N M M' d K Ms n n' : ℕ} (hM : M ≤ M') (hn : n ≤ n') :
    prepCost m L N M d K Ms n ≤ prepCost m L N M' d K Ms n' := by
  have h1 := wCost_mono (le_refl (m + L)) hn
  have h2 : 4 ^ n ≤ 4 ^ n' := Nat.pow_le_pow_right (by norm_num) hn
  unfold prepCost ovCost
  gcongr

variable (m : ℕ)

lemma poly_nat_L : PolyLe Q fun θ => (θ.L : ℝ) :=
  poly_L.mono fun θ => ⟨Nat.cast_nonneg _, by linarith⟩

lemma poly_nat_N : PolyLe Q fun θ => (θ.N : ℝ) :=
  poly_N.mono fun θ => ⟨Nat.cast_nonneg _, by linarith⟩

lemma poly_real_X : PolyLe Q fun θ => θ.X :=
  poly_X.mono fun θ => ⟨θ.X_nonneg, by linarith⟩

/-- `4 ^ n` for the largest degree `n = 2 m (N + 1)` of a monomial. -/
lemma poly_pow_deg : PolyLe Q fun θ => (4 : ℝ) ^ (2 * (m * (θ.N + 1))) := by
  simpa only [mul_comm 2, pow_mul] using poly_pow (poly_pow4 m) 2

lemma poly_prepCost : PolyLe Q fun θ => (prepCost m θ.L θ.N (m * θ.N) (θ.d m) (θ.K m) (θ.Ms m)
    (2 * (m * (θ.N + 1))) : ℝ) := by
  have hL := poly_nat_L
  have hN := poly_nat_N
  have hd := poly_d m
  have hK := poly_K m
  have hM := poly_Ms m
  have h4 := poly_pow_deg m
  unfold prepCost baCost ovCost linN wCost Arith.detCost
  push_cast
  poly

/-- **The operation count of one run is polynomial in `Q`**, for every monomial of degree
    `n ≤ 2 m (N + 1)` and every number `M ≤ m N` of pivots, with an exponent that depends on `m`
    only. -/
theorem poly_famCost : ∃ C : ℕ, ∀ (θ : Par) (M n : ℕ), M ≤ m * θ.N → n ≤ 2 * (m * (θ.N + 1)) →
    famCost m θ.L θ.N M (θ.d m) (θ.K m) (θ.Ms m) n (3 * θ.X) (9 * log (θ.L + 2)) (θ.g m) (θ.ε m) ≤
      θ.Q ^ C := by
  have hL := poly_nat_L
  have hN := poly_nat_N
  have hX := poly_real_X
  have hd := poly_d m
  have hK := poly_K m
  have hM := poly_Ms m
  have h4 := poly_pow_deg m
  have hl := poly_logL
  have hg := poly_g m
  have hε := poly_ε m
  have hp := poly_prepCost m
  have key : PolyLe Q fun θ => (prepCost m θ.L θ.N (m * θ.N) (θ.d m) (θ.K m) (θ.Ms m)
      (2 * (m * (θ.N + 1))) : ℝ) + (θ.Ms m : ℝ) * ((4 : ℝ) ^ (2 * (m * (θ.N + 1))) + 1) *
        (200 * ((θ.d m : ℝ) + 1) ^ 3 * ((θ.K m : ℝ) + 1) ^ 2 * (((θ.L : ℝ) ^ 2 + θ.L + 1) *
          (3 * θ.X) + 2 * m * (9 * log (θ.L + 2)) + 84 * ((4 : ℝ) ^ (2 * (m * (θ.N + 1))) + 1) ^ 2 *
            (1 / θ.g m) ^ 2 * (1 / θ.ε m) + 1) +
          1000 * ((θ.L : ℝ) + θ.K m + 2 * (m * ((θ.N : ℝ) + 1)) + 1) ^ 6 * ((θ.L : ℝ) ^ 2 *
            (3 * θ.X) + 84 * ((4 : ℝ) ^ (2 * (m * (θ.N + 1))) + 1) ^ 2 * (1 / θ.g m) ^ 2 *
              (1 / θ.ε m) + 1)) + 2 := by poly
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun θ M n h1 h2 => le_trans ?_ (hC θ).2⟩
  have g0 := θ.g_pos m
  have g1 := θ.g_le m
  have e0 := θ.ε_pos m
  have e1 := θ.ε_le m
  have x0 := θ.X_nonneg
  have l0 := θ.log_L_pos.le
  have h3 : (4 : ℝ) ^ n ≤ 4 ^ (2 * (m * (θ.N + 1))) := pow_le_pow_right₀ (by norm_num) h2
  have h5 : (n : ℝ) ≤ 2 * (m * ((θ.N : ℝ) + 1)) := by exact_mod_cast h2
  have hge : (1 : ℝ) ≤ 84 * (4 ^ n + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have a1 : θ.g m ^ 2 * θ.ε m ≤ 1 := by
      simpa using mul_le_mul (pow_le_one₀ (n := 2) g0.le g1) e1 e0.le zero_le_one
    have a2 : (1 : ℝ) ≤ (4 ^ n + 1) ^ 2 :=
      one_le_pow₀ (by linarith [show (0 : ℝ) < 4 ^ n by positivity])
    linarith
  have hl0 := log_nonneg hge
  have hl1 : log (84 * (4 ^ n + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m)) ≤
      84 * ((4 : ℝ) ^ (2 * (m * (θ.N + 1))) + 1) ^ 2 * (1 / θ.g m) ^ 2 * (1 / θ.ε m) := by
    calc log (84 * (4 ^ n + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m))
        ≤ 84 * (4 ^ n + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m) :=
          (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      _ = 84 * (4 ^ n + 1) ^ 2 * (1 / θ.g m) ^ 2 * (1 / θ.ε m) := by field_simp
      _ ≤ _ := by gcongr
  have hpr : (prepCost m θ.L θ.N M (θ.d m) (θ.K m) (θ.Ms m) n : ℝ) ≤
      prepCost m θ.L θ.N (m * θ.N) (θ.d m) (θ.K m) (θ.Ms m) (2 * (m * (θ.N + 1))) := by
    exact_mod_cast prepCost_mono h1 h2
  unfold famCost runCost
  push_cast
  gcongr

end ImpurityComplexity.Jiang
