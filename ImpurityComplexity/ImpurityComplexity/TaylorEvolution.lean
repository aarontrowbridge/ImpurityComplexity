import ImpurityComplexity.ArithmeticCost
import ImpurityComplexity.ProductFormula
import ImpurityComplexity.KernelZero

/-!
# Evolution by Taylor polynomials: error and cost

`evolution_cost`: a program with a number of steps polynomial in the dimension, the number `J` of
stages, `g T` and `log (1/δ)` computes `v · (X₁ e^{t₁ G₁} ⋯ X_J e^{t_J G_J}) w` up to `δ`, for all
instances with `‖G_j‖ ≤ g`, `‖X_j‖ ≤ x`, `∑ t_j ≤ T` at once. The size `x^J e^{g T}` of intermediate
vectors enters only through its logarithm.
-/

namespace ImpurityComplexity.Arith

open Matrix NormedSpace

/-! ## Error of the Taylor polynomials -/

lemma two_pow_le_factorial (R : ℕ) : (2 : ℝ) ^ R ≤ 2 * R.factorial := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rcases Nat.eq_zero_or_pos R with rfl | h
    · norm_num
    · rw [Nat.factorial_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ R := by exact_mod_cast h
      have h2 : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
      push_cast
      nlinarith

section algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- Remainder of the exponential series. -/
lemma norm_exp_sub_tay (R : ℕ) (x : A) :
    ‖exp x - tay R x‖ ≤ ‖x‖ ^ R / R.factorial * Real.exp ‖x‖ := by
  have h1 := (expSeries_summable' (𝕂 := ℂ) x).sum_add_tsum_nat_add R
  have h2 : exp x - tay R x = ∑' k : ℕ, (((k + R).factorial : ℂ))⁻¹ • x ^ (k + R) := by
    rw [congrFun (exp_eq_tsum ℂ) x, tay, ← h1, add_sub_cancel_left]
  have h3 : HasSum (fun k : ℕ => ‖x‖ ^ R / R.factorial * (‖x‖ ^ k / k.factorial))
      (‖x‖ ^ R / R.factorial * Real.exp ‖x‖) := by
    refine HasSum.mul_left _ ?_
    rw [Real.exp_eq_exp_ℝ, exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial ‖x‖).hasSum
  rw [h2]
  refine tsum_of_norm_bounded h3 fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  have h4 : ((R.factorial : ℝ) * k.factorial) ≤ (k + R).factorial := by
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k R)
    rw [mul_comm]; exact_mod_cast this
  have h5 : (0 : ℝ) < R.factorial * k.factorial := by positivity
  calc _ ≤ ‖x‖ ^ (k + R) / (R.factorial * k.factorial) := by gcongr; exact norm_pow_le _ _
    _ = _ := by rw [pow_add]; field_simp

omit [CompleteSpace A] in
lemma norm_tay_le (R : ℕ) (x : A) : ‖tay R x‖ ≤ Real.exp ‖x‖ := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun r _ => ?_)
    (Real.sum_le_exp_of_nonneg (norm_nonneg x) R))
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  exact norm_pow_le _ _

/-- `n` Taylor steps instead of one exponential. -/
lemma norm_exp_sub_tay_pow {n : ℕ} (hn : n ≠ 0) (R : ℕ) {y : A} {a : ℝ} (hy : ‖y‖ ≤ a) (ha : a ≤ n) :
    ‖tay R ((n : ℂ)⁻¹ • y) ^ n‖ ≤ Real.exp a ∧
      ‖exp y - tay R ((n : ℂ)⁻¹ • y) ^ n‖ ≤ n / R.factorial * Real.exp a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set x := (n : ℂ)⁻¹ • y with hx
  have hx1 : ‖x‖ ≤ a / n := by
    rw [hx, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]; gcongr
  have hx2 : ‖x‖ ≤ 1 := hx1.trans ((div_le_one hn0).mpr ha)
  have e1 : exp y = exp x ^ n := by
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [← exp_nsmul, hx, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  have e2 : Real.exp (a / n) ^ n = Real.exp a := by
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have h1 : ‖tay R x‖ ≤ Real.exp (a / n) := (norm_tay_le R x).trans (Real.exp_le_exp.mpr hx1)
  have h2 : ‖exp x‖ ≤ Real.exp (a / n) := (ModeWords.norm_exp_le' x).trans (Real.exp_le_exp.mpr hx1)
  refine ⟨(norm_pow_le _ _).trans (e2 ▸ by gcongr), ?_⟩
  rw [e1]
  refine (norm_pow_sub_pow_le h2 h1 n).trans ?_
  have h3 : ‖exp x - tay R x‖ ≤ 1 / R.factorial * Real.exp (a / n) := by
    refine (norm_exp_sub_tay R x).trans ?_
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hx2
  calc _ ≤ n * Real.exp (a / n) ^ (n - 1) * (1 / R.factorial * Real.exp (a / n)) := by gcongr
    _ = n / R.factorial * (Real.exp (a / n) ^ (n - 1) * Real.exp (a / n)) := by ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), e2]

end algebra

/-! ## Error of the evolution -/

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the stages `X e^{tG}`, latest first. -/
noncomputable def evo (l : List (Stage Ω ι)) (ω : Ω) : Matrix ι ι ℂ :=
  l.foldr (fun s Y => s.X ω * exp ((s.t ω : ℂ) • s.G ω) * Y) 1

/-- A stage with norms bounded by `g` and `x` that takes at most the time `T`. -/
def Stage.Le (s : Stage Ω ι) (g x T : ℝ) (ω : Ω) : Prop :=
  0 ≤ s.t ω ∧ s.t ω ≤ T ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x

variable [Nonempty ι] {g x T : ℝ}

lemma stage_step (hg : 0 ≤ g) {n : ℕ} (hn : n ≠ 0) (hT : g * T ≤ n) (R : ℕ) {s : Stage Ω ι} {ω : Ω}
    (hs : s.Le g x T ω) : ‖exp ((s.t ω : ℂ) • s.G ω)‖ ≤ Real.exp (g * s.t ω) ∧
      ‖tay R (((s.t ω : ℂ) / n) • s.G ω) ^ n‖ ≤ Real.exp (g * s.t ω) ∧
      ‖exp ((s.t ω : ℂ) • s.G ω) - tay R (((s.t ω : ℂ) / n) • s.G ω) ^ n‖ ≤
        n / R.factorial * Real.exp (g * s.t ω) := by
  obtain ⟨h0, h1, h2, -⟩ := hs
  have hy : ‖(s.t ω : ℂ) • s.G ω‖ ≤ g * s.t ω := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0, mul_comm]; gcongr
  have e : ((s.t ω : ℂ) / n) • s.G ω = (n : ℂ)⁻¹ • (s.t ω : ℂ) • s.G ω := by
    rw [smul_smul, div_eq_inv_mul]
  rw [e]
  exact ⟨(ModeWords.norm_exp_le' _).trans (Real.exp_le_exp.mpr hy),
    norm_exp_sub_tay_pow hn R hy ((by gcongr : g * s.t ω ≤ g * T).trans hT)⟩

/-- **Error of the evolution**, relative to the size `x^J e^{g ∑ t}` of the product. -/
theorem norm_evo_sub_le (hg : 0 ≤ g) (hx : 1 ≤ x) {n : ℕ} (hn : n ≠ 0) (hT : g * T ≤ n) (R : ℕ) (ω : Ω)
    (l : List (Stage Ω ι)) (hl : ∀ s ∈ l, s.Le g x T ω) :
    ‖evo l ω‖ ≤ x ^ l.length * Real.exp (g * (l.map fun s => s.t ω).sum) ∧
      ‖evoT n R l ω‖ ≤ x ^ l.length * Real.exp (g * (l.map fun s => s.t ω).sum) ∧
      ‖evo l ω - evoT n R l ω‖ ≤ l.length * (n / R.factorial) *
        (x ^ l.length * Real.exp (g * (l.map fun s => s.t ω).sum)) := by
  induction l with
  | nil => simp [evo, evoT]
  | cons s l ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun s' h => hl s' (List.mem_cons_of_mem _ h)
    have hs := hl s List.mem_cons_self
    obtain ⟨j1, j2, j3⟩ := stage_step hg hn hT R hs
    have hX := hs.2.2.2
    set E := Real.exp (g * s.t ω) with hE
    set y := x ^ l.length * Real.exp (g * (l.map fun s => s.t ω).sum) with hy
    set ε : ℝ := n / R.factorial with hε
    set A := exp ((s.t ω : ℂ) • s.G ω)
    set B := tay R (((s.t ω : ℂ) / n) • s.G ω) ^ n
    have hx0 : 0 ≤ x := by linarith
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hy0 : 0 ≤ y := by positivity
    have hε0 : 0 ≤ ε := by positivity
    have e1 : evo (s :: l) ω = s.X ω * A * evo l ω := rfl
    have e2 : evoT n R (s :: l) ω = s.X ω * B * evoT n R l ω := rfl
    have e3 : x ^ (s :: l).length * Real.exp (g * ((s :: l).map fun s => s.t ω).sum) = x * E * y := by
      rw [List.map_cons, List.sum_cons, List.length_cons, pow_succ, mul_add, Real.exp_add]; ring
    have m3 : ∀ {P Q Y : Matrix ι ι ℂ} {p q r : ℝ}, 0 ≤ p → 0 ≤ q → ‖P‖ ≤ p → ‖Q‖ ≤ q → ‖Y‖ ≤ r →
        ‖P * Q * Y‖ ≤ p * q * r := by
      intro P Q Y p q r hp hq h1 h2 h3
      refine (norm_mul_le _ _).trans ?_
      have := (norm_mul_le P Q).trans (mul_le_mul h1 h2 (norm_nonneg _) hp)
      exact mul_le_mul this h3 (norm_nonneg _) (by positivity)
    rw [e3, e1, e2]
    refine ⟨m3 hx0 hE0 hX j1 i1, m3 hx0 hE0 hX j2 i2, ?_⟩
    have e4 : s.X ω * A * evo l ω - s.X ω * B * evoT n R l ω =
        s.X ω * (A - B) * evo l ω + s.X ω * B * (evo l ω - evoT n R l ω) := by noncomm_ring
    rw [e4]
    calc _ ≤ x * (ε * E) * y + x * E * (l.length * ε * y) :=
          norm_add_le_of_le (m3 hx0 (by positivity) hX j3 i1) (m3 hx0 hE0 hX j2 i3)
      _ = _ := by rw [List.length_cons]; push_cast; ring

omit [Nonempty ι] in
/-- Matrix elements in the maximum norm of the vectors. -/
lemma norm_dot_mulVec_le (v w : ι → ℂ) (M : Matrix ι ι ℂ) :
    ‖v ⬝ᵥ (M *ᵥ w)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (‖v‖ * ‖w‖) * ‖M‖ := by
  have h1 : ∀ i, ‖v i * (M *ᵥ w) i‖ ≤ ‖v‖ * (Fintype.card ι * (‖M‖ * ‖w‖)) := by
    intro i
    rw [norm_mul]
    refine mul_le_mul (norm_le_pi_norm v i) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul])
    rw [norm_mul]
    exact mul_le_mul (norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm w j) (norm_nonneg _)
      (norm_nonneg _)
  refine (norm_sum_le_of_le _ fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## The cost -/

/-- Logarithm of the relevant sizes: dimension `N`, `J` stages, norms `g`, `x`, time `T`, size `V` of the
    vectors, error `δ`. The order of the Taylor polynomials is proportional to it. -/
noncomputable def order (N J : ℕ) (g T x V δ : ℝ) : ℝ :=
  2 * Real.log (N + 1) + Real.log V + J * (1 + Real.log x) + 2 * (g * T) + 2 + Real.log (1 / δ)

/-- The order suffices. -/
lemma order_spec {N J n R : ℕ} {V δ : ℝ} (hgT : 0 ≤ g * T) (hx : 1 ≤ x) (hV : 1 ≤ V) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hn : (n : ℝ) ≤ g * T + 2) (hR : 2 * order N J g T x V δ + 1 ≤ R) :
    0 ≤ order N J g T x V δ ∧
    (N : ℝ) ^ 2 * V * (J * (n / R.factorial) * (x ^ J * Real.exp (g * T))) ≤ δ := by
  set Λ := order N J g T x V δ with hΛ
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hx0 : 0 < x := by linarith
  have hV0 : 0 < V := by linarith
  have a1 : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have a2 : 0 ≤ Real.log V := Real.log_nonneg hV
  have a3 : 0 ≤ Real.log x := Real.log_nonneg hx
  have a4 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, order]; positivity
  refine ⟨hΛ0, ?_⟩
  have e1 : Real.exp Λ = (N + 1) ^ 2 * V * (Real.exp J * x ^ J) * Real.exp (g * T) *
      Real.exp (g * T + 2) * (1 / δ) := by
    have b1 : Real.exp (2 * Real.log (N + 1)) = ((N : ℝ) + 1) ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]; norm_num
    have b2 : Real.exp (J * Real.log x) = x ^ J := by
      rw [Real.exp_natCast_mul, Real.exp_log hx0]
    have b3 : Λ = 2 * Real.log (N + 1) + Real.log V + (J + J * Real.log x) + g * T + (g * T + 2) +
        Real.log (1 / δ) := by rw [hΛ, order]; ring
    rw [b3, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, b1, b2,
      Real.exp_log hV0, Real.exp_log (by positivity)]
  have h1 : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
  have h2 : (n : ℝ) ≤ Real.exp (g * T + 2) := by linarith [Real.add_one_le_exp (g * T + 2)]
  have h3 : Real.exp Λ ≤ R.factorial := by
    have c1 := two_pow_le_factorial R
    have c2 : 2 * Real.exp Λ ≤ 2 ^ R := by
      have d1 : (2 : ℝ) ^ R = Real.exp (Real.log 2 * R) := by
        rw [Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
      have d2 : 2 * Real.exp Λ = Real.exp (Real.log 2 + Λ) := by
        rw [Real.exp_add, Real.exp_log two_pos]
      rw [d1, d2]
      refine Real.exp_le_exp.mpr ?_
      have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
      nlinarith
    linarith
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have h4 : (N : ℝ) ^ 2 * V * (J * n * (x ^ J * Real.exp (g * T))) ≤ δ * Real.exp Λ := by
    rw [e1]
    calc _ ≤ ((N : ℝ) + 1) ^ 2 * V * (Real.exp J * Real.exp (g * T + 2) *
          (x ^ J * Real.exp (g * T))) := by gcongr; linarith
      _ = _ := by field_simp
  calc _ = (N : ℝ) ^ 2 * V * (J * n * (x ^ J * Real.exp (g * T))) / R.factorial := by ring
    _ ≤ δ * Real.exp Λ / R.factorial := by gcongr
    _ ≤ δ := by rw [div_le_iff₀ hf]; gcongr

/-- **Cost of the evolution.** Let the stages satisfy `‖G‖ ≤ g`, `‖X‖ ≤ x`, `∑ t ≤ T` for all instances.
    One program computes `v · (∏ X e^{tG}) w` up to `δ` for all instances from the entries of `v, w, G`,
    of `X` and the times. Its length is polynomial in the dimension `N`, the number `J` of stages, `g T`,
    `log x`, `log V` and `log (1/δ)`. -/
theorem evolution_cost (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ) {V δ : ℝ} (hg : 0 ≤ g)
    (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ T) (hv : ∀ ω, ‖v ω‖ * ‖w ω‖ ≤ V) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}) {z} k ∧
      (k : ℝ) ≤ 4 * (l.length + 1) * (g * T + 2) *
        (order (Fintype.card ι) l.length g T x V δ + 3) * (Fintype.card ι + 1) ^ 2 ∧
      ∀ ω, ‖z ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)‖ ≤ δ := by
  set N := Fintype.card ι with hN
  set J := l.length with hJ
  set Λ := order N J g T x V δ with hΛ
  have hgT : 0 ≤ g * T := mul_nonneg hg hT
  set n := ⌈g * T⌉₊ + 1 with hn
  set R := ⌈2 * Λ⌉₊ + 1 with hR
  have hn1 : g * T ≤ n := by rw [hn]; push_cast; linarith [Nat.le_ceil (g * T)]
  have hn2 : (n : ℝ) ≤ g * T + 2 := by rw [hn]; push_cast; linarith [Nat.ceil_lt_add_one hgT]
  have hR1 : 2 * Λ + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := order_spec (N := N) (J := J) hgT hx hV hδ hδ1 hn2 hR1
  have hR2 : (R : ℝ) ≤ 2 * Λ + 2 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by positivity)]
  set S := vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}
  refine ⟨fun ω => v ω ⬝ᵥ (evoT n R l ω *ᵥ w ω),
    J * ((n * (R + 2) + 1) * (2 * (N + 1) ^ 2)) + (2 * N + 1), ?_, ?_, fun ω => ?_⟩
  · refine (cost_evoT (S := S) n R (fun x hx => .inl (.inr hx)) l fun s hs x hx =>
      .inr ⟨s, hs, hx⟩).bind fun S' h1 h2 => cost_dot (fun x hx => h1 (.inl (.inl hx))) h2
  · push_cast
    have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have a1 : (n : ℝ) * (R + 2) + 1 ≤ (g * T + 2) * (2 * Λ + 5) := by
      calc (n : ℝ) * (R + 2) + 1 ≤ (g * T + 2) * (2 * Λ + 2 + 2) + 1 := by gcongr
        _ ≤ _ := by nlinarith
    have a2 : (2 * N + 1 : ℝ) ≤ (g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2) := by
      have : (1 : ℝ) ≤ (g * T + 2) * (2 * Λ + 5) := by nlinarith
      nlinarith [sq_nonneg (N : ℝ)]
    calc (J : ℝ) * ((n * (R + 2) + 1) * (2 * (N + 1) ^ 2)) + (2 * N + 1) ≤
          J * ((g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2)) +
            (g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2) := by gcongr
      _ = 4 * (J + 1) * (g * T + 2) * (Λ + 5 / 2) * (N + 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · have hle : ∀ s ∈ l, s.Le g x T ω := fun s hs => ⟨(hl ω s hs).1,
      (List.single_le_sum (fun a ha => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp ha; exact (hl ω s' hs').1) _
        (List.mem_map_of_mem hs)).trans (ht ω), (hl ω s hs).2⟩
    obtain ⟨-, -, h⟩ := norm_evo_sub_le hg hx (Nat.succ_ne_zero _) hn1 R ω l hle
    have e : v ω ⬝ᵥ (evoT n R l ω *ᵥ w ω) - v ω ⬝ᵥ (evo l ω *ᵥ w ω) =
        -(v ω ⬝ᵥ ((evo l ω - evoT n R l ω) *ᵥ w ω)) := by
      rw [sub_mulVec, dotProduct_sub]; ring
    rw [e, norm_neg]
    refine (norm_dot_mulVec_le _ _ _).trans (le_trans ?_ hmain)
    have hx0 : 0 < x := by linarith
    refine mul_le_mul (by gcongr; exact hv ω) (h.trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    exact ht ω

end ImpurityComplexity.Arith
