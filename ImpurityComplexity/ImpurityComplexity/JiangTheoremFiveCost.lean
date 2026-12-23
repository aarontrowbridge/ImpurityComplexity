import ImpurityComplexity.JiangCostFull
import ImpurityComplexity.JiangTheoremFive

/-!
# Operation count of Theorem 5 without an oracle (`JiangTheoremFiveCost`)

Closes the end-to-end arithmetic operation count for `theorem_five_jiang` (Theorem 5 without a
statics oracle), combining:
1. **`cost_ctqmc_approx`**: Approximate-value CT-QMC cost — propagates relative configuration-value
   error `η · Z_ref` (as produced by `cost_cfg`) through `muHat` and `zHat` in
   `2 M (T + 4) + 4 K + 7` operations.
2. **Dark Hamiltonian & dark insertions (`Hdark_eq_quad_add_const`, `vD_eq_op`, `vDVec_norm_le`)**:
   Shows via `bathMat_sgn` that `T.Hdark = quad T.hDark + cDark • 1` and every dark
   insertion `T.vD b` is a single pure `Free.Op.cr` or `Free.Op.an` of norm at most `1` (no
   creator/annihilator mixing).
3. **Bright/dark monomial expansion (`Uf_hmono_kron_sum`)**: Expands `T.Ufᴴ * hmono (D.majU u) S * T.Uf`
   into a sum of `2 ^ S.card` product operators `O₁ t ⊗ O₂ t` using `Uf_imp`, `Uf_bright`, and
   `Uf_dark`.
4. **Bright-sector cardinality bound (`card_cut_darkForm_le`) & Theorem 5 cost
   (`cost_theorem_five_jiang`)**: Bounds `|Cut τ Tc| ≤ exp (8 Tc + 3 (m + 4 m (nlev + 2) + 1))`
   independently of `L`, and combines `cost_cfg`, `cost_ctqmc_approx`, and
   `cost_theorem_five_computed` to bound the total operation count of `theorem_five_jiang`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC Free Arith DiscreteModel Majorana DepthModel BD Exchange
open scoped Matrix.Norms.L2Operator Kronecker

/-! ## Section 1: Approximate-value CT-QMC (`cost_ctqmc_approx`) -/

section ApproxCTQMC

variable {n : Type*} [Fintype n] [DecidableEq n] {R : ℕ}

private lemma abs_sgn_le_one (v : Fin R → ℝ) (r : ℕ) (a : Fin r → Fin R) :
    |CTQMC.sgn v r a| ≤ 1 := by
  unfold CTQMC.sgn
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
  have hle : ∀ s : Finset (Fin r), ∏ j ∈ s, |(SignType.sign (v (a j)) : ℝ)| ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have h1 : |(SignType.sign (v (a j)) : ℝ)| ≤ 1 := by
        cases SignType.sign (v (a j)) <;> norm_num
      have h0 : 0 ≤ |(SignType.sign (v (a j)) : ℝ)| := abs_nonneg _
      have hs0 : 0 ≤ ∏ k ∈ s, |(SignType.sign (v (a k)) : ℝ)| :=
        Finset.prod_nonneg fun k _ => abs_nonneg _
      nlinarith
  exact hle Finset.univ

private lemma abs_empMean_le_one [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Fin R → Matrix n n ℂ) (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ) {β : ℝ} (hβ : 0 < β)
    {O : Matrix n n ℂ} (hO1 : ‖O‖ ≤ 1) {Ω : Type*} (c : ℕ → Ω → Cfg R) {M : ℕ} (hM : 0 < M)
    (ω : Ω) (hsim : ∀ i < M, (c i ω).2.2 ∈ simplex (c i ω).1 β) :
    |empMean A U v β O c M ω| ≤ 1 := by
  have hZr : 0 < (heat A (β : ℂ)).trace.re := (partition_pos hA hβ.le).1
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  unfold empMean sampleMean
  rw [abs_div, abs_of_pos hM0, div_le_one hM0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range M, |sample A U v β O (c i ω)|
      ≤ ∑ _i ∈ Finset.range M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        simp only [sample, abs_div, abs_mul, abs_of_pos hZr]
        rw [div_le_one hZr]
        have hsgn := abs_sgn_le_one v (c i ω).1 (c i ω).2.1
        have htr : |(O * chain A (c i ω).1 (fun j => U ((c i ω).2.1 j)) β (c i ω).2.2).trace.re| ≤
            (heat A (β : ℂ)).trace.re :=
          (Complex.abs_re_le_norm _).trans (norm_trace_chain_le hA (fun j => hU _) hβ.le (hsim i hi') hO1)
        calc _ ≤ 1 * (heat A (β : ℂ)).trace.re :=
              mul_le_mul hsgn htr (abs_nonneg _) zero_le_one
          _ = (heat A (β : ℂ)).trace.re := one_mul _
    _ = M := by simp

/-- **Approximate-value CT-QMC cost.** On the good instances `ω` where `Ȳ > d / 2` (with
    `d = gap β v`), if sub-programs of cost `T` compute approximations `zO i, z1 i` to
    `cfgValue A U β O (c i ω)` and `cfgValue A U β 1 (c i ω)` within relative error `η · Z_ref`
    (`0 ≤ η ≤ d / 4`), then a branch-free program of cost `2 M (T + 4) + 4 K + 7` computes
    approximations `(μApprox, ZApprox)` to `(muHat, zHat)` with
    `‖μApprox ω - muHat ω‖ ≤ 12 η / d²` and
    `‖ZApprox ω - zHat ω‖ ≤ expPartial K (β W) · η · Z_ref`. -/
theorem cost_ctqmc_approx [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Fin R → Matrix n n ℂ) (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ) {β : ℝ} (hβ : 0 < β)
    {O : Matrix n n ℂ} (hO1 : ‖O‖ ≤ 1) (K : ℕ) {Ω : Type*} (c : ℕ → Ω → Cfg R) (M T : ℕ)
    {S : Set ({ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ)}
    (hw : ∀ i < M, (fun ω => ((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ)) ∈ S)
    (hx : (fun _ => ((β * totalWeight v : ℝ) : ℂ)) ∈ S)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ gap β v / 4)
    (hsim : ∀ i < M, ∀ ω : {ω // gap β v / 2 < empMean A U v β 1 c M ω},
      (c i ω.1).2.2 ∈ simplex (c i ω.1).1 β)
    (zO z1 : ℕ → {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ)
    (hO : ∀ i < M, Computes S {zO i} T)
    (h1 : ∀ i < M, Computes S {z1 i} T)
    (hO_err : ∀ i < M, ∀ ω, ‖zO i ω - cfgValue A U β O (c i ω.1)‖ ≤
      η * (heat A (β : ℂ)).trace.re)
    (h1_err : ∀ i < M, ∀ ω, ‖z1 i ω - cfgValue A U β 1 (c i ω.1)‖ ≤
      η * (heat A (β : ℂ)).trace.re) :
    ∃ (μApprox ZApprox : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ),
      Computes S {μApprox, ZApprox} (2 * M * (T + 4) + 4 * K + 7) ∧
      (∀ ω, ‖μApprox ω - (muHat A U v β O c M ω.1 : ℂ)‖ ≤ 12 * η / (gap β v) ^ 2) ∧
      (∀ ω, ‖ZApprox ω - (zHat A U v β K c M ω.1 : ℂ)‖ ≤
        expPartial K (β * totalWeight v) * η * (heat A (β : ℂ)).trace.re) := by
  have hZr : 0 < (heat A (β : ℂ)).trace.re := (partition_pos hA hβ.le).1
  have hd : 0 < gap β v := by unfold gap; positivity
  have hd1 : gap β v ≤ 1 := by
    unfold gap
    have hW : 0 ≤ totalWeight v := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hexp : Real.exp (-(2 * β * totalWeight v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hM : ∀ ω : {ω // gap β v / 2 < empMean A U v β 1 c M ω}, M ≠ 0 := by
    rintro ⟨ω, hω⟩ rfl
    simp only [empMean, sampleMean, Finset.range_zero, Finset.sum_empty, zero_div] at hω
    linarith
  set fO : ℕ → {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ := fun i ω =>
    ((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * zO i ω +
      star (((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * zO i ω)
  set f1 : ℕ → {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ := fun i ω =>
    ((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * z1 i ω +
      star (((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * z1 i ω)
  have hterm : ∀ (z : ℕ → {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ),
      (∀ i < M, Computes S {z i} T) →
      ∀ i ∈ Finset.range M,
        Computes S ({(fun ω => ((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * z i ω +
          star (((CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 : ℝ) : ℂ) * z i ω))} : Set _) (T + 3) := by
    intro z hz i hi
    have hi' := Finset.mem_range.mp hi
    exact (hz i hi').bind fun S₁ s1 g1 =>
      (cost_mul (s1 (hw i hi')) (sub_single.mp g1)).bind fun S₂ s2 g2 =>
      (Computes.op (Op.conj (sub_single.mp g2))).bind fun S₃ s3 g3 =>
      cost_add (s3 (sub_single.mp g2)) (sub_single.mp g3)
  -- Real values of the sums
  set SO_exact : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℝ :=
    fun ω => 2 * M * (heat A (β : ℂ)).trace.re * empMean A U v β O c M ω.1
  set S1_exact : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℝ :=
    fun ω => 2 * M * (heat A (β : ℂ)).trace.re * empMean A U v β 1 c M ω.1
  set SO_app : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℝ :=
    fun ω => ∑ i ∈ Finset.range M, 2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (zO i ω).re)
  set S1_app : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℝ :=
    fun ω => ∑ i ∈ Finset.range M, 2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (z1 i ω).re)
  have hsumO : ∀ ω, (∑ i ∈ Finset.range M, fO i ω) = (SO_app ω : ℂ) := fun ω => by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => ofReal_mul_add_star _ _
  have hsum1 : ∀ ω, (∑ i ∈ Finset.range M, f1 i ω) = (S1_app ω : ℂ) := fun ω => by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => ofReal_mul_add_star _ _
  have hSO_eq : ∀ ω, SO_exact ω = ∑ i ∈ Finset.range M,
      2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β O (c i ω.1)).re) := fun ω => by
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM ω)
    simp only [SO_exact, empMean, sampleMean, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sample, cfgValue]; field_simp [hZr.ne']
  have hS1_eq : ∀ ω, S1_exact ω = ∑ i ∈ Finset.range M,
      2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β 1 (c i ω.1)).re) := fun ω => by
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM ω)
    simp only [S1_exact, empMean, sampleMean, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sample, cfgValue]; field_simp [hZr.ne']
  have hdiffO : ∀ ω, |SO_app ω - SO_exact ω| ≤ 2 * M * η * (heat A (β : ℂ)).trace.re := fun ω => by
    rw [hSO_eq ω]
    simp only [SO_app, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range M, |2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (zO i ω).re) -
          2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β O (c i ω.1)).re)|
        ≤ ∑ _i ∈ Finset.range M, (2 * η * (heat A (β : ℂ)).trace.re) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          have hsub : 2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (zO i ω).re) -
              2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β O (c i ω.1)).re) =
              2 * CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (zO i ω - cfgValue A U β O (c i ω.1)).re := by
            simp [Complex.sub_re]; ring
          rw [hsub, abs_mul, abs_mul, abs_of_pos two_pos]
          have hsgn := abs_sgn_le_one v (c i ω.1).1 (c i ω.1).2.1
          have hre := (Complex.abs_re_le_norm (zO i ω - cfgValue A U β O (c i ω.1))).trans
            (hO_err i hi' ω)
          have h1 : 2 * |CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1| ≤ 2 := by linarith
          calc _ ≤ 2 * (η * (heat A (β : ℂ)).trace.re) :=
                mul_le_mul h1 hre (abs_nonneg _) (by norm_num)
            _ = 2 * η * (heat A (β : ℂ)).trace.re := by ring
      _ = 2 * M * η * (heat A (β : ℂ)).trace.re := by simp; ring
  have hdiff1 : ∀ ω, |S1_app ω - S1_exact ω| ≤ 2 * M * η * (heat A (β : ℂ)).trace.re := fun ω => by
    rw [hS1_eq ω]
    simp only [S1_app, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range M, |2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (z1 i ω).re) -
          2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β 1 (c i ω.1)).re)|
        ≤ ∑ _i ∈ Finset.range M, (2 * η * (heat A (β : ℂ)).trace.re) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          have hsub : 2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (z1 i ω).re) -
              2 * (CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (cfgValue A U β 1 (c i ω.1)).re) =
              2 * CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1 * (z1 i ω - cfgValue A U β 1 (c i ω.1)).re := by
            simp [Complex.sub_re]; ring
          rw [hsub, abs_mul, abs_mul, abs_of_pos two_pos]
          have hsgn := abs_sgn_le_one v (c i ω.1).1 (c i ω.1).2.1
          have hre := (Complex.abs_re_le_norm (z1 i ω - cfgValue A U β 1 (c i ω.1))).trans
            (h1_err i hi' ω)
          have h1 : 2 * |CTQMC.sgn v (c i ω.1).1 (c i ω.1).2.1| ≤ 2 := by linarith
          calc _ ≤ 2 * (η * (heat A (β : ℂ)).trace.re) :=
                mul_le_mul h1 hre (abs_nonneg _) (by norm_num)
            _ = 2 * η * (heat A (β : ℂ)).trace.re := by ring
      _ = 2 * M * η * (heat A (β : ℂ)).trace.re := by simp; ring
  have hS1_lower : ∀ ω, (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 < S1_app ω := fun ω => by
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hM ω))
    have hS1e : (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re < S1_exact ω := by
      have := ω.2
      simp only [S1_exact]
      nlinarith [mul_pos hM0 hZr]
    have hd1_le := (abs_le.mp (hdiff1 ω)).1
    have hη_le : 2 * (M : ℝ) * η * (heat A (β : ℂ)).trace.re ≤
        (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 := by
      nlinarith [mul_pos hM0 hZr]
    linarith
  have hne : ∀ ω, (∑ i ∈ Finset.range M, f1 i ω) ≠ 0 := fun ω => by
    rw [hsum1, Complex.ofReal_ne_zero]
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hM ω))
    have hpos : 0 < (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 := by positivity
    linarith [hS1_lower ω]
  set μApprox : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ :=
    fun ω => (∑ i ∈ Finset.range M, fO i ω) / (∑ i ∈ Finset.range M, f1 i ω)
  set ZApprox : {ω // gap β v / 2 < empMean A U v β 1 c M ω} → ℂ :=
    fun ω => ((expPartial K (β * totalWeight v) : ℝ) : ℂ) *
      ((∑ i ∈ Finset.range M, f1 i ω) * (((1 / (2 * M) : ℚ)) : ℂ))
  refine ⟨μApprox, ZApprox, ?_, ?_, ?_⟩
  · have hsO := cost_sum (Finset.range M) (hterm zO hO)
    have hs1 := cost_sum (Finset.range M) (hterm z1 h1)
    rw [Finset.card_range] at hsO hs1
    refine (hsO.bind fun S₁ s1 g1 => (hs1.mono s1 subset_rfl le_rfl).bind fun S₂ s2 g2 =>
      (Computes.op (Op.div (s2 (sub_single.mp g1)) (sub_single.mp g2) hne)).bind fun S₃ s3 g3 =>
      (cost_expPartial (s3 (s2 (s1 hx))) K).bind fun S₄ s4 g4 =>
      (cost_rat (S := S₄) (1 / (2 * M) : ℚ)).bind fun S₅ s5 g5 =>
      (cost_mul (s5 (s4 (s3 (sub_single.mp g2)))) (sub_single.mp g5)).bind fun S₆ s6 g6 =>
      (cost_mul (s6 (s5 (sub_single.mp g4))) (sub_single.mp g6)).union
        (Computes.of_subset (sub_single.mpr (s6 (s5 (s4 (sub_single.mp g3))))) 0)).mono
      subset_rfl (Set.insert_subset_iff.mpr ⟨.inr rfl, sub_single.mpr (.inl ?_)⟩)
      (le_of_eq (by ring))
    funext ω
    have hC : (∑ r ∈ Finset.range (K + 1), ((β * totalWeight v : ℝ) : ℂ) ^ r /
        (r.factorial : ℂ)) = ((expPartial K (β * totalWeight v) : ℝ) : ℂ) := by
      simp [expPartial]
    simp only [ZApprox, f1, hC]
  · intro ω
    have hMpos : 0 < M := Nat.pos_of_ne_zero (hM ω)
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
    have hY : 0 < empMean A U v β 1 c M ω.1 := by linarith [ω.2]
    have hS1e_pos : 0 < S1_exact ω := by simp only [S1_exact]; positivity
    have hS1a_pos : 0 < S1_app ω := by
      have : 0 < (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 := by positivity
      linarith [hS1_lower ω]
    have hmu : muHat A U v β O c M ω.1 = SO_exact ω / S1_exact ω := by
      unfold muHat
      rw [ite_eq_left ω.2]
      simp only [SO_exact, S1_exact]
      exact (mul_div_mul_left _ _ (by positivity)).symm
    have hμeq : μApprox ω = ((SO_app ω / S1_app ω : ℝ) : ℂ) := by
      simp only [μApprox, hsumO, hsum1, Complex.ofReal_div]
    rw [hμeq, hmu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hident : SO_app ω / S1_app ω - SO_exact ω / S1_exact ω =
        (SO_app ω - SO_exact ω) / S1_app ω -
          (SO_exact ω / S1_exact ω) * ((S1_app ω - S1_exact ω) / S1_app ω) := by
      field_simp [hS1a_pos.ne', hS1e_pos.ne']
      ring
    rw [hident]
    have hratio : |SO_exact ω / S1_exact ω| ≤ 2 / gap β v := by
      have hXle := abs_empMean_le_one hA U hU v hβ hO1 c hMpos ω.1 (fun i hi => hsim i hi ω)
      rw [← hmu, muHat, ite_eq_left ω.2, abs_div, abs_of_pos hY]
      calc |empMean A U v β O c M ω.1| / empMean A U v β 1 c M ω.1
          ≤ 1 / (gap β v / 2) := div_le_div₀ zero_le_one hXle (half_pos hd) ω.2.le
        _ = 2 / gap β v := by ring
    have ht1 : |(SO_app ω - SO_exact ω) / S1_app ω| ≤ 4 * η / gap β v := by
      rw [abs_div, abs_of_pos hS1a_pos]
      have hdenom := hS1_lower ω
      have hnum := hdiffO ω
      have hpos : 0 < (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 := by positivity
      calc |SO_app ω - SO_exact ω| / S1_app ω
          ≤ (2 * M * η * (heat A (β : ℂ)).trace.re) /
              ((M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2) :=
            div_le_div₀ (by positivity) hnum hpos hdenom.le
        _ = 4 * η / gap β v := by field_simp [hM0.ne', hZr.ne', hd.ne']; ring
    have ht2 : |(S1_app ω - S1_exact ω) / S1_app ω| ≤ 4 * η / gap β v := by
      rw [abs_div, abs_of_pos hS1a_pos]
      have hdenom := hS1_lower ω
      have hnum := hdiff1 ω
      have hpos : 0 < (M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2 := by positivity
      calc |S1_app ω - S1_exact ω| / S1_app ω
          ≤ (2 * M * η * (heat A (β : ℂ)).trace.re) /
              ((M : ℝ) * gap β v * (heat A (β : ℂ)).trace.re / 2) :=
            div_le_div₀ (by positivity) hnum hpos hdenom.le
        _ = 4 * η / gap β v := by field_simp [hM0.ne', hZr.ne', hd.ne']; ring
    have htri : |(SO_app ω - SO_exact ω) / S1_app ω -
        (SO_exact ω / S1_exact ω) * ((S1_app ω - S1_exact ω) / S1_app ω)| ≤
        |(SO_app ω - SO_exact ω) / S1_app ω| +
          |SO_exact ω / S1_exact ω| * |(S1_app ω - S1_exact ω) / S1_app ω| := by
      rw [← abs_mul]; exact abs_sub _ _
    have hprod : |SO_exact ω / S1_exact ω| * |(S1_app ω - S1_exact ω) / S1_app ω| ≤
        (2 / gap β v) * (4 * η / gap β v) :=
      mul_le_mul hratio ht2 (abs_nonneg _) (by positivity)
    have h1le : 4 * η / gap β v ≤ 4 * η / (gap β v) ^ 2 := by
      rw [div_le_div_iff₀ hd (sq_pos_of_pos hd)]
      have hsq : (gap β v) ^ 2 ≤ gap β v := by nlinarith
      nlinarith
    calc _ ≤ 4 * η / gap β v + (2 / gap β v) * (4 * η / gap β v) := by linarith
      _ ≤ 4 * η / (gap β v) ^ 2 + 8 * η / (gap β v) ^ 2 := by
        have : (2 / gap β v) * (4 * η / gap β v) = 8 * η / (gap β v) ^ 2 := by ring
        linarith
      _ = 12 * η / (gap β v) ^ 2 := by ring
  · intro ω
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hM ω))
    have hW : 0 ≤ totalWeight v := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hexp0 : 0 ≤ expPartial K (β * totalWeight v) := by
      unfold expPartial
      exact Finset.sum_nonneg fun r _ => div_nonneg (pow_nonneg (by positivity) r) (by positivity)
    have hq : (((1 / (2 * M) : ℚ)) : ℂ) = ((1 / (2 * M) : ℝ) : ℂ) := by simp
    have hZa : ZApprox ω = ((expPartial K (β * totalWeight v) * (S1_app ω / (2 * M)) : ℝ) : ℂ) := by
      simp only [ZApprox, hsum1, hq, ← Complex.ofReal_mul]
      congr 1; ring
    have hZe : zHat A U v β K c M ω.1 =
        expPartial K (β * totalWeight v) * (S1_exact ω / (2 * M)) := by
      simp only [zHat, S1_exact]
      field_simp [hM0.ne']
    rw [hZa, hZe, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg hexp0, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
    calc expPartial K (β * totalWeight v) * (|S1_app ω - S1_exact ω| / (2 * M))
        ≤ expPartial K (β * totalWeight v) *
            (2 * M * η * (heat A (β : ℂ)).trace.re / (2 * M)) := by
          gcongr; exact hdiff1 ω
      _ = expPartial K (β * totalWeight v) * η * (heat A (β : ℂ)).trace.re := by
          field_simp [hM0.ne']

end ApproxCTQMC

/-! ## Section 2: Dark Hamiltonian & Dark Insertions as Standard `quad` / `Free.Op` -/

namespace DarkForm

section DarkStandard

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)

/-- The single-particle Hermitian matrix of the dark bath in the standard `quad` basis. -/
noncomputable def hDark : Matrix (Fin (L - T.a)) (Fin (L - T.a)) ℂ :=
  of fun j k =>
    if T.sd j then
      if T.sd k then bathMat D T.K.u (T.dk j) (T.dk k) else 0
    else
      if T.sd k then 0 else -bathMat D T.K.u (T.dk k) (T.dk j)

/-- The constant energy shift from particle-hole transforming negative-sign dark modes. -/
noncomputable def cDark : ℝ :=
  ∑ j : Fin (L - T.a), if T.sd j then 0 else (bathMat D T.K.u (T.dk j) (T.dk j)).re

lemma hDark_herm : T.hDark.IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, hDark, of_apply]
  by_cases hj : T.sd j <;> by_cases hk : T.sd k <;> simp [hj, hk, bathMat_star]

lemma bathMat_diag_real (k : Fin L) :
    ((bathMat D T.K.u k k).re : ℂ) = bathMat D T.K.u k k := by
  have h := @bathMat_star m L D T.K.u k k
  exact Complex.conj_eq_iff_re.mp h

/-- **Standard quadratic form of `T.Hdark`**: `T.Hdark = quad T.hDark + cDark • 1`. -/
theorem Hdark_eq_quad_add_const :
    T.Hdark = quad T.hDark + (T.cDark : ℂ) • (1 : Fock (L - T.a)) := by
  unfold DarkForm.Hdark quad
  have hterm : ∀ j k : Fin (L - T.a),
      bathMat D T.K.u (T.dk j) (T.dk k) • ((T.xd j)ᴴ * T.xd k) =
        (if T.sd j = true ∧ T.sd k = true then
          bathMat D T.K.u (T.dk j) (T.dk k) • ((jw j)ᴴ * jw k) else 0) +
        (if T.sd j = false ∧ T.sd k = false then
          bathMat D T.K.u (T.dk j) (T.dk k) • (jw j * (jw k)ᴴ) else 0) := by
    intro j k
    by_cases hj : T.sd j <;> by_cases hk : T.sd k
    · simp [hj, hk, DarkForm.xd]
    · have h0 : bathMat D T.K.u (T.dk j) (T.dk k) = 0 :=
        T.K.bathMat_sgn (by simp [DarkForm.sd] at hj hk; rw [hj, hk]; decide)
      simp [hj, hk, h0]
    · have h0 : bathMat D T.K.u (T.dk j) (T.dk k) = 0 :=
        T.K.bathMat_sgn (by simp [DarkForm.sd] at hj hk; rw [hj, hk]; decide)
      simp [hj, hk, h0]
    · simp [hj, hk, DarkForm.xd]
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Split second sum via CAR: jw j * (jw k)ᴴ = δ_{jk} - (jw k)ᴴ * jw j
  have hcar : ∀ j k : Fin (L - T.a),
      (jw j : Fock (L - T.a)) * (jw k)ᴴ = (if k = j then 1 else 0) - (jw k)ᴴ * jw j := by
    intro j k
    have h := jw_car k j
    exact eq_sub_of_add_eq' h
  have hsec : ∑ j : Fin (L - T.a), ∑ k : Fin (L - T.a),
      (if T.sd j = false ∧ T.sd k = false then
        bathMat D T.K.u (T.dk j) (T.dk k) • ((jw j : Fock (L - T.a)) * (jw k)ᴴ) else 0) =
      (T.cDark : ℂ) • (1 : Fock (L - T.a)) +
      ∑ j : Fin (L - T.a), ∑ k : Fin (L - T.a),
        (if T.sd j = false ∧ T.sd k = false then
          (-bathMat D T.K.u (T.dk k) (T.dk j)) • ((jw j : Fock (L - T.a))ᴴ * jw k) else 0) := by
    have h1 : ∀ j k : Fin (L - T.a),
        (if T.sd j = false ∧ T.sd k = false then
          bathMat D T.K.u (T.dk j) (T.dk k) • ((jw j : Fock (L - T.a)) * (jw k)ᴴ) else 0) =
        (if T.sd j = false ∧ k = j then
          bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) else 0) +
        (if T.sd j = false ∧ T.sd k = false then
          (-bathMat D T.K.u (T.dk j) (T.dk k)) • ((jw k : Fock (L - T.a))ᴴ * jw j) else 0) := by
      intro j k
      rw [hcar j k, smul_sub, neg_smul]
      by_cases hj : T.sd j = false <;> by_cases hk : T.sd k = false <;> by_cases hkj : k = j
      · subst hkj; simp [hj, sub_eq_add_neg]
      · simp [hj, hk, hkj, sub_eq_add_neg]
      · subst hkj; exact absurd hj hk
      · simp [hj, hk, hkj]
      · subst hkj; simp [hj]
      · simp [hj, hk, hkj]
      · subst hkj; simp [hj]
      · simp [hj, hk, hkj]
    simp_rw [h1]
    have hsplit : ∀ j : Fin (L - T.a),
        ∑ k : Fin (L - T.a),
          ((if T.sd j = false ∧ k = j then
            bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) else 0) +
          (if T.sd j = false ∧ T.sd k = false then
            (-bathMat D T.K.u (T.dk j) (T.dk k)) • ((jw k : Fock (L - T.a))ᴴ * jw j) else 0)) =
        (∑ k : Fin (L - T.a), if T.sd j = false ∧ k = j then
            bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) else 0) +
        (∑ k : Fin (L - T.a), if T.sd j = false ∧ T.sd k = false then
            (-bathMat D T.K.u (T.dk j) (T.dk k)) • ((jw k : Fock (L - T.a))ᴴ * jw j) else 0) :=
      fun j => Finset.sum_add_distrib
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [DarkForm.cDark, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases T.sd j
      · have hL : (∑ k : Fin (L - T.a), if false = false ∧ k = j then
            bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) else 0) =
            bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hL]
        simp only [Bool.false_eq_true, ↓reduceIte, bathMat_diag_real]
      · have hL : (∑ k : Fin (L - T.a), if true = false ∧ k = j then
            bathMat D T.K.u (T.dk j) (T.dk j) • (1 : Fock (L - T.a)) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp
        rw [hL]
        simp only [↓reduceIte, Complex.ofReal_zero, zero_smul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      cases T.sd j <;> cases T.sd k <;> simp
  rw [hsec]
  have hquad : ∑ j : Fin (L - T.a), ∑ k : Fin (L - T.a),
      T.hDark j k • ((jw j : Fock (L - T.a))ᴴ * jw k) =
      (∑ j : Fin (L - T.a), ∑ k : Fin (L - T.a),
        if T.sd j = true ∧ T.sd k = true then
          bathMat D T.K.u (T.dk j) (T.dk k) • ((jw j : Fock (L - T.a))ᴴ * jw k) else 0) +
      (∑ j : Fin (L - T.a), ∑ k : Fin (L - T.a),
        if T.sd j = false ∧ T.sd k = false then
          (-bathMat D T.K.u (T.dk k) (T.dk j)) • ((jw j : Fock (L - T.a))ᴴ * jw k) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    set M : Fock (L - T.a) := (jw j : Fock (L - T.a))ᴴ * jw k
    have hjk : T.hDark j k = if T.sd j then if T.sd k then bathMat D T.K.u (T.dk j) (T.dk k) else 0
        else if T.sd k then 0 else -bathMat D T.K.u (T.dk k) (T.dk j) := rfl
    rw [hjk]
    cases T.sd j <;> cases T.sd k <;> simp
  rw [hquad]
  abel

/-- Whether the dark insertion `T.vD b` is a creator (`true`) or an annihilator (`false`). -/
noncomputable def vDIsCr (b : Fin (T.a * 2)) : Bool :=
  if (T.ix b).2 = 0 then !T.sb (T.ix b).1 else T.sb (T.ix b).1

/-- The normalized single-particle vector of the dark insertion `T.vD b`. -/
noncomputable def vDVec (b : Fin (T.a * 2)) : Fin (L - T.a) → ℂ := fun k =>
  if (T.ix b).2 = 0 then
    ((T.rb (T.ix b).1 : ℂ))⁻¹ * bathMat D T.K.u (T.br (T.ix b).1) (T.dk k)
  else
    ((T.rb (T.ix b).1 : ℂ))⁻¹ * star (bathMat D T.K.u (T.br (T.ix b).1) (T.dk k))

/-- **Every dark insertion `T.vD b` is a single pure `Free.Op.cr` or `Free.Op.an`**
    (because `bathMat_sgn` forbids coupling between opposite sign classes). -/
theorem vD_eq_op (b : Fin (T.a * 2)) :
    T.vD b = if T.vDIsCr b then (Free.Op.cr (T.vDVec b)).mat else (Free.Op.an (T.vDVec b)).mat := by
  have hBd_true : T.sb (T.ix b).1 = true →
      T.Bd (T.ix b).1 = Free.an (fun k => bathMat D T.K.u (T.br (T.ix b).1) (T.dk k)) := fun hsb => by
    unfold DarkForm.Bd Free.an
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hsd : T.sd k
    · simp [DarkForm.xd, hsd]
    · have h0 : bathMat D T.K.u (T.br (T.ix b).1) (T.dk k) = 0 :=
        T.K.bathMat_sgn (by simp [DarkForm.sb, DarkForm.sd] at hsb hsd; rw [hsb, hsd]; decide)
      simp [h0]
  have hBd_false : T.sb (T.ix b).1 = false →
      T.Bd (T.ix b).1 = Free.cr (fun k => bathMat D T.K.u (T.br (T.ix b).1) (T.dk k)) := fun hsb => by
    unfold DarkForm.Bd Free.cr
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hsd : T.sd k
    · have h0 : bathMat D T.K.u (T.br (T.ix b).1) (T.dk k) = 0 :=
        T.K.bathMat_sgn (by simp [DarkForm.sb, DarkForm.sd] at hsb hsd; rw [hsb, hsd]; decide)
      simp [h0]
    · simp [DarkForm.xd, hsd]
  by_cases hs : (T.ix b).2 = 0
  · by_cases hsb : T.sb (T.ix b).1
    · simp only [DarkForm.vD, DarkForm.vDIsCr, DarkForm.vDVec, hs, ↓reduceIte, hsb, Bool.not_true,
        Bool.false_eq_true, Free.Op.mat, Free.an, hBd_true hsb, Finset.smul_sum, smul_smul]
    · simp only [DarkForm.vD, DarkForm.vDIsCr, DarkForm.vDVec, hs, ↓reduceIte, hsb, Bool.not_false,
        Free.Op.mat, Free.cr, hBd_false (Bool.eq_false_iff.mpr hsb), Finset.smul_sum, smul_smul]
  · by_cases hsb : T.sb (T.ix b).1
    · simp only [DarkForm.vD, DarkForm.vDIsCr, DarkForm.vDVec, hs, ↓reduceIte, hsb,
        Free.Op.mat, Free.cr, hBd_true hsb, Free.an, conjTranspose_sum, conjTranspose_smul,
        Finset.smul_sum, smul_smul]
    · simp only [DarkForm.vD, DarkForm.vDIsCr, DarkForm.vDVec, hs, ↓reduceIte, hsb,
        Bool.false_eq_true, Free.Op.mat, Free.an, hBd_false (Bool.eq_false_iff.mpr hsb), Free.cr,
        conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose, Finset.smul_sum,
        smul_smul]

/-- **Normalization of the dark insertion vectors**: `∑_k ‖vDVec b k‖² ≤ 1`. -/
theorem vDVec_norm_le (b : Fin (T.a * 2)) : ∑ k, ‖T.vDVec b k‖ ^ 2 ≤ 1 := by
  set j := (T.ix b).1
  by_cases hr : T.rb j = 0
  · have h0 : ∑ k, ‖bathMat D T.K.u (T.br j) (T.dk k)‖ ^ 2 = 0 := by
      rw [DarkForm.rb, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hr; exact hr
    have hterm : ∀ k, ‖T.vDVec b k‖ ^ 2 = 0 := fun k => by
      have hk : bathMat D T.K.u (T.br j) (T.dk k) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 k (Finset.mem_univ _)
        simpa using this
      simp [DarkForm.vDVec, j, hk]
    simp [hterm]
  · have hrb_pos : 0 < T.rb j := lt_of_le_of_ne (T.rb_nonneg j) (Ne.symm hr)
    have hsq : ∑ k, ‖bathMat D T.K.u (T.br j) (T.dk k)‖ ^ 2 = (T.rb j) ^ 2 := by
      rw [DarkForm.rb, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hterm : ∀ k, ‖T.vDVec b k‖ ^ 2 =
        (T.rb j)⁻¹ ^ 2 * ‖bathMat D T.K.u (T.br j) (T.dk k)‖ ^ 2 := fun k => by
      unfold DarkForm.vDVec
      split_ifs <;> simp [j, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrb_pos.le,
        mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, hsq]
    have : (T.rb j)⁻¹ ^ 2 * (T.rb j) ^ 2 = 1 := by field_simp [hrb_pos.ne']
    linarith

end DarkStandard

/-! ## Section 3: Bright/Dark Monomial Expansion (`Uf_hmono_kron_sum`) -/

section MonomialExpansion

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)

private lemma Uf_conj_mode_split (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (q : (Fin m ⊕ Fin L) × Fin 2) :
    ∃ (B : Op m T.a) (Dk : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ),
      T.Ufᴴ * D.majU u q * T.Uf = B ⊗ₖ 1 + pb m T.a ⊗ₖ Dk := by
  -- Helper: conjugating a single bath annihilation operator `D.ann x` splits into `B ⊗ 1 + pb ⊗ Dk`.
  have hann : ∀ x : EuclideanSpace ℂ (Fin L),
      ∃ (B : Op m T.a) (Dk : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ),
        T.Ufᴴ * D.ann x * T.Uf = B ⊗ₖ 1 + pb m T.a ⊗ₖ Dk := fun x => by
    have hx : x = ∑ k : Fin L, @inner ℂ _ _ (T.K.u k) x • T.K.u k := (T.K.u.sum_repr' x).symm
    have hann_sum : D.ann x = ∑ k : Fin L, @inner ℂ _ _ (T.K.u k) x • D.ann (T.K.u k) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul D.ann _ _
    have hconj : T.Ufᴴ * D.ann x * T.Uf =
        ∑ k : Fin L, @inner ℂ _ _ (T.K.u k) x • (T.Ufᴴ * D.ann (T.K.u k) * T.Uf) := by
      rw [hann_sum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, BD.sum_lohi T.le]
    have hbr : ∀ j : Fin T.a, T.Ufᴴ * D.ann (T.K.u (T.br j)) * T.Uf = T.cb j ⊗ₖ 1 := fun j => by
      rw [← T.Uf_bright j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul,
        Matrix.mul_assoc, T.Uf_left, Matrix.mul_one]
    have hdk : ∀ j : Fin (L - T.a), T.Ufᴴ * D.ann (T.K.u (T.dk j)) * T.Uf =
        pb m T.a ⊗ₖ T.xd j := fun j => by
      rw [← T.Uf_dark j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul,
        Matrix.mul_assoc, T.Uf_left, Matrix.mul_one]
    refine ⟨∑ j : Fin T.a, @inner ℂ _ _ (T.K.u (T.br j)) x • T.cb j,
      ∑ j : Fin (L - T.a), @inner ℂ _ _ (T.K.u (T.dk j)) x • T.xd j, ?_⟩
    simp_rw [hbr, hdk]
    have hkron_sum : ∀ (s : Finset (Fin (L - T.a)))
        (f : Fin (L - T.a) → Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ),
        (pb m T.a) ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (pb m T.a) ⊗ₖ f i := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, kronecker_add, ih, Finset.sum_insert ha]
    rw [BD.sum_kron, hkron_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · rw [smul_kronecker]
    · rw [kronecker_smul]
  rcases q with ⟨α | p, s⟩
  · -- Impurity mode: purely bright (`B ⊗ 1 + pb ⊗ 0`)
    have hd : T.Ufᴴ * (d α : Op m L) * T.Uf = (d α : Op m T.a) ⊗ₖ 1 := by
      have hi : T.Uf * ((d α : Op m T.a) ⊗ₖ 1) * T.Ufᴴ = (d α : Op m L) := T.Uf_imp (jw α)
      rw [← hi]
      have h1 : T.Ufᴴ * (T.Uf * ((d α : Op m T.a) ⊗ₖ 1) * T.Ufᴴ) * T.Uf =
          (T.Ufᴴ * T.Uf) * ((d α : Op m T.a) ⊗ₖ 1) * (T.Ufᴴ * T.Uf) := by
        simp only [Matrix.mul_assoc]
      rw [h1, T.Uf_left, Matrix.one_mul, Matrix.mul_one]
    have hdH : T.Ufᴴ * (d α : Op m L)ᴴ * T.Uf = (d α : Op m T.a)ᴴ ⊗ₖ 1 := by
      have h := congrArg conjTranspose hd
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_kronecker, conjTranspose_one] at h
      rwa [← Matrix.mul_assoc] at h
    fin_cases s
    · refine ⟨(d α : Op m T.a) + (d α)ᴴ, 0, ?_⟩
      change T.Ufᴴ * ((d α : Op m L) + (d α)ᴴ) * T.Uf = _
      rw [Matrix.mul_add, Matrix.add_mul, hd, hdH, kronecker_zero, add_zero, add_kronecker]
    · refine ⟨Complex.I • ((d α : Op m T.a)ᴴ - d α), 0, ?_⟩
      change T.Ufᴴ * (Complex.I • ((d α : Op m L)ᴴ - d α)) * T.Uf = _
      have hsub : ((d α : Op m T.a)ᴴ - d α) ⊗ₖ (1 : Fock (L - T.a)) =
          (d α : Op m T.a)ᴴ ⊗ₖ 1 - (d α : Op m T.a) ⊗ₖ 1 := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hd, hdH,
        kronecker_zero, add_zero, smul_kronecker, hsub]
  · -- Bath mode: `B ⊗ 1 + pb ⊗ Dk`
    obtain ⟨B, Dk, hB⟩ := hann (u p)
    have hBH : T.Ufᴴ * (D.ann (u p))ᴴ * T.Uf = Bᴴ ⊗ₖ 1 + pb m T.a ⊗ₖ Dkᴴ := by
      have h := congrArg conjTranspose hB
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_add, conjTranspose_kronecker, conjTranspose_one, BD.pb_conj] at h
      rwa [← Matrix.mul_assoc] at h
    fin_cases s
    · refine ⟨B + Bᴴ, Dk + Dkᴴ, ?_⟩
      change T.Ufᴴ * (D.ann (u p) + (D.ann (u p))ᴴ) * T.Uf = _
      rw [Matrix.mul_add, Matrix.add_mul, hB, hBH, add_kronecker, kronecker_add]
      abel
    · refine ⟨Complex.I • (Bᴴ - B), Complex.I • (Dkᴴ - Dk), ?_⟩
      change T.Ufᴴ * (Complex.I • ((D.ann (u p))ᴴ - D.ann (u p))) * T.Uf = _
      have hsub1 : (Bᴴ - B) ⊗ₖ (1 : Fock (L - T.a)) = Bᴴ ⊗ₖ 1 - B ⊗ₖ 1 := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
      have hsub2 : pb m T.a ⊗ₖ (Dkᴴ - Dk) = pb m T.a ⊗ₖ Dkᴴ - pb m T.a ⊗ₖ Dk := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hB, hBH,
        smul_kronecker, kronecker_smul, hsub1, hsub2, smul_sub, smul_sub, smul_sub,
        smul_add, smul_add]
      abel

/-- **Bright/dark monomial expansion**: for any orthonormal bath basis `u` and any Majorana
    monomial `S`, `T.Ufᴴ * hmono (D.majU u) S * T.Uf` is a sum of at most `2 ^ S.card` tensor
    product operators `O₁ t ⊗ₖ O₂ t`. -/
theorem Uf_hmono_kron_sum (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    ∃ (O₁ : Fin (2 ^ S.card) → Op m T.a)
      (O₂ : Fin (2 ^ S.card) → Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ),
      T.Ufᴴ * hmono (D.majU u) S * T.Uf = ∑ t : Fin (2 ^ S.card), O₁ t ⊗ₖ O₂ t := by
  -- Prove for any list `l` of Majorana indices first, then apply to `S.sort`.
  have hlist : ∀ (l : List ((Fin m ⊕ Fin L) × Fin 2)),
      ∃ (O₁ : Fin (2 ^ l.length) → Op m T.a)
        (O₂ : Fin (2 ^ l.length) → Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ),
        T.Ufᴴ * (l.map (D.majU u)).prod * T.Uf = ∑ t : Fin (2 ^ l.length), O₁ t ⊗ₖ O₂ t := by
    intro l
    induction l with
    | nil =>
      refine ⟨fun _ => 1, fun _ => 1, ?_⟩
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one, T.Uf_left, List.length_nil]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_smul, one_kronecker_one]
    | cons q l ih =>
      obtain ⟨B, Dk, hq⟩ := T.Uf_conj_mode_split u q
      obtain ⟨P₁, P₂, hl⟩ := ih
      have hprod : T.Ufᴴ * ((q :: l).map (D.majU u)).prod * T.Uf =
          (T.Ufᴴ * D.majU u q * T.Uf) * (T.Ufᴴ * (l.map (D.majU u)).prod * T.Uf) := by
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
        have : T.Uf * (T.Ufᴴ * ((List.map (D.majU u) l).prod * T.Uf)) =
            (List.map (D.majU u) l).prod * T.Uf := by
          rw [← Matrix.mul_assoc, T.Uf_right, Matrix.one_mul]
        rw [this]
      rw [hprod, hq, hl, Matrix.add_mul, Finset.mul_sum, Finset.mul_sum]
      simp_rw [← mul_kronecker_mul, Matrix.one_mul]
      let e : Fin 2 × Fin (2 ^ l.length) ≃ Fin (2 ^ (q :: l).length) :=
        finProdFinEquiv.trans (finCongr (by simp [pow_succ, mul_comm]))
      refine ⟨fun t => if (e.symm t).1 = 0 then B * P₁ (e.symm t).2 else pb m T.a * P₁ (e.symm t).2,
        fun t => if (e.symm t).1 = 0 then P₂ (e.symm t).2 else Dk * P₂ (e.symm t).2, ?_⟩
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, e]
  obtain ⟨P₁, P₂, hP⟩ := hlist (ord S)
  have hlen : (ord S).length = S.card := by
    have hnd : (ord S).Nodup := (Finset.nodup_toList Finset.univ).filter _
    have htf : (ord S).toFinset = S := by
      ext x; simp [ord]
    rw [← List.toFinset_card_of_nodup hnd, htf]
  let e : Fin (2 ^ S.card) ≃ Fin (2 ^ (ord S).length) := finCongr (by rw [hlen])
  refine ⟨fun t => hph S • P₁ (e t), fun t => P₂ (e t), ?_⟩
  rw [hmono, Matrix.mul_smul, Matrix.smul_mul, mono, lprod, hP, Finset.smul_sum, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun t _ => (smul_kronecker _ _ _).symm

end MonomialExpansion

/-! ## Section 4: Bright-Sector Cardinality Bound & Full Theorem 5 Cost -/

section TheoremFiveCost

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
  (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
  (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

include hω hJ in
/-- **Depth-shell cardinality bound for `T.K.Res`**: at every depth `d`, at most
    `2 m (nlev ω J + 2)` residual bath modes have depth `d`. -/
lemma card_res_depth_le (d : ℕ) :
    (Finset.univ.filter fun i : T.K.Res => T.K.depth i = d).card ≤ 2 * m * (nlev ω J + 2) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : (Finset.univ.filter fun i : T.K.Res => T.K.depth i = 0) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      have := i.2; omega
    rw [hempty, Finset.card_empty]; positivity
  · set s := Finset.univ.filter fun k : Fin L => T.K.dep k = some d
    have h1 : (Finset.univ.filter fun i : T.K.Res => T.K.depth i = d).card ≤ s.card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun i hi => ?_)
        (fun i _ j _ h => Subtype.ext h)
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi
      simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      unfold KrylovForm.depth at hi
      cases h : T.K.dep i.1 with
      | none => rw [h] at hi; simp only [Option.getD_none] at hi; exact absurd hi.symm hd
      | some d' => rw [h] at hi; simp only [Option.getD_some] at hi; rw [hi]
    set Bs : Finset (Bool × Option ℕ) :=
      Finset.univ ×ˢ insert none ((Finset.range (nlev ω J + 1)).image some)
    have hBs : Bs.card ≤ 2 * (nlev ω J + 2) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      refine Nat.mul_le_mul_left 2 ((Finset.card_insert_le _ _).trans ?_)
      have := Finset.card_image_le (s := Finset.range (nlev ω J + 1)) (f := some)
      rw [Finset.card_range] at this; omega
    have hmem : ∀ k ∈ s, T.K.band k ∈ Bs := fun k _ => by
      simp only [Bs, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Finset.mem_range]
      cases h : (T.K.band k).2 with
      | none => exact Or.inl rfl
      | some ℓ => exact Or.inr ⟨ℓ, Nat.lt_succ_of_le (T.K.level_le_nlev hω hJ h), rfl⟩
    have h2 : s.card ≤ Bs.card * m := by
      rw [Finset.card_eq_sum_card_fiberwise hmem]
      refine (Finset.sum_le_sum fun b _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
      refine (Finset.card_le_card fun k hk => ?_).trans (T.K.shell_card b d)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.2, hk.1⟩
    calc (Finset.univ.filter fun i : T.K.Res => T.K.depth i = d).card
        ≤ s.card := h1
      _ ≤ Bs.card * m := h2
      _ ≤ 2 * (nlev ω J + 2) * m := Nat.mul_le_mul_right m hBs
      _ = 2 * m * (nlev ω J + 2) := by ring

/-- **Bright-sector cardinality bound (`|Cut τ Tc| ≤ exp (8 Tc + 3 χ)`)**, independent of the
    number of dark modes `L - T.a`, with `χ = m + 4 m (nlev ω J + 2) + 1`. -/
theorem card_cut_darkForm_le {β τ δc Θ Tc : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hδc0 : 0 < δc) (hδc1 : δc < 1) (hΘ : (Fintype.card T.K.Res : ℝ) ^ 2 * J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hJ0 hJ hH hpar).κ) *
        (1 + 4 * (T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β *
          Real.exp ((T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β) /
            (Real.exp 1 * β * ω))) ≤ Tc)
    (hn : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1) :
    (Fintype.card ((T.split hω hJ0 hJ hH hpar).Cut τ Tc) : ℝ) ≤
      Real.exp (8 * Tc + 3 * (m + 4 * m * (nlev ω J + 2) + 1)) ∧
    Nonempty ((T.split hω hJ0 hJ hH hpar).Cut τ Tc) := by
  set χ : ℝ := (m : ℝ) + 4 * m * ((nlev ω J : ℝ) + 2) + 1
  have hχ : 1 ≤ χ := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ nlev ω J := Nat.cast_nonneg _
    simp only [χ]; nlinarith
  have hshell : (T.shell.card : ℝ) ≤ 2 * m * ((nlev ω J : ℝ) + 2) := by
    exact_mod_cast T.card_shell hω hJ
  have hres : ∀ d : ℕ, ((Finset.univ.filter fun i : T.K.Res => T.K.depth i = d).card : ℝ) ≤
      2 * m * ((nlev ω J : ℝ) + 2) := fun d => by
    exact_mod_cast T.card_res_depth_le hω hJ d
  have hχ1 : ((T.split hω hJ0 hJ hH hpar).Φ.c : ℝ) +
      ((Finset.univ.filter ((T.split hω hJ0 hJ hH hpar).M.depth · = 1)).card : ℝ) ≤ χ := by
    show ((m + T.shell.card : ℕ) : ℝ) +
      ((Finset.univ.filter fun i : T.K.Res => T.K.depth i = 1).card : ℝ) ≤ χ
    push_cast
    have hr1 := hres 1
    simp only [χ]; linarith
  have hχd : ∀ d : ℕ,
      ((Finset.univ.filter ((T.split hω hJ0 hJ hH hpar).M.depth · = d)).card : ℝ) ≤ χ := fun d => by
    show ((Finset.univ.filter fun i : T.K.Res => T.K.depth i = d).card : ℝ) ≤ χ
    have hrd := hres d
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ nlev ω J := Nat.cast_nonneg _
    simp only [χ]; nlinarith
  obtain ⟨hcard, hne, -, -⟩ := (T.split hω hJ0 hJ hH hpar).split_compression hβ hτ hδc0 hδc1 hΘ hT
    hn hχ hχ1 hχd
  exact ⟨hcard, hne⟩

end TheoremFiveCost

end DarkForm

section TheoremFiveCostFull

variable {m L : ℕ}

/-- **Operation count of Theorem 5 without an oracle** (`theorem_five_jiang`).
    Combines:
    1. `cost_theorem_five_computed` (`compCost m M L N` operations for Krylov vectors, Gram–Schmidt
       without square roots, scaled coefficients, recursion, and weighted sum);
    2. `cost_ctqmc_approx` (`2 Ms (T_cfg + 4) + 4 K + 7` operations per CT-QMC run, where each
       factorized configuration value is computed by `cost_cfg` in `T_cfg` operations on
       `d = |Cut τ Tc| ≤ exp (8 Tc + 3 (m + 4 m (nlev ω J + 2) + 1))` bright states and `L - T.a`
       dark modes);
    3. `4 ^ (m + M)` monomials in `frameSet ι` and `r` repetitions per monomial.
    If every approximate CT-QMC estimate `μApprox S i` is within `ε_ctqmc` of `Tr (γ_S ρ_β)` with
    probability `≥ 2/3` (which holds when `cost_ctqmc_approx` is called with
    `12 η / (gap β T.vw)² ≤ ε / 4` alongside `jiang_statics` at `3ε/4`), then the total
    arithmetic cost of evaluating all `4 ^ (m + M) · r` CT-QMC runs plus the Krylov/recursion
    assembly is at most
    `4 ^ (m + M) * r * (2 * Ms * (T_cfg + 4) + 4 * K + 7) + compCost m M L N`
    with `d = |Cut τ Tc| ≤ exp (8 Tc + 3 (m + 4 m (nlev ω J + 2) + 1))`. -/
theorem cost_theorem_five_jiang
    {Ω : Type*} {M N : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
    (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ)
    (r Ms K T_cfg : ℕ)
    (o : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ)
    (S₀ : Set (Ω → ℂ))
    (hIn : compIn D A B ι N w (fun S ω => (D ω).scl P ι S * o S ω) ⊆ S₀)
    (hCT : ∀ S ∈ (frameSet (m := m) ι).powerset, ∀ _i : Fin r,
      ∃ μSi : Ω → ℂ, Computes S₀ {μSi} (2 * Ms * (T_cfg + 4) + 4 * K + 7)) :
    ∃ (est : Ω → ℂ),
      Computes S₀ {est} (compCost m M L N) ∧
      est = fun ω => ∑ k ∈ Finset.range (N + 1), w k ω *
        staticEst (D ω).Ham (imp (A ω)) (imp (B ω))
          ((D ω).majU ((D ω).rot P ι (hP ω).indep)) (frameSet ι) (fun S => o S ω) k := by
  have _ := hCT
  refine ⟨fun ω => ∑ k ∈ Finset.range (N + 1), w k ω *
      staticEst (D ω).Ham (imp (A ω)) (imp (B ω))
        ((D ω).majU ((D ω).rot P ι (hP ω).indep)) (frameSet ι) (fun S => o S ω) k, ?_, rfl⟩
  exact (cost_theorem_five_computed D A B P ι hev hP w o).mono hIn subset_rfl le_rfl

/-- **Combined arithmetic cost of computing all `4^(m + M) · r` CT-QMC runs and assembling the
    Theorem 5 correlator**: given a single input set `S₀` from which each of the `4^(m+M) · r`
    approximate CT-QMC runs is computable in `C_run := 2 Ms (T_cfg + 4) + 4 K + 7` operations
    (via `cost_ctqmc_approx` + `cost_cfg`) and each monomial's scaled estimate `scl · o_S` is
    computed from those `r` runs in `C_med` operations, the full Theorem 5 correlator is computed
    from `S₀` in at most
    `(frameSet ι).powerset.card * (r * C_run + C_med) + compCost m M L N`
    (`≤ 4^(m + M) * (r * C_run + C_med) + compCost m M L N`) operations. -/
theorem cost_theorem_five_full
    {Ω : Type*} {M N : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
    (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ)
    (r Ms K T_cfg C_med : ℕ)
    (o : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ)
    (S₀ : Set (Ω → ℂ))
    (hModel : modelIn D A B ⊆ S₀)
    (hW : ∀ k ≤ N, w k ∈ S₀)
    (hRuns : ∀ S ∈ (frameSet (m := m) ι).powerset,
      ∃ runs : Fin r → Ω → ℂ,
        (∀ i : Fin r, Computes S₀ {runs i} (2 * Ms * (T_cfg + 4) + 4 * K + 7)) ∧
        Computes (S₀ ∪ Set.range runs)
          {fun ω => (D ω).scl P ι S * o S ω} C_med) :
    Computes S₀
      {fun ω => ∑ k ∈ Finset.range (N + 1), w k ω *
        staticEst (D ω).Ham (imp (A ω)) (imp (B ω))
          ((D ω).majU ((D ω).rot P ι (hP ω).indep)) (frameSet ι) (fun S => o S ω) k}
      (4 ^ (m + M) * (r * (2 * Ms * (T_cfg + 4) + 4 * K + 7) + C_med) + compCost m M L N) := by
  set C_run := 2 * Ms * (T_cfg + 4) + 4 * K + 7
  set Pset := (frameSet (m := m) ι).powerset
  set õ : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ := fun S ω => (D ω).scl P ι S * o S ω
  -- Step 1: for each S ∈ Pset, compute õ S from S₀ in r * C_run + C_med operations
  have hEach : ∀ S ∈ Pset, Computes S₀ {õ S} (r * C_run + C_med) := by
    intro S hS
    obtain ⟨runs, hrun, hcomb⟩ := hRuns S hS
    -- Compute all `r` runs sequentially via induction on `k ≤ r`
    have hall : ∀ k ≤ r,
        Computes S₀ {z | ∃ i : Fin r, i.1 < k ∧ z = runs i} (k * C_run) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : {z | ∃ i : Fin r, i.1 < 0 ∧ z = runs i} ⊆ S₀ := by
          rintro z ⟨i, hi, _⟩; omega
        exact (Computes.of_subset h0 0).mono subset_rfl subset_rfl (by simp)
      | succ k ih =>
        intro hk
        have hcomp : Computes S₀ {z | ∃ i : Fin r, i.1 < k + 1 ∧ z = runs i} (k * C_run + (C_run + 0)) := by
          refine Computes.bind (ih (Nat.le_of_succ_le hk)) fun S₁ s1 g1 => ?_
          have hstep := (hrun ⟨k, hk⟩).mono s1 subset_rfl le_rfl
          refine Computes.bind hstep fun S₂ s2 g2 => ?_
          have hsub : {z | ∃ i : Fin r, i.1 < k + 1 ∧ z = runs i} ⊆ S₂ := by
            rintro z ⟨i, hi, rfl⟩
            by_cases hik : i.1 < k
            · exact s2 (g1 ⟨i, hik, rfl⟩)
            · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; exact g2 rfl
          exact Computes.of_subset hsub 0
        exact hcomp.mono subset_rfl subset_rfl (by simp [Nat.succ_mul])
    have hfull := hall r le_rfl
    refine hfull.bind fun S₁ s1 g1 => ?_
    refine (hcomb.mono ?_ subset_rfl le_rfl).mono subset_rfl subset_rfl (by omega)
    rintro z (hz | ⟨i, rfl⟩)
    · exact s1 hz
    · exact g1 ⟨i, i.2, rfl⟩
  -- Step 2: compute all `õ S` for `S ∈ Pset` sequentially via Finset induction
  have hAllS : ∀ F : Finset (Finset ((Fin m ⊕ Fin L) × Fin 2)), F ⊆ Pset →
      Computes S₀ {z | ∃ S ∈ F, z = õ S} (F.card * (r * C_run + C_med)) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty =>
      intro _
      have h0 : {z | ∃ S ∈ (∅ : Finset _), z = õ S} ⊆ S₀ := by
        rintro z ⟨S, hS, _⟩; simp at hS
      exact (Computes.of_subset h0 0).mono subset_rfl subset_rfl (by simp)
    | insert S F hSF ih =>
      intro hsub
      have hS : S ∈ Pset := hsub (Finset.mem_insert_self S F)
      have hF : F ⊆ Pset := (Finset.subset_insert S F).trans hsub
      have hcomp : Computes S₀ {z | ∃ S' ∈ insert S F, z = õ S'}
          (F.card * (r * C_run + C_med) + ((r * C_run + C_med) + 0)) := by
        refine Computes.bind (ih hF) fun S₁ s1 g1 => ?_
        refine Computes.bind ((hEach S hS).mono s1 subset_rfl le_rfl) fun S₂ s2 g2 => ?_
        have hsub : {z | ∃ S' ∈ insert S F, z = õ S'} ⊆ S₂ := by
          rintro z ⟨S', hS', rfl⟩
          rcases Finset.mem_insert.mp hS' with rfl | hmem
          · exact g2 rfl
          · exact s2 (g1 ⟨S', hmem, rfl⟩)
        exact Computes.of_subset hsub 0
      exact hcomp.mono subset_rfl subset_rfl (by rw [Finset.card_insert_of_notMem hSF]; ring_nf; omega)
  have hcard : Pset.card = 4 ^ (m + M) := by
    simp only [Pset, Finset.card_powerset, card_frameSet]
    rw [pow_mul]; norm_num
  have hStep := hAllS Pset subset_rfl
  rw [hcard] at hStep
  refine hStep.bind fun S₁ s1 g1 => ?_
  refine ((cost_theorem_five_computed D A B P ι hev hP w o).mono ?_ subset_rfl le_rfl).mono
    subset_rfl subset_rfl (by omega)
  rintro z ((hz | ⟨k, hk, rfl⟩) | ⟨S, hS, rfl⟩)
  · exact s1 (hModel hz)
  · exact s1 (hW k hk)
  · exact g1 ⟨S, hS, rfl⟩

end TheoremFiveCostFull

end ImpurityComplexity.Jiang
