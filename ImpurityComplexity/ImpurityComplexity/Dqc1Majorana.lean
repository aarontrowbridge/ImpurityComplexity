import ImpurityComplexity.StaticsFrame
import ImpurityComplexity.Dqc1Combine

/-!
# Majorana expansion of impurity operators at infinite temperature

Multiplying a Majorana monomial `γ_S` by `1` or `i` makes it a Hermitian reflection `P_S` (`hmono`),
and the `P_S` are orthogonal for the trace. An impurity operator is `X = ∑_S a_S P_S` over the `4^m`
subsets of the `2m` impurity Majorana operators, with `a_S = Tr (P_S X)/2^m` and
`∑_S |a_S| ≤ 2^m ‖X‖` (`expansion_imp`, `sum_norm_aimp_le`). On the Fock space the `P_S ⊗ 1`,
`S ≠ ∅`, are traceless, so the correlator at `β = 0` of `X ⊗ 1` and `Y ⊗ 1` is a combination of
`K ≤ 16^m` clean-qubit correlators of total weight `W ≤ 4^m ‖X‖ ‖Y‖` (`correlator_majorana`), and
`dqc1_majorana` estimates it from `K ⌈2 W² log (2K/η)/δ²⌉` runs.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Exchange DiscreteModel MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Majorana

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {γ : κ → Matrix n n ℂ}

/-- The phase that makes `γ_S` Hermitian. -/
noncomputable def hph (S : Finset κ) : ℂ := if csgn S = 1 then 1 else Complex.I

/-- The Hermitian Majorana monomial `P_S = hph S • γ_S`. -/
noncomputable def hmono (γ : κ → Matrix n n ℂ) (S : Finset κ) : Matrix n n ℂ := hph S • mono γ S

/-- The coefficient `Tr (P_S X)/d` of `P_S` in `X`. -/
noncomputable def hcoef (γ : κ → Matrix n n ℂ) (S : Finset κ) (X : Matrix n n ℂ) : ℂ :=
  (hmono γ S * X).trace / Fintype.card n

lemma star_hph_mul (S : Finset κ) : star (hph S) * hph S = 1 := by
  unfold hph; split_ifs <;> simp

lemma hph_mul_self (S : Finset κ) : hph S * hph S = csgn S := by
  unfold hph
  split_ifs with h
  · rw [h, mul_one]
  · rcases csgn_sign S with h' | h'
    · exact absurd h' h
    · rw [h', Complex.I_mul_I]

lemma star_hph_mul_csgn (S : Finset κ) : star (hph S) * csgn S = hph S := by
  unfold hph
  split_ifs with h
  · rw [h]; simp
  · rcases csgn_sign S with h' | h'
    · exact absurd h' h
    · rw [h']; simp

@[simp] lemma hmono_empty : hmono γ ∅ = 1 := by
  have h : csgn (∅ : Finset κ) = 1 := by simp [csgn, ord, lsgn]
  simp [hmono, hph, h]

namespace IsMajorana

variable (hγ : IsMajorana γ)
include hγ

lemma hmono_herm (S : Finset κ) : (hmono γ S)ᴴ = hmono γ S := by
  rw [hmono, conjTranspose_smul, hγ.conjTranspose_mono, smul_smul, star_hph_mul_csgn]

lemma hmono_isHermitian (S : Finset κ) : (hmono γ S).IsHermitian := hγ.hmono_herm S

lemma hmono_unitary (S : Finset κ) : (hmono γ S)ᴴ * hmono γ S = 1 := by
  rw [hmono, conjTranspose_smul, smul_mul_smul_comm, hγ.mono_unitary, star_hph_mul, one_smul]

/-- `P_S` is a reflection. -/
lemma hmono_sq (S : Finset κ) : hmono γ S * hmono γ S = 1 := by
  have h := hγ.hmono_unitary S
  rwa [hγ.hmono_herm] at h

lemma trace_hmono (hκ : Even (Fintype.card κ)) {S : Finset κ} (hS : S ≠ ∅) :
    (hmono γ S).trace = 0 := by
  rw [hmono, trace_smul, hγ.trace_mono hκ hS, smul_zero]

/-- **Orthogonality.** `Tr (P_S P_T) = d δ_ST`. -/
lemma trace_hmono_mul (hκ : Even (Fintype.card κ)) (S T : Finset κ) :
    (hmono γ S * hmono γ T).trace = if S = T then (Fintype.card n : ℂ) else 0 := by
  have h : (hmono γ S * hmono γ T).trace = ((hmono γ S)ᴴ * hmono γ T).trace := by
    rw [hγ.hmono_herm]
  rw [h, hmono, hmono, conjTranspose_smul, smul_mul_smul_comm, trace_smul, hγ.trace_mono_mul hκ]
  split_ifs with hST
  · rw [hST, star_hph_mul, one_smul]
  · rw [smul_zero]

/-- **Expansion into Hermitian reflections.** If the monomials span all matrices,
    `X = ∑_S a_S P_S` with `a_S = Tr (P_S X)/d`. -/
theorem hexpansion [Nonempty n] (hκ : Even (Fintype.card κ))
    (hsp : monoSpan γ Finset.univ = ⊤) (X : Matrix n n ℂ) :
    X = ∑ S, hcoef γ S X • hmono γ S := by
  have h := hγ.expansion hκ (T := Finset.univ) (X := X) (by rw [hsp]; exact Submodule.mem_top)
  rw [Finset.powerset_univ] at h
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [coef, hcoef, hmono, hγ.conjTranspose_mono, smul_mul_assoc, smul_mul_assoc, trace_smul,
    trace_smul, smul_smul, smul_eq_mul, smul_eq_mul, ← hph_mul_self S]
  congr 1
  ring

/-- **Parseval.** `∑_S |a_S|² = Tr (X† X)/d`. -/
theorem sum_norm_sq_hcoef [Nonempty n] (hκ : Even (Fintype.card κ))
    (hsp : monoSpan γ Finset.univ = ⊤) (X : Matrix n n ℂ) :
    (∑ S, (‖hcoef γ S X‖ : ℂ) ^ 2) = (Xᴴ * X).trace / Fintype.card n := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX := hγ.hexpansion hκ hsp X
  have h1 : Xᴴ = ∑ S, star (hcoef γ S X) • hmono γ S := by
    conv_lhs => rw [hX]
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [conjTranspose_smul, hγ.hmono_herm]
  have h2 : (Xᴴ * X).trace = ∑ S, star (hcoef γ S X) * (Fintype.card n * hcoef γ S X) := by
    rw [h1, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_mul_assoc, trace_smul, smul_eq_mul, hcoef, mul_div_cancel₀ _ hd]
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Complex.conj_mul', Complex.star_def]
  field_simp

end IsMajorana

/-- The trace of `X† X` is at most `d ‖X‖²`. -/
lemma trace_conjTranspose_mul_self_le (X : Matrix n n ℂ) :
    (Xᴴ * X).trace.re ≤ Fintype.card n * ‖X‖ ^ 2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖(Xᴴ * X).diag i‖ ≤ ‖X‖ ^ 2 := fun i => by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    exact norm_apply_le_l2_opNorm _ i i
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The coefficients are summable:** `∑_S |a_S| ≤ √(2^|κ|) ‖X‖`. -/
theorem IsMajorana.sum_norm_hcoef_le [Nonempty n] (hγ : IsMajorana γ)
    (hκ : Even (Fintype.card κ)) (hsp : monoSpan γ Finset.univ = ⊤) (X : Matrix n n ℂ) {c : ℝ}
    (hc : 0 ≤ c) (hcard : (Fintype.card (Finset κ) : ℝ) ≤ c ^ 2) :
    ∑ S, ‖hcoef γ S X‖ ≤ c * ‖X‖ := by
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ S, ‖hcoef γ S X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    have h := congrArg Complex.re (hγ.sum_norm_sq_hcoef hκ hsp X)
    have e : (∑ S, (‖hcoef γ S X‖ : ℂ) ^ 2).re = ∑ S, ‖hcoef γ S X‖ ^ 2 := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have e2 : ((Xᴴ * X).trace / Fintype.card n).re = (Xᴴ * X).trace.re / Fintype.card n := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    rw [e, e2] at h
    rw [h, div_le_iff₀ hd, mul_comm]
    exact trace_conjTranspose_mul_self_le X
  have h2 : (∑ S, ‖hcoef γ S X‖) ^ 2 ≤ (c * ‖X‖) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => ‖hcoef γ S X‖) fun _ => (1 : ℝ)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    refine h.trans ?_
    rw [mul_pow, mul_comm (_ ^ 2)]
    exact mul_le_mul h1 hcard (Nat.cast_nonneg _) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

end Majorana

namespace DiscreteModel

variable {m L : ℕ}

/-- The Hermitian impurity Majorana monomial `P_S`. -/
noncomputable abbrev pimp (S : Finset (Fin m × Fin 2)) : IOp m := hmono (majImp m) S

/-- The coefficient of `P_S` in an impurity operator. -/
noncomputable abbrev aimp (S : Finset (Fin m × Fin 2)) (X : IOp m) : ℂ := hcoef (majImp m) S X

/-- The nonempty sets of impurity Majorana operators. -/
def Sub (m : ℕ) := {S : Finset (Fin m × Fin 2) // S ≠ ∅}

noncomputable instance : Fintype (Sub m) :=
  inferInstanceAs (Fintype {S : Finset (Fin m × Fin 2) // S ≠ ∅})

lemma even_card_maj : Even (Fintype.card (Fin m × Fin 2)) := by simp

lemma pimp_isHermitian (S : Finset (Fin m × Fin 2)) : (pimp S).IsHermitian :=
  majImp_majorana.hmono_isHermitian S

lemma pimp_sq (S : Finset (Fin m × Fin 2)) : pimp S * pimp S = 1 :=
  majImp_majorana.hmono_sq S

/-- **Majorana expansion of an impurity operator.** -/
theorem expansion_imp (X : IOp m) : X = ∑ S, aimp S X • pimp S :=
  majImp_majorana.hexpansion even_card_maj monoSpan_majImp X

/-- **The coefficients are summable:** `∑_S |a_S| ≤ 2^m ‖X‖`. -/
theorem sum_norm_aimp_le (X : IOp m) : ∑ S, ‖aimp S X‖ ≤ 2 ^ m * ‖X‖ :=
  majImp_majorana.sum_norm_hcoef_le even_card_maj monoSpan_majImp X (by positivity) (by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm])

lemma sum_sub {M : Type*} [AddCommMonoid M] (f : Finset (Fin m × Fin 2) → M) :
    ∑ r : Sub m, f r.1 = ∑ S ∈ {∅}ᶜ, f S :=
  (Finset.sum_subtype (p := fun S => S ≠ ∅) ({∅}ᶜ) (fun S => by simp) f).symm

lemma sum_norm_aimp_sub_le (X : IOp m) : ∑ r : Sub m, ‖aimp r.1 X‖ ≤ 2 ^ m * ‖X‖ := by
  refine le_trans ?_ (sum_norm_aimp_le X)
  rw [sum_sub fun S => ‖aimp S X‖]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _

lemma card_sub_le : Fintype.card (Sub m × Sub m) ≤ 16 ^ m := by
  have h : Fintype.card (Sub m) ≤ 4 ^ m := by
    refine (Fintype.card_subtype_le (fun S : Finset (Fin m × Fin 2) => S ≠ ∅)).trans_eq ?_
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul']
    norm_num
  rw [Fintype.card_prod, show 16 ^ m = 4 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  exact Nat.mul_le_mul h h

lemma imp_sum {ι : Type*} (s : Finset ι) (X : ι → IOp m) :
    (imp (∑ i ∈ s, X i) : Op m L) = ∑ i ∈ s, imp (X i) := by
  ext a b
  simp [imp, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

lemma imp_smul (c : ℂ) (X : IOp m) : (imp (c • X) : Op m L) = c • imp X := by
  rw [imp, imp, smul_kronecker]

lemma imp_one' : (imp (1 : IOp m) : Op m L) = 1 := one_kronecker_one

lemma pimp_empty : pimp (∅ : Finset (Fin m × Fin 2)) = 1 := hmono_empty

lemma imp_pimp_isHermitian (S : Finset (Fin m × Fin 2)) : (imp (pimp S) : Op m L).IsHermitian := by
  rw [IsHermitian, imp_conj, (pimp_isHermitian S).eq]

lemma trace_imp_pimp {S : Finset (Fin m × Fin 2)} (hS : S ≠ ∅) :
    (imp (pimp S) : Op m L).trace = 0 := by
  rw [imp, trace_kronecker, majImp_majorana.trace_hmono even_card_maj hS, zero_mul]

/-- `X ⊗ 1 = a_∅ + ∑_{S ≠ ∅} a_S P_S ⊗ 1`. -/
lemma imp_expansion (X : IOp m) :
    (imp X : Op m L) = aimp ∅ X • 1 + ∑ r : Sub m, aimp r.1 X • imp (pimp r.1) := by
  conv_lhs => rw [expansion_imp X]
  rw [imp_sum, Fintype.sum_eq_add_sum_compl ∅, imp_smul, pimp_empty, imp_one',
    sum_sub fun S => aimp S X • (imp (pimp S) : Op m L)]
  simp only [imp_smul]

/-- **The correlator at `β = 0` as a combination of clean-qubit correlators.** For `A = X ⊗ 1`,
    `B = Y ⊗ 1`, `Tr (A(t) B)/d = a_∅ b_∅ + ∑_{r, s ≠ ∅} a_r b_s Tr (P_r(t) P_s)/d`. -/
theorem correlator_majorana {U : Op m L} (hU : Uᴴ * U = 1) (X Y : IOp m) :
    (Uᴴ * imp X * U * imp Y).trace / Fintype.card (Occ m L) =
      aimp ∅ X * aimp ∅ Y + ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((Uᴴ * imp (pimp k.1.1) * U * imp (pimp k.2.1)).trace / Fintype.card (Occ m L)) := by
  rw [imp_expansion X, imp_expansion Y]
  exact correlator_expand hU _ _ _ _ (fun r => trace_imp_pimp r.2) fun s => trace_imp_pimp s.2

/-- The number of runs is monotone in the weight and the number of terms. -/
lemma runs_le {W W' K K' η δ : ℝ} {n : ℕ} (hW : 0 ≤ W) (hWW : W ≤ W') (hK : 0 ≤ K)
    (hKK : K ≤ K') (hη : 0 < η) (hn : 2 * W' ^ 2 * Real.log (2 * K' / η) / δ ^ 2 ≤ n) :
    2 * W ^ 2 * Real.log (2 * K / η) / δ ^ 2 ≤ n := by
  rcases le_or_gt (Real.log (2 * K / η)) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (sq_nonneg _)).trans (Nat.cast_nonneg _)
  · have hK0 : 0 < 2 * K / η := by
      rcases hK.eq_or_lt with h0 | h0
      · rw [← h0] at h; simp at h
      · positivity
    have h1 : Real.log (2 * K / η) ≤ Real.log (2 * K' / η) :=
      Real.log_le_log hK0 (by gcongr)
    refine le_trans ?_ hn
    gcongr

/-- The total weight `W ≤ 4^m ‖X‖ ‖Y‖`. -/
lemma weight_le (X Y : IOp m) :
    (∑ r : Sub m, ‖aimp r.1 X‖) * ∑ s : Sub m, ‖aimp s.1 Y‖ ≤ 4 ^ m * ‖X‖ * ‖Y‖ := by
  calc _ ≤ (2 ^ m * ‖X‖) * (2 ^ m * ‖Y‖) :=
        mul_le_mul (sum_norm_aimp_sub_le X) (sum_norm_aimp_sub_le Y)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring

lemma card_sub_mul_le : (Fintype.card (Sub m) : ℝ) * Fintype.card (Sub m) ≤ 16 ^ m := by
  rw [← Nat.cast_mul, ← Fintype.card_prod]; exact_mod_cast card_sub_le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Estimating `Tr (A(t) B)/d` at `β = 0` for impurity operators.** For each of the
    `K ≤ 16^m` pairs `k = (r, s)` of nonempty sets, repeat `n ≥ 2 (4^m ‖X‖ ‖Y‖)² log (2·16^m/η)/δ²`
    times an experiment with outcomes in `[0, 1]` of mean `Tr (U† (1 + P_r)/2 U (1 + P_s)/d)`.
    Then `a_∅ b_∅ + ∑_k a_r b_s (2 X̄_k - 1)` is within `δ` of the correlator with probability at
    least `1 - η`. -/
theorem dqc1_majorana {U : Op m L} (hU : Uᴴ * U = 1) (X Y : IOp m)
    {Xs : Sub m × Sub m → ℕ → Ω → ℝ} (hind : ∀ k, iIndepFun (Xs k) μ)
    (hm : ∀ k i, Measurable (Xs k i)) (hb : ∀ k i, ∀ᵐ ω ∂μ, Xs k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ k i, μ[Xs k i] = (Uᴴ * ((2⁻¹ : ℂ) • (1 + imp (pimp k.1.1))) * U *
      ((Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp (pimp k.2.1)))).trace.re)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ}
    (hn : 2 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖aimp ∅ X * aimp ∅ Y + ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (Xs k) n ω - 1 : ℝ) : ℂ) -
          (Uᴴ * imp X * U * imp Y).trace / Fintype.card (Occ m L)‖ < δ} := by
  have hP : ∀ r : Sub m, (imp (pimp r.1) : Op m L).IsHermitian := fun r => imp_pimp_isHermitian _
  have hP0 : ∀ r : Sub m, (imp (pimp r.1) : Op m L).trace = 0 := fun r => trace_imp_pimp r.2
  have h := dqc1_combine (μ := μ) hU (aimp ∅ X) (aimp ∅ Y) (fun r : Sub m => aimp r.1 X)
    (fun s : Sub m => aimp s.1 Y) hP hP hP0 hP0 hind hm hb hp hδ hη
    (runs_le (by positivity) (weight_le X Y) (by positivity) card_sub_mul_le hη hn)
  rw [imp_expansion X, imp_expansion Y]
  exact h

end DiscreteModel

end ImpurityComplexity
