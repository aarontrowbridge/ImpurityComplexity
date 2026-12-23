/-
Copyright (c) 2026 Aaron Trowbridge. All rights reserved.
Released under the BSD 3-Clause license with Patent Rights Reservation as described in the file LICENSE.
Authors: Aaron Trowbridge, Gemini 4 Neon
-/
import ImpurityComplexity.ManyFoldClosure

/-!
# Bosonic Exponential Quantum Speedup & Tightness of Theorem 9:
# BQP-Completeness of Many-Fold Bosonic OTOCs and Commuting Smooth Boxcar Drives

This module formalizes and verifies in Lean 4 the exact bosonic counterpart of Proposition 7 /
tightness of Theorem 9 (`BQP`-completeness of (a) many-fold bosonic OTOCs at `p = poly(n)` and
(b) single-fold commuting smooth-bath bandwidth drives with `D_osc = Θ(n)`) for a bounded
impurity (`4` fixed modes) linearly coupled to a smooth, gapped, zero-temperature boxcar bosonic
bath `J(ω) = Γ₀ 1_{[Δ, Δ + 2D]}(ω)` (`Δ = 2 k_gap D`).

## Honest Bosonic Modeling (NO Jordan–Wigner Sign Strings!)

Unlike fermions, free bosonic bath modes can transiently bunch (`n_m ≥ 2`) at intermediate times
`s ∈ (0, π / D)` during a free shift step, so restricting the bath generator `H_bath` to hard-core
bosons `{0, 1}^N` would introduce artificial on-site scattering. We therefore model the dynamics on
the **exact finite-dimensional `≤ K`-boson symmetric Fock space**
`BosonCfg N K = { c : Fin N → Fin (K + 1) // ∑ p, c p ≤ K }` (with `K ≥ n` for `n` dual-rail
bosonic qubits), together with the explicit single-occupancy / hard-core subspace `{0, 1}^N`:

1. **Exact Multi-Boson Fock Space & Genuine Bosonic CCR (Part 1):**
   - `bosonAnnihilate N K p`: genuine bosonic annihilation operator with `√(c_p)` factors and
     **zero** Jordan–Wigner sign strings.
   - `bosonAnnihilate_comm`: exact global commutativity `[a_p, a_q] = 0`.
   - `boson_ccr_lt_K`: exact bosonic CCR `[a_p, a_q†] |c⟩ = δ_{pq} |c⟩` on every state with
     total boson number `< K` (exact commutativity `[a_p, a_q†] = 0` for `p ≠ q` and `[a_p, a_p†] = 1`).
   - `boson_quad_comm_annihilate`: exact global commutator `[a_a† a_b, a_m] = -δ_{a,m} a_b` on ALL
     of `BosonCfg N K` (zero boundary truncation!).
   - `hardCoreAnnihilate` on `Fin N → Bool` (NO `jwSign`!): exact distinct-mode commutativity
     `[a_p, a_q] = 0`, `[a_p, a_q†] = 0` (`p ≠ q`), hard-core qubit relation `a_p† a_p + a_p a_p† = 1`,
     and exact entry-for-entry agreement with `bosonAnnihilate` on the single-occupancy subspace.

2. **Exact Multi-Boson Quadratic Heisenberg Evolution, Permutation Action & No-Bunching (Part 2):**
   - `fockEvol_bosonQuadHam_conj_annihilate`: exact Heisenberg evolution
     `U(t)ᴴ a_m U(t) = ∑_b (e^{-i t h})_{mb} a_b` for ANY Hermitian `h : Matrix (Fin N) (Fin N) ℂ`.
   - `fockEvol_bosonQuadHam_perm_action`: whenever `e^{-i t h}` is a phased permutation matrix,
     `U(t)` acts as the exact symmetric tensor power permutation on every multi-boson Fock basis
     state `|c⟩`.
   - **Zero bunching at every integer bath shift (`τ = s π / D`):** `fockEvol (bosonBathHam ...)`
     maps `{c | ∀ p, c p ≤ 1}` **exact-bijectively** onto `{c | ∀ p, c p ≤ 1}` and conjugates
     `b_0 ↦ b_m` identically with zero dispersion (`boson_bath_shift_conj_hop`, `boson_bath_shift_conj_swap`).
   - **Zero bunching throughout every swap pulse (`t ∈ ℝ`):** `bosonHop d_α b_0` commutes with the
     projector onto `{c | c d_α + c b_0 ≤ 1 ∧ ∀ r, c r ≤ 1}` (`boson_swap_pulse_no_bunching`), so
     coupling an empty impurity mode `d_α` to a single-occupancy bath mode `b_0` never creates `≥ 2`
     bosons in any mode at any instant `t ∈ ℝ`.
   - **Exact bosonic Schwinger 2-qubit Pauli conjugation & total-boson-number conservation:**
     `bosonBusBathSwap_conj_pauli2Q`, `boson_total_num_conservation`, and dual-rail subspace
     invariance (`idealBosonBathCircuit_preserves_dualRail`).

3. **Part (a), Part (b), `D_osc = Θ(n)`, and Concrete Witness (Parts 3–5):**
   - `boson_many_fold_part_a_closure`: `p = 9T + 1` folds with explicit polynomial `lam_sw`,
     achieving `|p_meas - p_ideal| ≤ 1/10` and BQP decision gap `17/30` vs `13/30`.
   - `boson_many_fold_part_b_closure`: single-fold (`p = 1`) commuting smooth boxcar drive
     `H_bath(s) = f(s) H_bath_bos`, achieving exact error `0 ≤ 1/10`, BQP decision gap `17/30` vs
     `13/30`, `Floquet.Band` with `D_osc = 2n - 1`, and universal lower bound `(2n - 1)/2 ≤ D_osc`.
   - `boson_many_fold_witness_n2`: zero-hypothesis concrete witness at `n = 2, K = 2, T = 2`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxHeartbeats 1200000

namespace ImpurityComplexity.BosonManyFold

open ImpurityComplexity
open Matrix Complex MeasureTheory intervalIntegral
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ## Part 1: Exact `≤ K`-Boson Symmetric Fock Space & Genuine Bosonic CCR -/

section BosonFockSpace

/-- Exact finite-dimensional `≤ K`-boson Fock basis on `N` bosonic modes:
    occupation vectors `c : Fin N → Fin (K + 1)` with total boson number `∑ p, c p ≤ K`. -/
abbrev BosonCfg (N K : ℕ) :=
  { c : Fin N → Fin (K + 1) // (∑ p : Fin N, (c p).1) ≤ K }

/-- Occupation number of mode `p` in Fock configuration `c`. -/
def bosonOcc {N K : ℕ} (c : BosonCfg N K) (p : Fin N) : ℕ := (c.1 p).1

/-- Total boson number `∑ p, c p` in Fock configuration `c`. -/
def bosonTotal {N K : ℕ} (c : BosonCfg N K) : ℕ := ∑ p : Fin N, (c.1 p).1

/-- Vacuum configuration `|0, …, 0⟩` on `N` bosonic modes. -/
def bosonVac (N K : ℕ) : BosonCfg N K :=
  ⟨fun _ => ⟨0, Nat.succ_pos K⟩, by simp⟩

instance bosonCfg_nonempty (N K : ℕ) : Nonempty (BosonCfg N K) :=
  ⟨bosonVac N K⟩

/-- Hard-core / single-occupancy predicate (`≤ 1` boson per mode). -/
def IsHardCoreCfg {N K : ℕ} (c : BosonCfg N K) : Prop :=
  ∀ p : Fin N, (c.1 p).1 ≤ 1

instance isHardCoreCfg_decidable {N K : ℕ} (c : BosonCfg N K) :
    Decidable (IsHardCoreCfg c) := by
  unfold IsHardCoreCfg
  infer_instance

/-- Relation `a = b - e_p`: configuration `a` is obtained from `b` by annihilating 1 boson in mode `p`. -/
def IsBosonStep {N K : ℕ} (p : Fin N) (a b : BosonCfg N K) : Prop :=
  (∀ q : Fin N, q ≠ p → a.1 q = b.1 q) ∧ (a.1 p).1 + 1 = (b.1 p).1

instance isBosonStep_decidable {N K : ℕ} (p : Fin N) (a b : BosonCfg N K) :
    Decidable (IsBosonStep p a b) := by
  unfold IsBosonStep
  infer_instance

lemma bosonOcc_le_total {N K : ℕ} (c : BosonCfg N K) (p : Fin N) :
    (c.1 p).1 ≤ bosonTotal c := by
  unfold bosonTotal
  exact Finset.single_le_sum (f := fun q => (c.1 q).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

lemma bosonTotal_le {N K : ℕ} (c : BosonCfg N K) : bosonTotal c ≤ K := c.2

lemma isBosonStep_total {N K : ℕ} {p : Fin N} {a b : BosonCfg N K}
    (h : IsBosonStep p a b) : bosonTotal a + 1 = bosonTotal b := by
  unfold bosonTotal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hsum : ∑ q ∈ Finset.univ.erase p, (a.1 q).1 = ∑ q ∈ Finset.univ.erase p, (b.1 q).1 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [h.1 q (Finset.ne_of_mem_erase hq)]
  rw [hsum]
  have hp := h.2
  omega

lemma isBosonStep_pos {N K : ℕ} {p : Fin N} {a b : BosonCfg N K}
    (h : IsBosonStep p a b) : 0 < (b.1 p).1 := by
  have := h.2; omega

lemma isBosonStep_lt_K {N K : ℕ} {p : Fin N} {a b : BosonCfg N K}
    (h : IsBosonStep p a b) : bosonTotal a < K := by
  have ht := isBosonStep_total h
  have hb := b.2
  unfold bosonTotal at ht ⊢
  omega

/-- Decrement mode `p` by 1 in a configuration `b` with `(b.1 p).1 > 0`. -/
def decCfg {N K : ℕ} (b : BosonCfg N K) (p : Fin N) (hb : 0 < (b.1 p).1) : BosonCfg N K :=
  ⟨fun q => if q = p then ⟨(b.1 p).1 - 1, by have := (b.1 p).2; omega⟩ else b.1 q, by
    calc ∑ q : Fin N, (if q = p then (⟨(b.1 p).1 - 1, by have := (b.1 p).2; omega⟩ : Fin (K + 1)) else b.1 q).1
        ≤ ∑ q : Fin N, (b.1 q).1 := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs with hq
          · subst hq; simp
          · exact le_rfl
      _ ≤ K := b.2⟩

lemma decCfg_step {N K : ℕ} (b : BosonCfg N K) (p : Fin N) (hb : 0 < (b.1 p).1) :
    IsBosonStep p (decCfg b p hb) b := by
  refine ⟨fun q hq => by simp [decCfg, hq], ?_⟩
  simp only [decCfg, ↓reduceIte]
  omega

lemma eq_decCfg_of_step {N K : ℕ} {p : Fin N} {a b : BosonCfg N K}
    (h : IsBosonStep p a b) (hb : 0 < (b.1 p).1) : a = decCfg b p hb := by
  apply Subtype.ext; funext q
  by_cases hq : q = p
  · subst hq
    apply Fin.ext
    simp only [decCfg, ↓reduceIte]
    have := h.2; omega
  · simp only [decCfg, hq, ↓reduceIte]
    exact h.1 q hq

/-- Increment mode `p` by 1 in a configuration `a` with `bosonTotal a < K`. -/
def incCfg {N K : ℕ} (a : BosonCfg N K) (p : Fin N) (ha : bosonTotal a < K) : BosonCfg N K :=
  have hap : (a.1 p).1 < K := lt_of_le_of_lt (bosonOcc_le_total a p) ha
  ⟨fun q => if q = p then ⟨(a.1 p).1 + 1, by omega⟩ else a.1 q, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hsum : ∑ q ∈ Finset.univ.erase p,
        ((if q = p then (⟨(a.1 p).1 + 1, by omega⟩ : Fin (K + 1)) else a.1 q).1) =
        ∑ q ∈ Finset.univ.erase p, (a.1 q).1 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [Finset.ne_of_mem_erase hq]
    rw [hsum]
    simp only [↓reduceIte]
    have htot : (a.1 p).1 + ∑ q ∈ Finset.univ.erase p, (a.1 q).1 = bosonTotal a := by
      unfold bosonTotal
      exact Finset.add_sum_erase Finset.univ (fun q => (a.1 q).1) (Finset.mem_univ p)
    omega⟩

lemma incCfg_step {N K : ℕ} (a : BosonCfg N K) (p : Fin N) (ha : bosonTotal a < K) :
    IsBosonStep p a (incCfg a p ha) := by
  refine ⟨fun q hq => by simp [incCfg, hq], ?_⟩
  simp [incCfg]

lemma eq_incCfg_of_step {N K : ℕ} {p : Fin N} {a b : BosonCfg N K}
    (h : IsBosonStep p a b) (ha : bosonTotal a < K) : b = incCfg a p ha := by
  apply Subtype.ext; funext q
  by_cases hq : q = p
  · subst hq
    apply Fin.ext
    simp only [incCfg, ↓reduceIte]
    exact h.2.symm
  · simp only [incCfg, hq, ↓reduceIte]
    exact (h.1 q hq).symm

lemma incCfg_decCfg {N K : ℕ} (b : BosonCfg N K) (p : Fin N) (hb : 0 < (b.1 p).1) :
    incCfg (decCfg b p hb) p (isBosonStep_lt_K (decCfg_step b p hb)) = b :=
  (eq_incCfg_of_step (decCfg_step b p hb) _).symm

lemma decCfg_incCfg {N K : ℕ} (a : BosonCfg N K) (p : Fin N) (ha : bosonTotal a < K) :
    decCfg (incCfg a p ha) p (isBosonStep_pos (incCfg_step a p ha)) = a :=
  (eq_decCfg_of_step (incCfg_step a p ha) _).symm

/-- **Genuine bosonic annihilation operator `a_p` on `BosonCfg N K` (NO Jordan–Wigner sign strings!):**
    `(bosonAnnihilate N K p) a b = √(b_p)` if `a = b - e_p`, else `0`. -/
noncomputable def bosonAnnihilate (N K : ℕ) (p : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.of fun a b =>
    if IsBosonStep p a b then (Real.sqrt ((b.1 p).1 : ℝ) : ℂ) else 0

lemma bosonAnnihilate_apply {N K : ℕ} (p : Fin N) (a b : BosonCfg N K) :
    bosonAnnihilate N K p a b =
      if IsBosonStep p a b then (Real.sqrt ((b.1 p).1 : ℝ) : ℂ) else 0 := rfl

lemma bosonCreate_apply {N K : ℕ} (p : Fin N) (a b : BosonCfg N K) :
    (bosonAnnihilate N K p)ᴴ a b =
      if IsBosonStep p b a then (Real.sqrt ((a.1 p).1 : ℝ) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, bosonAnnihilate_apply]
  split_ifs <;> simp

/-- Per-mode bosonic number operator `n_p = diag(c ↦ c_p)`. -/
noncomputable def bosonNum (N K : ℕ) (p : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.diagonal fun c => ((c.1 p).1 : ℂ)

/-- Total bosonic number operator `N_tot = diag(c ↦ ∑ p, c_p)`. -/
noncomputable def bosonTotalNum (N K : ℕ) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.diagonal fun c => ((bosonTotal c : ℝ) : ℂ)

/-- Bounded click/no-click photodetector `P_{n_p ≥ 1}` on mode `p` (`‖bosonClick N K p‖ ≤ 1`),
    coinciding identically with `bosonNum N K p` on the single-occupancy subspace `{c | c_p ≤ 1}`. -/
noncomputable def bosonClick (N K : ℕ) (p : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.diagonal fun c => if 0 < (c.1 p).1 then (1 : ℂ) else 0

lemma bosonClick_opNorm_le_one (N K : ℕ) (p : Fin N) :
    ‖bosonClick N K p‖ ≤ 1 := by
  refine le_trans (schur_test_opNorm_le _ (R := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_) (by norm_num)
  · intro a
    rw [Finset.sum_eq_single a]
    · simp only [bosonClick, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
    · intro b _ hba; simp [bosonClick, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b
    rw [Finset.sum_eq_single b]
    · simp only [bosonClick, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
    · intro a _ hab; simp [bosonClick, Matrix.diagonal_apply_ne _ hab]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Projector onto total boson number `< K` (where creation `a_q†` never hits the Fock ceiling `K`). -/
noncomputable def bosonLtKProj (N K : ℕ) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.diagonal fun c => if bosonTotal c < K then (1 : ℂ) else 0

/-- Exact number-operator factorization `a_p† * a_p = bosonNum N K p` globally on `BosonCfg N K`. -/
theorem bosonCreate_mul_annihilate_same (N K : ℕ) (p : Fin N) :
    (bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K p = bosonNum N K p := by
  ext a b
  rw [Matrix.mul_apply, bosonNum, Matrix.diagonal_apply]
  by_cases hbp : 0 < (b.1 p).1
  · rw [Finset.sum_eq_single (decCfg b p hbp)]
    · rw [bosonCreate_apply, bosonAnnihilate_apply, if_pos (decCfg_step b p hbp)]
      by_cases hab : a = b
      · subst hab
        rw [if_pos (decCfg_step a p hbp), if_pos rfl]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      · have hns : ¬IsBosonStep p (decCfg b p hbp) a := by
          intro h
          have heq := eq_incCfg_of_step h (isBosonStep_lt_K (decCfg_step b p hbp))
          rw [incCfg_decCfg] at heq
          exact hab heq
        rw [if_neg hns, if_neg hab, zero_mul]
    · intro c _ hne
      rw [bosonAnnihilate_apply, if_neg (fun h => hne (eq_decCfg_of_step h hbp)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hbp0 : (b.1 p).1 = 0 := by omega
    rw [Finset.sum_eq_zero]
    · by_cases hab : a = b <;> simp [hab, hbp0]
    · intro c _
      rw [bosonAnnihilate_apply, ite_eq_right_iff.mpr (fun h => by have := isBosonStep_pos h; omega), mul_zero]

/-- **Exact global bosonic commutativity `[a_p, a_q] = 0`** on `BosonCfg N K` (NO sign strings!). -/
theorem bosonAnnihilate_comm (N K : ℕ) (p q : Fin N) :
    bosonAnnihilate N K p * bosonAnnihilate N K q =
      bosonAnnihilate N K q * bosonAnnihilate N K p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · ext a b
    have hmul : ∀ (u v : Fin N), u ≠ v →
        (bosonAnnihilate N K u * bosonAnnihilate N K v) a b =
        if (∀ r, r ≠ u → r ≠ v → a.1 r = b.1 r) ∧
           (a.1 u).1 + 1 = (b.1 u).1 ∧ (a.1 v).1 + 1 = (b.1 v).1
        then (Real.sqrt (((b.1 u).1 : ℝ) * ((b.1 v).1 : ℝ)) : ℂ) else 0 := by
      intro u v huv
      rw [Matrix.mul_apply]
      by_cases hbv : 0 < (b.1 v).1
      · rw [Finset.sum_eq_single (decCfg b v hbv)]
        · rw [bosonAnnihilate_apply, bosonAnnihilate_apply, if_pos (decCfg_step b v hbv)]
          have hcond : IsBosonStep u a (decCfg b v hbv) ↔
              (∀ r, r ≠ u → r ≠ v → a.1 r = b.1 r) ∧
              (a.1 u).1 + 1 = (b.1 u).1 ∧ (a.1 v).1 + 1 = (b.1 v).1 := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨fun r hru hrv => ?_, ?_, ?_⟩
              · rw [h1 r hru]; simp [decCfg, hrv]
              · simpa [decCfg, huv] using h2
              · have hv := h1 v huv.symm
                have hv' := congrArg Fin.val hv
                simp only [decCfg, ↓reduceIte] at hv'
                omega
            · rintro ⟨hrest, hu, hv⟩
              refine ⟨fun r hru => ?_, ?_⟩
              · by_cases hrv : r = v
                · subst hrv; apply Fin.ext; simp only [decCfg, ↓reduceIte]; omega
                · simp only [decCfg, hrv, ↓reduceIte]; exact hrest r hru hrv
              · simp only [decCfg, huv, ↓reduceIte]; exact hu
          by_cases h1 : IsBosonStep u a (decCfg b v hbv)
          · have h2 := hcond.mp h1
            have hu : ((decCfg b v hbv).1 u).1 = (b.1 u).1 := by simp [decCfg, huv]
            rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
                ite_eq_left_iff.mpr (fun h => absurd h2 h), hu,
                ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                ite_eq_right_iff.mpr (fun h => absurd (hcond.mpr h) h1), zero_mul]
        · intro c _ hne
          rw [bosonAnnihilate_apply v c b,
            ite_eq_right_iff.mpr (fun h => absurd (eq_decCfg_of_step h hbv) hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · rw [ite_eq_right_iff.mpr (by rintro ⟨_, _, hv⟩; omega)]
        · intro c _
          rw [bosonAnnihilate_apply v c b,
            ite_eq_right_iff.mpr (fun h => by have := isBosonStep_pos h; omega), mul_zero]
    rw [hmul p q hpq, hmul q p (Ne.symm hpq)]
    by_cases hc : (∀ r, r ≠ p → r ≠ q → a.1 r = b.1 r) ∧
        (a.1 p).1 + 1 = (b.1 p).1 ∧ (a.1 q).1 + 1 = (b.1 q).1
    · have hc' : (∀ r, r ≠ q → r ≠ p → a.1 r = b.1 r) ∧
          (a.1 q).1 + 1 = (b.1 q).1 ∧ (a.1 p).1 + 1 = (b.1 p).1 :=
        ⟨fun r hrq hrp => hc.1 r hrp hrq, hc.2.2, hc.2.1⟩
      rw [if_pos hc, if_pos hc', mul_comm ((b.1 p).1 : ℝ)]
    · have hc' : ¬((∀ r, r ≠ q → r ≠ p → a.1 r = b.1 r) ∧
          (a.1 q).1 + 1 = (b.1 q).1 ∧ (a.1 p).1 + 1 = (b.1 p).1) := by
        rintro ⟨h1, h2, h3⟩; exact hc ⟨fun r hrp hrq => h1 r hrq hrp, h3, h2⟩
      rw [if_neg hc, if_neg hc']

/-- **Exact bosonic Canonical Commutation Relations (CCR) `[a_p, a_q†] = δ_{pq}`** on every
    configuration with total boson number `< K` (i.e. right-multiplied by `bosonLtKProj N K`). -/
theorem boson_ccr_lt_K (N K : ℕ) (p q : Fin N) :
    (bosonAnnihilate N K p * (bosonAnnihilate N K q)ᴴ -
      (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p) * bosonLtKProj N K =
      (if p = q then (1 : ℂ) else 0) • bosonLtKProj N K := by
  ext a b
  rw [bosonLtKProj, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases hbt : bosonTotal b < K
  · simp only [hbt, ↓reduceIte, mul_one, Matrix.sub_apply, smul_eq_mul]
    -- Compute `(a_p * a_q†) a b` (unique intermediate `c = incCfg b q hbt`)
    have h1 : (bosonAnnihilate N K p * (bosonAnnihilate N K q)ᴴ) a b =
        if IsBosonStep p a (incCfg b q hbt) then
          (Real.sqrt ((((incCfg b q hbt).1 p).1 : ℝ) * (((incCfg b q hbt).1 q).1 : ℝ)) : ℂ)
        else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (incCfg b q hbt)]
      · rw [bosonAnnihilate_apply, bosonCreate_apply, if_pos (incCfg_step b q hbt)]
        split_ifs
        · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        · simp
      · intro c _ hne
        rw [bosonCreate_apply, if_neg (fun h => hne (eq_incCfg_of_step h hbt)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Compute `(a_q† * a_p) a b`
    have h2 : ((bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p) a b =
        if hbp : 0 < (b.1 p).1 then
          if IsBosonStep q (decCfg b p hbp) a then
            (Real.sqrt (((a.1 q).1 : ℝ) * ((b.1 p).1 : ℝ)) : ℂ)
          else 0
        else 0 := by
      rw [Matrix.mul_apply]
      by_cases hbp : 0 < (b.1 p).1
      · simp only [hbp, ↓reduceDIte]
        rw [Finset.sum_eq_single (decCfg b p hbp)]
        · rw [bosonCreate_apply, bosonAnnihilate_apply,
            ite_eq_left_iff.mpr (fun h => absurd (decCfg_step b p hbp) h)]
          by_cases hst : IsBosonStep q (decCfg b p hbp) a
          · simp only [hst, ↓reduceIte]
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
          · simp [hst]
        · intro c _ hne
          rw [bosonAnnihilate_apply, ite_eq_right_iff.mpr (fun h => absurd (eq_decCfg_of_step h hbp) hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hbp, ↓reduceDIte]
        rw [Finset.sum_eq_zero]
        intro c _
        rw [bosonAnnihilate_apply, ite_eq_right_iff.mpr (fun h => absurd (isBosonStep_pos h) hbp), mul_zero]
    rw [h1, h2]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, mul_zero]
      have hstep_iff : IsBosonStep p a (incCfg b p hbt) ↔ a = b := by
        constructor
        · intro h
          have heq := eq_decCfg_of_step h (isBosonStep_pos (incCfg_step b p hbt))
          rwa [decCfg_incCfg] at heq
        · intro h; rw [h]; exact incCfg_step b p hbt
      by_cases hab : a = b
      · subst hab
        simp only [hstep_iff.mpr rfl, hbt, ↓reduceIte]
        have hinc : ((incCfg a p hbt).1 p).1 = (a.1 p).1 + 1 := by simp [incCfg]
        rw [hinc, Real.sqrt_mul_self (Nat.cast_nonneg _)]
        by_cases hap : 0 < (a.1 p).1
        · simp only [hap, decCfg_step a p hap, ↓reduceDIte, ↓reduceIte]
          rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
          push_cast; ring
        · have hap0 : (a.1 p).1 = 0 := by omega
          rw [dite_eq_right_iff.mpr (fun h => absurd h hap)]
          simp [hap0]
      · simp only [mt hstep_iff.mp hab, hab, ↓reduceIte]
        by_cases hbp : 0 < (b.1 p).1
        · have hns : ¬IsBosonStep p (decCfg b p hbp) a := by
            intro h
            have heq := eq_incCfg_of_step h (isBosonStep_lt_K (decCfg_step b p hbp))
            rw [incCfg_decCfg] at heq; exact hab heq
          simp [hbp, hns]
        · simp [hbp]
    · simp only [hpq, ↓reduceIte, zero_mul]
      have hcond1 : IsBosonStep p a (incCfg b q hbt) ↔
          (∀ r, r ≠ p → r ≠ q → a.1 r = b.1 r) ∧
          (a.1 p).1 + 1 = (b.1 p).1 ∧ (a.1 q).1 = (b.1 q).1 + 1 := by
        constructor
        · rintro ⟨hr, hp⟩
          refine ⟨fun r hrp hrq => by rw [hr r hrp]; simp [incCfg, hrq], ?_, ?_⟩
          · simpa [incCfg, hpq] using hp
          · have hq := congrArg Fin.val (hr q (Ne.symm hpq))
            simpa [incCfg] using hq
        · rintro ⟨hrest, hp, hq⟩
          refine ⟨fun r hrp => ?_, ?_⟩
          · by_cases hrq : r = q
            · subst hrq; apply Fin.ext; simp [incCfg, hq]
            · simp [incCfg, hrq, hrest r hrp hrq]
          · simp [incCfg, hpq, hp]
      by_cases hc : (∀ r, r ≠ p → r ≠ q → a.1 r = b.1 r) ∧
          (a.1 p).1 + 1 = (b.1 p).1 ∧ (a.1 q).1 = (b.1 q).1 + 1
      · have hbp : 0 < (b.1 p).1 := by omega
        have hstep2 : IsBosonStep q (decCfg b p hbp) a := by
          refine ⟨fun r hrq => ?_, ?_⟩
          · by_cases hrp : r = p
            · subst hrp; apply Fin.ext; simp only [decCfg, ↓reduceIte]; omega
            · simp only [decCfg, hrp, ↓reduceIte]; exact (hc.1 r hrp hrq).symm
          · simp only [decCfg, Ne.symm hpq, ↓reduceIte]; omega
        simp only [hcond1.mpr hc, hbp, hstep2, ↓reduceIte, ↓reduceDIte]
        have hval1 : ((incCfg b q hbt).1 p).1 = (b.1 p).1 := by simp [incCfg, hpq]
        have hval2 : ((incCfg b q hbt).1 q).1 = (b.1 q).1 + 1 := by simp [incCfg]
        rw [hval1, hval2, hc.2.2, mul_comm ((b.1 p).1 : ℝ), sub_self]
      · simp only [mt hcond1.mp hc, ↓reduceIte]
        by_cases hbp : 0 < (b.1 p).1
        · have hns : ¬IsBosonStep q (decCfg b p hbp) a := by
            rintro ⟨hr, hq⟩
            apply hc
            refine ⟨fun r hrp hrq => ?_, ?_, ?_⟩
            · have := hr r hrq; simpa [decCfg, hrp] using this.symm
            · have hp := congrArg Fin.val (hr p hpq)
              simp only [decCfg, ↓reduceIte] at hp; omega
            · simp only [decCfg, Ne.symm hpq, ↓reduceIte] at hq; omega
          simp [hbp, hns]
        · simp [hbp]
  · by_cases hab : a = b <;> simp [hab, hbt]

/-- **Master global bosonic quadratic commutator on ALL of `BosonCfg N K`:**
    `[a_a† a_b, a_m] = -δ_{a,m} a_b` with ZERO boundary truncation even at total occupation `= K`. -/
theorem boson_quad_comm_annihilate {N K : ℕ} (a b m : Fin N) :
    ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * bosonAnnihilate N K m -
      bosonAnnihilate N K m * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) =
      if a = m then -bosonAnnihilate N K b else 0 := by
  -- Helper: closed form of `(a_a† * a_b) u v`
  have hquad : ∀ (u v : BosonCfg N K),
      ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) u v =
        if hvb : 0 < (v.1 b).1 then
          if IsBosonStep a (decCfg v b hvb) u then
            (Real.sqrt (((u.1 a).1 : ℝ) * ((v.1 b).1 : ℝ)) : ℂ)
          else 0
        else 0 := by
    intro u v
    rw [Matrix.mul_apply]
    by_cases hvb : 0 < (v.1 b).1
    · simp only [hvb, ↓reduceDIte]
      rw [Finset.sum_eq_single (decCfg v b hvb)]
      · rw [bosonCreate_apply, bosonAnnihilate_apply,
          ite_eq_left_iff.mpr (fun h => absurd (decCfg_step v b hvb) h)]
        by_cases hst : IsBosonStep a (decCfg v b hvb) u
        · simp only [hst, ↓reduceIte]
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        · simp [hst]
      · intro c _ hne
        rw [bosonAnnihilate_apply, ite_eq_right_iff.mpr (fun h => absurd (eq_decCfg_of_step h hvb) hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hvb, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro c _
      rw [bosonAnnihilate_apply, ite_eq_right_iff.mpr (fun h => absurd (isBosonStep_pos h) hvb), mul_zero]
  ext x y
  rw [Matrix.sub_apply]
  -- Evaluate left term `((a_a† * a_b) * a_m) x y`
  have hL : (((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * bosonAnnihilate N K m) x y =
      if hym : 0 < (y.1 m).1 then
        ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x (decCfg y m hym) *
          (Real.sqrt ((y.1 m).1 : ℝ) : ℂ)
      else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with hym
    · rw [Finset.sum_eq_single (decCfg y m hym)]
      · rw [bosonAnnihilate_apply, if_pos (decCfg_step y m hym)]
      · intro c _ hne
        rw [bosonAnnihilate_apply, if_neg (fun h => hne (eq_decCfg_of_step h hym)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      intro c _
      rw [bosonAnnihilate_apply, if_neg (fun h => hym (isBosonStep_pos h)), mul_zero]
  -- Evaluate right term `(a_m * (a_a† * a_b)) x y`
  have hR : (bosonAnnihilate N K m * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b)) x y =
      if hxt : bosonTotal x < K then
        (Real.sqrt (((x.1 m).1 + 1 : ℕ) : ℝ) : ℂ) *
          ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) (incCfg x m hxt) y
      else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with hxt
    · rw [Finset.sum_eq_single (incCfg x m hxt)]
      · rw [bosonAnnihilate_apply, if_pos (incCfg_step x m hxt)]
        simp [incCfg]
      · intro c _ hne
        rw [bosonAnnihilate_apply, if_neg (fun h => hne (eq_incCfg_of_step h hxt)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      intro c _
      rw [bosonAnnihilate_apply, if_neg (fun h => hxt (isBosonStep_lt_K h)), zero_mul]
  rw [hL, hR]
  -- Case split on `a = m`
  by_cases ham : a = m
  · subst ham
    simp only [↓reduceIte, Matrix.neg_apply, bosonAnnihilate_apply]
    by_cases hxy : IsBosonStep b x y
    · rw [if_pos hxy]
      have hxt : bosonTotal x < K := isBosonStep_lt_K hxy
      have hyb : 0 < (y.1 b).1 := isBosonStep_pos hxy
      -- Evaluate right term on `IsBosonStep b x y`
      have hstepR : IsBosonStep a (decCfg y b hyb) (incCfg x a hxt) := by
        have hdx : decCfg y b hyb = x := (eq_decCfg_of_step hxy hyb).symm
        rw [hdx]
        exact incCfg_step x a hxt
      have hRval : (if hxt' : bosonTotal x < K then
            (Real.sqrt (((x.1 a).1 + 1 : ℕ) : ℝ) : ℂ) *
              ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) (incCfg x a hxt') y
            else 0) =
          (((x.1 a).1 + 1 : ℕ) : ℂ) * (Real.sqrt ((y.1 b).1 : ℝ) : ℂ) := by
        rw [dif_pos hxt, hquad, dif_pos hyb, if_pos hstepR]
        have hinc : ((incCfg x a hxt).1 a).1 = (x.1 a).1 + 1 := by simp [incCfg]
        rw [hinc, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      -- Evaluate left term on `IsBosonStep b x y`
      have hLval : (if hym : 0 < (y.1 a).1 then
            ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x (decCfg y a hym) *
              (Real.sqrt ((y.1 a).1 : ℝ) : ℂ)
            else 0) =
          ((x.1 a).1 : ℂ) * (Real.sqrt ((y.1 b).1 : ℝ) : ℂ) := by
        by_cases hba : b = a
        · subst hba
          rw [dif_pos hyb, hquad]
          have hdx : decCfg y b hyb = x := (eq_decCfg_of_step hxy hyb).symm
          rw [hdx]
          by_cases hxb : 0 < (x.1 b).1
          · rw [dif_pos hxb, if_pos (decCfg_step x b hxb), Real.sqrt_mul_self (Nat.cast_nonneg _)]
            simp
          · have hxb0 : (x.1 b).1 = 0 := by omega
            rw [dif_neg hxb, hxb0]; simp
        · by_cases hya : 0 < (y.1 a).1
          · have hxa_eq : (x.1 a).1 = (y.1 a).1 := by
              have := congrArg Fin.val (hxy.1 a (Ne.symm hba)); exact this
            have hdb : 0 < ((decCfg y a hya).1 b).1 := by simp [decCfg, hba, hyb]
            have hstepL : IsBosonStep a (decCfg (decCfg y a hya) b hdb) x := by
              refine ⟨fun r hra => ?_, ?_⟩
              · by_cases hrb : r = b
                · subst hrb
                  apply Fin.ext
                  simp only [decCfg, hba, ↓reduceIte]
                  have := hxy.2; omega
                · simp only [decCfg, hrb, hra, ↓reduceIte]
                  exact (hxy.1 r hrb).symm
              · simp only [decCfg, Ne.symm hba, ↓reduceIte]; omega
            rw [dif_pos hya, hquad, dif_pos hdb, if_pos hstepL]
            have hdbv : ((decCfg y a hya).1 b).1 = (y.1 b).1 := by simp [decCfg, hba]
            rw [hdbv, hxa_eq, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
              mul_comm (Real.sqrt ((y.1 a).1 : ℝ) : ℂ) (Real.sqrt ((y.1 b).1 : ℝ) : ℂ),
              mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
            simp [mul_comm]
          · have hya0 : (y.1 a).1 = 0 := by omega
            have hxa0 : (x.1 a).1 = 0 := by
              have := congrArg Fin.val (hxy.1 a (Ne.symm hba)); omega
            rw [dif_neg hya, hxa0]; simp
      rw [hLval, hRval]
      push_cast; ring
    · -- `¬IsBosonStep b x y`: both left and right terms vanish
      rw [if_neg hxy, neg_zero]
      have hL0 : (if hym : 0 < (y.1 a).1 then
            ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x (decCfg y a hym) *
              (Real.sqrt ((y.1 a).1 : ℝ) : ℂ)
            else 0) = 0 := by
        split_ifs with hya
        · rw [hquad]
          split_ifs with hdb hstep
          · exfalso; apply hxy
            refine ⟨fun r hrb => ?_, ?_⟩
            · by_cases hra : r = a
              · subst r
                by_cases hba : b = a
                · exact absurd hba.symm hrb
                · apply Fin.ext
                  have h1 := hstep.2
                  simp only [decCfg, Ne.symm hba, ↓reduceIte] at h1
                  omega
              · have h1 := hstep.1 r hra
                simp only [decCfg, hrb, hra, ↓reduceIte] at h1
                exact h1.symm
            · by_cases hba : b = a
              · subst hba
                have h1 := hstep.2
                simp only [decCfg, ↓reduceIte] at h1 hdb
                omega
              · have h1 := congrArg Fin.val (hstep.1 b hba)
                simp only [decCfg, hba, ↓reduceIte] at h1 hdb
                omega
          · simp
          · simp
        · rfl
      have hR0 : (if hxt : bosonTotal x < K then
            (Real.sqrt (((x.1 a).1 + 1 : ℕ) : ℝ) : ℂ) *
              ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) (incCfg x a hxt) y
            else 0) = 0 := by
        split_ifs with hxt
        · rw [hquad]
          split_ifs with hyb hstep
          · exfalso; apply hxy
            have hdec : decCfg y b hyb = x := by
              have h1 := eq_decCfg_of_step hstep (isBosonStep_pos (incCfg_step x a hxt))
              rwa [decCfg_incCfg] at h1
            rw [← hdec]
            exact decCfg_step y b hyb
          · simp
          · simp
        · rfl
      rw [hL0, hR0, sub_zero]
  · -- Case `a ≠ m`: commutator vanishes identically!
    simp only [ham, ↓reduceIte, Matrix.zero_apply]
    apply sub_eq_zero.mpr
    by_cases hbm : b = m
    · -- Subcase `a ≠ m = b`: nonzero iff `y_m ≥ 2`, `x_a = y_a + 1`, `x_m + 2 = y_m`, others equal
      subst hbm
      have hLform : (if hym : 0 < (y.1 b).1 then
            ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x (decCfg y b hym) *
              (Real.sqrt ((y.1 b).1 : ℝ) : ℂ)
            else 0) =
          if (∀ r, r ≠ a → r ≠ b → x.1 r = y.1 r) ∧
             (x.1 a).1 = (y.1 a).1 + 1 ∧ (x.1 b).1 + 2 = (y.1 b).1 then
            (Real.sqrt ((((y.1 a).1 + 1 : ℕ) : ℝ) * (((y.1 b).1 - 1 : ℕ) : ℝ) * ((y.1 b).1 : ℝ)) : ℂ)
          else 0 := by
        split_ifs with hym hcond
        · rw [hquad]
          have hdb : 0 < ((decCfg y b hym).1 b).1 := by simp only [decCfg, ↓reduceIte]; omega
          have hstep : IsBosonStep a (decCfg (decCfg y b hym) b hdb) x := by
            refine ⟨fun r hra => ?_, ?_⟩
            · by_cases hrb : r = b
              · subst hrb; apply Fin.ext; simp only [decCfg, ↓reduceIte]; omega
              · simp only [decCfg, hrb, ↓reduceIte]; exact (hcond.1 r hra hrb).symm
            · simp only [decCfg, ham, ↓reduceIte]; omega
          rw [dif_pos hdb, if_pos hstep]
          have hdbv : ((decCfg y b hym).1 b).1 = (y.1 b).1 - 1 := by simp [decCfg]
          rw [hdbv, hcond.2.1, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        · rw [hquad]
          split_ifs with hdb hstep
          · exfalso; apply hcond
            refine ⟨fun r hra hrb => ?_, ?_, ?_⟩
            · have := hstep.1 r hra; simp only [decCfg, hrb, ↓reduceIte] at this; exact this.symm
            · have := hstep.2; simp only [decCfg, ham, ↓reduceIte] at this; omega
            · have := congrArg Fin.val (hstep.1 b (Ne.symm ham))
              simp only [decCfg, ↓reduceIte] at this hdb; omega
          · simp
          · simp
        · exfalso; omega
        · rfl
      have hRform : (if hxt : bosonTotal x < K then
            (Real.sqrt (((x.1 b).1 + 1 : ℕ) : ℝ) : ℂ) *
              ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) (incCfg x b hxt) y
            else 0) =
          if (∀ r, r ≠ a → r ≠ b → x.1 r = y.1 r) ∧
             (x.1 a).1 = (y.1 a).1 + 1 ∧ (x.1 b).1 + 2 = (y.1 b).1 then
            (Real.sqrt ((((y.1 a).1 + 1 : ℕ) : ℝ) * (((y.1 b).1 - 1 : ℕ) : ℝ) * ((y.1 b).1 : ℝ)) : ℂ)
          else 0 := by
        by_cases hxt : bosonTotal x < K
        · simp only [hxt, ↓reduceDIte]
          by_cases hcond : (∀ r, r ≠ a → r ≠ b → x.1 r = y.1 r) ∧
              (x.1 a).1 = (y.1 a).1 + 1 ∧ (x.1 b).1 + 2 = (y.1 b).1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hquad]
            have hyb : 0 < (y.1 b).1 := by omega
            have hstep : IsBosonStep a (decCfg y b hyb) (incCfg x b hxt) := by
              refine ⟨fun r hra => ?_, ?_⟩
              · by_cases hrb : r = b
                · subst hrb; apply Fin.ext; simp only [decCfg, incCfg, ↓reduceIte]; omega
                · simp only [decCfg, incCfg, hrb, ↓reduceIte]; exact (hcond.1 r hra hrb).symm
              · simp only [decCfg, incCfg, ham, ↓reduceIte]; omega
            simp only [hyb, hstep, ↓reduceDIte, ↓reduceIte]
            have hxa : ((incCfg x b hxt).1 a).1 = (y.1 a).1 + 1 := by simp [incCfg, ham, hcond.2.1]
            have hxb : (x.1 b).1 + 1 = (y.1 b).1 - 1 := by omega
            have hsq : (((x.1 b).1 + 1 : ℕ) : ℝ) * ((((incCfg x b hxt).1 a).1 : ℝ) * ((y.1 b).1 : ℝ)) =
                (((y.1 a).1 + 1 : ℕ) : ℝ) * (((y.1 b).1 - 1 : ℕ) : ℝ) * ((y.1 b).1 : ℝ) := by
              rw [hxa, hxb]; push_cast; ring
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), hsq]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), hquad]
            split_ifs with hyb hstep
            · exfalso; apply hcond
              refine ⟨fun r hra hrb => ?_, ?_, ?_⟩
              · have := hstep.1 r hra; simp only [decCfg, incCfg, hrb, ↓reduceIte] at this; exact this.symm
              · have := hstep.2; simp only [decCfg, incCfg, ham, ↓reduceIte] at this; omega
              · have := congrArg Fin.val (hstep.1 b (Ne.symm ham))
                simp only [decCfg, incCfg, ↓reduceIte] at this; omega
            · simp
            · simp
        · simp only [hxt, ↓reduceDIte]
          by_cases hcond : (∀ r, r ≠ a → r ≠ b → x.1 r = y.1 r) ∧
              (x.1 a).1 = (y.1 a).1 + 1 ∧ (x.1 b).1 + 2 = (y.1 b).1
          · exfalso
            have htot : bosonTotal x + 1 = bosonTotal y := by
              unfold bosonTotal
              have hmem_a : a ∈ Finset.univ := Finset.mem_univ a
              have hmem_b : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm ham, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hmem_a, ← Finset.add_sum_erase _ _ hmem_b,
                  ← Finset.add_sum_erase _ _ hmem_a, ← Finset.add_sum_erase _ _ hmem_b]
              have hrest : ∑ r ∈ (Finset.univ.erase a).erase b, (x.1 r).1 =
                  ∑ r ∈ (Finset.univ.erase a).erase b, (y.1 r).1 := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hrb : r ≠ b := Finset.ne_of_mem_erase hr
                have hra : r ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                rw [hcond.1 r hra hrb]
              rw [hrest]; omega
            have hy := y.2; unfold bosonTotal at htot hxt; omega
          · simp [hcond]
      rw [hLform, hRform]
    · -- Subcase `a ≠ m` and `b ≠ m`
      by_cases hab : a = b
      · subst hab
        -- `a = b ≠ m`: `a_a† a_a` is diagonal `y_a`, commutes with `a_m`
        rw [bosonCreate_mul_annihilate_same]
        simp only [bosonNum, Matrix.diagonal_apply]
        by_cases hstep : IsBosonStep m x y
        · have hym : 0 < (y.1 m).1 := isBosonStep_pos hstep
          have hxt : bosonTotal x < K := isBosonStep_lt_K hstep
          have hdx : x = decCfg y m hym := eq_decCfg_of_step hstep hym
          have hiy : incCfg x m hxt = y := (eq_incCfg_of_step hstep hxt).symm
          simp only [hym, hxt, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr (fun h => absurd hdx h),
              ite_eq_left_iff.mpr (fun h => absurd hiy h)]
          have hia : ((incCfg x m hxt).1 a).1 = (x.1 a).1 := by simp [incCfg, ham]
          have hxm : (x.1 m).1 + 1 = (y.1 m).1 := hstep.2
          rw [hia, hxm, mul_comm]
        · have hL0 : (if hym : 0 < (y.1 m).1 then
              (if x = decCfg y m hym then ((x.1 a).1 : ℂ) else 0) *
                (Real.sqrt ((y.1 m).1 : ℝ) : ℂ) else 0) = 0 := by
            by_cases hym : 0 < (y.1 m).1
            · have hne : x ≠ decCfg y m hym := fun hdx => hstep (hdx ▸ decCfg_step y m hym)
              simp [hym, hne]
            · simp [hym]
          have hR0 : (if hxt : bosonTotal x < K then
              (Real.sqrt (((x.1 m).1 + 1 : ℕ) : ℝ) : ℂ) *
                (if incCfg x m hxt = y then (((incCfg x m hxt).1 a).1 : ℂ) else 0) else 0) = 0 := by
            by_cases hxt : bosonTotal x < K
            · have hne : incCfg x m hxt ≠ y := fun hiy => hstep (hiy ▸ incCfg_step x m hxt)
              simp [hxt, hne]
            · simp [hxt]
          exact hL0.trans hR0.symm
      · -- Subcase `a, b, m` pairwise distinct
        let cond : Prop :=
          (∀ r, r ≠ a → r ≠ b → r ≠ m → x.1 r = y.1 r) ∧
          (x.1 a).1 = (y.1 a).1 + 1 ∧ (x.1 b).1 + 1 = (y.1 b).1 ∧ (x.1 m).1 + 1 = (y.1 m).1
        have hLform : (if hym : 0 < (y.1 m).1 then
              ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x (decCfg y m hym) *
                (Real.sqrt ((y.1 m).1 : ℝ) : ℂ)
              else 0) =
            if cond then
              (Real.sqrt ((((y.1 a).1 + 1 : ℕ) : ℝ) * ((y.1 b).1 : ℝ) * ((y.1 m).1 : ℝ)) : ℂ)
            else 0 := by
          split_ifs with hym hc
          · rw [hquad]
            have hdb : 0 < ((decCfg y m hym).1 b).1 := by simp only [decCfg, hbm, ↓reduceIte]; omega
            have hstep : IsBosonStep a (decCfg (decCfg y m hym) b hdb) x := by
              refine ⟨fun r hra => ?_, ?_⟩
              · by_cases hrb : r = b
                · subst hrb; apply Fin.ext; simp only [decCfg, hbm, ↓reduceIte]; omega
                · by_cases hrm : r = m
                  · subst hrm; apply Fin.ext; simp only [decCfg, Ne.symm hbm, ↓reduceIte]; omega
                  · simp only [decCfg, hrb, hrm, ↓reduceIte]; exact (hc.1 r hra hrb hrm).symm
              · simp only [decCfg, hab, ham, ↓reduceIte]; omega
            rw [dif_pos hdb, if_pos hstep]
            have hdbv : ((decCfg y m hym).1 b).1 = (y.1 b).1 := by simp [decCfg, hbm]
            rw [hdbv, hc.2.1, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
          · rw [hquad]
            split_ifs with hdb hstep
            · exfalso; apply hc
              refine ⟨fun r hra hrb hrm => ?_, ?_, ?_, ?_⟩
              · have := hstep.1 r hra; simp only [decCfg, hrb, hrm, ↓reduceIte] at this; exact this.symm
              · have := hstep.2; simp only [decCfg, hab, ham, ↓reduceIte] at this; omega
              · have := congrArg Fin.val (hstep.1 b (Ne.symm hab))
                simp only [decCfg, hbm, ↓reduceIte] at this hdb; omega
              · have := congrArg Fin.val (hstep.1 m (Ne.symm ham))
                simp only [decCfg, Ne.symm hbm, ↓reduceIte] at this; omega
            · simp
            · simp
          · exfalso; omega
          · rfl
        have hRform : (if hxt : bosonTotal x < K then
              (Real.sqrt (((x.1 m).1 + 1 : ℕ) : ℝ) : ℂ) *
                ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) (incCfg x m hxt) y
              else 0) =
            if cond then
              (Real.sqrt ((((y.1 a).1 + 1 : ℕ) : ℝ) * ((y.1 b).1 : ℝ) * ((y.1 m).1 : ℝ)) : ℂ)
            else 0 := by
          by_cases hxt : bosonTotal x < K
          · simp only [hxt, ↓reduceDIte]
            by_cases hc : cond
            · simp only [hc, ↓reduceIte]
              rw [hquad]
              have hyb : 0 < (y.1 b).1 := by omega
              have hstep : IsBosonStep a (decCfg y b hyb) (incCfg x m hxt) := by
                refine ⟨fun r hra => ?_, ?_⟩
                · by_cases hrb : r = b
                  · subst hrb; apply Fin.ext; simp only [decCfg, incCfg, hbm, ↓reduceIte]; omega
                  · by_cases hrm : r = m
                    · subst hrm; apply Fin.ext; simp only [decCfg, incCfg, Ne.symm hbm, ↓reduceIte]; omega
                    · simp only [decCfg, incCfg, hrb, hrm, ↓reduceIte]; exact (hc.1 r hra hrb hrm).symm
                · simp only [decCfg, incCfg, hab, ham, ↓reduceIte]; omega
              simp only [hyb, hstep, ↓reduceDIte, ↓reduceIte]
              have hxa : ((incCfg x m hxt).1 a).1 = (y.1 a).1 + 1 := by simp [incCfg, ham, hc.2.1]
              rw [hxa, hc.2.2.2, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
              congr 2; push_cast; ring
            · simp only [hc, ↓reduceIte]
              rw [hquad]
              split_ifs with hyb hstep
              · exfalso; apply hc
                refine ⟨fun r hra hrb hrm => ?_, ?_, ?_, ?_⟩
                · have := hstep.1 r hra; simp only [decCfg, incCfg, hrb, hrm, ↓reduceIte] at this; exact this.symm
                · have := hstep.2; simp only [decCfg, incCfg, hab, ham, ↓reduceIte] at this; omega
                · have := congrArg Fin.val (hstep.1 b (Ne.symm hab))
                  simp only [decCfg, incCfg, hbm, ↓reduceIte] at this; omega
                · have := congrArg Fin.val (hstep.1 m (Ne.symm ham))
                  simp only [decCfg, incCfg, Ne.symm hbm, ↓reduceIte] at this; omega
              · simp
              · simp
          · simp only [hxt, ↓reduceDIte]
            by_cases hc : cond
            · exfalso
              have htot : bosonTotal x + 1 = bosonTotal y := by
                unfold bosonTotal
                have hma : a ∈ Finset.univ := Finset.mem_univ a
                have hmb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
                have hmm : m ∈ (Finset.univ.erase a).erase b :=
                  Finset.mem_erase.mpr ⟨Ne.symm hbm, Finset.mem_erase.mpr ⟨Ne.symm ham, Finset.mem_univ m⟩⟩
                rw [← Finset.add_sum_erase _ _ hma, ← Finset.add_sum_erase _ _ hmb,
                    ← Finset.add_sum_erase _ _ hmm,
                    ← Finset.add_sum_erase _ _ hma, ← Finset.add_sum_erase _ _ hmb,
                    ← Finset.add_sum_erase _ _ hmm]
                have hrest : ∑ r ∈ ((Finset.univ.erase a).erase b).erase m, (x.1 r).1 =
                    ∑ r ∈ ((Finset.univ.erase a).erase b).erase m, (y.1 r).1 := by
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hrm : r ≠ m := Finset.ne_of_mem_erase hr
                  have hrb : r ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                  have hra : r ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
                  rw [hc.1 r hra hrb hrm]
                rw [hrest]; omega
              have hy := y.2; unfold bosonTotal at htot hxt; omega
            · simp [hc]
        rw [hLform, hRform]

/-- Adjoint master commutator `[a_a† a_b, a_m†] = δ_{b,m} a_a†` globally on `BosonCfg N K`. -/
lemma boson_quad_comm_create {N K : ℕ} (a b m : Fin N) :
    ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K m)ᴴ -
      (bosonAnnihilate N K m)ᴴ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) =
      if b = m then (bosonAnnihilate N K a)ᴴ else 0 := by
  have h := congrArg Matrix.conjTranspose (boson_quad_comm_annihilate (N := N) (K := K) b a m)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h
  have hneg : ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K m)ᴴ -
      (bosonAnnihilate N K m)ᴴ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) =
      -((bosonAnnihilate N K m)ᴴ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) -
        ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K m)ᴴ) := by abel
  rw [hneg]
  have h' : (bosonAnnihilate N K m)ᴴ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) -
      ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K m)ᴴ =
      (if b = m then -bosonAnnihilate N K a else 0)ᴴ := by
    simpa [Matrix.mul_assoc] using h
  rw [h']
  split_ifs <;> simp

/-- Bilinear bosonic operators on disjoint mode pairs commute globally on `BosonCfg N K`. -/
lemma boson_quad_comm_disjoint {N K : ℕ} {a b c d : Fin N}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) *
      ((bosonAnnihilate N K c)ᴴ * bosonAnnihilate N K d) =
    ((bosonAnnihilate N K c)ᴴ * bosonAnnihilate N K d) *
      ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) := by
  have hc : ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K c)ᴴ =
      (bosonAnnihilate N K c)ᴴ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) :=
    sub_eq_zero.mp (by simpa [hbc] using boson_quad_comm_create (N := N) (K := K) a b c)
  have hd : ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * bosonAnnihilate N K d =
      bosonAnnihilate N K d * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) :=
    sub_eq_zero.mp (by simpa [had] using boson_quad_comm_annihilate (N := N) (K := K) a b d)
  calc ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) *
        ((bosonAnnihilate N K c)ᴴ * bosonAnnihilate N K d)
      = (((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * (bosonAnnihilate N K c)ᴴ) *
        bosonAnnihilate N K d := (Matrix.mul_assoc _ _ _).symm
    _ = (bosonAnnihilate N K c)ᴴ * (((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) *
        bosonAnnihilate N K d) := by rw [hc, Matrix.mul_assoc]
    _ = ((bosonAnnihilate N K c)ᴴ * bosonAnnihilate N K d) *
        ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) := by rw [hd, Matrix.mul_assoc]

/-- Exact total-boson-number conservation of every bilinear operator `a_a† a_b`. -/
lemma boson_quad_comm_totalNum {N K : ℕ} (a b : Fin N) :
    ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * bosonTotalNum N K =
      bosonTotalNum N K * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) := by
  ext x y
  rw [bosonTotalNum, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hzero : ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) x y = 0
  · simp [hzero]
  · rw [Matrix.mul_apply] at hzero
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzero
    have h1 : (bosonAnnihilate N K a)ᴴ x c ≠ 0 := left_ne_zero_of_mul hc
    have h2 : bosonAnnihilate N K b c y ≠ 0 := right_ne_zero_of_mul hc
    rw [bosonCreate_apply] at h1
    rw [bosonAnnihilate_apply] at h2
    have hs1 : IsBosonStep a c x := by by_contra hn; exact h1 (if_neg hn)
    have hs2 : IsBosonStep b c y := by by_contra hn; exact h2 (if_neg hn)
    have htot : bosonTotal x = bosonTotal y := by
      have ht1 := isBosonStep_total hs1
      have ht2 := isBosonStep_total hs2
      omega
    rw [htot, mul_comm]

/-- Operator-norm bound `‖bosonAnnihilate N K p‖ ≤ √K`. -/
lemma bosonAnnihilate_opNorm_le (N K : ℕ) (p : Fin N) :
    ‖bosonAnnihilate N K p‖ ≤ Real.sqrt (K : ℝ) := by
  have hsq_nn : 0 ≤ Real.sqrt (K : ℝ) := Real.sqrt_nonneg _
  refine le_trans (schur_test_opNorm_le _ hsq_nn hsq_nn ?_ ?_) (by rw [Real.sqrt_mul_self hsq_nn])
  · intro a
    by_cases hat : bosonTotal a < K
    · rw [Finset.sum_eq_single (incCfg a p hat)]
      · rw [bosonAnnihilate_apply, if_pos (incCfg_step a p hat), Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hle : ((incCfg a p hat).1 p).1 ≤ K :=
          (bosonOcc_le_total (incCfg a p hat) p).trans (incCfg a p hat).2
        exact_mod_cast hle
      · intro b _ hne
        rw [bosonAnnihilate_apply, if_neg (fun h => hne (eq_incCfg_of_step h hat)), norm_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact hsq_nn
      · intro b _
        rw [bosonAnnihilate_apply, if_neg (fun h => hat (isBosonStep_lt_K h)), norm_zero]
  · intro b
    by_cases hbp : 0 < (b.1 p).1
    · rw [Finset.sum_eq_single (decCfg b p hbp)]
      · rw [bosonAnnihilate_apply, if_pos (decCfg_step b p hbp), Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hle : (b.1 p).1 ≤ K := (bosonOcc_le_total b p).trans b.2
        exact_mod_cast hle
      · intro a _ hne
        rw [bosonAnnihilate_apply, if_neg (fun h => hne (eq_decCfg_of_step h hbp)), norm_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact hsq_nn
      · intro a _
        rw [bosonAnnihilate_apply, if_neg (fun h => hbp (isBosonStep_pos h)), norm_zero]

lemma bosonCreate_mul_annihilate_opNorm_le (N K : ℕ) (a b : Fin N) :
    ‖(bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b‖ ≤ (K : ℝ) := by
  have ha : ‖(bosonAnnihilate N K a)ᴴ‖ ≤ Real.sqrt (K : ℝ) := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact bosonAnnihilate_opNorm_le N K a
  have hb := bosonAnnihilate_opNorm_le N K b
  calc ‖(bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b‖
      ≤ ‖(bosonAnnihilate N K a)ᴴ‖ * ‖bosonAnnihilate N K b‖ := norm_mul_le _ _
    _ ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
        mul_le_mul ha hb (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)

/-! ### Explicit Hard-Core Boson / Qubit Operators on `Fin N → Bool` (NO `jwSign`!) -/

/-- Hard-core bosonic annihilation operator on `Fin N → Bool` with **NO Jordan–Wigner sign string**. -/
def hardCoreAnnihilate {N : ℕ} (p : Fin N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun a b => if b p = true ∧ a = Function.update b p false then 1 else 0

/-- Exact commutativity `[a_p, a_q] = 0` for hard-core bosonic annihilation operators (NO sign!). -/
theorem hardCoreAnnihilate_comm {N : ℕ} (p q : Fin N) :
    hardCoreAnnihilate p * hardCoreAnnihilate q =
      hardCoreAnnihilate q * hardCoreAnnihilate p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · ext a b
    have hmul : ∀ (u v : Fin N), u ≠ v →
        (hardCoreAnnihilate u * hardCoreAnnihilate v) a b =
        if b u = true ∧ b v = true ∧
           a = Function.update (Function.update b v false) u false then 1 else 0 := by
      intro u v huv
      rw [Matrix.mul_apply]
      by_cases hbv : b v = true
      · rw [Finset.sum_eq_single (Function.update b v false)]
        · simp only [hardCoreAnnihilate, Matrix.of_apply, hbv, true_and, ↓reduceIte, mul_one,
            Function.update_of_ne huv]
        · intro c _ hne
          simp [hardCoreAnnihilate, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [hbv]
        · intro c _; simp [hardCoreAnnihilate, hbv]
    rw [hmul p q hpq, hmul q p (Ne.symm hpq)]
    have hupd : Function.update (Function.update b q false) p false =
        Function.update (Function.update b p false) q false :=
      Function.update_comm (Ne.symm hpq) false false b
    rw [hupd]
    by_cases hp : b p = true <;> by_cases hq : b q = true <;> simp [hp, hq]

/-- Exact distinct-mode commutativity `[a_p, a_q†] = 0` (`p ≠ q`) for hard-core bosons (NO sign!). -/
theorem hardCoreAnnihilate_comm_create_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    hardCoreAnnihilate p * (hardCoreAnnihilate q)ᴴ =
      (hardCoreAnnihilate q)ᴴ * hardCoreAnnihilate p := by
  ext a b
  have h1 : (hardCoreAnnihilate p * (hardCoreAnnihilate q)ᴴ) a b =
      if b p = true ∧ b q = false ∧
         a = Function.update (Function.update b q true) p false then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases hbq : b q = false
    · rw [Finset.sum_eq_single (Function.update b q true)]
      · have hb_back : b = Function.update (Function.update b q true) q false := by
          ext r; by_cases hr : r = q
          · subst hr; simp [hbq]
          · simp [Function.update_of_ne hr]
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply,
          Function.update_self, hb_back.symm, true_and, ↓reduceIte, star_one, mul_one,
          Function.update_of_ne hpq, hbq]
      · intro c _ hne
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hneg : ¬(c q = true ∧ b = Function.update c q false) := by
          rintro ⟨hcq, heq⟩
          apply hne; ext r; by_cases hr : r = q
          · subst hr; simp [hcq]
          · have := congrFun heq r; simpa [Function.update_of_ne hr] using this.symm
        simp [hneg]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hbq]
      · intro c _
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hneg : ¬(c q = true ∧ b = Function.update c q false) := by
          rintro ⟨_, heq⟩; have := congrFun heq q; simp at this; exact hbq this
        simp [hneg]
  have h2 : ((hardCoreAnnihilate q)ᴴ * hardCoreAnnihilate p) a b =
      if b p = true ∧ b q = false ∧
         a = Function.update (Function.update b p false) q true then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases hbp : b p = true
    · rw [Finset.sum_eq_single (Function.update b p false)]
      · simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply, hbp,
          true_and, ↓reduceIte, mul_one]
        have hcond : (a q = true ∧ Function.update b p false = Function.update a q false) ↔
            (b q = false ∧ a = Function.update (Function.update b p false) q true) := by
          constructor
          · rintro ⟨haq, heq⟩
            have hbq : b q = false := by
              have := congrFun heq q; simpa [Function.update_of_ne (Ne.symm hpq)] using this
            refine ⟨hbq, ?_⟩
            ext r; by_cases hr : r = q
            · subst hr; simp [haq]
            · have := congrFun heq r; simpa [Function.update_of_ne hr] using this.symm
          · rintro ⟨hbq, rfl⟩
            refine ⟨by simp, ?_⟩
            ext r; by_cases hr : r = q
            · subst hr; simp [Function.update_of_ne (Ne.symm hpq), hbq]
            · simp [Function.update_of_ne hr]
        by_cases hL : a q = true ∧ Function.update b p false = Function.update a q false
        · rw [ite_eq_left_iff.mpr (fun h => absurd hL h),
              ite_eq_left_iff.mpr (fun h => absurd (hcond.mp hL) h), star_one]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hL),
              ite_eq_right_iff.mpr (fun h => absurd (hcond.mpr h) hL), star_zero]
      · intro c _ hne; simp [hardCoreAnnihilate, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hbp]
      · intro c _; simp [hardCoreAnnihilate, hbp]
  rw [h1, h2, Function.update_comm hpq false true b]

/-- Hard-core qubit relation `a_p† a_p + a_p a_p† = 1` on `Fin N → Bool`. -/
theorem hardCoreAnnihilate_qubit_rel {N : ℕ} (p : Fin N) :
    (hardCoreAnnihilate p)ᴴ * hardCoreAnnihilate p +
      hardCoreAnnihilate p * (hardCoreAnnihilate p)ᴴ = 1 := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
  have h1 : ∑ c : Fin N → Bool, (hardCoreAnnihilate p)ᴴ a c * hardCoreAnnihilate p c b =
      if a = b ∧ b p = true then 1 else 0 := by
    by_cases hbp : b p = true
    · rw [Finset.sum_eq_single (Function.update b p false)]
      · simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply, hbp,
          true_and, ↓reduceIte, mul_one]
        have hiff : (a p = true ∧ Function.update b p false = Function.update a p false) ↔ a = b := by
          constructor
          · rintro ⟨hap, heq⟩; ext r; by_cases hr : r = p
            · subst hr; rw [hap, hbp]
            · have := congrFun heq r; simpa [Function.update_of_ne hr] using this.symm
          · rintro rfl; exact ⟨hbp, rfl⟩
        split_ifs with hL hR <;> simp_all
      · intro c _ hne; simp [hardCoreAnnihilate, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hbp]
      · intro c _; simp [hardCoreAnnihilate, hbp]
  have h2 : ∑ c : Fin N → Bool, hardCoreAnnihilate p a c * (hardCoreAnnihilate p)ᴴ c b =
      if a = b ∧ b p = false then 1 else 0 := by
    by_cases hbp : b p = false
    · rw [Finset.sum_eq_single (Function.update b p true)]
      · have hb_back : b = Function.update (Function.update b p true) p false := by
          ext r; by_cases hr : r = p
          · subst hr; simp [hbp]
          · simp [Function.update_of_ne hr]
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply,
          Function.update_self, hb_back.symm, true_and, ↓reduceIte, star_one, mul_one, hbp]
        by_cases hab : a = b <;> simp [hab]
      · intro c _ hne
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hneg : ¬(c p = true ∧ b = Function.update c p false) := by
          rintro ⟨hcp, heq⟩; apply hne; ext r; by_cases hr : r = p
          · subst hr; simp [hcp]
          · have := congrFun heq r; simpa [Function.update_of_ne hr] using this.symm
        simp [hneg]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hbp]
      · intro c _
        simp only [hardCoreAnnihilate, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hneg : ¬(c p = true ∧ b = Function.update c p false) := by
          rintro ⟨_, heq⟩; have := congrFun heq p; simp at this; exact hbp this
        simp [hneg]
  rw [h1, h2]
  by_cases hab : a = b <;> cases hbp : b p <;> simp [hab, hbp]

/-- Isometric embedding of `{c : Fin N → Bool // ∑ c ≤ K}` into `BosonCfg N K` (`K ≥ 1`). -/
def embedHardCore {N K : ℕ} (hK : 1 ≤ K)
    (c : { f : Fin N → Bool // (∑ p : Fin N, if f p then 1 else 0) ≤ K }) : BosonCfg N K :=
  ⟨fun p => if c.1 p then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
    simpa [apply_ite Fin.val] using c.2⟩

/-- Exact entry-for-entry agreement of `bosonAnnihilate` with `hardCoreAnnihilate` on the
    single-occupancy subspace `{c : Fin N → Bool // ∑ c ≤ K}`. -/
theorem bosonAnnihilate_agrees_hardCore {N K : ℕ} (hK : 1 ≤ K) (p : Fin N)
    (a b : { f : Fin N → Bool // (∑ r : Fin N, if f r then 1 else 0) ≤ K }) :
    bosonAnnihilate N K p (embedHardCore hK a) (embedHardCore hK b) =
      hardCoreAnnihilate p a.1 b.1 := by
  rw [bosonAnnihilate_apply, hardCoreAnnihilate, Matrix.of_apply]
  have hiff : IsBosonStep p (embedHardCore hK a) (embedHardCore hK b) ↔
      (b.1 p = true ∧ a.1 = Function.update b.1 p false) := by
    constructor
    · rintro ⟨h1, h2⟩
      have hbp : b.1 p = true := by
        cases h : b.1 p <;> simp [embedHardCore, h] at h2 ⊢
      have hap : a.1 p = false := by
        cases h : a.1 p <;> simp [embedHardCore, h, hbp] at h2 ⊢
      refine ⟨hbp, ?_⟩
      ext q; by_cases hq : q = p
      · subst hq; simp [hap]
      · have hq' := congrArg Fin.val (h1 q hq)
        simp only [Function.update_of_ne hq]
        cases ha : a.1 q <;> cases hb : b.1 q <;> simp [embedHardCore, ha, hb] at hq' ⊢
    · rintro ⟨hbp, haeq⟩
      refine ⟨fun q hq => ?_, ?_⟩
      · simp [embedHardCore, haeq, Function.update_of_ne hq]
      · simp [embedHardCore, haeq, hbp]
  by_cases h1 : IsBosonStep p (embedHardCore hK a) (embedHardCore hK b)
  · have h2 := hiff.mp h1
    have hbp : b.1 p = true := h2.1
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd h2 h)]
    simp [embedHardCore, hbp]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) h1)]

end BosonFockSpace

/-! ## Part 2: Exact Multi-Boson Quadratic Evolution, Permutation Action & No-Bunching -/

section BosonQuadraticEvolution

private lemma boson_commute_exp_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = B * A) :
    NormedSpace.exp A * B = B * NormedSpace.exp A := by
  have hpow : ∀ k : ℕ, A ^ k * B = B * A ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let fL : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X * B
        map_add' := fun X Y => Matrix.add_mul X Y B
        map_smul' := fun c X => Matrix.smul_mul c X B }
  let fR : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => B * X
        map_add' := fun X Y => Matrix.mul_add B X Y
        map_smul' := fun c X => Matrix.mul_smul B c X }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) A)
  change fL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) =
    fR (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [fL.map_tsum hsum, fR.map_tsum hsum]
  congr 1; funext k
  change (((k.factorial : ℂ)⁻¹) • A ^ k) * B = B * (((k.factorial : ℂ)⁻¹) • A ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

private lemma boson_fockEvol_comm_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H B : Matrix ι ι ℂ} (hcomm : H * B = B * H) (t : ℝ) :
    fockEvol H t * B = B * fockEvol H t := by
  unfold fockEvol heat
  apply boson_commute_exp_left
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, hcomm]

private lemma boson_hasDerivAt_fockEvol_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H r) (((-I) • H) * fockEvol H s) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hcomm : NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((s : ℂ) • ((-I) • H)) := by
    apply boson_commute_exp_left
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  have hfun : (fun r : ℝ => fockEvol H r) =
      (fun z : ℂ => NormedSpace.exp (z • ((-I) • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  have hder : ((-I) • H) * fockEvol H s =
      NormedSpace.exp ((s : ℂ) • ((-I) • H)) * ((-I) • H) := by
    rw [hcomm]; unfold fockEvol heat; congr 2
    rw [smul_smul, smul_neg, ← neg_smul]; congr 1; ring
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

private lemma boson_hasDerivAt_fockEvol_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fockEvol H (-r)) (fockEvol H (-s) * (I • H)) s := by
  have ha : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H)) (s : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (s : ℂ)
  have hb := (ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
  have hfun : (fun r : ℝ => fockEvol H (-r)) =
      (fun z : ℂ => NormedSpace.exp (z • (I • H))) ∘ (Complex.ofReal : ℝ → ℂ) := by
    funext u; simp only [Function.comp_apply]; unfold fockEvol heat; congr 1
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  have hder : fockEvol H (-s) * (I • H) = NormedSpace.exp ((s : ℂ) • (I • H)) * (I • H) := by
    unfold fockEvol heat; congr 2
    rw [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  rw [hfun, hder]
  simpa [Complex.ofRealCLM_apply] using hb

/-- General second-quantized bosonic quadratic Hamiltonian `∑_{a,b} h_{ab} a_a† a_b` on `BosonCfg N K`. -/
noncomputable def bosonQuadHam (N K : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  ∑ a : Fin N, ∑ b : Fin N,
    (h a b) • ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b)

lemma bosonQuadHam_isHermitian (N K : ℕ) (h : Matrix (Fin N) (Fin N) ℂ)
    (hh : h.IsHermitian) : (bosonQuadHam N K h).IsHermitian := by
  show (bosonQuadHam N K h)ᴴ = bosonQuadHam N K h
  unfold bosonQuadHam
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hab : star (h a b) = h b a := by
    have := congrFun (congrFun hh.eq b) a
    simpa [Matrix.conjTranspose_apply] using this
  rw [hab]

lemma bosonQuadHam_comm_totalNum (N K : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) :
    bosonQuadHam N K h * bosonTotalNum N K = bosonTotalNum N K * bosonQuadHam N K h := by
  unfold bosonQuadHam
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, boson_quad_comm_totalNum]

lemma bosonQuadHam_comm_annihilate (N K : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) (m : Fin N) :
    bosonQuadHam N K h * bosonAnnihilate N K m -
      bosonAnnihilate N K m * bosonQuadHam N K h =
      -∑ b : Fin N, (h m b) • bosonAnnihilate N K b := by
  unfold bosonQuadHam
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ a : Fin N,
      (∑ b : Fin N, (h a b) • ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b)) *
          bosonAnnihilate N K m -
        bosonAnnihilate N K m *
          (∑ b : Fin N, (h a b) • ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b)) =
      if a = m then -∑ b : Fin N, (h m b) • bosonAnnihilate N K b else 0 := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ b : Fin N,
        (h a b) • ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) *
            bosonAnnihilate N K m -
          bosonAnnihilate N K m *
            ((h a b) • ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b)) =
        if a = m then -((h m b) • bosonAnnihilate N K b) else 0 := by
      intro b
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, boson_quad_comm_annihilate]
      by_cases ham : a = m
      · subst ham; simp [smul_neg]
      · simp [ham]
    simp_rw [hterm]
    split_ifs with ham
    · rw [Finset.sum_neg_distrib]
    · simp
  simp_rw [hinner]
  simp

/-- **Exact Heisenberg evolution of bosonic annihilation operators under ANY Hermitian quadratic
    Hamiltonian `bosonQuadHam N K h` on `BosonCfg N K`:**
    `(fockEvol (bosonQuadHam N K h) t)ᴴ * a_m * fockEvol (bosonQuadHam N K h) t = ∑ b, (fockEvol h t m b) • a_b`. -/
theorem fockEvol_bosonQuadHam_conj_annihilate (N K : ℕ)
    (h : Matrix (Fin N) (Fin N) ℂ) (hh : h.IsHermitian) (m : Fin N) (t : ℝ) :
    (fockEvol (bosonQuadHam N K h) t)ᴴ * bosonAnnihilate N K m *
      fockEvol (bosonQuadHam N K h) t =
      ∑ b : Fin N, (fockEvol h t m b) • bosonAnnihilate N K b := by
  set H := bosonQuadHam N K h
  have hH : H.IsHermitian := bosonQuadHam_isHermitian N K h hh
  let M : ℝ → Matrix (BosonCfg N K) (BosonCfg N K) ℂ := fun s =>
    ∑ b : Fin N, (fockEvol h s m b) • bosonAnnihilate N K b
  let A : ℝ → Matrix (BosonCfg N K) (BosonCfg N K) ℂ := fun s =>
    fockEvol H s * M s * fockEvol H (-s)
  have hM_deriv : ∀ s : ℝ, HasDerivAt M
      (∑ b : Fin N, ((fockEvol h s * ((-I) • h)) m b) • bosonAnnihilate N K b) s := by
    intro s
    have hsp : HasDerivAt (fun r : ℝ => fockEvol h r) (fockEvol h s * ((-I) • h)) s := by
      have hd := boson_hasDerivAt_fockEvol_pos h s
      have hc : ((-I) • h) * fockEvol h s = fockEvol h s * ((-I) • h) :=
        (boson_fockEvol_comm_of_comm (by simp) s).symm
      rwa [hc] at hd
    have hcomp : ∀ b : Fin N, HasDerivAt (fun r : ℝ => fockEvol h r m b)
        ((fockEvol h s * ((-I) • h)) m b) s := by
      intro b
      let ev : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X m b
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hsp
    exact HasDerivAt.fun_sum fun b _ => (hcomp b).smul_const (bosonAnnihilate N K b)
  have hA_deriv : ∀ s : ℝ, HasDerivAt A 0 s := by
    intro s
    have h1 := boson_hasDerivAt_fockEvol_pos H s
    have h2 := hM_deriv s
    have h3 := boson_hasDerivAt_fockEvol_neg H s
    have htot := (h1.mul h2).mul h3
    convert htot using 1
    have hcomm1 : ((-I) • H) * fockEvol H s = fockEvol H s * ((-I) • H) :=
      (boson_fockEvol_comm_of_comm (by simp) s).symm
    have hcomm2 : fockEvol H (-s) * (I • H) = (I • H) * fockEvol H (-s) :=
      boson_fockEvol_comm_of_comm (by simp) (-s)
    set dM := ∑ b : Fin N, ((fockEvol h s * ((-I) • h)) m b) • bosonAnnihilate N K b
    have hfactor : (((-I) • H * fockEvol H s) * M s + fockEvol H s * dM) * fockEvol H (-s) +
        fockEvol H s * M s * (fockEvol H (-s) * (I • H)) =
        fockEvol H s * (((-I) • (H * M s - M s * H)) + dM) * fockEvol H (-s) := by
      rw [hcomm1, hcomm2]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc]
      abel
    have hbracket : ((-I) • (H * M s - M s * H)) + dM = 0 := by
      have hHM : H * M s - M s * H =
          -∑ k : Fin N, ∑ b : Fin N,
            (fockEvol h s m k * h k b) • bosonAnnihilate N K b := by
        dsimp only [M]
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, bosonQuadHam_comm_annihilate,
          smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_smul]
      have hdM_eq : dM = ∑ k : Fin N, ∑ b : Fin N,
          ((-I) * (fockEvol h s m k * h k b)) • bosonAnnihilate N K b := by
        dsimp only [dM]
        have h1' : ∀ b : Fin N,
            ((fockEvol h s * ((-I) • h)) m b) • bosonAnnihilate N K b =
            ∑ k : Fin N, ((-I) * (fockEvol h s m k * h k b)) • bosonAnnihilate N K b := by
          intro b
          rw [Matrix.mul_apply, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          congr 1; ring
        simp_rw [h1']
        exact Finset.sum_comm
      rw [hHM, hdM_eq, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [smul_smul, neg_add_cancel]
    dsimp only [Pi.mul_apply]
    rw [hfactor, hbracket, Matrix.mul_zero, Matrix.zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hA_deriv s).differentiableAt)
    (fun s => (hA_deriv s).deriv) t 0
  have hA0 : A 0 = bosonAnnihilate N K m := by
    simp [A, M, fockEvol_zero, Matrix.one_apply]
  rw [hA0] at hconst
  rw [fockEvol_conjTranspose H hH t]
  calc fockEvol H (-t) * bosonAnnihilate N K m * fockEvol H t
      = fockEvol H (-t) * A t * fockEvol H t := by rw [← hconst]
    _ = (fockEvol H (-t) * fockEvol H t) * M t * (fockEvol H (-t) * fockEvol H t) := by
        dsimp only [A]; simp only [Matrix.mul_assoc]
    _ = M t := by rw [← fockEvol_add, neg_add_cancel, fockEvol_zero, Matrix.one_mul, Matrix.mul_one]

/-- Exact vacuum invariance of every quadratic bosonic evolution: `fockEvol (bosonQuadHam N K h) t`
    fixes `bosonVac N K`. -/
lemma fockEvol_bosonQuadHam_vac (N K : ℕ) (h : Matrix (Fin N) (Fin N) ℂ) (t : ℝ)
    (a : BosonCfg N K) :
    fockEvol (bosonQuadHam N K h) t a (bosonVac N K) = if a = bosonVac N K then 1 else 0 := by
  have hH_vac : ∀ u : BosonCfg N K, bosonQuadHam N K h u (bosonVac N K) = 0 := by
    intro u
    unfold bosonQuadHam
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hmul : ((bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K q) u (bosonVac N K) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [bosonAnnihilate_apply, if_neg (fun hs => by have := isBosonStep_pos hs; simp [bosonVac] at this),
        mul_zero]
    rw [hmul, mul_zero]
  set A : Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
    (I * (t : ℂ)) • (-bosonQuadHam N K h)
  have hA_vac : ∀ u, A u (bosonVac N K) = 0 := fun u => by
    simp [A, hH_vac u]
  have hpow_vac : ∀ k : ℕ, ∀ u : BosonCfg N K,
      (A ^ k) u (bosonVac N K) = if k = 0 then (if u = bosonVac N K then 1 else 0) else 0 := by
    intro k; induction k with
    | zero => intro u; simp [Matrix.one_apply]
    | succ k ih =>
      intro u
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hA_vac c, mul_zero]
  unfold fockEvol heat
  change (NormedSpace.exp A) a (bosonVac N K) = _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let ev : Matrix (BosonCfg N K) (BosonCfg N K) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X a (bosonVac N K)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℂ) A)
  change ev (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = _
  rw [ev.map_tsum hsum]
  rw [tsum_eq_single 0]
  · change ((((0 : ℕ).factorial : ℂ)⁻¹) • A ^ 0) a (bosonVac N K) = _
    simp [hpow_vac 0 a, Matrix.one_apply]
  · intro k hk
    change ((((k.factorial : ℂ)⁻¹) • A ^ k)) a (bosonVac N K) = 0
    simp [hpow_vac k a, hk]

/-- Permuted Fock configuration `(permCfg π c)_r = c_{π r}`. -/
def permCfg {N K : ℕ} (π : Fin N ≃ Fin N) (c : BosonCfg N K) : BosonCfg N K :=
  ⟨fun r => c.1 (π r), by
    have h := Equiv.sum_comp π (fun r => (c.1 r).1)
    rw [h]; exact c.2⟩

lemma permCfg_hardCore {N K : ℕ} (π : Fin N ≃ Fin N) (c : BosonCfg N K) :
    IsHardCoreCfg (permCfg π c) ↔ IsHardCoreCfg c := by
  constructor
  · intro h p
    simpa [permCfg] using h (π.symm p)
  · intro h p
    exact h (π p)

/-- Exact symmetric-tensor-power phase factor `∏ r, (ω r)^{c_{π r}}`. -/
def permPhase {N K : ℕ} (π : Fin N ≃ Fin N) (ω : Fin N → ℂ) (c : BosonCfg N K) : ℂ :=
  ∏ r : Fin N, (ω r) ^ (c.1 (π r)).1

/-- **Exact Symmetric Tensor Power Permutation Action on Multi-Boson Fock Space:**
    Whenever the single-particle unitary `fockEvol h t` is a phased permutation
    `(fockEvol h t) a b = if b = π a then ω a else 0` (`|ω a| = 1`), the exact multi-boson
    evolution `fockEvol (bosonQuadHam N K h) t` maps every Fock basis state `|b⟩` to
    `permPhase π ω b • |permCfg π b⟩` with zero leakage and zero bunching! -/
theorem fockEvol_bosonQuadHam_perm_action (N K : ℕ)
    (h : Matrix (Fin N) (Fin N) ℂ) (hh : h.IsHermitian) (t : ℝ)
    (π : Fin N ≃ Fin N) (ω : Fin N → ℂ) (hω : ∀ r, star (ω r) * ω r = 1)
    (hperm : ∀ a b : Fin N, fockEvol h t a b = if b = π a then ω a else 0) :
    ∀ a b : BosonCfg N K,
      fockEvol (bosonQuadHam N K h) t a b =
        if a = permCfg π b then permPhase π ω b else 0 := by
  set U := fockEvol (bosonQuadHam N K h) t
  have hH : (bosonQuadHam N K h).IsHermitian := bosonQuadHam_isHermitian N K h hh
  have hUr : U * Uᴴ = 1 := fockEvol_unitary_right _ hH t
  -- Exact intertwining `U * a_p† = ω (π.symm p) • (a_{π.symm p}† * U)`
  have hinter : ∀ p : Fin N,
      U * (bosonAnnihilate N K p)ᴴ = (ω (π.symm p)) • ((bosonAnnihilate N K (π.symm p))ᴴ * U) := by
    intro p
    have hann := fockEvol_bosonQuadHam_conj_annihilate N K h hh (π.symm p) t
    have hsum : ∑ b : Fin N, (fockEvol h t (π.symm p) b) • bosonAnnihilate N K b =
        (ω (π.symm p)) • bosonAnnihilate N K p := by
      rw [Finset.sum_eq_single p]
      · rw [hperm (π.symm p) p, Equiv.apply_symm_apply, if_pos rfl]
      · intro b _ hbp
        rw [hperm (π.symm p) b, Equiv.apply_symm_apply, if_neg hbp, zero_smul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsum] at hann
    have hcre := congrArg Matrix.conjTranspose hann
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.mul_assoc] at hcre
    -- `Uᴴ * a_{π.symm p}† * U = star (ω (π.symm p)) • a_p†`
    have h1 : (bosonAnnihilate N K (π.symm p))ᴴ * U =
        (star (ω (π.symm p))) • (U * (bosonAnnihilate N K p)ᴴ) := by
      calc (bosonAnnihilate N K (π.symm p))ᴴ * U
          = (U * Uᴴ) * ((bosonAnnihilate N K (π.symm p))ᴴ * U) := by rw [hUr, Matrix.one_mul]
        _ = U * (Uᴴ * ((bosonAnnihilate N K (π.symm p))ᴴ * U)) := by simp only [Matrix.mul_assoc]
        _ = U * ((star (ω (π.symm p))) • (bosonAnnihilate N K p)ᴴ) := by rw [hcre]
        _ = (star (ω (π.symm p))) • (U * (bosonAnnihilate N K p)ᴴ) := Matrix.mul_smul _ _ _
    have h2 := congrArg ((ω (π.symm p)) • ·) h1
    rw [smul_smul, mul_comm (ω (π.symm p)), hω (π.symm p), one_smul] at h2
    exact h2.symm
  -- Prove by induction on `k = bosonTotal b`
  suffices hind : ∀ k : ℕ, ∀ b : BosonCfg N K, bosonTotal b = k →
      ∀ a : BosonCfg N K, U a b = if a = permCfg π b then permPhase π ω b else 0 by
    intro a b; exact hind (bosonTotal b) b rfl a
  intro k
  induction k with
  | zero =>
    intro b htot a
    have hvac : b = bosonVac N K := by
      apply Subtype.ext; funext p; apply Fin.ext
      have hle := bosonOcc_le_total b p
      simp only [bosonVac]; omega
    subst hvac
    have hpvac : permCfg π (bosonVac N K) = bosonVac N K := by
      apply Subtype.ext; funext p; rfl
    have hphvac : permPhase π ω (bosonVac N K) = 1 := by
      unfold permPhase; simp [bosonVac]
    rw [hpvac, hphvac]
    exact fockEvol_bosonQuadHam_vac N K h t a
  | succ k ih =>
    intro b htot a
    -- Pick a mode `p` with `(b.1 p).1 > 0`
    have hex : ∃ p : Fin N, 0 < (b.1 p).1 := by
      by_contra hall; push_neg at hall
      have h0 : bosonTotal b = 0 := by
        unfold bosonTotal
        exact Finset.sum_eq_zero fun p _ => Nat.eq_zero_of_le_zero (hall p)
      omega
    obtain ⟨p, hbp⟩ := hex
    set b' := decCfg b p hbp
    have htot' : bosonTotal b' = k := by
      have hs := isBosonStep_total (decCfg_step b p hbp)
      change bosonTotal b' + 1 = bosonTotal b at hs
      omega
    have hih := ih b' htot'
    -- Compare `(U * a_p†) a b'` and `((ω (π.symm p)) • (a_{π.symm p}† * U)) a b'`
    have heq_entry := congrFun (congrFun (hinter p) a) b'
    -- LHS: `(U * a_p†) a b' = U a b * √(b_p)`
    have hLHS : (U * (bosonAnnihilate N K p)ᴴ) a b' =
        U a b * (Real.sqrt ((b.1 p).1 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · rw [bosonCreate_apply, if_pos (decCfg_step b p hbp)]
      · intro c _ hcb
        rw [bosonCreate_apply, if_neg (fun hs => hcb (by
          have := eq_incCfg_of_step hs (isBosonStep_lt_K (decCfg_step b p hbp))
          rwa [incCfg_decCfg] at this)), mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    -- RHS: `ω (π.symm p) * (a_{π.symm p}† * U) a b'`
    have hRHS : ((ω (π.symm p)) • ((bosonAnnihilate N K (π.symm p))ᴴ * U)) a b' =
        (if a = permCfg π b then permPhase π ω b else 0) * (Real.sqrt ((b.1 p).1 : ℝ) : ℂ) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (permCfg π b')]
      · rw [hih (permCfg π b'), if_pos rfl, bosonCreate_apply]
        have hstep_iff : IsBosonStep (π.symm p) (permCfg π b') a ↔ a = permCfg π b := by
          have hstep0 : IsBosonStep (π.symm p) (permCfg π b') (permCfg π b) := by
            refine ⟨fun r hr => ?_, ?_⟩
            · have hne : π r ≠ p := fun heq => hr (by rw [← heq, Equiv.symm_apply_apply])
              simp [permCfg, b', decCfg, hne]
            · simp only [permCfg, Equiv.apply_symm_apply, b', decCfg, ↓reduceIte]
              omega
          constructor
          · intro hs
            have hlt := isBosonStep_lt_K hstep0
            rw [eq_incCfg_of_step hs hlt, eq_incCfg_of_step hstep0 hlt]
          · rintro rfl; exact hstep0
        by_cases ha : a = permCfg π b
        · rw [if_pos (hstep_iff.mpr ha), if_pos ha]
          have hocc : (a.1 (π.symm p)).1 = (b.1 p).1 := by
            rw [ha]; simp [permCfg]
          have hph : permPhase π ω b = ω (π.symm p) * permPhase π ω b' := by
            unfold permPhase
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π.symm p)),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ (π.symm p))]
            have hprod : ∏ r ∈ Finset.univ.erase (π.symm p), (ω r) ^ (b.1 (π r)).1 =
                ∏ r ∈ Finset.univ.erase (π.symm p), (ω r) ^ (b'.1 (π r)).1 := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have hne : π r ≠ p := fun heq =>
                (Finset.ne_of_mem_erase hr) (by rw [← heq, Equiv.symm_apply_apply])
              simp [b', decCfg, hne]
            rw [hprod, Equiv.apply_symm_apply]
            have hbp' : (b'.1 p).1 + 1 = (b.1 p).1 := (decCfg_step b p hbp).2
            rw [← hbp', pow_succ']; ring
          rw [hocc, hph]; ring
        · rw [if_neg (mt hstep_iff.mp ha), if_neg ha]; ring
      · intro c _ hne
        rw [hih c, if_neg hne, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hLHS, hRHS] at heq_entry
    have hsqrt_ne : (Real.sqrt ((b.1 p).1 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hbp)).ne'
    exact mul_right_cancel₀ hsqrt_ne heq_entry

/-- Corollary: Conjugation of any diagonal observable by a phased-permutation quadratic bosonic unitary. -/
lemma fockEvol_bosonQuadHam_perm_conj_diagonal (N K : ℕ)
    (h : Matrix (Fin N) (Fin N) ℂ) (hh : h.IsHermitian) (t : ℝ)
    (π : Fin N ≃ Fin N) (ω : Fin N → ℂ) (hω : ∀ r, star (ω r) * ω r = 1)
    (hperm : ∀ a b : Fin N, fockEvol h t a b = if b = π a then ω a else 0)
    (f : BosonCfg N K → ℂ) :
    (fockEvol (bosonQuadHam N K h) t)ᴴ * Matrix.diagonal f * fockEvol (bosonQuadHam N K h) t =
      Matrix.diagonal (fun c => f (permCfg π c)) := by
  have hact := fockEvol_bosonQuadHam_perm_action N K h hh t π ω hω hperm
  have hph_unit : ∀ c : BosonCfg N K, star (permPhase π ω c) * permPhase π ω c = 1 := by
    intro c
    unfold permPhase
    rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [map_pow, ← mul_pow, ← Complex.star_def, hω r, one_pow]
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hact]
  rw [Finset.sum_eq_single (permCfg π b)]
  · by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      calc star (permPhase π ω a) * f (permCfg π a) * permPhase π ω a
          = (star (permPhase π ω a) * permPhase π ω a) * f (permCfg π a) := by ring
        _ = f (permCfg π a) := by rw [hph_unit a, one_mul]
    · have hne : permCfg π b ≠ permCfg π a := by
        intro heq; apply hab
        apply Subtype.ext; funext p
        have := congrFun (congrArg Subtype.val heq) (π.symm p)
        simpa [permCfg] using this.symm
      rw [if_neg hne, if_neg hab]; simp
  · intro c _ hcb
    rw [if_neg hcb, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-! ### Exact Bosonic Beam-Splitter Hopping, Swap, and Zero-Bunching During Swap Pulses -/

/-- Single-particle hopping matrix `E_{pq} + E_{qp}` on `Fin N`. -/
def singleHopMat {N : ℕ} (p q : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => (if a = p ∧ b = q then 1 else 0) + (if a = q ∧ b = p then 1 else 0)

lemma singleHopMat_isHermitian {N : ℕ} (p q : Fin N) : (singleHopMat p q).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, singleHopMat, Matrix.of_apply, star_add,
    apply_ite star, star_one, star_zero]
  by_cases h1 : a = p <;> by_cases h2 : b = q <;> by_cases h3 : a = q <;> by_cases h4 : b = p <;>
    simp [h1, h2, h3, h4, eq_comm] <;> ring

/-- Exact single-particle unitary `fockEvol (singleHopMat p q) t` (`p ≠ q`). -/
theorem fockEvol_singleHopMat {N : ℕ} {p q : Fin N} (hpq : p ≠ q) (t : ℝ) (a b : Fin N) :
    fockEvol (singleHopMat p q) t a b =
      if a = p ∧ b = p then (Real.cos t : ℂ)
      else if a = q ∧ b = q then (Real.cos t : ℂ)
      else if a = p ∧ b = q then (-I) * (Real.sin t : ℂ)
      else if a = q ∧ b = p then (-I) * (Real.sin t : ℂ)
      else if a = b then 1 else 0 := by
  set h := singleHopMat p q
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    Matrix.of fun i j =>
      if i = p ∧ j = p then (Real.cos s : ℂ)
      else if i = q ∧ j = q then (Real.cos s : ℂ)
      else if i = p ∧ j = q then (-I) * (Real.sin s : ℂ)
      else if i = q ∧ j = p then (-I) * (Real.sin s : ℂ)
      else if i = j then 1 else 0
  let dM : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    Matrix.of fun i j =>
      if i = p ∧ j = p then (-(Real.sin s) : ℂ)
      else if i = q ∧ j = q then (-(Real.sin s) : ℂ)
      else if i = p ∧ j = q then (-I) * (Real.cos s : ℂ)
      else if i = q ∧ j = p then (-I) * (Real.cos s : ℂ)
      else 0
  have hdM_eq : ∀ s : ℝ, dM s = ((-I) • h) * M s := by
    intro s; ext i j
    rw [Matrix.mul_apply]
    simp only [dM, h, M, singleHopMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hip : i = p
    · subst i
      rw [Finset.sum_eq_single q]
      · by_cases hjp : j = p
        · subst j; simp [hpq, hpq.symm]; ring_nf; simp [Complex.I_mul_I]
        · by_cases hjq : j = q
          · subst j; simp [hpq, hpq.symm]
          · simp [hpq, hpq.symm, hjp, hjq, Ne.symm hjq]
      · intro c _ hcq
        have h1 : ¬(p = p ∧ c = q) := fun hc => hcq hc.2
        have h2 : ¬(p = q ∧ c = p) := fun hc => hpq hc.1
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h2), add_zero, mul_zero, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · by_cases hiq : i = q
      · subst i
        rw [Finset.sum_eq_single p]
        · by_cases hjp : j = p
          · subst j; simp [hpq, hpq.symm]
          · by_cases hjq : j = q
            · subst j; simp [hpq, hpq.symm]; ring_nf; simp [Complex.I_mul_I]
            · simp [hpq, hpq.symm, hjp, hjq, Ne.symm hjp]
        · intro c _ hcp
          have h1 : ¬(q = p ∧ c = q) := fun hc => hpq hc.1.symm
          have h2 : ¬(q = q ∧ c = p) := fun hc => hcp hc.2
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h2), add_zero, mul_zero, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [Finset.sum_eq_zero]
        · simp [hip, hiq]
        · intro c _; simp [hip, hiq]
  have hM_deriv : ∀ s : ℝ, HasDerivAt M (((-I) • h) * M s) s := by
    intro s
    rw [← hdM_eq s]
    have hcos_c : HasDerivAt (fun r : ℝ => (Real.cos r : ℂ)) (-(Real.sin s) : ℂ) s := by
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
      exact hd.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hsin_c : HasDerivAt (fun r : ℝ => (-I) * (Real.sin r : ℂ)) ((-I) * (Real.cos s : ℂ)) s := by
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)).const_mul (-I)
      exact hd.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hentry : ∀ i j : Fin N, HasDerivAt (fun r => M r i j) (dM s i j) s := by
      intro i j
      by_cases h1 : i = p ∧ j = p
      · have hfn : (fun r => M r i j) = fun r => (Real.cos r : ℂ) := by funext r; simp [M, h1]
        have hd0 : dM s i j = (-(Real.sin s) : ℂ) := by simp [dM, h1]
        rw [hfn, hd0]; exact hcos_c
      · by_cases h2 : i = q ∧ j = q
        · have hfn : (fun r => M r i j) = fun r => (Real.cos r : ℂ) := by funext r; simp [M, h1, h2]
          have hd0 : dM s i j = (-(Real.sin s) : ℂ) := by simp [dM, h1, h2]
          rw [hfn, hd0]; exact hcos_c
        · by_cases h3 : i = p ∧ j = q
          · have hfn : (fun r => M r i j) = fun r => (-I) * (Real.sin r : ℂ) := by
              funext r; simp [M, h1, h2, h3, hpq, hpq.symm]
            have hd0 : dM s i j = (-I) * (Real.cos s : ℂ) := by
              simp [dM, h1, h2, h3, hpq, hpq.symm]
            rw [hfn, hd0]; exact hsin_c
          · by_cases h4 : i = q ∧ j = p
            · have hfn : (fun r => M r i j) = fun r => (-I) * (Real.sin r : ℂ) := by
                funext r; simp [M, h1, h2, h3, h4, hpq, hpq.symm]
              have hd0 : dM s i j = (-I) * (Real.cos s : ℂ) := by
                simp [dM, h1, h2, h3, h4, hpq, hpq.symm]
              rw [hfn, hd0]; exact hsin_c
            · have hfn : (fun r => M r i j) = fun _ => if i = j then (1 : ℂ) else 0 := by
                funext r; simp [M, h1, h2, h3, h4]
              have hd0 : dM s i j = 0 := by simp [dM, h1, h2, h3, h4]
              rw [hfn, hd0]; exact hasDerivAt_const s _
    -- Assemble matrix derivative from entrywise derivatives via `hasDerivAt_pi`
    have hpi : HasDerivAt (fun r => M r) (dM s) s :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hentry i j
    exact hpi
  -- Differentiate `A(s) = fockEvol h (-s) * M s`
  let A : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => fockEvol h (-s) * M s
  have hA_deriv : ∀ s : ℝ, HasDerivAt A 0 s := by
    intro s
    have h1 := boson_hasDerivAt_fockEvol_neg h s
    have h2 := hM_deriv s
    have htot := h1.mul h2
    convert htot using 1
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, neg_smul,
      Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun s => (hA_deriv s).differentiableAt)
    (fun s => (hA_deriv s).deriv) t 0
  have hA0 : A 0 = 1 := by
    simp only [A, neg_zero, fockEvol_zero, Matrix.one_mul]
    ext i j
    simp only [M, Matrix.of_apply, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, Matrix.one_apply]
    by_cases h1 : i = p ∧ j = p
    · simp [h1, h1.1, h1.2]
    · by_cases h2 : i = q ∧ j = q
      · simp [h1, h2, h2.1, h2.2]
      · by_cases h3 : i = p ∧ j = q
        · have hij : i ≠ j := by rcases h3 with ⟨rfl, rfl⟩; exact hpq
          simp [h1, h2, h3, hij, hpq, hpq.symm]
        · by_cases h4 : i = q ∧ j = p
          · have hij : i ≠ j := by rcases h4 with ⟨rfl, rfl⟩; exact hpq.symm
            simp [h1, h2, h3, h4, hij, hpq, hpq.symm]
          · simp [h1, h2, h3, h4]
  rw [hA0] at hconst
  have hMeq : fockEvol h t = M t := by
    calc fockEvol h t = fockEvol h t * 1 := (Matrix.mul_one _).symm
      _ = fockEvol h t * (fockEvol h (-t) * M t) := by rw [← hconst]
      _ = (fockEvol h t * fockEvol h (-t)) * M t := (Matrix.mul_assoc _ _ _).symm
      _ = M t := by rw [← fockEvol_add, add_neg_cancel, fockEvol_zero, Matrix.one_mul]
  rw [hMeq]
  rfl

/-- Bosonic beam-splitter hopping operator `bosonHop N K p q = a_p† a_q + a_q† a_p`. -/
noncomputable def bosonHop (N K : ℕ) (p q : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  (bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K q +
    (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p

lemma bosonHop_isHermitian (N K : ℕ) (p q : Fin N) :
    (bosonHop N K p q).IsHermitian := by
  show (bosonHop N K p q)ᴴ = bosonHop N K p q
  unfold bosonHop
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]

lemma bosonHop_comm_totalNum (N K : ℕ) (p q : Fin N) :
    bosonHop N K p q * bosonTotalNum N K = bosonTotalNum N K * bosonHop N K p q := by
  unfold bosonHop
  rw [Matrix.add_mul, Matrix.mul_add, boson_quad_comm_totalNum, boson_quad_comm_totalNum]

lemma bosonHop_eq_quadHam {N K : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    bosonHop N K p q = bosonQuadHam N K (singleHopMat p q) := by
  unfold bosonQuadHam singleHopMat bosonHop
  have hinner : ∀ a : Fin N,
      (∑ b : Fin N, (((if a = p ∧ b = q then (1 : ℂ) else 0) +
          (if a = q ∧ b = p then (1 : ℂ) else 0)) •
          ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b))) =
      (if a = p then (bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K q else 0) +
      (if a = q then (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p else 0) := by
    intro a
    by_cases hap : a = p
    · subst hap
      simp only [↓reduceIte, hpq, false_and, add_zero, true_and]
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hbq; simp [hbq]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · by_cases haq : a = q
      · subst haq
        simp only [hap, false_and, ↓reduceIte, zero_add, true_and]
        rw [Finset.sum_eq_single p]
        · simp
        · intro b _ hbp; simp [hbp]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · simp only [hap, haq, false_and, ↓reduceIte, add_zero, zero_smul, Finset.sum_const_zero]
  simp only [Matrix.of_apply, hinner, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Exact bosonic beam-splitter iSWAP unitary `bosonSwap N K p q = fockEvol (bosonHop N K p q) (π/2)`. -/
noncomputable def bosonSwap (N K : ℕ) (p q : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  fockEvol (bosonHop N K p q) (Real.pi / 2)

lemma bosonSwap_unitary (N K : ℕ) (p q : Fin N) :
    (bosonSwap N K p q)ᴴ * bosonSwap N K p q = 1 ∧
      bosonSwap N K p q * (bosonSwap N K p q)ᴴ = 1 :=
  ⟨fockEvol_unitary_left _ (bosonHop_isHermitian N K p q) _,
   fockEvol_unitary_right _ (bosonHop_isHermitian N K p q) _⟩

lemma fockEvol_bosonHop_pi_div_two {N K : ℕ} (p q : Fin N) {V : ℝ} (hV : 0 < V) :
    fockEvol ((V : ℂ) • bosonHop N K p q) (Real.pi / (2 * V)) = bosonSwap N K p q := by
  unfold bosonSwap fockEvol heat
  congr 1
  rw [smul_neg, smul_neg, smul_smul]
  congr 1; congr 1
  have hVne : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  push_cast
  field_simp [hVne]

/-- Exact bosonic swap conjugation of annihilation operators:
    `S_{pq}ᴴ a_p S_{pq} = -i a_q`, `S_{pq}ᴴ a_q S_{pq} = -i a_p`, `S_{pq}ᴴ a_r S_{pq} = a_r`. -/
theorem bosonSwap_conj_annihilate {N K : ℕ} {p q : Fin N} (hpq : p ≠ q) (r : Fin N) :
    (bosonSwap N K p q)ᴴ * bosonAnnihilate N K r * bosonSwap N K p q =
      if r = p then (-I) • bosonAnnihilate N K q
      else if r = q then (-I) • bosonAnnihilate N K p
      else bosonAnnihilate N K r := by
  unfold bosonSwap
  rw [bosonHop_eq_quadHam hpq,
    fockEvol_bosonQuadHam_conj_annihilate N K (singleHopMat p q) (singleHopMat_isHermitian p q) r (Real.pi / 2)]
  have hsp : ∀ b : Fin N, fockEvol (singleHopMat p q) (Real.pi / 2) r b =
      if r = p ∧ b = q then -I
      else if r = q ∧ b = p then -I
      else if r ≠ p ∧ r ≠ q ∧ r = b then 1 else 0 := by
    intro b
    rw [fockEvol_singleHopMat hpq (Real.pi / 2) r b, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one]
    by_cases hrp : r = p
    · subst r
      by_cases hbp : b = p
      · subst b; simp [hpq, hpq.symm]
      · by_cases hbq : b = q
        · subst b; simp [hpq, hpq.symm]
        · simp [hbp, hbq, Ne.symm hbp, Ne.symm hbq, hpq, hpq.symm]
    · by_cases hrq : r = q
      · subst r
        by_cases hbp : b = p
        · subst b; simp [hpq, hpq.symm]
        · by_cases hbq : b = q
          · subst b; simp [hpq, hpq.symm]
          · simp [hbp, hbq, Ne.symm hbp, Ne.symm hbq, hpq, hpq.symm]
      · by_cases hrb : r = b
        · subst b; simp [hrp, hrq]
        · simp [hrp, hrq, hrb]
  simp_rw [hsp]
  by_cases hrp : r = p
  · subst r
    simp only [↓reduceIte, hpq, false_and, true_and, not_true_eq_false]
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq; simp [hbq]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · by_cases hrq : r = q
    · subst r
      simp only [hrp, false_and, ↓reduceIte, true_and, not_true_eq_false, and_false]
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hbp; simp [hbp]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · simp only [hrp, hrq, false_and, ↓reduceIte, not_false_eq_true, true_and]
      rw [Finset.sum_eq_single r]
      · simp [hrp, hrq]
      · intro b _ hbr; simp [Ne.symm hbr]
      · intro h0; exact absurd (Finset.mem_univ _) h0

theorem bosonSwap_conj_create {N K : ℕ} {p q : Fin N} (hpq : p ≠ q) (r : Fin N) :
    (bosonSwap N K p q)ᴴ * (bosonAnnihilate N K r)ᴴ * bosonSwap N K p q =
      if r = p then I • (bosonAnnihilate N K q)ᴴ
      else if r = q then I • (bosonAnnihilate N K p)ᴴ
      else (bosonAnnihilate N K r)ᴴ := by
  have h := congrArg Matrix.conjTranspose (bosonSwap_conj_annihilate (K := K) hpq r)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc, h]
  split_ifs <;> simp [Matrix.conjTranspose_smul]

/-- Exact photodetector swap `(bosonSwap N K p q)ᴴ * bosonClick N K p * bosonSwap N K p q = bosonClick N K q`
    globally on `BosonCfg N K`. -/
theorem bosonSwap_conj_click {N K : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    (bosonSwap N K p q)ᴴ * bosonClick N K p * bosonSwap N K p q = bosonClick N K q := by
  unfold bosonSwap bosonClick
  rw [bosonHop_eq_quadHam hpq]
  let ω : Fin N → ℂ := fun r => if r = p ∨ r = q then -I else 1
  have hω : ∀ r, star (ω r) * ω r = 1 := by
    intro r; dsimp only [ω]; split_ifs
    · simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      linear_combination -Complex.I_mul_I
    · simp
  have hperm : ∀ a b : Fin N, fockEvol (singleHopMat p q) (Real.pi / 2) a b =
      if b = Equiv.swap p q a then ω a else 0 := by
    intro a b
    rw [fockEvol_singleHopMat hpq (Real.pi / 2) a b, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one, ω]
    by_cases hap : a = p
    · subst a
      rw [Equiv.swap_apply_left]
      by_cases hbq : b = q
      · subst b; simp [hpq, hpq.symm]
      · by_cases hbp : b = p
        · subst b; simp [hpq, hpq.symm]
        · simp [hbq, hbp, Ne.symm hbp, Ne.symm hbq, hpq, hpq.symm]
    · by_cases haq : a = q
      · subst a
        rw [Equiv.swap_apply_right]
        by_cases hbq : b = q
        · subst b; simp [hpq, hpq.symm]
        · by_cases hbp : b = p
          · subst b; simp [hpq, hpq.symm]
          · simp [hbq, hbp, Ne.symm hbp, Ne.symm hbq, hpq, hpq.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
        by_cases hab : a = b
        · subst hab; simp [hap, haq]
        · simp [hap, haq, hab, Ne.symm hab]
  rw [fockEvol_bosonQuadHam_perm_conj_diagonal N K (singleHopMat p q) (singleHopMat_isHermitian p q)
    (Real.pi / 2) (Equiv.swap p q) ω hω hperm]
  congr 1; funext c
  simp [permCfg, Equiv.swap_apply_left]

/-- **Zero-Bunching Theorem During Swap Pulses:**
    The projector `pairNoBunchProj N K p q` onto `{c | c_p + c_q ≤ 1 ∧ ∀ r, c_r ≤ 1}` commutes with
    `bosonHop N K p q`, hence with `fockEvol (λ • bosonHop N K p q) t` for EVERY `λ, t ∈ ℝ`.
    Therefore, whenever impurity mode `p` is empty (`c_p = 0`) and bath mode `q` has `≤ 1` boson,
    no mode EVER reaches `≥ 2` bosons at any instant `t ∈ ℝ` during the swap pulse! -/
noncomputable def pairNoBunchProj (N K : ℕ) (p q : Fin N) :
    Matrix (BosonCfg N K) (BosonCfg N K) ℂ :=
  Matrix.diagonal fun c =>
    if (c.1 p).1 + (c.1 q).1 ≤ 1 ∧ IsHardCoreCfg c then (1 : ℂ) else 0

theorem boson_swap_pulse_no_bunching {N K : ℕ} {p q : Fin N} (hpq : p ≠ q) (lam t : ℝ) :
    fockEvol ((lam : ℂ) • bosonHop N K p q) t * pairNoBunchProj N K p q =
      pairNoBunchProj N K p q * fockEvol ((lam : ℂ) • bosonHop N K p q) t := by
  have hcomm_quad : ∀ (u v : Fin N), (u = p ∧ v = q) ∨ (u = q ∧ v = p) →
      ((bosonAnnihilate N K u)ᴴ * bosonAnnihilate N K v) * pairNoBunchProj N K p q =
      pairNoBunchProj N K p q * ((bosonAnnihilate N K u)ᴴ * bosonAnnihilate N K v) := by
    intro u v huv
    ext a b
    rw [pairNoBunchProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : ((bosonAnnihilate N K u)ᴴ * bosonAnnihilate N K v) a b = 0
    · simp [h0]
    · rw [Matrix.mul_apply] at h0
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      have h1 : (bosonAnnihilate N K u)ᴴ a c ≠ 0 := left_ne_zero_of_mul hc
      have h2 : bosonAnnihilate N K v c b ≠ 0 := right_ne_zero_of_mul hc
      rw [bosonCreate_apply] at h1; rw [bosonAnnihilate_apply] at h2
      have hs1 : IsBosonStep u c a := by by_contra hn; exact h1 (if_neg hn)
      have hs2 : IsBosonStep v c b := by by_contra hn; exact h2 (if_neg hn)
      have hsame_other : ∀ r, r ≠ p → r ≠ q → a.1 r = b.1 r := by
        intro r hrp hrq
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hs1.1 r hrp).symm.trans (hs2.1 r hrq)
        · exact (hs1.1 r hrq).symm.trans (hs2.1 r hrp)
      have hsame_sum : (a.1 p).1 + (a.1 q).1 = (b.1 p).1 + (b.1 q).1 := by
        rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u; subst v
          have h1p := hs1.2
          have h1q := congrArg Fin.val (hs1.1 q (Ne.symm hpq))
          have h2q := hs2.2
          have h2p := congrArg Fin.val (hs2.1 p hpq)
          omega
        · subst u; subst v
          have h1q := hs1.2
          have h1p := congrArg Fin.val (hs1.1 p hpq)
          have h2p := hs2.2
          have h2q := congrArg Fin.val (hs2.1 q (Ne.symm hpq))
          omega
      have hiff : ((a.1 p).1 + (a.1 q).1 ≤ 1 ∧ IsHardCoreCfg a) ↔
          ((b.1 p).1 + (b.1 q).1 ≤ 1 ∧ IsHardCoreCfg b) := by
        constructor
        · rintro ⟨hsum, hhc⟩
          refine ⟨by omega, fun r => ?_⟩
          by_cases hrp : r = p
          · subst hrp; omega
          · by_cases hrq : r = q
            · subst hrq; omega
            · rw [← hsame_other r hrp hrq]; exact hhc r
        · rintro ⟨hsum, hhc⟩
          refine ⟨by omega, fun r => ?_⟩
          by_cases hrp : r = p
          · subst hrp; omega
          · by_cases hrq : r = q
            · subst hrq; omega
            · rw [hsame_other r hrp hrq]; exact hhc r
      by_cases hpred : (b.1 p).1 + (b.1 q).1 ≤ 1 ∧ IsHardCoreCfg b
      · rw [if_pos hpred, if_pos (hiff.mpr hpred), mul_one, one_mul]
      · rw [if_neg hpred, if_neg (mt hiff.mp hpred), mul_zero, zero_mul]
  have hcomm_hop : ((lam : ℂ) • bosonHop N K p q) * pairNoBunchProj N K p q =
      pairNoBunchProj N K p q * ((lam : ℂ) • bosonHop N K p q) := by
    unfold bosonHop
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      hcomm_quad p q (Or.inl ⟨rfl, rfl⟩), hcomm_quad q p (Or.inr ⟨rfl, rfl⟩)]
  exact boson_fockEvol_comm_of_comm hcomm_hop t

end BosonQuadraticEvolution

/-! ## Part 3: Bosonic Nyquist–Wannier Boxcar Bath, Shift Register & Schwinger 2-Qubit Gates -/

section BosonBoxcarBath

/-- Embed a `2n × 2n` bath single-particle matrix `h` into the `(4 + 2n) × (4 + 2n)` single-particle
    space (zero on the 4 impurity modes `0, 1, 2, 3`). -/
def liftBathMat (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Matrix (Fin (4 + 2 * n)) (Fin (4 + 2 * n)) ℂ :=
  Matrix.of fun a b =>
    if ha : 4 ≤ a.1 then
      if hb : 4 ≤ b.1 then
        h ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
      else 0
    else 0

lemma liftBathMat_isHermitian (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hh : h.IsHermitian) : (liftBathMat n h).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, liftBathMat, Matrix.of_apply]
  by_cases ha : 4 ≤ a.1 <;> by_cases hb : 4 ≤ b.1
  · simp only [ha, hb, ↓reduceDIte]
    have := congrFun (congrFun hh.eq ⟨a.1 - 4, by omega⟩) ⟨b.1 - 4, by omega⟩
    simpa [Matrix.conjTranspose_apply] using this
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- Exact block-diagonal evolution `fockEvol (liftBathMat n h) t`:
    identity on the 4 impurity modes `0..3`, and `fockEvol h t` on the `2n` bath modes `4..4+2n-1`. -/
lemma fockEvol_liftBathMat (n : ℕ) (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (t : ℝ) :
    fockEvol (liftBathMat n h) t =
      Matrix.of fun a b =>
        if ha : 4 ≤ a.1 then
          if hb : 4 ≤ b.1 then
            fockEvol h t ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
          else 0
        else if a = b then 1 else 0 := by
  -- Prove `(liftBathMat n h)^k` is block-diagonal for `k ≥ 1`, then sum the exponential series
  have hpow : ∀ k : ℕ, (liftBathMat n h) ^ (k + 1) = liftBathMat n (h ^ (k + 1)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext a b
      rw [Matrix.mul_apply]
      by_cases ha : 4 ≤ a.1
      · by_cases hb : 4 ≤ b.1
        · simp only [liftBathMat, Matrix.of_apply, ha, hb, ↓reduceDIte, Matrix.mul_apply]
          -- Sum over `c : Fin (4 + 2 * n)` equals sum over `m : Fin (2 * n)` via `bathNWMode n`
          let f : Fin (4 + 2 * n) → ℂ := fun c =>
            (if hc : 4 ≤ c.1 then (h ^ (k + 1)) ⟨a.1 - 4, by omega⟩ ⟨c.1 - 4, by omega⟩ else 0) *
            (if hc : 4 ≤ c.1 then h ⟨c.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩ else 0)
          change ∑ c : Fin (4 + 2 * n), f c = _
          rw [← Finset.sum_subset (s₁ := Finset.univ.image (bathNWMode n))
            (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun x _ y _ hxy => bathNWMode_injective n hxy)]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hge : 4 ≤ (bathNWMode n m).1 := by simp [bathNWMode]
            have hsub : (⟨(bathNWMode n m).1 - 4, by omega⟩ : Fin (2 * n)) = m := by
              ext; simp [bathNWMode]
            simp only [f, hge, ↓reduceDIte, hsub]; rfl
          · intro c _ hc
            have hlt : ¬(4 ≤ c.1) := by
              intro hge; apply hc
              exact Finset.mem_image.mpr ⟨⟨c.1 - 4, by omega⟩, Finset.mem_univ _,
                Fin.ext (by simp [bathNWMode]; omega)⟩
            simp [f, hlt]
        · simp only [liftBathMat, Matrix.of_apply, ha, hb, ↓reduceDIte]
          exact Finset.sum_eq_zero fun c _ => by split_ifs <;> simp
      · simp only [liftBathMat, Matrix.of_apply, ha, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ => by simp
  set c : ℂ := I * (t : ℂ)
  have hpow_smul : ∀ k : ℕ, (c • (-liftBathMat n h)) ^ (k + 1) =
      liftBathMat n ((c • (-h)) ^ (k + 1)) := by
    intro k
    have h1 : (c • (-liftBathMat n h)) ^ (k + 1) = (-c) ^ (k + 1) • ((liftBathMat n h) ^ (k + 1)) := by
      rw [smul_neg, ← neg_smul, smul_pow]
    have h2 : (c • (-h)) ^ (k + 1) = (-c) ^ (k + 1) • (h ^ (k + 1)) := by
      rw [smul_neg, ← neg_smul, smul_pow]
    rw [h1, h2, hpow k]
    ext a b; simp only [Matrix.smul_apply, liftBathMat, Matrix.of_apply]
    split_ifs <;> simp
  ext a b
  unfold fockEvol heat
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  let evL : Matrix (Fin (4 + 2 * n)) (Fin (4 + 2 * n)) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hsumL : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) (c • (-liftBathMat n h)))
  change evL (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ k) = _
  rw [evL.map_tsum hsumL]
  by_cases ha : 4 ≤ a.1
  · by_cases hb : 4 ≤ b.1
    · simp only [Matrix.of_apply, ha, hb, ↓reduceDIte]
      let evR : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have hsumR : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (c • (-h)) ^ k) := by
        simpa [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_summable (𝕂 := ℂ) (c • (-h)))
      change _ = evR (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (c • (-h)) ^ k)
      rw [evR.map_tsum hsumR]
      congr 1; funext k
      cases k with
      | zero =>
        change ((((0 : ℕ).factorial : ℂ)⁻¹) • ((1 : Matrix (Fin (4 + 2 * n)) (Fin (4 + 2 * n)) ℂ))) a b =
          ((((0 : ℕ).factorial : ℂ)⁻¹) • ((1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)))
            ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Matrix.one_apply]
        have hiff : a = b ↔ (⟨a.1 - 4, by omega⟩ : Fin (2 * n)) = ⟨b.1 - 4, by omega⟩ := by
          constructor
          · rintro rfl; rfl
          · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp at this; omega
        by_cases hab : a = b
        · simp [hab, hiff.mp hab]
        · simp [hab, mt hiff.mpr hab]
      | succ k =>
        change ((((k + 1).factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ (k + 1)) a b =
          ((((k + 1).factorial : ℂ)⁻¹) • (c • (-h)) ^ (k + 1))
            ⟨a.1 - 4, by omega⟩ ⟨b.1 - 4, by omega⟩
        rw [Matrix.smul_apply, Matrix.smul_apply, hpow_smul k]
        simp only [liftBathMat, Matrix.of_apply, ha, hb, ↓reduceDIte]
    · simp only [Matrix.of_apply, ha, hb, ↓reduceDIte]
      have h0 : ∀ k : ℕ, evL (((k.factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ k) = 0 := by
        intro k; cases k with
        | zero =>
          change ((((0 : ℕ).factorial : ℂ)⁻¹) • ((1 : Matrix (Fin (4 + 2 * n)) (Fin (4 + 2 * n)) ℂ))) a b = 0
          have hne : a ≠ b := fun heq => hb (heq ▸ ha)
          simp [Matrix.one_apply, hne]
        | succ k =>
          change ((((k + 1).factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ (k + 1)) a b = 0
          rw [Matrix.smul_apply, hpow_smul k]
          simp only [liftBathMat, Matrix.of_apply, ha, hb, ↓reduceDIte, smul_zero]
      simp_rw [h0]; exact tsum_zero
  · simp only [Matrix.of_apply, ha, ↓reduceDIte]
    rw [tsum_eq_single 0]
    · change ((((0 : ℕ).factorial : ℂ)⁻¹) • ((1 : Matrix (Fin (4 + 2 * n)) (Fin (4 + 2 * n)) ℂ))) a b = _
      simp [Matrix.one_apply]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k =>
        change ((((k + 1).factorial : ℂ)⁻¹) • (c • (-liftBathMat n h)) ^ (k + 1)) a b = 0
        rw [Matrix.smul_apply, hpow_smul k]
        simp only [liftBathMat, Matrix.of_apply, ha, ↓reduceDIte, smul_zero]

/-- **Second-quantized bosonic boxcar Nyquist–Wannier bath Hamiltonian on `BosonCfg (4 + 2 * n) K`.** -/
noncomputable def bosonBathHam (n K : ℕ) (D : ℝ) (k_gap : ℤ) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  bosonQuadHam (4 + 2 * n) K (liftBathMat n (hNWPos (2 * n) D k_gap))

lemma bosonBathHam_eq_bath_sum (n K : ℕ) (D : ℝ) (k_gap : ℤ) :
    bosonBathHam n K D k_gap =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (hNWPos (2 * n) D k_gap a b) •
          ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
            bosonAnnihilate (4 + 2 * n) K (bathNWMode n b)) := by
  unfold bosonBathHam bosonQuadHam
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (bathNWMode n)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun x _ y _ hxy => bathNWMode_injective n hxy)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (bathNWMode n)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun x _ y _ hxy => bathNWMode_injective n hxy)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha : 4 ≤ (bathNWMode n a).1 := by simp [bathNWMode]
      have hb : 4 ≤ (bathNWMode n b).1 := by simp [bathNWMode]
      have ha' : (⟨(bathNWMode n a).1 - 4, by omega⟩ : Fin (2 * n)) = a := by ext; simp [bathNWMode]
      have hb' : (⟨(bathNWMode n b).1 - 4, by omega⟩ : Fin (2 * n)) = b := by ext; simp [bathNWMode]
      simp [liftBathMat, ha, hb, ha', hb']
    · intro b _ hb
      have hlt : ¬(4 ≤ b.1) := by
        intro hge; apply hb
        exact Finset.mem_image.mpr ⟨⟨b.1 - 4, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [bathNWMode]; omega)⟩
      simp [liftBathMat, hlt]
  · intro a _ ha
    have hlt : ¬(4 ≤ a.1) := by
      intro hge; apply ha
      exact Finset.mem_image.mpr ⟨⟨a.1 - 4, by omega⟩, Finset.mem_univ _,
        Fin.ext (by simp [bathNWMode]; omega)⟩
    simp [liftBathMat, hlt]

lemma bosonBathHam_isHermitian (n K : ℕ) (D : ℝ) (k_gap : ℤ) :
    (bosonBathHam n K D k_gap).IsHermitian :=
  bosonQuadHam_isHermitian _ _ _ (liftBathMat_isHermitian n _ (hNWPos_isHermitian (2 * n) D k_gap))

lemma bosonBathHam_comm_totalNum (n K : ℕ) (D : ℝ) (k_gap : ℤ) :
    bosonBathHam n K D k_gap * bosonTotalNum (4 + 2 * n) K =
      bosonTotalNum (4 + 2 * n) K * bosonBathHam n K D k_gap :=
  bosonQuadHam_comm_totalNum _ _ _

/-- Explicit polynomial operator-norm bound on the bosonic bath Hamiltonian on `BosonCfg (4 + 2 * n) K`:
    `‖bosonBathHam n K D k_gap‖ ≤ (2n)² * K * (2 k_gap D + 2 D)`. -/
theorem bosonBathHam_norm_le {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    {k_gap : ℤ} (hk : 1 ≤ k_gap) :
    ‖bosonBathHam n K D k_gap‖ ≤
      ((2 * n : ℝ) ^ 2) * (K : ℝ) * (2 * (k_gap : ℝ) * D + 2 * D) := by
  have h2n : 0 < 2 * n := by omega
  have hh_norm := hNWPos_norm_le h2n hD hk
  have hentry : ∀ a b : Fin (2 * n), ‖hNWPos (2 * n) D k_gap a b‖ ≤ 2 * (k_gap : ℝ) * D + 2 * D :=
    fun a b => (norm_apply_le_l2_opNorm _ a b).trans hh_norm
  rw [bosonBathHam_eq_bath_sum]
  calc ‖∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (hNWPos (2 * n) D k_gap a b) •
          ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
            bosonAnnihilate (4 + 2 * n) K (bathNWMode n b))‖
      ≤ ∑ a : Fin (2 * n), ‖∑ b : Fin (2 * n),
          (hNWPos (2 * n) D k_gap a b) •
            ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
              bosonAnnihilate (4 + 2 * n) K (bathNWMode n b))‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          ‖(hNWPos (2 * n) D k_gap a b) •
            ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
              bosonAnnihilate (4 + 2 * n) K (bathNWMode n b))‖ :=
        Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ _a : Fin (2 * n), ∑ _b : Fin (2 * n),
          (2 * (k_gap : ℝ) * D + 2 * D) * (K : ℝ) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [norm_smul]
        have hBnn : 0 ≤ 2 * (k_gap : ℝ) * D + 2 * D := by
          have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
          positivity
        exact mul_le_mul (hentry a b) (bosonCreate_mul_annihilate_opNorm_le _ K _ _) (norm_nonneg _) hBnn
    _ = ((2 * n : ℝ) ^ 2) * (K : ℝ) * (2 * (k_gap : ℝ) * D + 2 * D) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Cyclic bath-mode shift permutation on `Fin (4 + 2 * n)` (fixes impurity modes `0..3`,
    shifts bath mode `m ↦ (m + s) mod 2n`). -/
def bathShiftPerm {n : ℕ} (hn : 0 < n) (s : ℤ) : Fin (4 + 2 * n) ≃ Fin (4 + 2 * n) :=
  let L : ℕ := 2 * n
  have hL : 0 < L := by omega
  let shiftFin (k : ℤ) (m : Fin L) : Fin L :=
    ⟨Int.toNat (((m.1 : ℤ) + k) % (L : ℤ)), by
      have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
      have h1 := Int.emod_nonneg ((m.1 : ℤ) + k) hpos.ne'
      have h2 := Int.emod_lt_of_pos ((m.1 : ℤ) + k) hpos
      omega⟩
  have hshift_inv : ∀ (k : ℤ) (m : Fin L), shiftFin (-k) (shiftFin k m) = m := by
    intro k m; apply Fin.ext
    have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have h1 := Int.emod_nonneg ((m.1 : ℤ) + k) hpos.ne'
    have h2 : (((((m.1 : ℤ) + k) % (L : ℤ)) + -k) % (L : ℤ)) = (m.1 : ℤ) := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, show (m.1 : ℤ) + k + -k = (m.1 : ℤ) by ring,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast m.2)]
    simp only [shiftFin, Int.toNat_of_nonneg h1, h2]
    exact Int.toNat_natCast m.1
  { toFun := fun r =>
      if hr : 4 ≤ r.1 then bathNWMode n (shiftFin s ⟨r.1 - 4, by omega⟩) else r
    invFun := fun r =>
      if hr : 4 ≤ r.1 then bathNWMode n (shiftFin (-s) ⟨r.1 - 4, by omega⟩) else r
    left_inv := fun r => by
      by_cases hr : 4 ≤ r.1
      · simp only [hr, ↓reduceDIte]
        have hge : 4 ≤ (bathNWMode n (shiftFin s ⟨r.1 - 4, by omega⟩)).1 := by simp [bathNWMode]
        simp only [hge, ↓reduceDIte]
        have heq : (⟨(bathNWMode n (shiftFin s ⟨r.1 - 4, by omega⟩)).1 - 4, by omega⟩ : Fin L) =
            shiftFin s ⟨r.1 - 4, by omega⟩ := by ext; simp [bathNWMode]
        rw [heq, hshift_inv]
        apply Fin.ext; simp [bathNWMode]; omega
      · simp [hr]
    right_inv := fun r => by
      by_cases hr : 4 ≤ r.1
      · simp only [hr, ↓reduceDIte]
        have hge : 4 ≤ (bathNWMode n (shiftFin (-s) ⟨r.1 - 4, by omega⟩)).1 := by simp [bathNWMode]
        simp only [hge, ↓reduceDIte]
        have heq : (⟨(bathNWMode n (shiftFin (-s) ⟨r.1 - 4, by omega⟩)).1 - 4, by omega⟩ : Fin L) =
            shiftFin (-s) ⟨r.1 - 4, by omega⟩ := by ext; simp [bathNWMode]
        have hinv2 := hshift_inv (-s) ⟨r.1 - 4, by omega⟩
        rw [neg_neg] at hinv2
        rw [heq, hinv2]
        apply Fin.ext; simp [bathNWMode]; omega
      · simp [hr] }

/-- **Exact Dispersionless Multi-Boson Bilateral Shift & Hard-Core Subspace Bijection:**
    At any integer shift time `τ = s * π / D`, the free bosonic boxcar bath unitary
    `fockEvol (bosonBathHam n K D k_gap) (s * π / D)` acts as the exact zero-phase permutation
    `permCfg (bathShiftPerm hn s)` on `BosonCfg (4 + 2 * n) K` — hence maps the single-occupancy
    subspace `{c | ∀ p, c p ≤ 1}` **exact-bijectively** onto itself (zero bunching after every shift!). -/
theorem boson_bath_shift_exact_perm {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    (k_gap s : ℤ) (a b : BosonCfg (4 + 2 * n) K) :
    fockEvol (bosonBathHam n K D k_gap) ((s : ℝ) * Real.pi / D) a b =
      if a = permCfg (bathShiftPerm hn s) b then 1 else 0 := by
  have h2n : 0 < 2 * n := by omega
  have hperm : ∀ x y : Fin (4 + 2 * n),
      fockEvol (liftBathMat n (hNWPos (2 * n) D k_gap)) ((s : ℝ) * Real.pi / D) x y =
        if y = bathShiftPerm hn s x then (1 : ℂ) else 0 := by
    intro x y
    rw [fockEvol_liftBathMat]
    simp only [Matrix.of_apply]
    by_cases hx : 4 ≤ x.1
    · by_cases hy : 4 ≤ y.1
      · simp only [hx, hy, ↓reduceDIte]
        rw [fockEvol_hNWPos_shift h2n hD k_gap s]
        congr 1; apply propext
        have hpos : (0 : ℤ) < ((2 * n : ℕ) : ℤ) := by exact_mod_cast h2n
        have hmod_nn := Int.emod_nonneg (((x.1 - 4 : ℕ) : ℤ) + s) hpos.ne'
        have hmod_lt := Int.emod_lt_of_pos (((x.1 - 4 : ℕ) : ℤ) + s) hpos
        constructor
        · intro hdvd
          apply Fin.ext
          simp only [bathShiftPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, bathNWMode]
          have h1 : (((y.1 - 4 : ℕ) : ℤ)) % ((2 * n : ℕ) : ℤ) =
              (((x.1 - 4 : ℕ) : ℤ) + s) % ((2 * n : ℕ) : ℤ) := by
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have hsub : ((y.1 - 4 : ℕ) : ℤ) - (((x.1 - 4 : ℕ) : ℤ) + s) =
                ((y.1 - 4 : ℕ) : ℤ) - ((x.1 - 4 : ℕ) : ℤ) - s := by ring
            rw [hsub]
            exact Int.emod_eq_zero_of_dvd hdvd
          rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
          omega
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [bathShiftPerm, Equiv.coe_fn_mk, hx, ↓reduceDIte, bathNWMode] at hv
          have h1 : ((y.1 - 4 : ℕ) : ℤ) = (((x.1 - 4 : ℕ) : ℤ) + s) % ((2 * n : ℕ) : ℤ) := by
            omega
          have h2 : (((y.1 - 4 : ℕ) : ℤ) - ((x.1 - 4 : ℕ) : ℤ) - s) % ((2 * n : ℕ) : ℤ) = 0 := by
            rw [show ((y.1 - 4 : ℕ) : ℤ) - ((x.1 - 4 : ℕ) : ℤ) - s =
              ((y.1 - 4 : ℕ) : ℤ) - (((x.1 - 4 : ℕ) : ℤ) + s) by ring,
              Int.sub_emod, h1, Int.emod_emod, sub_self, Int.zero_emod]
          exact Int.dvd_of_emod_eq_zero h2
      · simp only [hx, hy, ↓reduceDIte]
        have hne : y ≠ bathShiftPerm hn s x := by
          intro heq; apply hy; rw [heq]; simp [bathShiftPerm, hx, bathNWMode]
        simp [hne]
    · simp only [hx, ↓reduceDIte, bathShiftPerm, Equiv.coe_fn_mk]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
  have hact := fockEvol_bosonQuadHam_perm_action (4 + 2 * n) K
    (liftBathMat n (hNWPos (2 * n) D k_gap))
    (liftBathMat_isHermitian n _ (hNWPos_isHermitian (2 * n) D k_gap))
    ((s : ℝ) * Real.pi / D) (bathShiftPerm hn s) (fun _ => 1) (fun _ => by simp) hperm a b
  simpa [bosonBathHam, permPhase] using hact

/-- **Exact bosonic Nyquist–Wannier shift-register conjugation of annihilation operators:**
    - Impurity mode `d_{α,s}` is invariant under `U = fockEvol bosonBathHam (m π / D)`;
    - Bath mode `b_0` shifts identically to `b_m`: `Uᴴ a_{b_0} U = a_{b_m}`. -/
theorem boson_bath_shift_conj_annihilate {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    (k_gap : ℤ) (m : Fin (2 * n)) :
    let U := fockEvol (bosonBathHam n K D k_gap) ((m.1 : ℝ) * Real.pi / D)
    Uᴴ * bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, by omega⟩) * U =
      bosonAnnihilate (4 + 2 * n) K (bathNWMode n m) ∧
    (∀ α s : Fin 2,
      Uᴴ * bosonAnnihilate (4 + 2 * n) K (busMode n α s) * U =
        bosonAnnihilate (4 + 2 * n) K (busMode n α s)) := by
  intro U
  have h2n : 0 < 2 * n := by omega
  have hL := liftBathMat_isHermitian n _ (hNWPos_isHermitian (2 * n) D k_gap)
  constructor
  · dsimp only [U, bosonBathHam]
    rw [fockEvol_bosonQuadHam_conj_annihilate _ K _ hL]
    rw [Finset.sum_eq_single (bathNWMode n m)]
    · rw [fockEvol_liftBathMat]
      have h0 : 4 ≤ (bathNWMode n ⟨0, h2n⟩).1 := by simp [bathNWMode]
      have hm : 4 ≤ (bathNWMode n m).1 := by simp [bathNWMode]
      have h0' : (⟨(bathNWMode n ⟨0, h2n⟩).1 - 4, by omega⟩ : Fin (2 * n)) = ⟨0, h2n⟩ := by
        ext; simp [bathNWMode]
      have hm' : (⟨(bathNWMode n m).1 - 4, by omega⟩ : Fin (2 * n)) = m := by
        ext; simp [bathNWMode]
      simp only [Matrix.of_apply, h0, hm, ↓reduceDIte, h0', hm',
        fockEvol_hNWPos_shift_zero h2n hD k_gap m m, ↓reduceIte, one_smul]
    · intro b _ hbm
      rw [fockEvol_liftBathMat]
      have h0 : 4 ≤ (bathNWMode n ⟨0, h2n⟩).1 := by simp [bathNWMode]
      simp only [Matrix.of_apply, h0, ↓reduceDIte]
      by_cases hb : 4 ≤ b.1
      · simp only [hb, ↓reduceDIte]
        have h0' : (⟨(bathNWMode n ⟨0, h2n⟩).1 - 4, by omega⟩ : Fin (2 * n)) = ⟨0, h2n⟩ := by
          ext; simp [bathNWMode]
        have hne : (⟨b.1 - 4, by omega⟩ : Fin (2 * n)) ≠ m := by
          intro heq; apply hbm; apply Fin.ext
          have := congrArg Fin.val heq; simp [bathNWMode] at this ⊢; omega
        rw [h0', fockEvol_hNWPos_shift_zero h2n hD k_gap m _, if_neg hne, zero_smul]
      · simp [hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro α s
    dsimp only [U, bosonBathHam]
    rw [fockEvol_bosonQuadHam_conj_annihilate _ K _ hL]
    have hlt : ¬(4 ≤ (busMode n α s).1) := by
      fin_cases α <;> fin_cases s <;> simp [busMode]
    rw [Finset.sum_eq_single (busMode n α s)]
    · rw [fockEvol_liftBathMat]; simp [hlt]
    · intro b _ hne
      rw [fockEvol_liftBathMat]; simp [hlt, Ne.symm hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Exact shift-register conjugation of the `b_0`-coupled bosonic hopping & swap. -/
theorem boson_bath_shift_conj_hop {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) :
    let U := fockEvol (bosonBathHam n K D k_gap) ((m.1 : ℝ) * Real.pi / D)
    Uᴴ * bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩) * U =
      bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n m) := by
  intro U
  have h2n : 0 < 2 * n := by omega
  have hH := bosonBathHam_isHermitian n K D k_gap
  have hUr : U * Uᴴ = 1 := fockEvol_unitary_right _ hH _
  obtain ⟨hb_ann, hd_all⟩ := boson_bath_shift_conj_annihilate hn K hD k_gap m
  have hd_ann := hd_all α s
  have hb_cre : Uᴴ * (bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, h2n⟩))ᴴ * U =
      (bosonAnnihilate (4 + 2 * n) K (bathNWMode n m))ᴴ := by
    have h := congrArg Matrix.conjTranspose hb_ann
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  have hd_cre : Uᴴ * (bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ * U =
      (bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ := by
    have h := congrArg Matrix.conjTranspose hd_ann
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  unfold bosonHop
  rw [Matrix.mul_add, Matrix.add_mul]
  have h1 : Uᴴ * ((bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, h2n⟩)) * U =
      (bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathNWMode n m) := by
    calc _ = (Uᴴ * (bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ * U) *
            (Uᴴ * bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, h2n⟩) * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      _ = _ := by rw [hd_cre, hb_ann]
  have h2 : Uᴴ * ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, h2n⟩))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (busMode n α s)) * U =
      (bosonAnnihilate (4 + 2 * n) K (bathNWMode n m))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (busMode n α s) := by
    calc _ = (Uᴴ * (bosonAnnihilate (4 + 2 * n) K (bathNWMode n ⟨0, h2n⟩))ᴴ * U) *
            (Uᴴ * bosonAnnihilate (4 + 2 * n) K (busMode n α s) * U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
      _ = _ := by rw [hb_cre, hd_ann]
  rw [h1, h2]

theorem boson_bath_shift_conj_swap {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    let U := fockEvol (bosonBathHam n K D k_gap) ((m.1 : ℝ) * Real.pi / D)
    let S0 := if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
              else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩))ᴴ
    let Sm := if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m)
              else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m))ᴴ
    Uᴴ * S0 * U = Sm := by
  intro U S0 Sm
  have h2n : 0 < 2 * n := by omega
  have hH := bosonBathHam_isHermitian n K D k_gap
  have hUl : Uᴴ * U = 1 := fockEvol_unitary_left _ hH _
  have hUr : U * Uᴴ = 1 := fockEvol_unitary_right _ hH _
  have hpos : Uᴴ * bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩) * U =
      bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m) := by
    unfold bosonSwap
    have hconj := fockEvol_unitary_conj Uᴴ
      (bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
      (by simpa using hUl) (by simpa using hUr) (Real.pi / 2)
    simp only [Matrix.conjTranspose_conjTranspose] at hconj
    rw [← hconj]
    congr 1
    exact boson_bath_shift_conj_hop hn K hD k_gap α s m
  cases sign
  · simp only [S0, Sm, Bool.false_eq_true, ↓reduceIte]
    have h := congrArg Matrix.conjTranspose hpos
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  · simpa [S0, Sm] using hpos

/-! ### Bounded 4-Mode Impurity Schwinger Pauli Gates & Bosonic Swap Conjugation -/

/-- Schwinger-boson 1-qubit logical Pauli operator on a dual-rail pair `(p, q)` in `BosonCfg N K`.
    On the dual-rail subspace (`n_p + n_q = 1`), these are the exact Pauli matrices `I, X, Y, Z`. -/
noncomputable def bosonPauli1Q (N K : ℕ) (p q : Fin N) :
    BusPauli1Q → Matrix (BosonCfg N K) (BosonCfg N K) ℂ
  | .I => 1
  | .X => (bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K q +
          (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p
  | .Y => (-I) • ((bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K q -
                  (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K p)
  | .Z => (bosonAnnihilate N K p)ᴴ * bosonAnnihilate N K p -
          (bosonAnnihilate N K q)ᴴ * bosonAnnihilate N K q

lemma bosonPauli1Q_isHermitian (N K : ℕ) (p q : Fin N) (g : BusPauli1Q) :
    (bosonPauli1Q N K p q g).IsHermitian := by
  cases g with
  | I => exact Matrix.isHermitian_one
  | X =>
    show (bosonPauli1Q N K p q .X)ᴴ = _
    unfold bosonPauli1Q
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]
  | Y =>
    show (bosonPauli1Q N K p q .Y)ᴴ = _
    unfold bosonPauli1Q
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← neg_sub, smul_neg, ← neg_smul]
  | Z =>
    show (bosonPauli1Q N K p q .Z)ᴴ = _
    unfold bosonPauli1Q
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma bosonPauli1Q_comm_totalNum (N K : ℕ) (p q : Fin N) (g : BusPauli1Q) :
    bosonPauli1Q N K p q g * bosonTotalNum N K =
      bosonTotalNum N K * bosonPauli1Q N K p q g := by
  cases g with
  | I => simp [bosonPauli1Q]
  | X =>
    unfold bosonPauli1Q
    rw [Matrix.add_mul, Matrix.mul_add, boson_quad_comm_totalNum, boson_quad_comm_totalNum]
  | Y =>
    unfold bosonPauli1Q
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      boson_quad_comm_totalNum, boson_quad_comm_totalNum]
  | Z =>
    unfold bosonPauli1Q
    rw [Matrix.sub_mul, Matrix.mul_sub, boson_quad_comm_totalNum, boson_quad_comm_totalNum]

lemma bosonPauli1Q_comm_disjoint {N K : ℕ} {p₁ q₁ p₂ q₂ : Fin N}
    (h1 : p₁ ≠ p₂) (h2 : p₁ ≠ q₂) (h3 : q₁ ≠ p₂) (h4 : q₁ ≠ q₂)
    (g₁ g₂ : BusPauli1Q) :
    bosonPauli1Q N K p₁ q₁ g₁ * bosonPauli1Q N K p₂ q₂ g₂ =
      bosonPauli1Q N K p₂ q₂ g₂ * bosonPauli1Q N K p₁ q₁ g₁ := by
  -- Show any bilinear on `{p₁, q₁}` commutes with `bosonPauli1Q N K p₂ q₂ g₂`
  have hbil : ∀ (a b : Fin N), (a = p₁ ∨ a = q₁) → (b = p₁ ∨ b = q₁) →
      ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) * bosonPauli1Q N K p₂ q₂ g₂ =
      bosonPauli1Q N K p₂ q₂ g₂ * ((bosonAnnihilate N K a)ᴴ * bosonAnnihilate N K b) := by
    intro a b ha hb
    have hap₂ : a ≠ p₂ := by rcases ha with rfl | rfl <;> assumption
    have haq₂ : a ≠ q₂ := by rcases ha with rfl | rfl <;> assumption
    have hbp₂ : b ≠ p₂ := by rcases hb with rfl | rfl <;> assumption
    have hbq₂ : b ≠ q₂ := by rcases hb with rfl | rfl <;> assumption
    cases g₂ with
    | I => simp [bosonPauli1Q]
    | X =>
      unfold bosonPauli1Q
      rw [Matrix.mul_add, Matrix.add_mul,
        boson_quad_comm_disjoint hap₂ haq₂ hbp₂ hbq₂,
        boson_quad_comm_disjoint haq₂ hap₂ hbq₂ hbp₂]
    | Y =>
      unfold bosonPauli1Q
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        boson_quad_comm_disjoint hap₂ haq₂ hbp₂ hbq₂,
        boson_quad_comm_disjoint haq₂ hap₂ hbq₂ hbp₂]
    | Z =>
      unfold bosonPauli1Q
      rw [Matrix.mul_sub, Matrix.sub_mul,
        boson_quad_comm_disjoint hap₂ hap₂ hbp₂ hbp₂,
        boson_quad_comm_disjoint haq₂ haq₂ hbq₂ hbq₂]
  cases g₁ with
  | I => simp [bosonPauli1Q]
  | X =>
    change ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K q₁ +
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K p₁) * bosonPauli1Q N K p₂ q₂ g₂ =
      bosonPauli1Q N K p₂ q₂ g₂ * ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K q₁ +
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K p₁)
    rw [Matrix.add_mul, Matrix.mul_add,
      hbil p₁ q₁ (Or.inl rfl) (Or.inr rfl),
      hbil q₁ p₁ (Or.inr rfl) (Or.inl rfl)]
  | Y =>
    change ((-I) • ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K q₁ -
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K p₁)) * bosonPauli1Q N K p₂ q₂ g₂ =
      bosonPauli1Q N K p₂ q₂ g₂ * ((-I) • ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K q₁ -
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K p₁))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      hbil p₁ q₁ (Or.inl rfl) (Or.inr rfl),
      hbil q₁ p₁ (Or.inr rfl) (Or.inl rfl)]
  | Z =>
    change ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K p₁ -
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K q₁) * bosonPauli1Q N K p₂ q₂ g₂ =
      bosonPauli1Q N K p₂ q₂ g₂ * ((bosonAnnihilate N K p₁)ᴴ * bosonAnnihilate N K p₁ -
        (bosonAnnihilate N K q₁)ᴴ * bosonAnnihilate N K q₁)
    rw [Matrix.sub_mul, Matrix.mul_sub,
      hbil p₁ p₁ (Or.inl rfl) (Or.inl rfl),
      hbil q₁ q₁ (Or.inr rfl) (Or.inr rfl)]

/-- Bounded 2-qubit impurity Pauli generator on the 4 fixed impurity modes `busMode n α s`. -/
noncomputable def bosonBusPauli2Q (n K : ℕ) (g : BusPauli2Q) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  bosonPauli1Q (4 + 2 * n) K (busMode n 0 0) (busMode n 0 1) g.1 *
    bosonPauli1Q (4 + 2 * n) K (busMode n 1 0) (busMode n 1 1) g.2

/-- Ideal 2-qubit logical Pauli generator on dual-rail bath qubits `(j 0, j 1)`. -/
noncomputable def bosonBathPauli2Q (n K : ℕ) (j : Fin 2 → Fin n) (g : BusPauli2Q) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  bosonPauli1Q (4 + 2 * n) K (bathMode n (j 0) 0) (bathMode n (j 0) 1) g.1 *
    bosonPauli1Q (4 + 2 * n) K (bathMode n (j 1) 0) (bathMode n (j 1) 1) g.2

lemma bosonBusPauli2Q_isHermitian (n K : ℕ) (g : BusPauli2Q) :
    (bosonBusPauli2Q n K g).IsHermitian := by
  have h00_10 : busMode n 0 0 ≠ busMode n 1 0 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h00_11 : busMode n 0 0 ≠ busMode n 1 1 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h01_10 : busMode n 0 1 ≠ busMode n 1 0 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  have h01_11 : busMode n 0 1 ≠ busMode n 1 1 := by intro h; have := congrArg Fin.val h; simp [busMode] at this
  show (bosonBusPauli2Q n K g)ᴴ = bosonBusPauli2Q n K g
  unfold bosonBusPauli2Q
  rw [Matrix.conjTranspose_mul, (bosonPauli1Q_isHermitian _ _ _ _ g.1).eq,
    (bosonPauli1Q_isHermitian _ _ _ _ g.2).eq,
    bosonPauli1Q_comm_disjoint h00_10 h00_11 h01_10 h01_11 g.1 g.2]

lemma bosonBathPauli2Q_isHermitian (n K : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) :
    (bosonBathPauli2Q n K j g).IsHermitian := by
  have hne : ∀ s₀ s₁ : Fin 2, bathMode n (j 0) s₀ ≠ bathMode n (j 1) s₁ := by
    intro s₀ s₁ h
    have hv := congrArg Fin.val h
    simp only [bathMode] at hv
    apply hj; apply Fin.ext
    fin_cases s₀ <;> fin_cases s₁ <;> simp at hv <;> omega
  show (bosonBathPauli2Q n K j g)ᴴ = bosonBathPauli2Q n K j g
  unfold bosonBathPauli2Q
  rw [Matrix.conjTranspose_mul, (bosonPauli1Q_isHermitian _ _ _ _ g.1).eq,
    (bosonPauli1Q_isHermitian _ _ _ _ g.2).eq,
    bosonPauli1Q_comm_disjoint (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1) g.1 g.2]

lemma bosonBusPauli2Q_comm_totalNum (n K : ℕ) (g : BusPauli2Q) :
    bosonBusPauli2Q n K g * bosonTotalNum (4 + 2 * n) K =
      bosonTotalNum (4 + 2 * n) K * bosonBusPauli2Q n K g := by
  unfold bosonBusPauli2Q
  rw [Matrix.mul_assoc, bosonPauli1Q_comm_totalNum, ← Matrix.mul_assoc,
    bosonPauli1Q_comm_totalNum, Matrix.mul_assoc]

lemma bosonBathHam_comm_bosonBusPauli2Q (n K : ℕ) (D : ℝ) (k_gap : ℤ) (g : BusPauli2Q) :
    bosonBathHam n K D k_gap * bosonBusPauli2Q n K g =
      bosonBusPauli2Q n K g * bosonBathHam n K D k_gap := by
  have hcomm_bil : ∀ (a b : Fin (2 * n)) (α : Fin 2) (p : BusPauli1Q),
      ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathNWMode n b)) *
        bosonPauli1Q (4 + 2 * n) K (busMode n α 0) (busMode n α 1) p =
      bosonPauli1Q (4 + 2 * n) K (busMode n α 0) (busMode n α 1) p *
      ((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathNWMode n b)) := by
    intro a b α p
    have ha0 := (busMode_ne_bathNWMode n α 0 a).symm
    have ha1 := (busMode_ne_bathNWMode n α 1 a).symm
    have hb0 := (busMode_ne_bathNWMode n α 0 b).symm
    have hb1 := (busMode_ne_bathNWMode n α 1 b).symm
    cases p with
    | I => simp [bosonPauli1Q]
    | X =>
      unfold bosonPauli1Q
      rw [Matrix.mul_add, Matrix.add_mul,
        boson_quad_comm_disjoint ha0 ha1 hb0 hb1,
        boson_quad_comm_disjoint ha1 ha0 hb1 hb0]
    | Y =>
      unfold bosonPauli1Q
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        boson_quad_comm_disjoint ha0 ha1 hb0 hb1,
        boson_quad_comm_disjoint ha1 ha0 hb1 hb0]
    | Z =>
      unfold bosonPauli1Q
      rw [Matrix.mul_sub, Matrix.sub_mul,
        boson_quad_comm_disjoint ha0 ha0 hb0 hb0,
        boson_quad_comm_disjoint ha1 ha1 hb1 hb1]
  rw [bosonBathHam_eq_bath_sum]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  unfold bosonBusPauli2Q
  calc _ = (((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
              bosonAnnihilate (4 + 2 * n) K (bathNWMode n b)) *
            bosonPauli1Q (4 + 2 * n) K (busMode n 0 0) (busMode n 0 1) g.1) *
            bosonPauli1Q (4 + 2 * n) K (busMode n 1 0) (busMode n 1 1) g.2 := (Matrix.mul_assoc _ _ _).symm
    _ = bosonPauli1Q (4 + 2 * n) K (busMode n 0 0) (busMode n 0 1) g.1 *
          (((bosonAnnihilate (4 + 2 * n) K (bathNWMode n a))ᴴ *
              bosonAnnihilate (4 + 2 * n) K (bathNWMode n b)) *
            bosonPauli1Q (4 + 2 * n) K (busMode n 1 0) (busMode n 1 1) g.2) := by
          rw [hcomm_bil a b 0 g.1, Matrix.mul_assoc]
    _ = _ := by rw [hcomm_bil a b 1 g.2, Matrix.mul_assoc]

/-- 4-mode bosonic bus-bath swap unitary `S_00 * S_01 * S_10 * S_11` swapping the 4 impurity
    modes with dual-rail bath qubits `(j 0, j 1)`. -/
noncomputable def bosonBusBathSwap (n K : ℕ) (j : Fin 2 → Fin n) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  bosonSwap (4 + 2 * n) K (busMode n 0 0) (bathMode n (j 0) 0) *
  bosonSwap (4 + 2 * n) K (busMode n 0 1) (bathMode n (j 0) 1) *
  bosonSwap (4 + 2 * n) K (busMode n 1 0) (bathMode n (j 1) 0) *
  bosonSwap (4 + 2 * n) K (busMode n 1 1) (bathMode n (j 1) 1)

lemma bosonBusBathSwap_unitary (n K : ℕ) (j : Fin 2 → Fin n) :
    (bosonBusBathSwap n K j)ᴴ * bosonBusBathSwap n K j = 1 ∧
      bosonBusBathSwap n K j * (bosonBusBathSwap n K j)ᴴ = 1 := by
  have h1 := bosonSwap_unitary (4 + 2 * n) K (busMode n 0 0) (bathMode n (j 0) 0)
  have h2 := bosonSwap_unitary (4 + 2 * n) K (busMode n 0 1) (bathMode n (j 0) 1)
  have h3 := bosonSwap_unitary (4 + 2 * n) K (busMode n 1 0) (bathMode n (j 1) 0)
  have h4 := bosonSwap_unitary (4 + 2 * n) K (busMode n 1 1) (bathMode n (j 1) 1)
  unfold bosonBusBathSwap
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bosonSwap _ _ (busMode n 0 0) _)ᴴ, h1.1, Matrix.one_mul,
        ← Matrix.mul_assoc (bosonSwap _ _ (busMode n 0 1) _)ᴴ, h2.1, Matrix.one_mul,
        ← Matrix.mul_assoc (bosonSwap _ _ (busMode n 1 0) _)ᴴ, h3.1, Matrix.one_mul, h4.1]
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bosonSwap _ _ (busMode n 1 1) _), h4.2, Matrix.one_mul,
        ← Matrix.mul_assoc (bosonSwap _ _ (busMode n 1 0) _), h3.2, Matrix.one_mul,
        ← Matrix.mul_assoc (bosonSwap _ _ (busMode n 0 1) _), h2.2, Matrix.one_mul, h1.2]

/-- Exact bosonic bus-bath swap conjugation of annihilation operators `d_{α,s} ↦ -i b_{j_α, s}`. -/
lemma bosonBusBathSwap_conj_busAnnihilate (n K : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (α s : Fin 2) :
    (bosonBusBathSwap n K j)ᴴ * bosonAnnihilate (4 + 2 * n) K (busMode n α s) *
      bosonBusBathSwap n K j =
      (-I) • bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s) := by
  have hbb : ∀ α' s', busMode n α' s' ≠ bathMode n (j α') s' := fun α' s' =>
    busMode_ne_bathMode n α' s' (j α') s'
  have hne_bus : ∀ α₁ s₁ α₂ s₂ : Fin 2, (α₁, s₁) ≠ (α₂, s₂) →
      busMode n α₁ s₁ ≠ busMode n α₂ s₂ := by
    intro α₁ s₁ α₂ s₂ hne h
    have hv := congrArg Fin.val h
    fin_cases α₁ <;> fin_cases s₁ <;> fin_cases α₂ <;> fin_cases s₂ <;>
      first | exact absurd rfl hne | (simp [busMode] at hv)
  have hne_bath : ∀ α₁ s₁ α₂ s₂ : Fin 2, (α₁, s₁) ≠ (α₂, s₂) →
      bathMode n (j α₁) s₁ ≠ bathMode n (j α₂) s₂ := by
    intro α₁ s₁ α₂ s₂ hne h
    have hv := congrArg Fin.val h
    simp only [bathMode] at hv
    have hs : s₁ = s₂ := by
      fin_cases s₁ <;> fin_cases s₂ <;> simp at hv ⊢ <;> omega
    subst s₂
    have hj_eq : j α₁ = j α₂ := Fin.ext (by omega)
    have hα : α₁ = α₂ := by
      fin_cases α₁ <;> fin_cases α₂
      · rfl
      · exact absurd hj_eq hj
      · exact absurd hj_eq.symm hj
      · rfl
    exact hne (Prod.ext hα rfl)
  set S00 := bosonSwap (4 + 2 * n) K (busMode n 0 0) (bathMode n (j 0) 0)
  set S01 := bosonSwap (4 + 2 * n) K (busMode n 0 1) (bathMode n (j 0) 1)
  set S10 := bosonSwap (4 + 2 * n) K (busMode n 1 0) (bathMode n (j 1) 0)
  set S11 := bosonSwap (4 + 2 * n) K (busMode n 1 1) (bathMode n (j 1) 1)
  have hfold : ∀ X : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ,
      (bosonBusBathSwap n K j)ᴴ * X * bosonBusBathSwap n K j =
        S11ᴴ * (S10ᴴ * (S01ᴴ * (S00ᴴ * X * S00) * S01) * S10) * S11 := by
    intro X; unfold bosonBusBathSwap; simp only [S00, S01, S10, S11, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfold]
  fin_cases α <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0)
    rw [bosonSwap_conj_annihilate (hbb 0 0), ite_eq_left_iff.mpr (fun h => absurd rfl h),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 0 1),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 0 1 (j 0) 0).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 0 0 0 1 (by decide))),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 1 0),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 0 (j 0) 0).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 0 0 1 0 (by decide))),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 1 1),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 0) 0).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 0 0 1 1 (by decide)))]
  · -- (0, 1)
    rw [bosonSwap_conj_annihilate (hbb 0 0),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 0 1 0 0 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 0 1 (j 0) 0)),
      bosonSwap_conj_annihilate (hbb 0 1), ite_eq_left_iff.mpr (fun h => absurd rfl h),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 1 0),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 0 (j 0) 1).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 0 1 1 0 (by decide))),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 1 1),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 0) 1).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 0 1 1 1 (by decide)))]
  · -- (1, 0)
    rw [bosonSwap_conj_annihilate (hbb 0 0),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 1 0 0 0 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 0 (j 0) 0)),
      bosonSwap_conj_annihilate (hbb 0 1),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 1 0 0 1 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 0 (j 0) 1)),
      bosonSwap_conj_annihilate (hbb 1 0), ite_eq_left_iff.mpr (fun h => absurd rfl h),
      Matrix.mul_smul, Matrix.smul_mul, bosonSwap_conj_annihilate (hbb 1 1),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 1) 0).symm),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bath 1 0 1 1 (by decide)))]
  · -- (1, 1)
    rw [bosonSwap_conj_annihilate (hbb 0 0),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 1 1 0 0 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 0) 0)),
      bosonSwap_conj_annihilate (hbb 0 1),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 1 1 0 1 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 0) 1)),
      bosonSwap_conj_annihilate (hbb 1 0),
      ite_eq_right_iff.mpr (fun h => absurd h (hne_bus 1 1 1 0 (by decide))),
      ite_eq_right_iff.mpr (fun h => absurd h (busMode_ne_bathMode n 1 1 (j 1) 0)),
      bosonSwap_conj_annihilate (hbb 1 1), ite_eq_left_iff.mpr (fun h => absurd rfl h)]

/-- **Exact Bosonic 2-Qubit Pauli Conjugation (Zero Phase Twist!):**
    `(bosonBusBathSwap n K j)ᴴ * bosonBusPauli2Q n K g * bosonBusBathSwap n K j = bosonBathPauli2Q n K j g`
    globally on `BosonCfg (4 + 2 * n) K`! -/
theorem bosonBusBathSwap_conj_pauli2Q (n K : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (g : BusPauli2Q) :
    (bosonBusBathSwap n K j)ᴴ * bosonBusPauli2Q n K g * bosonBusBathSwap n K j =
      bosonBathPauli2Q n K j g := by
  set S := bosonBusBathSwap n K j
  have hSl : Sᴴ * S = 1 := (bosonBusBathSwap_unitary n K j).1
  have hSr : S * Sᴴ = 1 := (bosonBusBathSwap_unitary n K j).2
  have hann : ∀ α s, Sᴴ * bosonAnnihilate (4 + 2 * n) K (busMode n α s) * S =
      (-I) • bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s) :=
    fun α s => bosonBusBathSwap_conj_busAnnihilate n K j hj α s
  have hcre : ∀ α s, Sᴴ * (bosonAnnihilate (4 + 2 * n) K (busMode n α s))ᴴ * S =
      I • (bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s))ᴴ := by
    intro α s
    have h := congrArg Matrix.conjTranspose (hann α s)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.mul_assoc] using h
  have hbil : ∀ α s₁ s₂,
      Sᴴ * ((bosonAnnihilate (4 + 2 * n) K (busMode n α s₁))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (busMode n α s₂)) * S =
      (bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₁))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₂) := by
    intro α s₁ s₂
    calc Sᴴ * ((bosonAnnihilate (4 + 2 * n) K (busMode n α s₁))ᴴ *
            bosonAnnihilate (4 + 2 * n) K (busMode n α s₂)) * S
        = (Sᴴ * (bosonAnnihilate (4 + 2 * n) K (busMode n α s₁))ᴴ * S) *
          (Sᴴ * bosonAnnihilate (4 + 2 * n) K (busMode n α s₂) * S) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S Sᴴ, hSr, Matrix.one_mul]
      _ = (I • (bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₁))ᴴ) *
          ((-I) • bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₂)) := by
          rw [hcre α s₁, hann α s₂]
      _ = (bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₁))ᴴ *
          bosonAnnihilate (4 + 2 * n) K (bathMode n (j α) s₂) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hI : I * (-I) = 1 := by linear_combination -Complex.I_mul_I
          rw [hI, one_smul]
  have h1q : ∀ α p, Sᴴ * bosonPauli1Q (4 + 2 * n) K (busMode n α 0) (busMode n α 1) p * S =
      bosonPauli1Q (4 + 2 * n) K (bathMode n (j α) 0) (bathMode n (j α) 1) p := by
    intro α p
    cases p with
    | I => simp [bosonPauli1Q, hSl]
    | X =>
      unfold bosonPauli1Q
      rw [Matrix.mul_add, Matrix.add_mul, hbil α 0 1, hbil α 1 0]
    | Y =>
      unfold bosonPauli1Q
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        hbil α 0 1, hbil α 1 0]
    | Z =>
      unfold bosonPauli1Q
      rw [Matrix.mul_sub, Matrix.sub_mul, hbil α 0 0, hbil α 1 1]
  unfold bosonBusPauli2Q bosonBathPauli2Q
  calc Sᴴ * (bosonPauli1Q (4 + 2 * n) K (busMode n 0 0) (busMode n 0 1) g.1 *
          bosonPauli1Q (4 + 2 * n) K (busMode n 1 0) (busMode n 1 1) g.2) * S
      = (Sᴴ * bosonPauli1Q (4 + 2 * n) K (busMode n 0 0) (busMode n 0 1) g.1 * S) *
        (Sᴴ * bosonPauli1Q (4 + 2 * n) K (busMode n 1 0) (busMode n 1 1) g.2 * S) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc S Sᴴ, hSr, Matrix.one_mul]
    _ = _ := by rw [h1q 0 g.1, h1q 1 g.2]

/-- Ideal single 2-qubit bosonic Pauli gate `e^{-i θ P_{j_0, j_1}}` on `BosonCfg (4 + 2 * n) K`. -/
noncomputable def idealBosonBathGate (n K : ℕ) (j : Fin 2 → Fin n) (g : BusPauli2Q) (θ : ℝ) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  fockEvol ((θ : ℂ) • bosonBathPauli2Q n K j g) 1

/-- Ideal `T`-gate universal bosonic quantum circuit on `BosonCfg (4 + 2 * n) K`. -/
noncomputable def idealBosonBathCircuit (n K : ℕ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  seqProd ((List.finRange T).map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r))

/-- Ideal bosonic readout swap `bosonSwap (d_1, b_1)` mapping the `|1⟩`-rail of logical qubit 0
    (`bathMode n 0 1`) onto impurity mode `d_1` (`busMode n 0 1`). -/
noncomputable def idealBosonReadoutSwap (n K : ℕ) (hn : 0 < n) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  bosonSwap (4 + 2 * n) K (busMode n 0 1) (bathNWMode n ⟨1, by omega⟩)

lemma idealBosonReadoutSwap_conj_click {n : ℕ} (K : ℕ) (hn : 0 < n) :
    (idealBosonReadoutSwap n K hn)ᴴ * bosonClick (4 + 2 * n) K (busMode n 0 1) *
      idealBosonReadoutSwap n K hn =
      bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1) := by
  have hmode : bathNWMode n ⟨1, by omega⟩ = bathMode n ⟨0, hn⟩ 1 := by
    ext; simp [bathNWMode, bathMode]
  unfold idealBosonReadoutSwap
  rw [bosonSwap_conj_click (busMode_ne_bathNWMode n 0 1 _), hmode]

private lemma boson_inner_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S U O : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin (S * U) ψ)
      (Matrix.toEuclideanLin O (Matrix.toEuclideanLin (S * U) ψ)) =
    inner ℂ (Matrix.toEuclideanLin U ψ)
      (Matrix.toEuclideanLin (Sᴴ * O * S) (Matrix.toEuclideanLin U ψ)) := by
  have hofLp : ∀ (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
      (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp := fun _ _ => rfl
  have h1 : ∀ (A : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι),
      inner ℂ (Matrix.toEuclideanLin A v) w = inner ℂ v (Matrix.toEuclideanLin Aᴴ w) := by
    intro A v w
    simp only [EuclideanSpace.inner_eq_star_dotProduct, hofLp, dotProduct,
      Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcomp : ∀ (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
      Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
    intro A B v
    apply WithLp.ofLp_injective 2
    rw [hofLp, hofLp, hofLp, Matrix.mulVec_mulVec]
  rw [hcomp S U ψ, h1 S, ← hcomp Sᴴ, ← hcomp _ S]

lemma idealBosonReadout_eq_bathClick {n : ℕ} (K : ℕ) (hn : 0 < n)
    (U_circ : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ)
    (ψ₀ : EuclideanSpace ℂ (BosonCfg (4 + 2 * n) K)) :
    (inner ℂ (Matrix.toEuclideanLin (idealBosonReadoutSwap n K hn * U_circ) ψ₀)
      (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (busMode n 0 1))
        (Matrix.toEuclideanLin (idealBosonReadoutSwap n K hn * U_circ) ψ₀))).re =
    (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
      (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀))).re :=
  congrArg Complex.re <| by
    rw [boson_inner_conj (idealBosonReadoutSwap n K hn) U_circ
        (bosonClick (4 + 2 * n) K (busMode n 0 1)) ψ₀,
      idealBosonReadoutSwap_conj_click K hn]

lemma bosonBusBathSwap_conj_fockEvol (n K : ℕ) (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1)
    (g : BusPauli2Q) (θ : ℝ) :
    (bosonBusBathSwap n K j)ᴴ * fockEvol ((θ : ℂ) • bosonBusPauli2Q n K g) 1 *
      bosonBusBathSwap n K j = idealBosonBathGate n K j g θ := by
  have hconj := fockEvol_unitary_conj (bosonBusBathSwap n K j)ᴴ ((θ : ℂ) • bosonBusPauli2Q n K g)
    (by simpa using (bosonBusBathSwap_unitary n K j).1)
    (by simpa using (bosonBusBathSwap_unitary n K j).2) 1
  simp only [Matrix.conjTranspose_conjTranspose] at hconj
  unfold idealBosonBathGate
  rw [← hconj]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, bosonBusBathSwap_conj_pauli2Q n K j hj g]

/-! ### Exact Dual-Rail Subspace Invariance & `bosonClick = bosonNum` on Dual-Rail States -/

/-- Dual-rail bosonic configuration: 4 impurity modes empty (`0` bosons) and every bath logical
    qubit `k ∈ Fin n` has exactly `1` boson distributed across its two rails `(2k, 2k+1)`. -/
def IsBosonDualRailCfg {n K : ℕ} (c : BosonCfg (4 + 2 * n) K) : Prop :=
  (∀ α s : Fin 2, (c.1 (busMode n α s)).1 = 0) ∧
  (∀ k : Fin n, (c.1 (bathMode n k 0)).1 + (c.1 (bathMode n k 1)).1 = 1)

lemma isBosonDualRailCfg_hardCore {n K : ℕ} {c : BosonCfg (4 + 2 * n) K}
    (hc : IsBosonDualRailCfg c) : IsHardCoreCfg c := by
  intro r
  by_cases hr : r.1 < 4
  · have hbus : ∃ α s : Fin 2, r = busMode n α s := by
      refine ⟨⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩, Fin.ext ?_⟩
      simp [busMode]; omega
    obtain ⟨α, s, rfl⟩ := hbus
    rw [hc.1 α s]; exact Nat.zero_le 1
  · have hbath : ∃ (k : Fin n) (s : Fin 2), r = bathMode n k s := by
      refine ⟨⟨(r.1 - 4) / 2, by omega⟩, ⟨(r.1 - 4) % 2, by omega⟩, Fin.ext ?_⟩
      simp [bathMode]; omega
    obtain ⟨k, s, rfl⟩ := hbath
    have hk := hc.2 k
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hk ⊢ <;> omega

instance isBosonDualRailCfg_decidable {n K : ℕ} (c : BosonCfg (4 + 2 * n) K) :
    Decidable (IsBosonDualRailCfg c) := by
  unfold IsBosonDualRailCfg
  infer_instance

/-- Projector onto the dual-rail bosonic code subspace. -/
noncomputable def dualRailProj (n K : ℕ) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  Matrix.diagonal fun c =>
    if IsBosonDualRailCfg c then (1 : ℂ) else 0

lemma bosonBathPauli2Q_comm_dualRailProj (n K : ℕ) (j : Fin 2 → Fin n) (g : BusPauli2Q) :
    bosonBathPauli2Q n K j g * dualRailProj n K = dualRailProj n K * bosonBathPauli2Q n K j g := by
  have hbil : ∀ (k : Fin n) (s₁ s₂ : Fin 2),
      ((bosonAnnihilate (4 + 2 * n) K (bathMode n k s₁))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathMode n k s₂)) * dualRailProj n K =
      dualRailProj n K *
      ((bosonAnnihilate (4 + 2 * n) K (bathMode n k s₁))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathMode n k s₂)) := by
    intro k s₁ s₂
    ext a b
    rw [dualRailProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : ((bosonAnnihilate (4 + 2 * n) K (bathMode n k s₁))ᴴ *
        bosonAnnihilate (4 + 2 * n) K (bathMode n k s₂)) a b = 0
    · simp [h0]
    · rw [Matrix.mul_apply] at h0
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      have h1 : (bosonAnnihilate (4 + 2 * n) K (bathMode n k s₁))ᴴ a c ≠ 0 := left_ne_zero_of_mul hc
      have h2 : bosonAnnihilate (4 + 2 * n) K (bathMode n k s₂) c b ≠ 0 := right_ne_zero_of_mul hc
      rw [bosonCreate_apply] at h1; rw [bosonAnnihilate_apply] at h2
      have hs1 : IsBosonStep (bathMode n k s₁) c a := by by_contra hn; exact h1 (if_neg hn)
      have hs2 : IsBosonStep (bathMode n k s₂) c b := by by_contra hn; exact h2 (if_neg hn)
      have hother : ∀ r, r ≠ bathMode n k 0 → r ≠ bathMode n k 1 → a.1 r = b.1 r := by
        intro r hr0 hr1
        have hne1 : r ≠ bathMode n k s₁ := by fin_cases s₁ <;> assumption
        have hne2 : r ≠ bathMode n k s₂ := by fin_cases s₂ <;> assumption
        exact (hs1.1 r hne1).symm.trans (hs2.1 r hne2)
      have hsum : (a.1 (bathMode n k 0)).1 + (a.1 (bathMode n k 1)).1 =
          (b.1 (bathMode n k 0)).1 + (b.1 (bathMode n k 1)).1 := by
        have h01 : bathMode n k 0 ≠ bathMode n k 1 := by
          intro h; have := congrArg Fin.val h; simp [bathMode] at this
        fin_cases s₁ <;> fin_cases s₂
        · change IsBosonStep (bathMode n k 0) c a at hs1
          change IsBosonStep (bathMode n k 0) c b at hs2
          have := hs1.2; have := hs2.2
          have := congrArg Fin.val (hs1.1 (bathMode n k 1) h01.symm)
          have := congrArg Fin.val (hs2.1 (bathMode n k 1) h01.symm); omega
        · change IsBosonStep (bathMode n k 0) c a at hs1
          change IsBosonStep (bathMode n k 1) c b at hs2
          have := hs1.2; have := hs2.2
          have := congrArg Fin.val (hs1.1 (bathMode n k 1) h01.symm)
          have := congrArg Fin.val (hs2.1 (bathMode n k 0) h01); omega
        · change IsBosonStep (bathMode n k 1) c a at hs1
          change IsBosonStep (bathMode n k 0) c b at hs2
          have := hs1.2; have := hs2.2
          have := congrArg Fin.val (hs1.1 (bathMode n k 0) h01)
          have := congrArg Fin.val (hs2.1 (bathMode n k 1) h01.symm); omega
        · change IsBosonStep (bathMode n k 1) c a at hs1
          change IsBosonStep (bathMode n k 1) c b at hs2
          have := hs1.2; have := hs2.2
          have := congrArg Fin.val (hs1.1 (bathMode n k 0) h01)
          have := congrArg Fin.val (hs2.1 (bathMode n k 0) h01); omega
      have hiff : IsBosonDualRailCfg a ↔ IsBosonDualRailCfg b := by
        have himp : ∀ α s, a.1 (busMode n α s) = b.1 (busMode n α s) := fun α s =>
          hother _ (busMode_ne_bathMode n α s k 0) (busMode_ne_bathMode n α s k 1)
        have hkb : ∀ k' : Fin n, k' ≠ k →
            a.1 (bathMode n k' 0) = b.1 (bathMode n k' 0) ∧
            a.1 (bathMode n k' 1) = b.1 (bathMode n k' 1) := by
          intro k' hk'
          have hne : ∀ s s' : Fin 2, bathMode n k' s ≠ bathMode n k s' := by
            intro s s' heq; have hv := congrArg Fin.val heq; simp [bathMode] at hv
            apply hk'; apply Fin.ext; fin_cases s <;> fin_cases s' <;> simp at hv <;> omega
          exact ⟨hother _ (hne 0 0) (hne 0 1), hother _ (hne 1 0) (hne 1 1)⟩
        constructor
        · rintro ⟨ha1, ha2⟩
          refine ⟨fun α s => by rw [← himp α s]; exact ha1 α s, fun k' => ?_⟩
          by_cases hk' : k' = k
          · subst hk'; rw [← hsum]; exact ha2 k'
          · obtain ⟨e0, e1⟩ := hkb k' hk'; rw [← e0, ← e1]; exact ha2 k'
        · rintro ⟨hb1, hb2⟩
          refine ⟨fun α s => by rw [himp α s]; exact hb1 α s, fun k' => ?_⟩
          by_cases hk' : k' = k
          · subst hk'; rw [hsum]; exact hb2 k'
          · obtain ⟨e0, e1⟩ := hkb k' hk'; rw [e0, e1]; exact hb2 k'
      classical
      by_cases hb : IsBosonDualRailCfg b
      · rw [if_pos hb, if_pos (hiff.mpr hb), mul_one, one_mul]
      · rw [if_neg hb, if_neg (mt hiff.mp hb), mul_zero, zero_mul]
  have h1q : ∀ (k : Fin n) (p : BusPauli1Q),
      bosonPauli1Q (4 + 2 * n) K (bathMode n k 0) (bathMode n k 1) p * dualRailProj n K =
      dualRailProj n K * bosonPauli1Q (4 + 2 * n) K (bathMode n k 0) (bathMode n k 1) p := by
    intro k p; cases p with
    | I => simp [bosonPauli1Q]
    | X => unfold bosonPauli1Q; rw [Matrix.add_mul, Matrix.mul_add, hbil k 0 1, hbil k 1 0]
    | Y => unfold bosonPauli1Q; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hbil k 0 1, hbil k 1 0]
    | Z => unfold bosonPauli1Q; rw [Matrix.sub_mul, Matrix.mul_sub, hbil k 0 0, hbil k 1 1]
  unfold bosonBathPauli2Q
  rw [Matrix.mul_assoc, h1q (j 1) g.2, ← Matrix.mul_assoc, h1q (j 0) g.1, Matrix.mul_assoc]

/-- Every ideal bosonic dual-rail circuit preserves the dual-rail bosonic code subspace (`≤ 1` boson/mode). -/
theorem idealBosonBathCircuit_comm_dualRailProj (n K : ℕ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    idealBosonBathCircuit n K targets pauli angle * dualRailProj n K =
      dualRailProj n K * idealBosonBathCircuit n K targets pauli angle := by
  have hgate : ∀ r : Fin T,
      idealBosonBathGate n K (targets r) (pauli r) (angle r) * dualRailProj n K =
      dualRailProj n K * idealBosonBathGate n K (targets r) (pauli r) (angle r) := by
    intro r
    unfold idealBosonBathGate
    apply boson_fockEvol_comm_of_comm
    rw [Matrix.smul_mul, Matrix.mul_smul, bosonBathPauli2Q_comm_dualRailProj]
  have hlist : ∀ L : List (Fin T),
      seqProd (L.map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r)) * dualRailProj n K =
      dualRailProj n K * seqProd (L.map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r)) := by
    intro L; induction L with
    | nil => simp [seqProd]
    | cons r rest ih =>
      rw [List.map_cons, seqProd_cons, Matrix.mul_assoc, hgate r, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  exact hlist (List.finRange T)

/-- On any dual-rail state `ψ₀` (`dualRailProj ψ₀ = ψ₀`), `bosonClick` and `bosonNum` agree
    identically on the circuit output `U_circ ψ₀`! -/
theorem idealBosonBathCircuit_click_eq_num {n : ℕ} (K : ℕ) (hn : 0 < n) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (BosonCfg (4 + 2 * n) K))
    (hψ_dr : Matrix.toEuclideanLin (dualRailProj n K) ψ₀ = ψ₀) :
    let U_circ := idealBosonBathCircuit n K targets pauli angle
    (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
      (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀))).re =
    (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
      (Matrix.toEuclideanLin (bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀))).re := by
  intro U_circ
  have hclick_num : bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1) * dualRailProj n K =
      bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1) * dualRailProj n K := by
    unfold bosonClick bosonNum dualRailProj
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext c
    by_cases h : IsBosonDualRailCfg c
    · simp only [h, ↓reduceIte, mul_one]
      have hle : (c.1 (bathMode n ⟨0, hn⟩ 1)).1 ≤ 1 := isBosonDualRailCfg_hardCore h _
      have hcases : (c.1 (bathMode n ⟨0, hn⟩ 1)).1 = 0 ∨ (c.1 (bathMode n ⟨0, hn⟩ 1)).1 = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [h]
  have hcomp : ∀ (A B : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ)
      (v : EuclideanSpace ℂ (BosonCfg (4 + 2 * n) K)),
      Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
    intro A B v
    apply WithLp.ofLp_injective 2
    exact (Matrix.mulVec_mulVec v.ofLp A B).symm
  have hcomm_U : U_circ * dualRailProj n K = dualRailProj n K * U_circ :=
    idealBosonBathCircuit_comm_dualRailProj n K targets pauli angle
  have hP_U : Matrix.toEuclideanLin (dualRailProj n K) (Matrix.toEuclideanLin U_circ ψ₀) =
      Matrix.toEuclideanLin U_circ ψ₀ := by
    rw [← hcomp, ← hcomm_U, hcomp, hψ_dr]
  have hvec : Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀) =
      Matrix.toEuclideanLin (bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
        (Matrix.toEuclideanLin U_circ ψ₀) := by
    calc Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ ψ₀)
        = Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
            (Matrix.toEuclideanLin (dualRailProj n K) (Matrix.toEuclideanLin U_circ ψ₀)) := by
            rw [hP_U]
      _ = Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1) * dualRailProj n K)
            (Matrix.toEuclideanLin U_circ ψ₀) := (hcomp _ _ _).symm
      _ = Matrix.toEuclideanLin (bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1) * dualRailProj n K)
            (Matrix.toEuclideanLin U_circ ψ₀) := by rw [hclick_num]
      _ = Matrix.toEuclideanLin (bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
            (Matrix.toEuclideanLin (dualRailProj n K) (Matrix.toEuclideanLin U_circ ψ₀)) := hcomp _ _ _
      _ = Matrix.toEuclideanLin (bosonNum (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
            (Matrix.toEuclideanLin U_circ ψ₀) := by rw [hP_U]
  rw [hvec]

end BosonBoxcarBath

/-! ## Part 4: Part (a) Many-Fold Bosonic OTOC Closure (`p = 9T + 1` folds, Explicit Poly `lam_sw`) -/

section BosonManyFoldPartA

private lemma boson_conj_four_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D G : Matrix ι ι ℂ) :
    Dᴴ * (Cᴴ * (Bᴴ * (Aᴴ * (G * (A * (B * (C * D))))))) =
      (A * B * C * D)ᴴ * G * (A * B * C * D) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma boson_conj_four_prod_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D G : Matrix ι ι ℂ) :
    (A * B * C * D)ᴴ * G * (A * B * C * D) =
      Dᴴ * Cᴴ * Bᴴ * Aᴴ * G * A * B * C * D := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A single forward (`fwd = true`) or backward (`fwd = false`) Keldysh fold segment on
    `BosonCfg (4 + 2 * n) K` with time-independent bosonic boxcar bath `bosonBathHam`. -/
structure BosonFoldSegment (n K : ℕ) where
  fwd : Bool
  dur : ℝ
  H_imp : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ
  H_hyb : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ

/-- Actual bosonic unitary generated by a Keldysh fold segment under time-independent `bosonBathHam`. -/
noncomputable def bosonFoldSegmentUnitary {n : ℕ} (K : ℕ) (D : ℝ) (k_gap : ℤ)
    (seg : BosonFoldSegment n K) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  let H_tot := bosonBathHam n K D k_gap + seg.H_imp + seg.H_hyb
  if seg.fwd then fockEvol H_tot seg.dur else fockEvol (-H_tot) seg.dur

lemma bosonFoldSegmentUnitary_unitary {n : ℕ} (K : ℕ) (D : ℝ) (k_gap : ℤ)
    (seg : BosonFoldSegment n K)
    (himp : seg.H_imp.IsHermitian) (hhyb : seg.H_hyb.IsHermitian) :
    (bosonFoldSegmentUnitary K D k_gap seg)ᴴ * bosonFoldSegmentUnitary K D k_gap seg = 1 := by
  have hH : (bosonBathHam n K D k_gap + seg.H_imp + seg.H_hyb).IsHermitian :=
    ((bosonBathHam_isHermitian n K D k_gap).add himp).add hhyb
  unfold bosonFoldSegmentUnitary
  split_ifs
  · exact fockEvol_unitary_left _ hH _
  · exact fockEvol_unitary_left _ hH.neg _

/-- 3-segment folded single-mode bosonic swap block (`b_m ↔ d_{α,s}`):
    forward shift `+m π/D`, brief `b_0`-only swap pulse `±lam_sw • bosonHop(d_{α,s}, b_0)` for
    `τ_sw = π/(2 lam_sw)`, backward shift `-m π/D`. -/
noncomputable def bosonFoldSwapMode {n : ℕ} (hn : 0 < n) (K : ℕ) (D lam_sw : ℝ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) : List (BosonFoldSegment n K) :=
  let H_sw := (((if sign then (1 : ℝ) else -1) * lam_sw : ℝ) : ℂ) •
    bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
  [ ⟨true, (m.1 : ℝ) * Real.pi / D, 0, 0⟩,
    ⟨true, Real.pi / (2 * lam_sw), 0, H_sw⟩,
    ⟨false, (m.1 : ℝ) * Real.pi / D, 0, 0⟩ ]

lemma bosonFoldSwapMode_error {n : ℕ} (hn : 0 < n) (K : ℕ) {D lam_sw : ℝ}
    (hD : 0 < D) (hlam : 0 < lam_sw) (k_gap : ℤ) (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    let U_act := seqProd ((bosonFoldSwapMode hn K D lam_sw α s m sign).map
      (bosonFoldSegmentUnitary K D k_gap))
    let U_id := if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m)
                else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m))ᴴ
    U_actᴴ * U_act = 1 ∧ U_idᴴ * U_id = 1 ∧
      ‖U_act - U_id‖ ≤ (Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖ := by
  intro U_act U_id
  have h2n : 0 < 2 * n := by omega
  have hH := bosonBathHam_isHermitian n K D k_gap
  set H_sw : Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
    (((if sign then (1 : ℝ) else -1) * lam_sw : ℝ) : ℂ) •
      bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)
  have hHsw : H_sw.IsHermitian := by
    show H_swᴴ = H_sw
    simp only [H_sw, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (bosonHop_isHermitian _ _ _ _).eq]
  set U_sh := fockEvol (bosonBathHam n K D k_gap) ((m.1 : ℝ) * Real.pi / D)
  have hUsh_u : U_shᴴ * U_sh = 1 := fockEvol_unitary_left _ hH _
  have hUsh_adj : fockEvol (-(bosonBathHam n K D k_gap)) ((m.1 : ℝ) * Real.pi / D) = U_shᴴ := by
    rw [fockEvol_conjTranspose _ hH]
    unfold fockEvol heat; congr 1
    simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
  set τ := Real.pi / (2 * lam_sw)
  have hτ : 0 ≤ τ := by positivity
  have hUact_eq : U_act = U_shᴴ * fockEvol (bosonBathHam n K D k_gap + H_sw) τ * U_sh := by
    simp only [U_act, bosonFoldSwapMode, List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
      bosonFoldSegmentUnitary, ↓reduceIte, Bool.false_eq_true, add_zero, hUsh_adj, Matrix.mul_assoc]
    rfl
  set S0 := if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)
            else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩))ᴴ
  have hS0_evol : fockEvol H_sw τ = S0 := by
    cases sign
    · simp only [H_sw, S0, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have h1 : fockEvol (((-lam_sw : ℝ) : ℂ) •
            bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)) τ =
          (fockEvol ((lam_sw : ℂ) •
            bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)) τ)ᴴ := by
        have hLh : ((lam_sw : ℂ) •
            bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)).IsHermitian := by
          show ((lam_sw : ℂ) • bosonHop _ _ _ _)ᴴ = _
          simp [Matrix.conjTranspose_smul, (bosonHop_isHermitian _ _ _ _).eq]
        rw [fockEvol_conjTranspose _ hLh]
        unfold fockEvol heat; congr 1
        simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
      rw [h1, fockEvol_bosonHop_pi_div_two _ _ hlam]
    · simp only [H_sw, S0, ↓reduceIte, one_mul]
      exact fockEvol_bosonHop_pi_div_two _ _ hlam
  have hUid_eq : U_id = U_shᴴ * S0 * U_sh :=
    (boson_bath_shift_conj_swap hn K hD k_gap α s m sign).symm
  have hUact_u : U_actᴴ * U_act = 1 := by
    apply seqProd_unitary
    intro X hX
    simp only [bosonFoldSwapMode, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact bosonFoldSegmentUnitary_unitary K D k_gap _ Matrix.isHermitian_zero Matrix.isHermitian_zero
    · exact bosonFoldSegmentUnitary_unitary K D k_gap _ Matrix.isHermitian_zero hHsw
    · exact bosonFoldSegmentUnitary_unitary K D k_gap _ Matrix.isHermitian_zero Matrix.isHermitian_zero
  have hUid_u : U_idᴴ * U_id = 1 := by
    cases sign
    · simp only [U_id, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_conjTranspose]
      exact (bosonSwap_unitary _ _ _ _).2
    · simp only [U_id, ↓reduceIte]
      exact (bosonSwap_unitary _ _ _ _).1
  refine ⟨hUact_u, hUid_u, ?_⟩
  rw [hUact_eq, hUid_eq, ← hS0_evol]
  have hsub : U_shᴴ * fockEvol (bosonBathHam n K D k_gap + H_sw) τ * U_sh -
      U_shᴴ * fockEvol H_sw τ * U_sh =
      U_shᴴ * (fockEvol (bosonBathHam n K D k_gap + H_sw) τ - fockEvol H_sw τ) * U_sh := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hshort := short_pulse_swap_error (bosonBathHam n K D k_gap) H_sw hH hHsw hτ
  have hUsh1 : ‖U_sh‖ ≤ 1 := norm_unitary_le_one U_sh hUsh_u
  have hUshH1 : ‖U_shᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUsh1
  calc ‖U_shᴴ * (fockEvol (bosonBathHam n K D k_gap + H_sw) τ - fockEvol H_sw τ) * U_sh‖
      ≤ ‖U_shᴴ * (fockEvol (bosonBathHam n K D k_gap + H_sw) τ - fockEvol H_sw τ)‖ * ‖U_sh‖ :=
        norm_mul_le _ _
    _ ≤ (‖U_shᴴ‖ * ‖fockEvol (bosonBathHam n K D k_gap + H_sw) τ - fockEvol H_sw τ‖) * 1 :=
        mul_le_mul (norm_mul_le _ _) hUsh1 (norm_nonneg _) (by positivity)
    _ ≤ (1 * (τ * ‖bosonBathHam n K D k_gap‖)) * 1 := by gcongr
    _ = τ * ‖bosonBathHam n K D k_gap‖ := by ring

/-- 2-segment folded bosonic impurity gate block (`H_hyb = 0`, exact bath cancellation). -/
noncomputable def bosonFoldImpGate (n K : ℕ) (g : BusPauli2Q) (θ : ℝ) :
    List (BosonFoldSegment n K) :=
  [ ⟨true, 1, (θ : ℂ) • bosonBusPauli2Q n K g, 0⟩,
    ⟨false, 1, 0, 0⟩ ]

lemma bosonFoldImpGate_exact (n K : ℕ) (D : ℝ) (k_gap : ℤ) (g : BusPauli2Q) (θ : ℝ) :
    seqProd ((bosonFoldImpGate n K g θ).map (bosonFoldSegmentUnitary K D k_gap)) =
      fockEvol ((θ : ℂ) • bosonBusPauli2Q n K g) 1 := by
  have hcomm : bosonBathHam n K D k_gap * ((θ : ℂ) • bosonBusPauli2Q n K g) =
      ((θ : ℂ) • bosonBusPauli2Q n K g) * bosonBathHam n K D k_gap := by
    rw [Matrix.mul_smul, Matrix.smul_mul, bosonBathHam_comm_bosonBusPauli2Q]
  have hneg : fockEvol (-(bosonBathHam n K D k_gap)) 1 = fockEvol (bosonBathHam n K D k_gap) (-1) := by
    unfold fockEvol heat; congr 1
    simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
  simp only [bosonFoldImpGate, List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
    bosonFoldSegmentUnitary, ↓reduceIte, Bool.false_eq_true, add_zero, hneg]
  rw [fockEvol_add_commute _ _ hcomm 1, ← Matrix.mul_assoc, ← fockEvol_add,
    neg_add_cancel, fockEvol_zero, Matrix.one_mul]

/-- Complete folded schedule for one 2-qubit bosonic logical gate `(j, g, θ)`. -/
noncomputable def bosonFoldGateBlock {n : ℕ} (hn : 0 < n) (K : ℕ) (D lam_sw : ℝ)
    (j : Fin 2 → Fin n) (g : BusPauli2Q) (θ : ℝ) : List (BosonFoldSegment n K) :=
  let m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  let m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  let m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  let m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  bosonFoldSwapMode hn K D lam_sw 1 1 m11 true ++
  bosonFoldSwapMode hn K D lam_sw 1 0 m10 true ++
  bosonFoldSwapMode hn K D lam_sw 0 1 m01 true ++
  bosonFoldSwapMode hn K D lam_sw 0 0 m00 true ++
  bosonFoldImpGate n K g θ ++
  bosonFoldSwapMode hn K D lam_sw 0 0 m00 false ++
  bosonFoldSwapMode hn K D lam_sw 0 1 m01 false ++
  bosonFoldSwapMode hn K D lam_sw 1 0 m10 false ++
  bosonFoldSwapMode hn K D lam_sw 1 1 m11 false

lemma bosonFoldGateBlock_error {n : ℕ} (hn : 0 < n) (K : ℕ) {D lam_sw : ℝ}
    (hD : 0 < D) (hlam : 0 < lam_sw) (k_gap : ℤ)
    (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) (θ : ℝ) :
    let U_act := seqProd ((bosonFoldGateBlock hn K D lam_sw j g θ).map
      (bosonFoldSegmentUnitary K D k_gap))
    let U_id := idealBosonBathGate n K j g θ
    U_actᴴ * U_act = 1 ∧ U_idᴴ * U_id = 1 ∧
      ‖U_act - U_id‖ ≤ 8 * ((Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖) := by
  intro U_act U_id
  set m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  set m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  set m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  set m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  have hm00 : bathNWMode n m00 = bathMode n (j 0) 0 := by ext; simp [bathNWMode, bathMode, m00]
  have hm01 : bathNWMode n m01 = bathMode n (j 0) 1 := by ext; simp [bathNWMode, bathMode, m01]; omega
  have hm10 : bathNWMode n m10 = bathMode n (j 1) 0 := by ext; simp [bathNWMode, bathMode, m10]
  have hm11 : bathNWMode n m11 = bathMode n (j 1) 1 := by ext; simp [bathNWMode, bathMode, m11]; omega
  set A1 := seqProd ((bosonFoldSwapMode hn K D lam_sw 1 1 m11 true).map (bosonFoldSegmentUnitary K D k_gap))
  set A2 := seqProd ((bosonFoldSwapMode hn K D lam_sw 1 0 m10 true).map (bosonFoldSegmentUnitary K D k_gap))
  set A3 := seqProd ((bosonFoldSwapMode hn K D lam_sw 0 1 m01 true).map (bosonFoldSegmentUnitary K D k_gap))
  set A4 := seqProd ((bosonFoldSwapMode hn K D lam_sw 0 0 m00 true).map (bosonFoldSegmentUnitary K D k_gap))
  set A5 := seqProd ((bosonFoldImpGate n K g θ).map (bosonFoldSegmentUnitary K D k_gap))
  set A6 := seqProd ((bosonFoldSwapMode hn K D lam_sw 0 0 m00 false).map (bosonFoldSegmentUnitary K D k_gap))
  set A7 := seqProd ((bosonFoldSwapMode hn K D lam_sw 0 1 m01 false).map (bosonFoldSegmentUnitary K D k_gap))
  set A8 := seqProd ((bosonFoldSwapMode hn K D lam_sw 1 0 m10 false).map (bosonFoldSegmentUnitary K D k_gap))
  set A9 := seqProd ((bosonFoldSwapMode hn K D lam_sw 1 1 m11 false).map (bosonFoldSegmentUnitary K D k_gap))
  set B1 := bosonSwap (4 + 2 * n) K (busMode n 1 1) (bathNWMode n m11)
  set B2 := bosonSwap (4 + 2 * n) K (busMode n 1 0) (bathNWMode n m10)
  set B3 := bosonSwap (4 + 2 * n) K (busMode n 0 1) (bathNWMode n m01)
  set B4 := bosonSwap (4 + 2 * n) K (busMode n 0 0) (bathNWMode n m00)
  set B5 := fockEvol ((θ : ℂ) • bosonBusPauli2Q n K g) 1
  set B6 := (bosonSwap (4 + 2 * n) K (busMode n 0 0) (bathNWMode n m00))ᴴ
  set B7 := (bosonSwap (4 + 2 * n) K (busMode n 0 1) (bathNWMode n m01))ᴴ
  set B8 := (bosonSwap (4 + 2 * n) K (busMode n 1 0) (bathNWMode n m10))ᴴ
  set B9 := (bosonSwap (4 + 2 * n) K (busMode n 1 1) (bathNWMode n m11))ᴴ
  have h1 := bosonFoldSwapMode_error hn K hD hlam k_gap 1 1 m11 true
  have h2 := bosonFoldSwapMode_error hn K hD hlam k_gap 1 0 m10 true
  have h3 := bosonFoldSwapMode_error hn K hD hlam k_gap 0 1 m01 true
  have h4 := bosonFoldSwapMode_error hn K hD hlam k_gap 0 0 m00 true
  have h5_eq : A5 = B5 := bosonFoldImpGate_exact n K D k_gap g θ
  have hB5_u : B5ᴴ * B5 = 1 := by
    apply fockEvol_unitary_left
    show ((θ : ℂ) • bosonBusPauli2Q n K g)ᴴ = _
    simp [Matrix.conjTranspose_smul, (bosonBusPauli2Q_isHermitian n K g).eq]
  have h6 := bosonFoldSwapMode_error hn K hD hlam k_gap 0 0 m00 false
  have h7 := bosonFoldSwapMode_error hn K hD hlam k_gap 0 1 m01 false
  have h8 := bosonFoldSwapMode_error hn K hD hlam k_gap 1 0 m10 false
  have h9 := bosonFoldSwapMode_error hn K hD hlam k_gap 1 1 m11 false
  have hUact_eq : U_act = seqProd [A1, A2, A3, A4, A5, A6, A7, A8, A9] := by
    simp only [U_act, bosonFoldGateBlock, List.map_append, seqProd_append, seqProd, Matrix.one_mul,
      Matrix.mul_assoc]
    rfl
  have hUid_eq : U_id = seqProd [B1, B2, B3, B4, B5, B6, B7, B8, B9] := by
    have hS : bosonBusBathSwap n K j = B4 * B3 * B2 * B1 := by
      unfold bosonBusBathSwap; rw [← hm00, ← hm01, ← hm10, ← hm11]
    have hgate : (B4 * B3 * B2 * B1)ᴴ * B5 * (B4 * B3 * B2 * B1) = U_id := by
      rw [← hS]
      exact bosonBusBathSwap_conj_fockEvol n K j hj g θ
    rw [← hgate]
    simp only [seqProd, Matrix.one_mul]
    exact boson_conj_four_prod_left B4 B3 B2 B1 B5
  set e := (Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖
  have hL1_u : ∀ U ∈ [A1, A2, A3, A4, A5, A6, A7, A8, A9], Uᴴ * U = 1 := by
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · rw [h5_eq]; exact hB5_u
    · exact h6.1
    · exact h7.1
    · exact h8.1
    · exact h9.1
  have hL2_u : ∀ V ∈ [B1, B2, B3, B4, B5, B6, B7, B8, B9], Vᴴ * V = 1 := by
    intro V hV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
    rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.2.1
    · exact h2.2.1
    · exact h3.2.1
    · exact h4.2.1
    · exact hB5_u
    · exact h6.2.1
    · exact h7.2.1
    · exact h8.2.1
    · exact h9.2.1
  refine ⟨hUact_eq ▸ seqProd_unitary _ hL1_u, hUid_eq ▸ seqProd_unitary _ hL2_u, ?_⟩
  rw [hUact_eq, hUid_eq]
  have htel := seqProd_sub_norm_le [A1, A2, A3, A4, A5, A6, A7, A8, A9]
    [B1, B2, B3, B4, B5, B6, B7, B8, B9] [e, e, e, e, 0, e, e, e, e]
    rfl rfl hL1_u hL2_u (by
      intro i hi1 _ _
      simp only [List.length_cons, List.length_nil] at hi1
      interval_cases i
      · exact h1.2.2
      · exact h2.2.2
      · exact h3.2.2
      · exact h4.2.2
      · simp [h5_eq]
      · exact h6.2.2
      · exact h7.2.2
      · exact h8.2.2
      · exact h9.2.2)
  refine htel.trans_eq ?_
  simp only [List.sum_cons, List.sum_nil]
  ring

/-- Complete `p`-fold Keldysh schedule for a `T`-gate universal bosonic circuit plus readout swap. -/
noncomputable def bosonCircuitFoldSchedule {n : ℕ} (hn : 0 < n) (K : ℕ) (D lam_sw : ℝ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    List (BosonFoldSegment n K) :=
  ((List.finRange T).flatMap fun r => bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)) ++
    bosonFoldSwapMode hn K D lam_sw 0 1 ⟨1, by omega⟩ true

/-- Count of backward (`fwd = false`) segments in a bosonic Keldysh fold schedule (= number of folds `p`). -/
def bosonFoldCount {n K : ℕ} (L : List (BosonFoldSegment n K)) : ℕ :=
  (L.filter fun seg => !seg.fwd).length

lemma bosonFoldCount_circuitSchedule {n : ℕ} (hn : 0 < n) (K : ℕ) (D lam_sw : ℝ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    bosonFoldCount (bosonCircuitFoldSchedule hn K D lam_sw targets pauli angle) = 9 * T + 1 := by
  have hswap : ∀ α s m sign, bosonFoldCount (bosonFoldSwapMode hn K D lam_sw α s m sign) = 1 := by
    intro α s m sign; simp [bosonFoldCount, bosonFoldSwapMode]
  have hgate : ∀ j g θ, bosonFoldCount (bosonFoldGateBlock hn K D lam_sw j g θ) = 9 := by
    intro j g θ; simp [bosonFoldCount, bosonFoldGateBlock, bosonFoldSwapMode, bosonFoldImpGate]
  have happ : ∀ L₁ L₂ : List (BosonFoldSegment n K),
      bosonFoldCount (L₁ ++ L₂) = bosonFoldCount L₁ + bosonFoldCount L₂ := by
    intro L₁ L₂; simp [bosonFoldCount, List.filter_append]
  have hflat : ∀ (L : List (Fin T)),
      bosonFoldCount (L.flatMap fun r => bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)) =
        9 * L.length := by
    intro L; induction L with
    | nil => simp [bosonFoldCount]
    | cons r rest ih =>
      rw [List.flatMap_cons, happ, hgate, ih, List.length_cons]; omega
  unfold bosonCircuitFoldSchedule
  rw [happ, hflat, hswap, List.length_finRange]

/-- Telescoped unitary error bound for the `p = 9T + 1`-fold bosonic OTOC circuit simulation. -/
theorem boson_many_fold_otoc_circuit_error {n : ℕ} (hn : 0 < n) (K : ℕ) {D lam_sw : ℝ}
    (hD : 0 < D) (hlam : 0 < lam_sw) (k_gap : ℤ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    let U_fold := seqProd ((bosonCircuitFoldSchedule hn K D lam_sw targets pauli angle).map
      (bosonFoldSegmentUnitary K D k_gap))
    let U_ideal := idealBosonReadoutSwap n K hn * idealBosonBathCircuit n K targets pauli angle
    U_foldᴴ * U_fold = 1 ∧ U_idealᴴ * U_ideal = 1 ∧
      ‖U_fold - U_ideal‖ ≤
        ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖) := by
  intro U_fold U_ideal
  set e := (Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖
  have hcirc : ∀ (L : List (Fin T)),
      let Ua := seqProd ((L.flatMap fun r =>
        bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)).map
          (bosonFoldSegmentUnitary K D k_gap))
      let Ui := seqProd (L.map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r))
      Uaᴴ * Ua = 1 ∧ Uiᴴ * Ui = 1 ∧ ‖Ua - Ui‖ ≤ (8 * L.length : ℝ) * e := by
    intro L
    induction L with
    | nil => simp [seqProd]
    | cons r rest ih =>
      obtain ⟨hrest_a, hrest_i, hrest_e⟩ := ih
      have hg := bosonFoldGateBlock_error hn K hD hlam k_gap (targets r) (hdist r) (pauli r) (angle r)
      dsimp only
      rw [List.flatMap_cons, List.map_append, seqProd_append, List.map_cons, seqProd_cons]
      set Ur_a := seqProd ((bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)).map
        (bosonFoldSegmentUnitary K D k_gap))
      set Ur_i := idealBosonBathGate n K (targets r) (pauli r) (angle r)
      set Urest_a := seqProd ((rest.flatMap fun r =>
        bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)).map
          (bosonFoldSegmentUnitary K D k_gap))
      set Urest_i := seqProd (rest.map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r))
      have hua : (Urest_a * Ur_a)ᴴ * (Urest_a * Ur_a) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Urest_aᴴ,
          hrest_a, Matrix.one_mul, hg.1]
      have hui : (Urest_i * Ur_i)ᴴ * (Urest_i * Ur_i) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Urest_iᴴ,
          hrest_i, Matrix.one_mul, hg.2.1]
      refine ⟨hua, hui, ?_⟩
      have hsplit : Urest_a * Ur_a - Urest_i * Ur_i =
          (Urest_a - Urest_i) * Ur_a + Urest_i * (Ur_a - Ur_i) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsplit]
      have h1 : ‖(Urest_a - Urest_i) * Ur_a‖ ≤ (8 * rest.length : ℝ) * e := by
        calc ‖(Urest_a - Urest_i) * Ur_a‖
            ≤ ‖Urest_a - Urest_i‖ * ‖Ur_a‖ := norm_mul_le _ _
          _ ≤ ((8 * rest.length : ℝ) * e) * 1 :=
              mul_le_mul hrest_e (norm_unitary_le_one _ hg.1) (norm_nonneg _)
                ((norm_nonneg _).trans hrest_e)
          _ = (8 * rest.length : ℝ) * e := mul_one _
      have h2 : ‖Urest_i * (Ur_a - Ur_i)‖ ≤ 8 * e := by
        calc ‖Urest_i * (Ur_a - Ur_i)‖
            ≤ ‖Urest_i‖ * ‖Ur_a - Ur_i‖ := norm_mul_le _ _
          _ ≤ 1 * (8 * e) := mul_le_mul (norm_unitary_le_one _ hrest_i) hg.2.2
              (norm_nonneg _) zero_le_one
          _ = 8 * e := one_mul _
      calc ‖(Urest_a - Urest_i) * Ur_a + Urest_i * (Ur_a - Ur_i)‖
          ≤ ‖(Urest_a - Urest_i) * Ur_a‖ + ‖Urest_i * (Ur_a - Ur_i)‖ := norm_add_le _ _
        _ ≤ (8 * rest.length : ℝ) * e + 8 * e := add_le_add h1 h2
        _ = (8 * ((r :: rest).length : ℝ)) * e := by simp; ring
  have hc := hcirc (List.finRange T)
  have hread := bosonFoldSwapMode_error hn K hD hlam k_gap 0 1 ⟨1, by omega⟩ true
  simp only [↓reduceIte] at hread
  have hUf_eq : U_fold =
      seqProd ((bosonFoldSwapMode hn K D lam_sw 0 1 ⟨1, by omega⟩ true).map
        (bosonFoldSegmentUnitary K D k_gap)) *
      seqProd (((List.finRange T).flatMap fun r =>
        bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)).map
          (bosonFoldSegmentUnitary K D k_gap)) := by
    simp only [U_fold, bosonCircuitFoldSchedule, List.map_append, seqProd_append]
  set R_a := seqProd ((bosonFoldSwapMode hn K D lam_sw 0 1 ⟨1, by omega⟩ true).map
    (bosonFoldSegmentUnitary K D k_gap))
  set R_i := idealBosonReadoutSwap n K hn
  set C_a := seqProd (((List.finRange T).flatMap fun r =>
    bosonFoldGateBlock hn K D lam_sw (targets r) (pauli r) (angle r)).map
      (bosonFoldSegmentUnitary K D k_gap))
  set C_i := idealBosonBathCircuit n K targets pauli angle
  have hUf_u : U_foldᴴ * U_fold = 1 := by
    rw [hUf_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R_aᴴ,
      hread.1, Matrix.one_mul, hc.1]
  have hRi_u : R_iᴴ * R_i = 1 := hread.2.1
  have hCi_u : C_iᴴ * C_i = 1 := hc.2.1
  have hUi_u : U_idealᴴ * U_ideal = 1 := by
    change (R_i * C_i)ᴴ * (R_i * C_i) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R_iᴴ,
      hRi_u, Matrix.one_mul, hCi_u]
  refine ⟨hUf_u, hUi_u, ?_⟩
  rw [hUf_eq]
  have hsplit : R_a * C_a - R_i * C_i = (R_a - R_i) * C_a + R_i * (C_a - C_i) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  have h1 : ‖(R_a - R_i) * C_a‖ ≤ e := by
    calc ‖(R_a - R_i) * C_a‖ ≤ ‖R_a - R_i‖ * ‖C_a‖ := norm_mul_le _ _
      _ ≤ e * 1 := mul_le_mul hread.2.2 (norm_unitary_le_one _ hc.1) (norm_nonneg _)
          ((norm_nonneg _).trans hread.2.2)
      _ = e := mul_one _
  have h2 : ‖R_i * (C_a - C_i)‖ ≤ (8 * T : ℝ) * e := by
    have hce : ‖C_a - C_i‖ ≤ (8 * T : ℝ) * e := by
      simpa [C_a, C_i, idealBosonBathCircuit, List.length_finRange] using hc.2.2
    calc ‖R_i * (C_a - C_i)‖ ≤ ‖R_i‖ * ‖C_a - C_i‖ := norm_mul_le _ _
      _ ≤ 1 * ((8 * T : ℝ) * e) := mul_le_mul (norm_unitary_le_one _ hread.2.1) hce
          (norm_nonneg _) zero_le_one
      _ = (8 * T : ℝ) * e := one_mul _
  calc ‖(R_a - R_i) * C_a + R_i * (C_a - C_i)‖
      ≤ ‖(R_a - R_i) * C_a‖ + ‖R_i * (C_a - C_i)‖ := norm_add_le _ _
    _ ≤ e + (8 * T : ℝ) * e := add_le_add h1 h2
    _ = ((8 * T + 1 : ℕ) : ℝ) * e := by push_cast; ring

/-- **Bosonic Many-Fold OTOC End-to-End Closure (Part (a), Tightness of Theorem 9):**
    For any `n ≥ 1`, total-boson sector `K ≥ 1` (e.g. `K = n`), bandwidth `D > 0`, integer gap
    `k_gap ≥ 1`, universal `T`-gate 2-qubit bosonic Pauli circuit `(targets, pauli, angle)` with
    `targets r 0 ≠ targets r 1`, and normalized initial state `ψ₀` (`‖ψ₀‖ = 1`), the explicit
    polynomial swap pulse amplitude `lam_sw = 10 π (8T + 1) (2n)² K (2 k_gap D + 2 D)` yields a
    `(9T + 1)`-fold Keldysh evolution `U_fold` under the time-independent bosonic boxcar bath
    `bosonBathHam n K D k_gap` satisfying:
    1. `bosonFoldCount sched = 9 * T + 1`,
    2. `|p_meas - p_ideal| ≤ 1 / 10`,
    3. BQP decision gap `17 / 30` (YES) vs `13 / 30` (NO) on the impurity photodetector readout! -/
theorem boson_many_fold_part_a_closure
    {n K : ℕ} (hn : 0 < n) (hK : 0 < K) {D : ℝ} (hD : 0 < D) {k_gap : ℤ} (hk : 1 ≤ k_gap)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (BosonCfg (4 + 2 * n) K)) (hψ₀ : ‖ψ₀‖ = 1) :
    let E_act : ℝ := ((2 * n : ℝ) ^ 2) * (K : ℝ) * (2 * (k_gap : ℝ) * D + 2 * D)
    let lam_sw : ℝ := 10 * Real.pi * ((8 * T + 1 : ℕ) : ℝ) * E_act
    let sched := bosonCircuitFoldSchedule hn K D lam_sw targets pauli angle
    let U_fold := seqProd (sched.map (bosonFoldSegmentUnitary K D k_gap))
    let U_circ := idealBosonBathCircuit n K targets pauli angle
    let p_meas : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_fold ψ₀)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (busMode n 0 1))
          (Matrix.toEuclideanLin U_fold ψ₀))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ ψ₀))).re
    bosonFoldCount sched = 9 * T + 1 ∧
    |p_meas - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) := by
  intro E_act lam_sw sched U_fold U_circ p_meas p_ideal
  have hk' : (1 : ℝ) ≤ (k_gap : ℝ) := by exact_mod_cast hk
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hE_pos : 0 < E_act := by dsimp only [E_act]; positivity
  have hM_pos : (0 : ℝ) < ((8 * T + 1 : ℕ) : ℝ) := by positivity
  have hlam_pos : 0 < lam_sw := by dsimp only [lam_sw]; positivity
  have hnorm_H := bosonBathHam_norm_le hn K hD hk
  have herr_circ := boson_many_fold_otoc_circuit_error hn K hD hlam_pos k_gap targets hdist pauli angle
  have hU_err : ‖U_fold - idealBosonReadoutSwap n K hn * U_circ‖ ≤ 1 / 20 := by
    calc ‖U_fold - idealBosonReadoutSwap n K hn * U_circ‖
        ≤ ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * ‖bosonBathHam n K D k_gap‖) :=
          herr_circ.2.2
      _ ≤ ((8 * T + 1 : ℕ) : ℝ) * ((Real.pi / (2 * lam_sw)) * E_act) := by gcongr
      _ = 1 / 20 := by
          dsimp only [lam_sw]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, hE_pos.ne', hM_pos.ne']
          ring
  have hp_eq : p_ideal =
      (inner ℂ (Matrix.toEuclideanLin (idealBosonReadoutSwap n K hn * U_circ) ψ₀)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (busMode n 0 1))
          (Matrix.toEuclideanLin (idealBosonReadoutSwap n K hn * U_circ) ψ₀))).re :=
    (idealBosonReadout_eq_bathClick K hn U_circ ψ₀).symm
  have hpert : |p_meas - p_ideal| ≤ 2 * (1 / 20) := by
    rw [hp_eq]
    have h1 := expectation_perturbation_le U_fold (idealBosonReadoutSwap n K hn * U_circ)
      (bosonClick (4 + 2 * n) K (busMode n 0 1)) ψ₀
      herr_circ.1 herr_circ.2.1 (bosonClick_opNorm_le_one _ _ _) hψ₀
    exact h1.trans (by linarith)
  have hgap := many_fold_bqp_decision_gap p_meas p_ideal (1 / 20) hpert le_rfl
  exact ⟨bosonFoldCount_circuitSchedule hn K D lam_sw targets pauli angle,
    hpert.trans (by norm_num), hgap.1, hgap.2⟩

end BosonManyFoldPartA

/-! ## Part 5: Part (b) Single-Fold Commuting Boxcar Bosonic Drive & `D_osc = Θ(n)` -/

section BosonCommutingDrivePartB

/-- Exact bosonic unitary generated by a single uniform-duration (`τ = 2π / D`) slot of the
    commuting smooth boxcar drive `H(s) = f_slot(s) bosonBathHam + H_imp + H_hyb`. -/
noncomputable def bosonDriveSlotUnitary {n : ℕ} (hn : 0 < n) (K : ℕ) (D : ℝ) (k_gap : ℤ)
    (slot : DriveSlot) :
    Matrix (BosonCfg (4 + 2 * n) K) (BosonCfg (4 + 2 * n) K) ℂ :=
  let τ := 2 * Real.pi / D
  match slot with
  | .initRamp => fockEvol (bosonBathHam n K D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .initRamp u)
  | .shiftRight => fockEvol (bosonBathHam n K D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .shiftRight u)
  | .shiftLeft => fockEvol (bosonBathHam n K D k_gap) (∫ u in (0 : ℝ)..τ, slotProfile D .shiftLeft u)
  | .swap α s sign =>
    let H_sw := (((if sign then (1 : ℝ) else -1) * (D / 4) : ℝ) : ℂ) •
      bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
    fockEvol H_sw τ
  | .impGate g θ =>
    fockEvol (((θ / τ : ℝ) : ℂ) • bosonBusPauli2Q n K g) τ

lemma bosonDriveSlotUnitary_shiftRight {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    bosonDriveSlotUnitary hn K D k_gap .shiftRight =
      fockEvol (bosonBathHam n K D k_gap) (Real.pi / D) := by
  simp [bosonDriveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma bosonDriveSlotUnitary_shiftLeft {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    bosonDriveSlotUnitary hn K D k_gap .shiftLeft =
      fockEvol (bosonBathHam n K D k_gap) (-(Real.pi / D)) := by
  simp [bosonDriveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma bosonDriveSlotUnitary_initRamp {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ) :
    bosonDriveSlotUnitary hn K D k_gap .initRamp =
      fockEvol (bosonBathHam n K D k_gap) (Real.pi / D) := by
  simp [bosonDriveSlotUnitary, slotProfile_integral hD, slotDelta]

lemma bosonDriveSlotUnitary_swap {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (sign : Bool) :
    bosonDriveSlotUnitary hn K D k_gap (.swap α s sign) =
      if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩)
      else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, by omega⟩))ᴴ := by
  have h2n : 0 < 2 * n := by omega
  have hD4 : 0 < D / 4 := by positivity
  have hτ_eq : 2 * Real.pi / D = Real.pi / (2 * (D / 4)) := by field_simp [hD.ne']; ring
  unfold bosonDriveSlotUnitary
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [hτ_eq]
    have h1 : fockEvol (((-(D / 4) : ℝ) : ℂ) •
          bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
          (Real.pi / (2 * (D / 4))) =
        (fockEvol (((D / 4 : ℝ) : ℂ) •
          bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩))
          (Real.pi / (2 * (D / 4))))ᴴ := by
      have hLh : (((D / 4 : ℝ) : ℂ) •
          bosonHop (4 + 2 * n) K (busMode n α s) (bathNWMode n ⟨0, h2n⟩)).IsHermitian := by
        show (((D / 4 : ℝ) : ℂ) • bosonHop _ _ _ _)ᴴ = _
        simp [Matrix.conjTranspose_smul, (bosonHop_isHermitian _ _ _ _).eq]
      rw [fockEvol_conjTranspose _ hLh]
      unfold fockEvol heat; congr 1
      simp [Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]
    rw [h1, fockEvol_bosonHop_pi_div_two _ _ hD4]
  · simp only [↓reduceIte, one_mul]
    rw [hτ_eq]
    exact fockEvol_bosonHop_pi_div_two _ _ hD4

lemma bosonDriveSlotUnitary_impGate {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (g : BusPauli2Q) (θ : ℝ) :
    bosonDriveSlotUnitary hn K D k_gap (.impGate g θ) =
      fockEvol ((θ : ℂ) • bosonBusPauli2Q n K g) 1 := by
  have hτne : (2 * Real.pi / D : ℝ) ≠ 0 := by positivity
  unfold bosonDriveSlotUnitary fockEvol heat
  simp only [smul_neg, smul_smul, Complex.ofReal_one, mul_one]
  congr 3
  have hmul : (2 * Real.pi / D : ℝ) * (θ / (2 * Real.pi / D)) = θ := mul_div_cancel₀ θ hτne
  have hmulC : ((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ) = (θ : ℂ) := by
    exact_mod_cast hmul
  calc I * ((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ)
      = I * (((2 * Real.pi / D : ℝ) : ℂ) * ((θ / (2 * Real.pi / D) : ℝ) : ℂ)) := by ring
    _ = I * (θ : ℂ) := by rw [hmulC]

lemma boson_seqProd_replicate_shiftRight {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    (k_gap : ℤ) (m : ℕ) :
    seqProd ((List.replicate m DriveSlot.shiftRight).map (bosonDriveSlotUnitary hn K D k_gap)) =
      fockEvol (bosonBathHam n K D k_gap) ((m : ℝ) * Real.pi / D) := by
  induction m with
  | zero => simp [seqProd, fockEvol_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, seqProd_cons, ih,
      bosonDriveSlotUnitary_shiftRight hn K hD k_gap, ← fockEvol_add]
    congr 1; push_cast; ring

lemma boson_seqProd_replicate_shiftLeft {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    (k_gap : ℤ) (m : ℕ) :
    seqProd ((List.replicate m DriveSlot.shiftLeft).map (bosonDriveSlotUnitary hn K D k_gap)) =
      (fockEvol (bosonBathHam n K D k_gap) ((m : ℝ) * Real.pi / D))ᴴ := by
  rw [fockEvol_conjTranspose _ (bosonBathHam_isHermitian n K D k_gap)]
  induction m with
  | zero => simp [seqProd, fockEvol_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, seqProd_cons, ih,
      bosonDriveSlotUnitary_shiftLeft hn K hD k_gap, ← fockEvol_add]
    congr 1; push_cast; ring

lemma bosonDriveSwapMode_exact {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (α s : Fin 2) (m : Fin (2 * n)) (sign : Bool) :
    seqProd ((driveSwapMode α s m.1 sign).map (bosonDriveSlotUnitary hn K D k_gap)) =
      if sign then bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m)
      else (bosonSwap (4 + 2 * n) K (busMode n α s) (bathNWMode n m))ᴴ := by
  simp only [driveSwapMode, List.map_append, List.map_cons, List.map_nil, seqProd_append,
    seqProd, Matrix.one_mul, boson_seqProd_replicate_shiftRight hn K hD k_gap,
    boson_seqProd_replicate_shiftLeft hn K hD k_gap, bosonDriveSlotUnitary_swap hn K hD k_gap]
  rw [← Matrix.mul_assoc]
  exact boson_bath_shift_conj_swap hn K hD k_gap α s m sign

lemma bosonDriveGateBlock_exact {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D) (k_gap : ℤ)
    (j : Fin 2 → Fin n) (hj : j 0 ≠ j 1) (g : BusPauli2Q) (θ : ℝ) :
    seqProd ((driveGateBlock j g θ).map (bosonDriveSlotUnitary hn K D k_gap)) =
      idealBosonBathGate n K j g θ := by
  set m00 : Fin (2 * n) := ⟨2 * (j 0).1 + 0, by omega⟩
  set m01 : Fin (2 * n) := ⟨2 * (j 0).1 + 1, by omega⟩
  set m10 : Fin (2 * n) := ⟨2 * (j 1).1 + 0, by omega⟩
  set m11 : Fin (2 * n) := ⟨2 * (j 1).1 + 1, by omega⟩
  have hm00 : bathNWMode n m00 = bathMode n (j 0) 0 := by ext; simp [bathNWMode, bathMode, m00]
  have hm01 : bathNWMode n m01 = bathMode n (j 0) 1 := by ext; simp [bathNWMode, bathMode, m01]; omega
  have hm10 : bathNWMode n m10 = bathMode n (j 1) 0 := by ext; simp [bathNWMode, bathMode, m10]
  have hm11 : bathNWMode n m11 = bathMode n (j 1) 1 := by ext; simp [bathNWMode, bathMode, m11]; omega
  simp only [driveGateBlock, List.map_append, List.map_cons, List.map_nil, seqProd_append,
    seqProd, Matrix.one_mul]
  change seqProd ((driveSwapMode 1 1 m11.1 false).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (seqProd ((driveSwapMode 1 0 m10.1 false).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (seqProd ((driveSwapMode 0 1 m01.1 false).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (seqProd ((driveSwapMode 0 0 m00.1 false).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (bosonDriveSlotUnitary hn K D k_gap (.impGate g θ) *
    (seqProd ((driveSwapMode 0 0 m00.1 true).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (seqProd ((driveSwapMode 0 1 m01.1 true).map (bosonDriveSlotUnitary hn K D k_gap)) *
    (seqProd ((driveSwapMode 1 0 m10.1 true).map (bosonDriveSlotUnitary hn K D k_gap)) *
     seqProd ((driveSwapMode 1 1 m11.1 true).map (bosonDriveSlotUnitary hn K D k_gap))))))))) =
    idealBosonBathGate n K j g θ
  rw [bosonDriveSwapMode_exact hn K hD k_gap 1 1 m11 false,
      bosonDriveSwapMode_exact hn K hD k_gap 1 0 m10 false,
      bosonDriveSwapMode_exact hn K hD k_gap 0 1 m01 false,
      bosonDriveSwapMode_exact hn K hD k_gap 0 0 m00 false,
      bosonDriveSlotUnitary_impGate hn K hD k_gap g θ,
      bosonDriveSwapMode_exact hn K hD k_gap 0 0 m00 true,
      bosonDriveSwapMode_exact hn K hD k_gap 0 1 m01 true,
      bosonDriveSwapMode_exact hn K hD k_gap 1 0 m10 true,
      bosonDriveSwapMode_exact hn K hD k_gap 1 1 m11 true]
  simp only [↓reduceIte, Bool.false_eq_true, hm00, hm01, hm10, hm11]
  rw [boson_conj_four_prod]
  exact bosonBusBathSwap_conj_fockEvol n K j hj g θ

/-- Exact single-fold (`p = 1`) execution of an arbitrary `T`-gate bosonic circuit by the
    commuting smooth boxcar drive `circuitDriveSchedule`. -/
theorem bosonCircuitDriveSchedule_exact {n : ℕ} (hn : 0 < n) (K : ℕ) {D : ℝ} (hD : 0 < D)
    (k_gap : ℤ) {T : ℕ}
    (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ) :
    seqProd ((circuitDriveSchedule n targets pauli angle).map (bosonDriveSlotUnitary hn K D k_gap)) =
      idealBosonReadoutSwap n K hn * idealBosonBathCircuit n K targets pauli angle := by
  have hH := bosonBathHam_isHermitian n K D k_gap
  have hinit : seqProd (([DriveSlot.initRamp, DriveSlot.shiftLeft]).map
      (bosonDriveSlotUnitary hn K D k_gap)) = 1 := by
    simp only [List.map_cons, List.map_nil, seqProd, Matrix.one_mul,
      bosonDriveSlotUnitary_initRamp hn K hD k_gap, bosonDriveSlotUnitary_shiftLeft hn K hD k_gap,
      ← fockEvol_add, neg_add_cancel, fockEvol_zero]
  have hcal : seqProd ((List.replicate (2 * n - 1) DriveSlot.shiftLeft).map
        (bosonDriveSlotUnitary hn K D k_gap)) *
      seqProd ((List.replicate (2 * n - 1) DriveSlot.shiftRight).map
        (bosonDriveSlotUnitary hn K D k_gap)) = 1 := by
    rw [boson_seqProd_replicate_shiftRight hn K hD k_gap,
      boson_seqProd_replicate_shiftLeft hn K hD k_gap, fockEvol_unitary_left _ hH _]
  have hcirc : ∀ (L : List (Fin T)),
      seqProd ((L.flatMap fun r => driveGateBlock (targets r) (pauli r) (angle r)).map
        (bosonDriveSlotUnitary hn K D k_gap)) =
      seqProd (L.map fun r => idealBosonBathGate n K (targets r) (pauli r) (angle r)) := by
    intro L; induction L with
    | nil => simp [seqProd]
    | cons r rest ih =>
      rw [List.flatMap_cons, List.map_append, seqProd_append, ih,
        bosonDriveGateBlock_exact hn K hD k_gap (targets r) (hdist r) (pauli r) (angle r),
        List.map_cons, seqProd_cons]
  have hread : seqProd ((driveSwapMode 0 1 1 true).map (bosonDriveSlotUnitary hn K D k_gap)) =
      idealBosonReadoutSwap n K hn := by
    have h := bosonDriveSwapMode_exact hn K hD k_gap 0 1 ⟨1, by omega⟩ true
    simpa [idealBosonReadoutSwap] using h
  unfold circuitDriveSchedule idealBosonBathCircuit
  simp only [List.map_append, seqProd_append, hinit, hcal, hcirc, hread, Matrix.mul_one]

/-- **Bosonic Commuting Boxcar Drive Full End-to-End Closure (Part (b), Tightness of Theorem 9):**
    For a single fold (`p = 1`) with commuting smooth boxcar bath modulation
    `H_bath(s) = boxcarDrive D sched s * bosonBathHam n K D k_gap`:
    1. `f(0) = 1`, `|f(s)| ≤ 1` globally, and `(D / 2)`-Lipschitz continuity on `[0, t_tot]`.
    2. Polynomial slot count `4n + 3 ≤ sched.length ≤ 4n + 3 + 32 n T` (`t_tot = O(n T / D)`).
    3. Exact zero readout error (`p_meas = p_ideal`, hence `|p_meas - p_ideal| ≤ 1 / 10`) and
       BQP decision gap `17 / 30` vs `13 / 30`.
    4. Exact driven phase identity `∫_{s'}^s ε_k(v) dv = phase 0 ψ s k - phase 0 ψ s' k`.
    5. `Floquet.Band` holds with `D_osc = 2n - 1`, and EVERY `Floquet.Band` decomposition
       `(εbar, ψ_any, D_osc)` satisfies `(2n - 1) / 2 ≤ D_osc` (`D_osc = Θ(n)`). -/
theorem boson_many_fold_part_b_closure
    {n K : ℕ} (hn : 0 < n) {D Γ₀ σ : ℝ} (hD : 0 < D) (hΓ₀ : 0 ≤ Γ₀) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {k_gap : ℤ} (hk : 1 ≤ k_gap)
    {T : ℕ} (targets : Fin T → (Fin 2 → Fin n)) (hdist : ∀ r, targets r 0 ≠ targets r 1)
    (pauli : Fin T → BusPauli2Q) (angle : Fin T → ℝ)
    (ψ₀ : EuclideanSpace ℂ (BosonCfg (4 + 2 * n) K)) :
    let sched := circuitDriveSchedule n targets pauli angle
    let t_tot : ℝ := (sched.length : ℝ) * (2 * Real.pi / D)
    let U_drv := seqProd (sched.map (bosonDriveSlotUnitary hn K D k_gap))
    let U_circ := idealBosonBathCircuit n K targets pauli angle
    let p_meas : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_drv ψ₀)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (busMode n 0 1))
          (Matrix.toEuclideanLin U_drv ψ₀))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ ψ₀)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * n) K (bathMode n ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ ψ₀))).re
    boxcarDrive D sched 0 = 1 ∧
    (∀ s : ℝ, |boxcarDrive D sched s| ≤ 1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) t_tot, ∀ v ∈ Set.Icc (0 : ℝ) t_tot,
      |boxcarDrive D sched u - boxcarDrive D sched v| ≤ (D / 2) * |u - v|) ∧
    (4 * n + 3 ≤ sched.length ∧ sched.length ≤ 4 * n + 3 + 32 * n * T) ∧
    p_meas = p_ideal ∧
    |p_meas - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_meas) ∧
    (p_ideal ≤ 1 / 3 → p_meas ≤ 13 / 30) ∧
    (∀ (k : ℂ), ∀ s ∈ Set.Icc (0 : ℝ) t_tot, ∀ s' ∈ Set.Icc (0 : ℝ) t_tot,
      ∫ v in s'..s, boxcarDrivenEps D k_gap sched v k =
        Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s k -
        Floquet.phase (fun _ => 0) (boxcarPsi D k_gap sched) s' k) ∧
    Floquet.Band boxcarS σ (Γ₀ * Real.pi ^ 2) 1 1 (fun _ => (Γ₀ : ℂ))
      (boxcarDisp D k_gap) (fun _ => 0) (boxcarPsi D k_gap sched) t_tot (2 * (n : ℝ) - 1) ∧
    (∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS σ C r a Γ ε0 εbar ψ_any t_tot D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ) t_tot, ∀ z ∈ Floquet.band boxcarS σ,
        Floquet.phase εbar ψ_any s z = boxcarPsi D k_gap sched s z) →
      (2 * (n : ℝ) - 1) / 2 ≤ D_osc) := by
  intro sched t_tot U_drv U_circ p_meas p_ideal
  obtain ⟨hwj, -, -, -, -⟩ := circuitDriveSchedule_invariants hn targets pauli angle
  have hf0 : boxcarDrive D sched 0 = 1 := by
    dsimp only [sched, circuitDriveSchedule]
    exact boxcarDrive_at_zero D _
  have hUeq : U_drv = idealBosonReadoutSwap n K hn * U_circ :=
    bosonCircuitDriveSchedule_exact hn K hD k_gap targets hdist pauli angle
  have hpeq : p_meas = p_ideal := by
    dsimp only [p_meas, p_ideal]
    rw [hUeq]
    exact idealBosonReadout_eq_bathClick K hn U_circ ψ₀
  have herr0 : |p_meas - p_ideal| ≤ 2 * (0 : ℝ) := by rw [hpeq, sub_self, abs_zero]; norm_num
  have hgap := many_fold_bqp_decision_gap p_meas p_ideal 0 herr0 (by norm_num)
  have hlen := circuitDriveSchedule_length_bounds hn targets pauli angle
  have hBand := boxcar_drive_floquet_band hn hD hΓ₀ hσ hσ1 hk targets pauli angle
  refine ⟨hf0, boxcarDrive_abs_le_one D sched,
    fun u hu v hv => boxcarDrive_lipschitzOn hD hwj hu hv,
    hlen, hpeq, herr0.trans (by norm_num), hgap.1, hgap.2,
    fun k s hs s' hs' => boxcarDrivenEps_integral hD k_gap hwj k hs hs',
    hBand,
    fun C r a D_osc Γ ε0 εbar ψ_any hb hp =>
      boxcar_drive_D_osc_lower_bound hn hD hσ k_gap targets pauli angle Γ ε0 εbar ψ_any hb hp⟩

end BosonCommutingDrivePartB

/-! ## Part 6: Concrete Zero-Hypothesis Bosonic Witness (`n = 2, K = 2, T = 2`) -/

section ConcreteBosonWitness

/-- Explicit dual-rail initial bosonic Fock configuration `|0,0,0,0; 1,0, 1,0⟩` on `4 + 4 = 8`
    modes in the `≤ 2`-boson symmetric Fock space `BosonCfg 8 2`. -/
def bosonWitnessDualRailCfg : BosonCfg (4 + 2 * 2) 2 :=
  ⟨fun m => if m.1 = 4 ∨ m.1 = 6 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by decide⟩

lemma bosonWitnessDualRailCfg_isDualRail : IsBosonDualRailCfg bosonWitnessDualRailCfg := by
  constructor
  · intro α s; fin_cases α <;> fin_cases s <;> decide
  · intro k; fin_cases k <;> decide

/-- Normalized dual-rail bosonic basis state `|ψ₀⟩ ∈ EuclideanSpace ℂ (BosonCfg 8 2)`. -/
noncomputable def bosonWitnessInitState : EuclideanSpace ℂ (BosonCfg (4 + 2 * 2) 2) :=
  WithLp.toLp 2 fun cfg => if cfg = bosonWitnessDualRailCfg then (1 : ℂ) else 0

lemma bosonWitnessInitState_norm : ‖bosonWitnessInitState‖ = 1 := by
  have hsq : ‖bosonWitnessInitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single bosonWitnessDualRailCfg]
    · simp [bosonWitnessInitState]
    · intro b _ hb; simp [bosonWitnessInitState, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg bosonWitnessInitState]

lemma bosonWitnessInitState_dualRail :
    Matrix.toEuclideanLin (dualRailProj 2 2) bosonWitnessInitState = bosonWitnessInitState := by
  apply WithLp.ofLp_injective 2
  ext c
  change (dualRailProj 2 2 *ᵥ bosonWitnessInitState.ofLp) c = bosonWitnessInitState.ofLp c
  rw [dualRailProj, Matrix.mulVec_diagonal]
  classical
  by_cases hc : c = bosonWitnessDualRailCfg
  · subst hc
    simp [bosonWitnessInitState, bosonWitnessDualRailCfg_isDualRail]
  · simp [bosonWitnessInitState, hc]

/-- **Concrete Zero-Hypothesis Bosonic Witness (`n = 2, K = 2, T = 2, D = 1, k_gap = 1`):**
    On `n = 2` dual-rail bosonic qubits (`4` impurity modes + `4` bosonic Nyquist–Wannier bath
    modes in the exact `≤ 2`-boson symmetric Fock space `BosonCfg 8 2`), `T = 2` universal
    2-qubit Pauli gates, bandwidth `D = 1`, gap `k_gap = 1` (`Δ = 2`), density `Γ₀ = 1`,
    sector opening `σ = 1/2`, and normalized dual-rail initial state `|00⟩`:
    1. Part (a) (`p = 19` folds, explicit polynomial `lam_sw`): readout error `≤ 1/10` and
       BQP decision gap `17/30` vs `13/30`.
    2. Part (b) (`p = 1` commuting smooth boxcar drive, `f(0) = 1`, `|f| ≤ 1`): exact zero
       readout error (`p_drv = p_ideal`, `≤ 1/10`) and BQP decision gap `17/30` vs `13/30`.
    3. Exact agreement `p_ideal = ⟨U_circ ψ₀, n_{b_1} (U_circ ψ₀)⟩` (boson number = photodetector
       on the preserved dual-rail subspace).
    4. `Floquet.Band` holds with `D_osc = 3 = 2n - 1`, and EVERY `Floquet.Band` decomposition
       of the driven boxcar phase satisfies `3/2 ≤ D_osc`. -/
theorem boson_many_fold_witness_n2 :
    let hn : 0 < 2 := by omega
    let E_act : ℝ := ((2 * 2 : ℝ) ^ 2) * (2 : ℝ) * (2 * ((1 : ℤ) : ℝ) * 1 + 2 * 1)
    let lam_sw : ℝ := 10 * Real.pi * ((8 * 2 + 1 : ℕ) : ℝ) * E_act
    let schedFold := bosonCircuitFoldSchedule hn 2 1 lam_sw witnessTargets witnessPauli witnessAngle
    let schedDrv := circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle
    let U_fold := seqProd (schedFold.map (bosonFoldSegmentUnitary 2 1 1))
    let U_drv := seqProd (schedDrv.map (bosonDriveSlotUnitary hn 2 1 1))
    let U_circ := idealBosonBathCircuit 2 2 witnessTargets witnessPauli witnessAngle
    let p_fold : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_fold bosonWitnessInitState)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * 2) 2 (busMode 2 0 1))
          (Matrix.toEuclideanLin U_fold bosonWitnessInitState))).re
    let p_drv : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_drv bosonWitnessInitState)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * 2) 2 (busMode 2 0 1))
          (Matrix.toEuclideanLin U_drv bosonWitnessInitState))).re
    let p_ideal : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ bosonWitnessInitState)
        (Matrix.toEuclideanLin (bosonClick (4 + 2 * 2) 2 (bathMode 2 ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ bosonWitnessInitState))).re
    let p_ideal_num : ℝ :=
      (inner ℂ (Matrix.toEuclideanLin U_circ bosonWitnessInitState)
        (Matrix.toEuclideanLin (bosonNum (4 + 2 * 2) 2 (bathMode 2 ⟨0, hn⟩ 1))
          (Matrix.toEuclideanLin U_circ bosonWitnessInitState))).re
    bosonFoldCount schedFold = 19 ∧
    |p_fold - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_fold) ∧
    (p_ideal ≤ 1 / 3 → p_fold ≤ 13 / 30) ∧
    boxcarDrive 1 schedDrv 0 = 1 ∧
    (∀ s : ℝ, |boxcarDrive 1 schedDrv s| ≤ 1) ∧
    p_drv = p_ideal ∧
    |p_drv - p_ideal| ≤ 1 / 10 ∧
    (2 / 3 ≤ p_ideal → 17 / 30 ≤ p_drv) ∧
    (p_ideal ≤ 1 / 3 → p_drv ≤ 13 / 30) ∧
    p_ideal = p_ideal_num ∧
    Floquet.Band boxcarS (1 / 2) (1 * Real.pi ^ 2) 1 1 (fun _ => (1 : ℂ))
      (boxcarDisp 1 1) (fun _ => 0) (boxcarPsi 1 1 schedDrv)
      ((schedDrv.length : ℝ) * (2 * Real.pi / 1)) 3 ∧
    (∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS (1 / 2) C r a Γ ε0 εbar ψ_any
        ((schedDrv.length : ℝ) * (2 * Real.pi / 1)) D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ) ((schedDrv.length : ℝ) * (2 * Real.pi / 1)),
        ∀ z ∈ Floquet.band boxcarS (1 / 2),
          Floquet.phase εbar ψ_any s z = boxcarPsi 1 1 schedDrv s z) →
      (3 : ℝ) / 2 ≤ D_osc) := by
  have hn : 0 < 2 := by omega
  have hK : 0 < 2 := by omega
  have hdist : ∀ r : Fin 2, witnessTargets r 0 ≠ witnessTargets r 1 := by
    intro r; fin_cases r <;> decide
  have hA := boson_many_fold_part_a_closure hn hK (by norm_num : (0 : ℝ) < 1)
    (le_refl (1 : ℤ)) witnessTargets hdist witnessPauli witnessAngle
    bosonWitnessInitState bosonWitnessInitState_norm
  have hB := boson_many_fold_part_b_closure hn (K := 2) (D := 1) (Γ₀ := 1) (σ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl (1 : ℤ))
    witnessTargets hdist witnessPauli witnessAngle bosonWitnessInitState
  have hNum := idealBosonBathCircuit_click_eq_num 2 hn witnessTargets witnessPauli witnessAngle
    bosonWitnessInitState bosonWitnessInitState_dualRail
  have hBand3 : Floquet.Band boxcarS (1 / 2) (1 * Real.pi ^ 2) 1 1 (fun _ => (1 : ℂ))
      (boxcarDisp 1 1) (fun _ => 0)
      (boxcarPsi 1 1 (circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle))
      (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
        (2 * Real.pi / 1)) 3 := by
    convert hB.2.2.2.2.2.2.2.2.2.1 using 1
    norm_num
  have hLow : ∀ (C r a D_osc : ℝ) (Γ ε0 εbar : ℂ → ℂ) (ψ_any : ℝ → ℂ → ℂ),
      Floquet.Band boxcarS (1 / 2) C r a Γ ε0 εbar ψ_any
        (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
          (2 * Real.pi / 1)) D_osc →
      (∀ s ∈ Set.Icc (0 : ℝ)
          (((circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle).length : ℝ) *
            (2 * Real.pi / 1)),
        ∀ z ∈ Floquet.band boxcarS (1 / 2),
          Floquet.phase εbar ψ_any s z =
            boxcarPsi 1 1 (circuitDriveSchedule 2 witnessTargets witnessPauli witnessAngle) s z) →
      (3 : ℝ) / 2 ≤ D_osc := by
    intro C r a D_osc Γ ε0 εbar ψ_any hb hp
    have h := hB.2.2.2.2.2.2.2.2.2.2 C r a D_osc Γ ε0 εbar ψ_any hb hp
    norm_num at h
    exact h
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2,
    hB.1, hB.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1,
    hNum, hBand3, hLow⟩

end ConcreteBosonWitness

end ImpurityComplexity.BosonManyFold
