import ImpurityComplexity.Dqc1Circuit
import Mathlib.Probability.Independence.InfinitePi

/-!
# The Born rule for one-clean-qubit runs

`born o C = Tr (|0⟩⟨0|_o C ρ_DQC1 C†)` is the probability that the clean qubit `o` is found in
`|0⟩` after the circuit `C`; it lies in `[0, 1]` for unitary `C` (`born_mem`). `run o C` is the
Bernoulli law of one run, and `runs o C` the law of independent runs, infinitely many for each
circuit of a family (`Measure.infinitePi`). The outcomes are independent, in `[0, 1]` and of mean
`born o (C k)` (`indep_outcome`, `integral_outcome`), and `prop_dqc1_born` is Proposition 4 for
these runs, with no hypothesis on the measurements.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory Exchange DiscreteModel
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ## Bernoulli laws -/

/-- `p` clipped to `[0, 1]`. -/
noncomputable def clip (p : ℝ) : ℝ := max 0 (min p 1)

lemma clip_nonneg (p : ℝ) : 0 ≤ clip p := le_max_left _ _

lemma clip_le_one (p : ℝ) : clip p ≤ 1 := max_le zero_le_one (min_le_right _ _)

lemma clip_eq {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) : clip p = p := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

/-- The Bernoulli law on `Bool`: `true` with probability `p` (clipped to `[0, 1]`). -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (clip p) • Measure.dirac true + ENNReal.ofReal (1 - clip p) • Measure.dirac false

instance (p : ℝ) : IsProbabilityMeasure (bern p) := by
  constructor
  simp only [bern]
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add (clip_nonneg p) (by linarith [clip_le_one p])]
  simp

lemma integral_bern (p : ℝ) (f : Bool → ℝ) :
    ∫ b, f b ∂bern p = clip p * f true + (1 - clip p) * f false := by
  rw [bern, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (clip_nonneg p), ENNReal.toReal_ofReal (by linarith [clip_le_one p])]
  simp

/-! ## The Born rule -/

section Projector

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Tr (P C Q C†)` is real and nonnegative for orthogonal projectors `P`, `Q`. -/
lemma re_trace_proj_nonneg {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (C : Matrix n n ℂ) :
    0 ≤ (P * C * Q * Cᴴ).trace.re := by
  have e : (P * C * Q * Cᴴ).trace = ((P * C * Q) * (P * C * Q)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, hP.eq, hQ.eq]
    calc (P * C * Q * Cᴴ).trace = (P * (P * C * (Q * Q) * Cᴴ)).trace := by
          rw [hQ2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
      _ = (P * C * (Q * Q) * Cᴴ * P).trace := by rw [trace_mul_comm, Matrix.mul_assoc _ _ P]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose _).trace_nonneg).1

/-- For a projector `P` and a unitary `C`, `0 ≤ Tr (P C P C†) ≤ Tr P`. -/
lemma re_trace_proj_le {P C : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hC : Cᴴ * C = 1) : (P * C * P * Cᴴ).trace.re ≤ P.trace.re := by
  have hC' : C * Cᴴ = 1 := mul_eq_one_comm.mp hC
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]; simp
  have h0 := re_trace_proj_nonneg hP hP2 hQ hQ2 C
  have e : (P * C * P * Cᴴ).trace + (P * C * (1 - P) * Cᴴ).trace = P.trace := by
    rw [← trace_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, add_sub_cancel,
      Matrix.mul_assoc, hC', Matrix.mul_one]
  have := congrArg Complex.re e
  rw [Complex.add_re] at this
  linarith

end Projector

variable {m L : ℕ}

lemma zop_trace (o : Fin m) : (zop o).trace = 0 := by
  have hγ := majImp_majorana (m := m)
  have hab : ((o, 0) : Fin m × Fin 2) ≠ (o, 1) := by simp
  have h : (majImp m (o, 0) * majImp m (o, 1)).trace = 0 := by
    have e := hγ.anti _ _ hab
    have e2 : (majImp m (o, 0) * majImp m (o, 1)).trace =
        -(majImp m (o, 0) * majImp m (o, 1)).trace := by
      conv_lhs => rw [e, trace_neg, trace_mul_comm]
    have : (2 : ℂ) * (majImp m (o, 0) * majImp m (o, 1)).trace = 0 := by
      rw [two_mul]; nth_rewrite 1 [e2]; ring
    simpa using this
  rw [zop_eq, trace_smul, h, smul_zero]

lemma pzero_herm (o : Fin m) : (pzero o : Op m L).IsHermitian := by
  rw [pzero_eq, IsHermitian, imp_conj, diagonal_conjTranspose]
  congr 2; ext S; by_cases h : o ∈ S <;> simp [h]

lemma pzero_sq (o : Fin m) : (pzero o : Op m L) * pzero o = pzero o := by
  rw [pzero_eq, ← imp_mul, diagonal_mul_diagonal]
  congr 2; ext S; split_ifs <;> simp

lemma pzero_trace (o : Fin m) :
    (pzero o : Op m L).trace = (Fintype.card (Occ m L) : ℂ) / 2 := by
  rw [pzero, trace_smul, trace_add, trace_one, imp, trace_kronecker, zop_trace, zero_mul,
    add_zero, smul_eq_mul]
  ring

/-- **Born rule.** The probability that the clean qubit `o` is found in `|0⟩` after the circuit
    `C` acts on `ρ_DQC1`. -/
noncomputable def born (o : Fin m) (C : Op m L) : ℝ := (pzero o * C * rhoOne o * Cᴴ).trace.re

/-- **The Born probability is a probability** for every unitary circuit. -/
theorem born_mem (o : Fin m) {C : Op m L} (hC : Cᴴ * C = 1) : born o C ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) < Fintype.card (Occ m L) := by exact_mod_cast Fintype.card_pos
  have e : born o C = 2 / Fintype.card (Occ m L) * (pzero o * C * pzero o * Cᴴ).trace.re := by
    rw [born, rhoOne_eq, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      show (2 * (Fintype.card (Occ m L) : ℂ)⁻¹) = ((2 / Fintype.card (Occ m L) : ℝ) : ℂ) by
        push_cast; ring, Complex.re_ofReal_mul]
  have h0 := re_trace_proj_nonneg (pzero_herm o) (pzero_sq o) (pzero_herm o) (pzero_sq o) C
  have h1 := re_trace_proj_le (pzero_herm (L := L) o) (pzero_sq o) hC
  rw [pzero_trace, show ((Fintype.card (Occ m L) : ℂ) / 2) =
    ((Fintype.card (Occ m L) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h1
  rw [e]
  constructor
  · positivity
  · calc 2 / (Fintype.card (Occ m L) : ℝ) * (pzero o * C * pzero o * Cᴴ).trace.re ≤
          2 / Fintype.card (Occ m L) * (Fintype.card (Occ m L) / 2) := by gcongr
      _ = 1 := by field_simp

/-! ## Runs -/

/-- **One run** of the circuit `C`: `true` if the clean qubit is found in `|0⟩`, with the Born
    probability. -/
noncomputable def run (o : Fin m) (C : Op m L) : Measure Bool := bern (born o C)

instance (o : Fin m) (C : Op m L) : IsProbabilityMeasure (run o C) := by
  rw [run]; infer_instance

variable {κ : Type*}

/-- **Independent runs** of a family of circuits: the run `i` of the circuit `k` is the
    coordinate `(k, i)`. -/
noncomputable def runs (o : Fin m) (C : κ → Op m L) : Measure (κ × ℕ → Bool) :=
  Measure.infinitePi fun x => run o (C x.1)

instance (o : Fin m) (C : κ → Op m L) : IsProbabilityMeasure (runs o C) := by
  rw [runs]; infer_instance

/-- The outcome of the run `i` of the circuit `k`: `1` if the clean qubit is found in `|0⟩`. -/
def outcome (k : κ) (i : ℕ) (ω : κ × ℕ → Bool) : ℝ := if ω (k, i) then 1 else 0

lemma measurable_outcome (k : κ) (i : ℕ) : Measurable (outcome k i) :=
  (measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
    (measurable_pi_apply (k, i))

lemma outcome_mem (k : κ) (i : ℕ) (ω : κ × ℕ → Bool) : outcome k i ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold outcome; split_ifs <;> simp

/-- The runs of each circuit are independent. -/
theorem indep_outcome (o : Fin m) (C : κ → Op m L) (k : κ) :
    iIndepFun (outcome k) (runs o C) := by
  have h := iIndepFun_infinitePi (P := fun x : κ × ℕ => run o (C x.1))
    (X := fun _ b => if b then (1 : ℝ) else 0) fun _ => measurable_of_countable _
  exact h.precomp (g := fun i => (k, i)) fun i j h => (Prod.mk.inj h).2

/-- The mean outcome of a run of a unitary circuit is its Born probability. -/
theorem integral_outcome (o : Fin m) {C : κ → Op m L} (hC : ∀ k, (C k)ᴴ * C k = 1) (k : κ)
    (i : ℕ) : (runs o C)[outcome k i] = born o (C k) := by
  have h : (runs o C)[outcome k i] = ∫ b, (if b then (1 : ℝ) else 0) ∂run o (C k) := by
    rw [← Measure.infinitePi_map_eval (fun x : κ × ℕ => run o (C x.1)) (k, i),
      integral_map (measurable_pi_apply _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [h, run, integral_bern, clip_eq (born_mem o (hC k))]
  simp

/-! ## Proposition 4 with the Born rule -/

namespace DiscreteModel

variable (D : DiscreteModel m L)

lemma imp_unitary {V : IOp m} (hV : Vᴴ * V = 1) : (imp V : Op m L)ᴴ * imp V = 1 := by
  rw [imp_conj, ← imp_mul, hV, imp_one']

lemma circ_unitary (hH : D.Himp.IsHermitian) (o : Fin m) (t : ℝ) (r : ℕ) (k : Sub m × Sub m) :
    (D.circ o t r k)ᴴ * D.circ o t r k = 1 := by
  have h1 : (imp (prep o k.1).prod : Op m L)ᴴᴴ * (imp (prep o k.1).prod)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (imp_unitary (prep_spec o k.1).2.2.1)
  exact unitary_mul (unitary_mul h1 (trotter_unitary (D.terms_herm hH) t r))
    (imp_unitary (prep_spec o k.2).2.2.1)

/-- **Proposition 4 (`DQC1` containment) with the Born rule.** The hypotheses of
    `prop_dqc1_containment` on the measurements are dropped: the outcomes are those of independent
    runs of the circuits `circ k`, each a Bernoulli variable with the Born probability
    `Tr (|0⟩⟨0|_o C_k ρ_DQC1 C_k†)`. -/
theorem prop_dqc1_born (hH : D.Himp.IsHermitian) (o : Fin m) (X Y : IOp m) (t : ℝ) {r : ℕ}
    (hr0 : r ≠ 0) (hr : D.lam * |t| ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hrδ : 8 * ‖X‖ * ‖Y‖ * (D.lam * t) ^ 2 ≤ δ * r) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : 8 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / δ ^ 2 ≤ n) :
    1 - η ≤ (runs o (D.circ o t r)).real {ω | ‖aimp ∅ X * aimp ∅ Y +
      ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (outcome k) n ω - 1 : ℝ) : ℂ) -
          ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
            Fintype.card (Occ m L)‖ < δ} :=
  D.prop_dqc1_containment hH o X Y t hr0 hr hδ hrδ (indep_outcome o _)
    (fun k i => measurable_outcome k i) (fun k i => Filter.Eventually.of_forall (outcome_mem k i))
    (fun k i => integral_outcome o (D.circ_unitary hH o t r) k i) hη hn

end DiscreteModel

end ImpurityComplexity
