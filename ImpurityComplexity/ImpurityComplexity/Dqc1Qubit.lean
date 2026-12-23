import ImpurityComplexity.PauliHam
import ImpurityComplexity.Dqc1Measure
import ImpurityComplexity.DrivenRefine

/-!
# Proposition 4 (`prop:dqc1`) with one- and two-qubit gates

Proves `prop_dqc1_qubit`: the infinite-temperature `DQC1` correlator estimate using explicit
circuits of CNOT, `H`, `S`, `S†`, `X`, and `b`-bit rounded `R_z` gates, with Born-rule
measurements of independent runs.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory Exchange DiscreteModel
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Qubit

variable {m L : ℕ}

/-- The Pauli terms `c_x P_x` of `H - E₀` in a fixed order. -/
noncomputable def qlist (D : DiscreteModel m L) : List (Op m L) :=
  (Finset.univ : Finset (QTerm m L)).toList.map fun x => (coef D x : ℂ) • pstr (str x)

lemma qlist_herm (D : DiscreteModel m L) : ∀ K ∈ qlist D, K.IsHermitian := by
  intro K hK
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hK
  exact coef_pstr_herm D x

lemma stepE_smul (c : ℝ) (K : Op m L) (τ : ℝ) : stepE ((c : ℂ) • K) τ = stepE K (c * τ) := by
  rw [stepE, stepE, smul_smul]; congr 2; push_cast; ring

/-- One Trotter step as a circuit. -/
noncomputable def stepC (D : DiscreteModel m L) (τ : ℝ) : List (Gate m L) :=
  (Finset.univ : Finset (QTerm m L)).toList.flatMap fun x => rotC (str x) (coef D x * τ)

/-- `r` Trotter steps of length `t/r`. -/
noncomputable def midC (D : DiscreteModel m L) (t : ℝ) (r : ℕ) : List (Gate m L) :=
  (List.replicate r (stepC D (t / r))).flatten

/-- `θ` rounded to `b` binary digits. -/
noncomputable def rnd (b : ℕ) (θ : ℝ) : ℝ := (round (θ * 2 ^ b) : ℝ) / 2 ^ b

/-- `R_z` angles rounded to `b` bits; other gates unchanged. -/
noncomputable def Gate.rnd (b : ℕ) : Gate m L → Gate m L
  | .rz j θ => .rz j (Qubit.rnd b θ)
  | g => g

/-- The circuit of run `k = (r, s)`: `V_r† U V_s`, with `U` the rounded Trotter circuit. -/
noncomputable def qcirc (D : DiscreteModel m L) (o : Fin m) (t : ℝ) (r b : ℕ)
    (k : Sub m × Sub m) : List (Gate m L) :=
  circDag (prepC (istr k.1.1) (isgn k.1.1) o) ++ (midC D t r).map (Gate.rnd b) ++
    prepC (istr k.2.1) (isgn k.2.1) o

private lemma circOp_flatMap_rotC (D : DiscreteModel m L) (τ : ℝ) (xs : List (QTerm m L)) :
    circOp (xs.flatMap fun x => rotC (str x) (coef D x * τ)) =
      trotterStep (xs.map fun x => (coef D x : ℂ) • pstr (str x)) τ := by
  induction xs with
  | nil => simp [trotterStep]
  | cons x xs ih =>
    rw [List.flatMap_cons, circOp_append, ih, List.map_cons]
    simp only [trotterStep, List.map_cons, List.prod_cons]
    rw [stepE_smul, (rotC_spec (str x) (supp_str x) (coef D x * τ)).1]

lemma circOp_stepC (D : DiscreteModel m L) (τ : ℝ) :
    circOp (stepC D τ) = trotterStep (qlist D) τ :=
  circOp_flatMap_rotC D τ (Finset.univ : Finset (QTerm m L)).toList

private lemma circOp_replicate_stepC (D : DiscreteModel m L) (τ : ℝ) (k : ℕ) :
    circOp (List.replicate k (stepC D τ)).flatten = trotterStep (qlist D) τ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, circOp_append, ih, circOp_stepC, pow_succ']

lemma circOp_midC (D : DiscreteModel m L) (t : ℝ) (r : ℕ) :
    circOp (midC D t r) = trotter (qlist D) t r :=
  circOp_replicate_stepC D (t / r) r

private lemma norm_le_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ ≤ 1 := by
    calc ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
      _ = ‖(1 : Matrix n n ℂ)‖ := by rw [hU]
      _ ≤ 1 := by
        by_cases hn : Nonempty n
        · exact le_of_eq norm_one
        · have : IsEmpty n := not_nonempty_iff.mp hn
          simp [Subsingleton.elim (1 : Matrix n n ℂ) 0]
  nlinarith [norm_nonneg U]

private lemma norm_rz_sub_of_le (j : Mode m L) {θ θ' : ℝ} (h : θ' ≤ θ) :
    ‖(Gate.rz j θ).op - (Gate.rz j θ').op‖ ≤ (θ - θ') / 2 := by
  have hA_herm : (gate (m := m) (L := L) j sz).IsHermitian := by
    rw [Matrix.IsHermitian, gate_conj]
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [sz]
  have hsz_u : sz * szᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sz, Matrix.mul_apply]
  have hA_norm : ‖gate (m := m) (L := L) j sz‖ ≤ 1 :=
    norm_le_one_of_unitary (gate_unitary j hsz_u)
  have hrew : ∀ φ : ℝ, (Gate.rz j φ).op = stepE (gate (m := m) (L := L) j sz) (φ / 2) := fun φ => by
    simp only [Gate.op]
    rw [stepE_gate, stepE_sz, show 2 * (φ / 2) = φ by ring]
  rw [hrew θ, hrew θ']
  set A : Op m L := gate j sz
  have hsplit : stepE A (θ / 2) - stepE A (θ' / 2) =
      stepE A (θ' / 2) * (stepE A ((θ - θ') / 2) - stepE (0 : Op m L) ((θ - θ') / 2)) := by
    have h0 : stepE (0 : Op m L) ((θ - θ') / 2) = 1 := by simp [stepE]
    rw [h0, mul_sub, Matrix.mul_one, stepE_add, show θ' / 2 + (θ - θ') / 2 = θ / 2 by ring]
  rw [hsplit]
  have hU : ‖stepE A (θ' / 2)‖ ≤ 1 := norm_le_one_of_unitary (stepE_unitary hA_herm (θ' / 2))
  have hdiff : ‖stepE A ((θ - θ') / 2) - stepE (0 : Op m L) ((θ - θ') / 2)‖ ≤
      ‖A - 0‖ * ((θ - θ') / 2) :=
    norm_stepE_sub hA_herm isHermitian_zero (by linarith)
  calc ‖stepE A (θ' / 2) * (stepE A ((θ - θ') / 2) - stepE (0 : Op m L) ((θ - θ') / 2))‖
      ≤ ‖stepE A (θ' / 2)‖ * ‖stepE A ((θ - θ') / 2) - stepE (0 : Op m L) ((θ - θ') / 2)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * (‖A - 0‖ * ((θ - θ') / 2)) :=
        mul_le_mul hU hdiff (norm_nonneg _) zero_le_one
    _ = ‖A‖ * ((θ - θ') / 2) := by simp
    _ ≤ 1 * ((θ - θ') / 2) := mul_le_mul_of_nonneg_right hA_norm (by linarith)
    _ = (θ - θ') / 2 := one_mul _

lemma norm_rz_sub (j : Mode m L) (θ θ' : ℝ) :
    ‖(Gate.rz j θ).op - (Gate.rz j θ').op‖ ≤ |θ - θ'| / 2 := by
  rcases le_total θ' θ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_rz_sub_of_le j h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_rz_sub_of_le j h

private lemma abs_sub_rnd (b : ℕ) (θ : ℝ) : |θ - rnd b θ| ≤ 1 / (2 * (2 : ℝ) ^ b) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  rw [rnd, show θ - (round (θ * (2 : ℝ) ^ b) : ℝ) / (2 : ℝ) ^ b =
    (θ * (2 : ℝ) ^ b - round (θ * (2 : ℝ) ^ b)) / (2 : ℝ) ^ b by field_simp]
  rw [abs_div, abs_of_pos h2]
  have hr : |θ * (2 : ℝ) ^ b - round (θ * (2 : ℝ) ^ b)| ≤ 1 / 2 := abs_sub_round _
  calc |θ * (2 : ℝ) ^ b - round (θ * (2 : ℝ) ^ b)| / (2 : ℝ) ^ b
      ≤ (1 / 2) / (2 : ℝ) ^ b := div_le_div_of_nonneg_right hr h2.le
    _ = 1 / (2 * (2 : ℝ) ^ b) := by ring

lemma norm_round_le (b : ℕ) (l : List (Gate m L)) :
    ‖circOp l - circOp (l.map (Gate.rnd b))‖ ≤ l.countP Gate.isRz / (4 * 2 ^ b) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, circOp_cons, circOp_cons, List.countP_cons]
    have hsplit : g.op * circOp l - (g.rnd b).op * circOp (l.map (Gate.rnd b)) =
        (g.op - (g.rnd b).op) * circOp l +
          (g.rnd b).op * (circOp l - circOp (l.map (Gate.rnd b))) := by noncomm_ring
    rw [hsplit]
    have h1 : ‖(g.op - (g.rnd b).op) * circOp l‖ ≤ ‖g.op - (g.rnd b).op‖ := by
      calc ‖(g.op - (g.rnd b).op) * circOp l‖
          ≤ ‖g.op - (g.rnd b).op‖ * ‖circOp l‖ := norm_mul_le _ _
        _ ≤ ‖g.op - (g.rnd b).op‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_le_one_of_unitary (circOp_unitary l)) (norm_nonneg _)
        _ = ‖g.op - (g.rnd b).op‖ := mul_one _
    have h2 : ‖(g.rnd b).op * (circOp l - circOp (l.map (Gate.rnd b)))‖ ≤
        ‖circOp l - circOp (l.map (Gate.rnd b))‖ := by
      calc ‖(g.rnd b).op * (circOp l - circOp (l.map (Gate.rnd b)))‖
          ≤ ‖(g.rnd b).op‖ * ‖circOp l - circOp (l.map (Gate.rnd b))‖ := norm_mul_le _ _
        _ ≤ 1 * ‖circOp l - circOp (l.map (Gate.rnd b))‖ :=
            mul_le_mul_of_nonneg_right (norm_le_one_of_unitary (Gate.op_unitary _)) (norm_nonneg _)
        _ = ‖circOp l - circOp (l.map (Gate.rnd b))‖ := one_mul _
    have hg : ‖g.op - (g.rnd b).op‖ ≤ (if g.isRz then (1 : ℝ) else 0) / (4 * 2 ^ b) := by
      cases g with
      | rz j θ =>
        simp only [Gate.rnd, Gate.isRz, ite_true]
        calc ‖(Gate.rz j θ).op - (Gate.rz j (rnd b θ)).op‖
            ≤ |θ - rnd b θ| / 2 := norm_rz_sub j θ (rnd b θ)
          _ ≤ (1 / (2 * (2 : ℝ) ^ b)) / 2 := div_le_div_of_nonneg_right (abs_sub_rnd b θ) (by norm_num)
          _ = 1 / (4 * (2 : ℝ) ^ b) := by ring
      | hd j => simp [Gate.rnd, Gate.isRz]
      | s j => simp [Gate.rnd, Gate.isRz]
      | sdg j => simp [Gate.rnd, Gate.isRz]
      | x j => simp [Gate.rnd, Gate.isRz]
      | cnot j k => simp [Gate.rnd, Gate.isRz]
    have hsum : (if g.isRz then (1 : ℝ) else 0) / (4 * 2 ^ b) +
        (l.countP Gate.isRz : ℝ) / (4 * 2 ^ b) =
        ((l.countP Gate.isRz + if g.isRz then 1 else 0 : ℕ) : ℝ) / (4 * 2 ^ b) := by
      cases g.isRz <;> simp [add_div, add_comm]
    linarith [norm_add_le ((g.op - (g.rnd b).op) * circOp l)
      ((g.rnd b).op * (circOp l - circOp (l.map (Gate.rnd b))))]

lemma phase (D : DiscreteModel m L) (hH : D.Himp.IsHermitian) (t : ℝ) (A : Op m L) :
    (stepE D.Ham t)ᴴ * A * stepE D.Ham t =
      (stepE (qlist D).sum t)ᴴ * A * stepE (qlist D).sum t := by
  have hqsum : (qlist D).sum = ∑ x : QTerm m L, (coef D x : ℂ) • pstr (str x) := by
    rw [qlist, Finset.sum_map_toList]
  have hHam : D.Ham = (E0 D : ℂ) • (1 : Op m L) + (qlist D).sum := by
    rw [hqsum]; exact ham_pauli D hH
  set φ : ℂ := Complex.exp (-(Complex.I * (E0 D : ℂ) * (t : ℂ)))
  have hstep : stepE D.Ham t = φ • stepE (qlist D).sum t := by
    rw [hHam, stepE, smul_add, Matrix.exp_add_of_commute]
    · have h1 : NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ((E0 D : ℂ) • (1 : Op m L))) = φ • (1 : Op m L) := by
        rw [smul_smul, show -(Complex.I * (t : ℂ)) * (E0 D : ℂ) =
          -(Complex.I * (E0 D : ℂ) * (t : ℂ)) by ring]
        rw [show (-(Complex.I * (E0 D : ℂ) * (t : ℂ))) • (1 : Op m L) =
          Matrix.diagonal (fun _ => -(Complex.I * (E0 D : ℂ) * (t : ℂ))) by
          ext i j; by_cases hij : i = j <;> simp [hij]]
        rw [Matrix.exp_diagonal]
        ext i j; by_cases hij : i = j <;> simp [hij, φ, Complex.exp_eq_exp_ℂ]
      rw [h1, Matrix.smul_mul, Matrix.one_mul]; rfl
    · exact ((Commute.one_left _).smul_left _).smul_left _ |>.smul_right _
  have hφ : φ * star φ = 1 := by
    simp only [φ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have : -(Complex.I * (E0 D : ℂ) * (t : ℂ)) +
        (starRingEnd ℂ) (-(Complex.I * (E0 D : ℂ) * (t : ℂ))) = 0 := by
      simp [Complex.conj_ofReal]
    rw [this, Complex.exp_zero]
  rw [hstep, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    hφ, one_smul]

lemma qcirc_length (D : DiscreteModel m L) (o : Fin m) (t : ℝ) (r b : ℕ) (k : Sub m × Sub m) :
    (qcirc D o t r b k).length ≤ 6 * m + 6 + 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) := by
  have h1 : (prepC (L := L) (istr k.1.1) (isgn k.1.1) o).length ≤ 3 * m + 3 :=
    (prepC_spec (istr k.1.1) ((istr_spec k.1.1).2.2 k.1.2) (istr_spec k.1.1).1 o).2.1
  have h2 : (prepC (L := L) (istr k.2.1) (isgn k.2.1) o).length ≤ 3 * m + 3 :=
    (prepC_spec (istr k.2.1) ((istr_spec k.2.1).2.2 k.2.2) (istr_spec k.2.1).1 o).2.1
  have hstep : (stepC D (t / r)).length ≤ 6 * (4 ^ m + 4 * m * L + L) * (m + L) := by
    unfold stepC
    rw [List.length_flatMap]
    have hmap : ∀ x ∈ (Finset.univ : Finset (QTerm m L)).toList,
        (rotC (str x) (coef D x * (t / r))).length ≤ 6 * (m + L) := fun x _ => by
      have hrot := (rotC_spec (str x) (supp_str x) (coef D x * (t / r))).2.1
      have hcard : (supp (str x)).card ≤ m + L := by
        calc (supp (str x)).card ≤ Fintype.card (Mode m L) := Finset.card_le_univ _
          _ = m + L := by simp [Mode]
      omega
    have hsum : ((Finset.univ : Finset (QTerm m L)).toList.map
        fun x => (rotC (str x) (coef D x * (t / r))).length).sum ≤
        (Finset.univ : Finset (QTerm m L)).toList.length * (6 * (m + L)) := by
      have := List.sum_le_length_nsmul
        ((Finset.univ : Finset (QTerm m L)).toList.map
          fun x => (rotC (str x) (coef D x * (t / r))).length) (6 * (m + L)) (by
          intro a ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact hmap x hx)
      simpa [List.length_map] using this
    have hlen : (Finset.univ : Finset (QTerm m L)).toList.length ≤ 4 ^ m + 4 * m * L + L := by
      rw [Finset.length_toList, Finset.card_univ]
      exact card_qterm
    calc ((Finset.univ : Finset (QTerm m L)).toList.map
            fun x => (rotC (str x) (coef D x * (t / r))).length).sum
        ≤ (Finset.univ : Finset (QTerm m L)).toList.length * (6 * (m + L)) := hsum
      _ ≤ (4 ^ m + 4 * m * L + L) * (6 * (m + L)) := Nat.mul_le_mul_right _ hlen
      _ = 6 * (4 ^ m + 4 * m * L + L) * (m + L) := by ring
  have hmid : (midC D t r).length ≤ 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) := by
    unfold midC
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    calc r * (stepC D (t / r)).length
        ≤ r * (6 * (4 ^ m + 4 * m * L + L) * (m + L)) := Nat.mul_le_mul_left r hstep
      _ = 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) := by ring
  unfold qcirc
  simp only [List.length_append, length_circDag, List.length_map]
  omega

private lemma countP_isRz_midC (D : DiscreteModel m L) (t : ℝ) (r : ℕ) :
    (midC D t r).countP Gate.isRz ≤ r * (4 ^ m + 4 * m * L + L) := by
  have hstep : (stepC D (t / r)).countP Gate.isRz ≤ 4 ^ m + 4 * m * L + L := by
    unfold stepC
    have hflat : ∀ xs : List (QTerm m L),
        (xs.flatMap fun x => rotC (str x) (coef D x * (t / r))).countP Gate.isRz = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.countP_append, ih,
          (rotC_spec (str x) (supp_str x) (coef D x * (t / r))).2.2.2, List.length_cons, add_comm]
    rw [hflat, Finset.length_toList, Finset.card_univ]
    exact card_qterm
  unfold midC
  have hrep : ∀ k : ℕ, (List.replicate k (stepC D (t / r))).flatten.countP Gate.isRz =
      k * (stepC D (t / r)).countP Gate.isRz := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih, Nat.succ_mul, add_comm]
  rw [hrep]
  exact Nat.mul_le_mul_left r hstep

private lemma prep_state_op {V : Op m L} {Q : IOp m} (hV : Vᴴ * V = 1) (o : Fin m)
    (hVZ : V * imp (zop o) * Vᴴ = imp Q) (c : ℂ) :
    V * (c • (1 + (imp (zop o) : Op m L))) * Vᴴ = c • (1 + (imp Q : Op m L)) := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV', hVZ]

private lemma run_eq_op {U Vr Vs : Op m L} {P Q : IOp m} (o : Fin m)
    (hr : Vrᴴ * Vr = 1) (hs : Vsᴴ * Vs = 1)
    (hrZ : Vr * imp (zop o) * Vrᴴ = imp P) (hsZ : Vs * imp (zop o) * Vsᴴ = imp Q) :
    (Uᴴ * ((2⁻¹ : ℂ) • (1 + imp P)) * U *
      ((Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp Q))).trace =
      (pzero o * (Vrᴴ * U * Vs) * rhoOne o * (Vrᴴ * U * Vs)ᴴ).trace := by
  rw [← prep_state_op hr o hrZ, ← prep_state_op hs o hsZ, ← pzero, ← rhoOne]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Vr]
  simp only [Matrix.mul_assoc]

private lemma norm_pstr_le_one (a : Mode m L → Fin 4) : ‖pstr a‖ ≤ 1 := by
  apply norm_le_one_of_unitary
  rw [pstr_herm, pstr_sq]

private lemma norm_qlist_sum_le (D : DiscreteModel m L) :
    ((qlist D).map norm).sum ≤ 2 ^ m * D.lam := by
  unfold qlist
  rw [List.map_map, Finset.sum_map_toList]
  calc ∑ x : QTerm m L, ‖(coef D x : ℂ) • pstr (str x)‖
      ≤ ∑ x : QTerm m L, |coef D x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_pstr_le_one _)
    _ ≤ 2 ^ m * D.lam := sum_abs_coef_le D

/-- **Proposition 4 (`prop:dqc1`) with explicit one- and two-qubit gates.** -/
theorem prop_dqc1_qubit (D : DiscreteModel m L) (hH : D.Himp.IsHermitian) (o : Fin m)
    (X Y : IOp m) (t : ℝ) {r b : ℕ} (hr0 : r ≠ 0) (hr : 2 ^ m * D.lam * |t| ≤ r) {δ : ℝ}
    (hδ : 0 < δ) (hrδ : 16 * ‖X‖ * ‖Y‖ * (2 ^ m * D.lam * t) ^ 2 ≤ δ * r)
    (hbδ : 2 * ‖X‖ * ‖Y‖ * r * (4 ^ m + 4 * m * L + L) ≤ δ * 2 ^ b) {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 8 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / δ ^ 2 ≤ n) :
    1 - η ≤ (runs o fun k => circOp (qcirc D o t r b k)).real {ω | ‖aimp ∅ X * aimp ∅ Y +
      ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (outcome k) n ω - 1 : ℝ) : ℂ) -
          ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
            Fintype.card (Occ m L)‖ < δ} := by
  set U : Op m L := circOp ((midC D t r).map (Gate.rnd b))
  set T : Op m L := trotter (qlist D) t r
  set E : Op m L := stepE (qlist D).sum t
  have hU_u : Uᴴ * U = 1 := circOp_unitary _
  have hU_n : ‖U‖ ≤ 1 := norm_le_one_of_unitary hU_u
  have hE_u : Eᴴ * E = 1 := stepE_unitary (isHermitian_list_sum (qlist_herm D)) t
  have hE_n : ‖E‖ ≤ 1 := norm_le_one_of_unitary hE_u
  have hC_u : ∀ k, (circOp (qcirc D o t r b k))ᴴ * circOp (qcirc D o t r b k) = 1 :=
    fun k => circOp_unitary _
  have hprep : ∀ S : Sub m,
      circOp (prepC (L := L) (istr S.1) (isgn S.1) o) * imp (zop o) *
        (circOp (prepC (L := L) (istr S.1) (isgn S.1) o))ᴴ = imp (pimp S.1) := fun S => by
    have hspec := (prepC_spec (L := L) (istr S.1) ((istr_spec S.1).2.2 S.2) (istr_spec S.1).1 o).1
    rw [hspec, (istr_spec S.1).2.1, imp_smul]
  have hp' : ∀ k i, (runs o fun k => circOp (qcirc D o t r b k))[outcome k i] =
      (Uᴴ * ((2⁻¹ : ℂ) • (1 + imp (pimp k.1.1))) * U *
        ((Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp (pimp k.2.1)))).trace.re := fun k i => by
    rw [integral_outcome o hC_u k i, born]
    have hqeq : circOp (qcirc D o t r b k) =
        (circOp (prepC (L := L) (istr k.1.1) (isgn k.1.1) o))ᴴ * U *
          circOp (prepC (L := L) (istr k.2.1) (isgn k.2.1) o) := by
      unfold qcirc
      rw [circOp_append, circOp_append, circOp_dag]
    rw [hqeq, ← run_eq_op o (circOp_unitary _) (circOp_unitary _) (hprep k.1) (hprep k.2)]
  have hn' : 2 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / (δ / 2) ^ 2 ≤ n := by
    convert hn using 1; ring
  have hmaj := dqc1_majorana hU_u X Y (indep_outcome o _) (fun k i => measurable_outcome k i)
    (fun k i => Filter.Eventually.of_forall (outcome_mem k i)) hp' (half_pos hδ) hη hn'
  -- Trotter error: ‖T - E‖ ≤ 2 * (2^m * D.lam * t)^2 / r
  have hTrot : ‖T - E‖ ≤ 2 * (2 ^ m * D.lam * t) ^ 2 / r := by
    have hq_lam : ((qlist D).map norm).sum * |t| ≤ r :=
      (mul_le_mul_of_nonneg_right (norm_qlist_sum_le D) (abs_nonneg t)).trans hr
    have h1 := trotter_error (qlist_herm D) t hr0 hq_lam
    refine h1.trans ?_
    have hq0 : 0 ≤ ((qlist D).map norm).sum := List.sum_nonneg (by simp)
    rw [mul_pow, mul_pow]
    gcongr
    exact norm_qlist_sum_le D
  -- Rounding error: ‖U - T‖ ≤ r * (4^m + 4*m*L + L) / (4 * 2^b)
  have hRnd : ‖U - T‖ ≤ (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b) := by
    rw [norm_sub_rev]; change ‖trotter (qlist D) t r - circOp ((midC D t r).map (Gate.rnd b))‖ ≤ _; rw [← circOp_midC D t r]
    refine (norm_round_le b (midC D t r)).trans ?_
    have hc : ((midC D t r).countP Gate.isRz : ℝ) ≤ (r * (4 ^ m + 4 * m * L + L) : ℝ) := by
      exact_mod_cast countP_isRz_midC D t r
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hUE : ‖U - E‖ ≤ 2 * (2 ^ m * D.lam * t) ^ 2 / r +
      (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b) := by
    calc ‖U - E‖ = ‖(U - T) + (T - E)‖ := by abel_nf
      _ ≤ ‖U - T‖ + ‖T - E‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  -- Correlator difference bounded by δ / 2
  have hC : ‖(Uᴴ * imp X * U * imp Y).trace / (Fintype.card (Occ m L) : ℂ) -
      ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
        (Fintype.card (Occ m L) : ℂ)‖ ≤ δ / 2 := by
    rw [phase D hH t (imp X), ← sub_div, ← Matrix.trace_sub, ← sub_mul]
    have hdiv : ‖((Uᴴ * imp X * U - Eᴴ * imp X * E) * imp Y).trace /
        (Fintype.card (Occ m L) : ℂ)‖ ≤ ‖(Uᴴ * imp X * U - Eᴴ * imp X * E) * imp Y‖ :=
      norm_trace_div_le _
    have himpX : ‖(imp X : Op m L)‖ ≤ ‖X‖ := norm_imp_le X
    have himpY : ‖(imp Y : Op m L)‖ ≤ ‖Y‖ := norm_imp_le Y
    have hprod : ‖(Uᴴ * imp X * U - Eᴴ * imp X * E) * imp Y‖ ≤ 2 * ‖U - E‖ * ‖X‖ * ‖Y‖ := by
      calc ‖(Uᴴ * imp X * U - Eᴴ * imp X * E) * imp Y‖
          ≤ ‖Uᴴ * imp X * U - Eᴴ * imp X * E‖ * ‖(imp Y : Op m L)‖ := norm_mul_le _ _
        _ ≤ (2 * ‖U - E‖ * ‖(imp X : Op m L)‖) * ‖(imp Y : Op m L)‖ :=
            mul_le_mul_of_nonneg_right (norm_heis_sub_le hU_n hE_n) (norm_nonneg _)
        _ ≤ (2 * ‖U - E‖ * ‖X‖) * ‖Y‖ := by gcongr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have ht1 : 4 * ‖X‖ * ‖Y‖ * (2 ^ m * D.lam * t) ^ 2 / r ≤ δ / 4 := by
      rw [div_le_iff₀ hrpos]; linarith
    have ht2 : 2 * ‖X‖ * ‖Y‖ * ((r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b)) ≤ δ / 4 := by
      have : 2 * ‖X‖ * ‖Y‖ * ((r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b)) =
          (2 * ‖X‖ * ‖Y‖ * r * (4 ^ m + 4 * m * L + L)) / (4 * (2 : ℝ) ^ b) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have hmul : 2 * ‖U - E‖ * ‖X‖ * ‖Y‖ ≤
        4 * ‖X‖ * ‖Y‖ * (2 ^ m * D.lam * t) ^ 2 / r +
          2 * ‖X‖ * ‖Y‖ * ((r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b)) := by
      have hXY : 0 ≤ 2 * ‖X‖ * ‖Y‖ := by positivity
      calc 2 * ‖U - E‖ * ‖X‖ * ‖Y‖ = (2 * ‖X‖ * ‖Y‖) * ‖U - E‖ := by ring
        _ ≤ (2 * ‖X‖ * ‖Y‖) * (2 * (2 ^ m * D.lam * t) ^ 2 / r +
            (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b)) :=
            mul_le_mul_of_nonneg_left hUE hXY
        _ = _ := by ring
    linarith
  refine hmaj.trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri : ‖aimp ∅ X * aimp ∅ Y +
      ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (outcome k) n ω - 1 : ℝ) : ℂ) -
          ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
            Fintype.card (Occ m L)‖ ≤
      ‖aimp ∅ X * aimp ∅ Y +
        ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
          ((2 * sampleMean (outcome k) n ω - 1 : ℝ) : ℂ) -
            (Uᴴ * imp X * U * imp Y).trace / Fintype.card (Occ m L)‖ +
      ‖(Uᴴ * imp X * U * imp Y).trace / (Fintype.card (Occ m L) : ℂ) -
        ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
          (Fintype.card (Occ m L) : ℂ)‖ := by
    have := norm_add_le
      (aimp ∅ X * aimp ∅ Y +
        ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
          ((2 * sampleMean (outcome k) n ω - 1 : ℝ) : ℂ) -
            (Uᴴ * imp X * U * imp Y).trace / Fintype.card (Occ m L))
      ((Uᴴ * imp X * U * imp Y).trace / (Fintype.card (Occ m L) : ℂ) -
        ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
          (Fintype.card (Occ m L) : ℂ))
    simpa [sub_add_sub_cancel] using this
  linarith

end Qubit

end ImpurityComplexity
