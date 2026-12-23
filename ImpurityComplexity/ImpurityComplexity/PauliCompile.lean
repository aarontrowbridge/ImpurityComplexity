import ImpurityComplexity.QubitPauli

/-!
# Pauli rotations from one- and two-qubit gates

The gates are `CNOT`, `H`, `S`, `S†`, `X` and `R_z(θ)` on the qubits of the Fock space (`Gate`),
and a circuit is a list of gates (`circOp`). `rotGates_op`: for a Pauli string `P` of weight `w`,
`e^{-iθP} = B† L† R_z(2θ) L B` with `B` at most `2w` basis changes (`H` for `X`, `H S†` for `Y`)
and `L` a ladder of `w - 1` `CNOT`s. `prepC_spec`: a Clifford circuit of at most `3m + 3` gates
takes `Z_o` to `±P` for every impurity Pauli string `P ≠ 1`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix NormedSpace Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace Qubit

/-! ## One-qubit identities -/

lemma s2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

lemma hd_herm : hdᴴ = hd := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hd]

lemma hd_sq : hd * hd = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hd, Matrix.mul_apply, Fin.sum_univ_two, s2] <;> ring

lemma hd_sx : hd * sx * hd = sz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hd, sx, sz, Matrix.mul_apply, Fin.sum_univ_two, s2] <;> ring

lemma sgate_conj : sgateᴴ = !![1, 0; 0, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sgate]

lemma sgate_unitary : sgate * sgateᴴ = 1 := by
  rw [sgate_conj]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sgate, Matrix.mul_apply, Fin.sum_univ_two]

lemma sgate_sy : sgateᴴ * sy * sgate = sx := by
  rw [sgate_conj]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sgate, sy, sx, Matrix.mul_apply, Fin.sum_univ_two]

lemma sx_herm : sxᴴ = sx := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx]

lemma sx_sq : sx * sx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]

lemma sz_herm : szᴴ = sz := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz]

lemma sz_sq : sz * sz = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz, Matrix.mul_apply, Fin.sum_univ_two]

lemma sx_sz_sx : sx * sz * sx = (-1 : ℂ) • sz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]

lemma p0_herm : p0ᴴ = p0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [p0]

lemma p1_herm : p1ᴴ = p1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [p1]

lemma p0_sq : p0 * p0 = p0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p0, Matrix.mul_apply, Fin.sum_univ_two]

lemma p1_sq : p1 * p1 = p1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p1, Matrix.mul_apply, Fin.sum_univ_two]

lemma p0_p1 : p0 * p1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p0, p1, Matrix.mul_apply, Fin.sum_univ_two]

lemma p1_p0 : p1 * p0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p0, p1, Matrix.mul_apply, Fin.sum_univ_two]

lemma p0_add_p1 : p0 + p1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p0, p1]

lemma p_diag {u : M2} (h01 : u 0 1 = 0) (h10 : u 1 0 = 0) :
    p0 * u * p1 = 0 ∧ p1 * u * p0 = 0 ∧ p0 * u * p0 + (-1 : ℂ) • (p1 * u * p1) = sz * u := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply] <;>
    simp [p0, p1, sz, h01, h10]

lemma rz_conj (θ : ℝ) : (rz θ)ᴴ = rz (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, ← Complex.exp_conj, map_ofNat] <;> ring_nf

lemma rz_unitary (θ : ℝ) : rz θ * (rz θ)ᴴ = 1 := by
  rw [rz_conj]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rz, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf <;> simp

lemma stepE_sz (θ : ℝ) : stepE sz θ = rz (2 * θ) := by
  have : (-(Complex.I * θ)) • sz = diagonal ![-(Complex.I * θ), Complex.I * θ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sz]
  rw [stepE, this, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, ← Complex.exp_eq_exp_ℂ] <;> ring_nf

/-- The basis change taking the Pauli matrix `a` to `Z`: `H` for `X`, `H S†` for `Y`. -/
noncomputable def bmat : Fin 4 → M2 := ![1, hd, hd * sgateᴴ, 1]

lemma bmat_pauli (a : Fin 4) : bmat a * pauli a * (bmat a)ᴴ = if a = 0 then 1 else sz := by
  fin_cases a
  · simp [bmat, pauli]
  · simp [bmat, pauli, hd_herm, hd_sx]
  · simp only [bmat, pauli, Fin.reduceFinMk, Matrix.cons_val, conjTranspose_mul,
      conjTranspose_conjTranspose, hd_herm]
    rw [show hd * sgateᴴ * sy * (sgate * hd) = hd * (sgateᴴ * sy * sgate) * hd by
      simp only [Matrix.mul_assoc], sgate_sy, hd_sx]
    rfl
  · simp [bmat, pauli]

lemma bmat_unitary (a : Fin 4) : bmat a * (bmat a)ᴴ = 1 := by
  fin_cases a
  · simp [bmat]
  · simp [bmat, hd_herm, hd_sq]
  · simp only [bmat, Fin.reduceFinMk, Matrix.cons_val, conjTranspose_mul,
      conjTranspose_conjTranspose, hd_herm]
    rw [show hd * sgateᴴ * (sgate * hd) = hd * (sgateᴴ * sgate) * hd by
      simp only [Matrix.mul_assoc], mul_eq_one_comm.mp sgate_unitary, Matrix.mul_one, hd_sq]
  · simp [bmat]

/-! ## Gates on the Fock space -/

variable {m L : ℕ}

/-- The one-qubit operator `u` on the qubit `j`. -/
def gate (j : Mode m L) (u : M2) : Op m L := tensO (Function.update (1 : Mode m L → M2) j u)

lemma update_one_mul (j : Mode m L) (u v : M2) :
    Function.update (1 : Mode m L → M2) j u * Function.update (1 : Mode m L → M2) j v =
      Function.update (1 : Mode m L → M2) j (u * v) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma gate_mul (j : Mode m L) (u v : M2) : gate j u * gate j v = gate j (u * v) := by
  rw [gate, gate, tensO_mul, update_one_mul]; rfl

lemma gate_one (j : Mode m L) : gate j (1 : M2) = 1 := by
  rw [gate, show Function.update (1 : Mode m L → M2) j 1 = 1 by
    simp, tensO_one]

lemma gate_conj (j : Mode m L) (u : M2) : (gate j u)ᴴ = gate j uᴴ := by
  rw [gate, gate, tensO_conj]
  congr 1
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma gate_add (j : Mode m L) (u v : M2) : gate j (u + v) = gate j u + gate j v :=
  tensO_update_add _ _ _ _

lemma gate_smul (j : Mode m L) (c : ℂ) (u : M2) : gate j (c • u) = c • gate j u :=
  tensO_update_smul _ _ _ _

lemma gate_unitary (j : Mode m L) {u : M2} (hu : u * uᴴ = 1) : (gate j u)ᴴ * gate j u = 1 := by
  rw [gate_conj, gate_mul, mul_eq_one_comm.mp hu, gate_one]

/-- `gate j` is an algebra homomorphism. -/
noncomputable def gateHom (j : Mode m L) : M2 →ₐ[ℂ] Op m L where
  toFun := gate j
  map_one' := gate_one j
  map_mul' u v := (gate_mul j u v).symm
  map_zero' := tensO_update_zero _ _
  map_add' := gate_add j
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [gate_smul, gate_one]

noncomputable local instance : NormedAlgebra ℚ M2 :=
  { (inferInstance : Algebra ℚ M2) with
    norm_smul_le := fun q x => by
      rw [← algebraMap_smul ℂ q x, norm_smul]
      simp [← Rat.norm_cast_real] }

/-- `e^{-iτ u}` on one qubit. -/
lemma stepE_gate (j : Mode m L) (u : M2) (τ : ℝ) : stepE (gate j u) τ = gate j (stepE u τ) := by
  have hc : Continuous (gateHom (m := m) (L := L) j) :=
    LinearMap.continuous_of_finiteDimensional (gateHom j).toLinearMap
  rw [stepE, stepE, ← gate_smul]
  exact (NormedSpace.map_exp (gateHom j) hc _).symm

/-- Conjugation commutes with `e^{-iτH}`. -/
lemma stepE_conj {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (hW : Wᴴ * W = 1)
    (A : Matrix n n ℂ) (τ : ℝ) : stepE (Wᴴ * A * W) τ = Wᴴ * stepE A τ * W := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_left_inv hW
  have hu : IsUnit W :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hW)
  rw [stepE, stepE, ← hinv, show (-(Complex.I * τ)) • (W⁻¹ * A * W) =
    W⁻¹ * ((-(Complex.I * τ)) • A) * W by rw [Matrix.mul_smul, Matrix.smul_mul],
    Matrix.exp_conj' _ _ hu]

/-- `CNOT` with control `c` and target `t`: `|0⟩⟨0|_c + |1⟩⟨1|_c X_t`. -/
def cnot (c t : Mode m L) : Op m L :=
  gate c p0 + tensO (Function.update (Function.update (1 : Mode m L → M2) c p1) t sx)

lemma cnot_herm {c t : Mode m L} (h : c ≠ t) : (cnot c t)ᴴ = cnot c t := by
  rw [cnot, conjTranspose_add, gate_conj, p0_herm, tensO_conj]
  congr 2
  funext k
  by_cases hc : k = c
  · subst hc; simp [Function.update_of_ne h, p1_herm]
  · by_cases ht : k = t
    · subst ht; simp [sx_herm]
    · simp [Function.update_of_ne hc, Function.update_of_ne ht]

lemma cnot_sq {c t : Mode m L} (h : c ≠ t) : cnot c t * cnot c t = 1 := by
  rw [cnot, gate, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, tensO_mul, tensO_mul, tensO_mul,
    tensO_mul]
  have e1 : Function.update (1 : Mode m L → M2) c p0 * Function.update (1 : Mode m L → M2) c p0 =
      Function.update (1 : Mode m L → M2) c p0 := by rw [update_one_mul, p0_sq]
  have e2 : Function.update (1 : Mode m L → M2) c p0 *
      Function.update (Function.update (1 : Mode m L → M2) c p1) t sx =
        Function.update (Function.update (1 : Mode m L → M2) t sx) c 0 := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h, p0_p1]
    · by_cases ht : k = t
      · subst ht; simp [Function.update_of_ne hc]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht]
  have e3 : Function.update (Function.update (1 : Mode m L → M2) c p1) t sx *
      Function.update (1 : Mode m L → M2) c p0 = Function.update (Function.update (1 : Mode m L → M2) t sx) c 0 := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h, p1_p0]
    · by_cases ht : k = t
      · subst ht; simp [Function.update_of_ne hc]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht]
  have e4 : Function.update (Function.update (1 : Mode m L → M2) c p1) t sx *
      Function.update (Function.update (1 : Mode m L → M2) c p1) t sx = Function.update (1 : Mode m L → M2) c p1 := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h, p1_sq]
    · by_cases ht : k = t
      · subst ht; simp [Function.update_of_ne hc, sx_sq]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht]
  rw [e1, e2, e3, e4, tensO_update_zero, add_zero, zero_add, ← gate, ← gate, ← gate_add,
    p0_add_p1, gate_one]

/-- **`CNOT` on `Z`-strings:** it takes `Z_t` to `Z_c Z_t` and `Z_c Z_t` to `Z_t`. -/
lemma cnot_conj {c t : Mode m L} (h : c ≠ t) {F : Mode m L → M2} (ht : F t = sz)
    (h01 : F c 0 1 = 0) (h10 : F c 1 0 = 0) :
    cnot c t * tensO F * cnot c t = tensO (Function.update F c (sz * F c)) := by
  obtain ⟨d1, d2, d3⟩ := p_diag h01 h10
  rw [cnot, gate]
  simp only [Matrix.add_mul, Matrix.mul_add, tensO_mul]
  have e1 : Function.update (1 : Mode m L → M2) c p0 * F * Function.update (1 : Mode m L → M2) c p0 =
      Function.update F c (p0 * F c * p0) := by
    funext k
    by_cases hc : k = c
    · subst hc; simp
    · simp [Function.update_of_ne hc]
  have e2 : Function.update (1 : Mode m L → M2) c p0 * F *
      Function.update (Function.update (1 : Mode m L → M2) c p1) t sx =
        Function.update (Function.update F t (F t * sx)) c 0 := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h, d1]
    · by_cases ht' : k = t
      · subst ht'; simp [Function.update_of_ne hc]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht']
  have e3 : Function.update (Function.update (1 : Mode m L → M2) c p1) t sx * F *
      Function.update (1 : Mode m L → M2) c p0 = Function.update (Function.update F t (sx * F t)) c 0 := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h, d2]
    · by_cases ht' : k = t
      · subst ht'; simp [Function.update_of_ne hc]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht']
  have e4 : Function.update (Function.update (1 : Mode m L → M2) c p1) t sx * F *
      Function.update (Function.update (1 : Mode m L → M2) c p1) t sx =
        Function.update (Function.update F c (p1 * F c * p1)) t ((-1 : ℂ) • sz) := by
    funext k
    by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne h]
    · by_cases ht' : k = t
      · subst ht'; simp [ht, sx_sz_sx]
      · simp [Function.update_of_ne hc, Function.update_of_ne ht']
  have e5 : Function.update (Function.update F c (p1 * F c * p1)) t sz =
      Function.update F c (p1 * F c * p1) := by
    have : Function.update F c (p1 * F c * p1) t = sz := by rw [Function.update_of_ne h.symm, ht]
    rw [← this, Function.update_eq_self]
  rw [e1, e2, e3, e4, tensO_update_zero, tensO_update_zero, add_zero, zero_add,
    tensO_update_smul, e5, ← tensO_update_smul, ← tensO_update_add, d3]

/-! ## Gates and circuits -/

/-- The gate set: `CNOT`, `H`, `S`, `S†`, `X` and `R_z(θ)`. -/
inductive Gate (m L : ℕ) where
  | cnot (c t : Mode m L) (h : c ≠ t)
  | hd (j : Mode m L)
  | s (j : Mode m L)
  | sdg (j : Mode m L)
  | x (j : Mode m L)
  | rz (j : Mode m L) (θ : ℝ)

namespace Gate

/-- The operator of a gate. -/
noncomputable def op : Gate m L → Op m L
  | cnot c t _ => Qubit.cnot c t
  | hd j => gate j Qubit.hd
  | s j => gate j sgate
  | sdg j => gate j sgateᴴ
  | x j => gate j sx
  | rz j θ => gate j (Qubit.rz θ)

/-- The inverse gate. -/
def dag : Gate m L → Gate m L
  | cnot c t h => cnot c t h
  | hd j => hd j
  | s j => sdg j
  | sdg j => s j
  | x j => x j
  | rz j θ => rz j (-θ)

/-- `CNOT` gates. -/
def isCnot : Gate m L → Bool
  | cnot .. => true
  | _ => false

/-- `R_z` gates. -/
def isRz : Gate m L → Bool
  | rz .. => true
  | _ => false

lemma op_dag (g : Gate m L) : g.dag.op = g.opᴴ := by
  cases g with
  | cnot c t h => exact (cnot_herm h).symm
  | hd j => simp [dag, op, gate_conj, hd_herm]
  | s j => simp [dag, op, gate_conj]
  | sdg j => simp [dag, op, gate_conj]
  | x j => simp [dag, op, gate_conj, sx_herm]
  | rz j θ => simp [dag, op, gate_conj, rz_conj]

lemma op_unitary (g : Gate m L) : g.opᴴ * g.op = 1 := by
  cases g with
  | cnot c t h => rw [op, cnot_herm h, cnot_sq h]
  | hd j => exact gate_unitary j (by rw [hd_herm, hd_sq])
  | s j => exact gate_unitary j sgate_unitary
  | sdg j => exact gate_unitary j (by rw [conjTranspose_conjTranspose,
      mul_eq_one_comm.mp sgate_unitary])
  | x j => exact gate_unitary j (by rw [sx_herm, sx_sq])
  | rz j θ => exact gate_unitary j (rz_unitary θ)

lemma isCnot_dag (g : Gate m L) : g.dag.isCnot = g.isCnot := by cases g <;> rfl

lemma isRz_dag (g : Gate m L) : g.dag.isRz = g.isRz := by cases g <;> rfl

end Gate

/-- The operator of a circuit: the product of its gates, the last one acting first. -/
noncomputable def circOp (l : List (Gate m L)) : Op m L := (l.map Gate.op).prod

/-- The inverse circuit. -/
def circDag (l : List (Gate m L)) : List (Gate m L) := (l.map Gate.dag).reverse

@[simp] lemma circOp_nil : circOp ([] : List (Gate m L)) = 1 := rfl

lemma circOp_cons (g : Gate m L) (l : List (Gate m L)) : circOp (g :: l) = g.op * circOp l := by
  simp [circOp]

lemma circOp_append (l l' : List (Gate m L)) : circOp (l ++ l') = circOp l * circOp l' := by
  simp [circOp]

lemma circOp_dag (l : List (Gate m L)) : circOp (circDag l) = (circOp l)ᴴ := by
  induction l with
  | nil => simp [circDag]
  | cons g l ih =>
    rw [circDag, List.map_cons, List.reverse_cons, ← circDag, circOp_append, ih]
    simp only [circOp_cons, circOp_nil, Matrix.mul_one, conjTranspose_mul, Gate.op_dag]

lemma circOp_unitary (l : List (Gate m L)) : (circOp l)ᴴ * circOp l = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [circOp_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g.op)ᴴ,
      Gate.op_unitary, Matrix.one_mul, ih]

lemma circOp_unitary' (l : List (Gate m L)) : circOp l * (circOp l)ᴴ = 1 :=
  mul_eq_one_comm.mp (circOp_unitary l)

lemma length_circDag (l : List (Gate m L)) : (circDag l).length = l.length := by simp [circDag]

lemma cnot_circDag (l : List (Gate m L)) :
    (circDag l).countP Gate.isCnot = l.countP Gate.isCnot := by
  simp only [circDag, List.countP_reverse, List.countP_map]
  congr 1; funext g; exact Gate.isCnot_dag g

lemma rz_circDag (l : List (Gate m L)) : (circDag l).countP Gate.isRz = l.countP Gate.isRz := by
  simp only [circDag, List.countP_reverse, List.countP_map]
  congr 1; funext g; exact Gate.isRz_dag g

lemma conj_cancel {n : Type*} [Fintype n] [DecidableEq n] {W P : Matrix n n ℂ} (hW : Wᴴ * W = 1) :
    Wᴴ * (W * P * Wᴴ) * W = P := by
  simp only [← Matrix.mul_assoc]
  rw [hW, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one]

/-! ## Pauli rotations -/

/-- The qubits on which the Pauli string `a` acts. -/
def supp (a : Mode m L → Fin 4) : Finset (Mode m L) := Finset.univ.filter fun j => a j ≠ 0

/-- The `Z`-string on `A`. -/
def zs (A : Finset (Mode m L)) : Mode m L → M2 := fun j => if j ∈ A then sz else 1

/-- All modes, in a fixed order. -/
noncomputable def allModes : List (Mode m L) := Finset.univ.toList

lemma basis_conj (a : Mode m L → Fin 4) :
    tensO (fun j => bmat (a j)) * pstr a * (tensO fun j => bmat (a j))ᴴ = tensO (zs (supp a)) := by
  rw [pstr, tensO_conj, tensO_mul, tensO_mul]
  congr 1
  funext j
  simp only [Pi.mul_apply, bmat_pauli, zs, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp_all

/-- The basis change on the qubit `j`. -/
def bgates (a : Mode m L → Fin 4) (j : Mode m L) : List (Gate m L) :=
  if a j = 1 then [.hd j] else if a j = 2 then [.hd j, .sdg j] else []

lemma circOp_bgates (a : Mode m L → Fin 4) (j : Mode m L) :
    circOp (bgates a j) = gate j (bmat (a j)) := by
  unfold bgates
  split_ifs with h1 h2
  · simp [circOp, Gate.op, h1, bmat]
  · simp [circOp, Gate.op, gate_mul, h2, bmat]
  · have : a j = 0 ∨ a j = 3 := by omega
    rcases this with h | h <;> simp [h, bmat, gate_one]

lemma length_bgates (a : Mode m L → Fin 4) (j : Mode m L) :
    (bgates a j).length ≤ if a j ≠ 0 then 2 else 0 := by
  unfold bgates; split_ifs <;> simp_all

lemma countP_bgates (a : Mode m L → Fin 4) (j : Mode m L) :
    (bgates a j).countP Gate.isCnot = 0 ∧ (bgates a j).countP Gate.isRz = 0 := by
  unfold bgates; split_ifs <;> simp [Gate.isCnot, Gate.isRz]

/-- The basis changes `B` on the qubits of the list `l`. -/
def basisGates (a : Mode m L → Fin 4) (l : List (Mode m L)) : List (Gate m L) := l.flatMap (bgates a)

lemma circOp_basisGates (a : Mode m L → Fin 4) (l : List (Mode m L)) (hl : l.Nodup) :
    circOp (basisGates a l) = tensO fun j => if j ∈ l then bmat (a j) else 1 := by
  induction l with
  | nil => simp [basisGates, ← tensO_one]; rfl
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
    rw [basisGates, List.flatMap_cons, circOp_append, ← basisGates, circOp_bgates, ih hl', gate,
      tensO_mul]
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk]

lemma circOp_basis (a : Mode m L → Fin 4) :
    circOp (basisGates a allModes) = tensO fun j => bmat (a j) := by
  rw [circOp_basisGates a allModes (Finset.nodup_toList _)]
  congr 1; funext j; simp [allModes]

lemma basis_counts (a : Mode m L → Fin 4) :
    (basisGates a allModes).length ≤ 2 * (supp a).card ∧
      (basisGates a allModes).countP Gate.isCnot = 0 ∧
        (basisGates a allModes).countP Gate.isRz = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [basisGates, List.length_flatMap, allModes, Finset.sum_map_toList, supp, Finset.card_filter,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (length_bgates a j).trans (by split_ifs <;> simp)
  · rw [basisGates, List.countP_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact (countP_bgates a j).1
  · rw [basisGates, List.countP_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact (countP_bgates a j).2

/-- **The `CNOT` ladder** along `l ++ [k]`. -/
def ladder : List (Mode m L) → Mode m L → List (Gate m L)
  | [], _ => []
  | a :: l, k => ladder l k ++ (if h : a = l.headD k then [] else [.cnot a (l.headD k) h])

lemma ladder_counts (l : List (Mode m L)) (k : Mode m L) :
    (ladder l k).length ≤ l.length ∧ (ladder l k).countP Gate.isCnot ≤ l.length ∧
      (ladder l k).countP Gate.isRz = 0 := by
  induction l with
  | nil => simp [ladder]
  | cons a l ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [ladder]
    split_ifs
    · simp only [List.append_nil, List.length_cons]; exact ⟨by omega, by omega, ih3⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, List.countP_append,
        List.countP_cons, List.countP_nil, Gate.isCnot, Gate.isRz]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      exact ⟨by omega, by omega, by omega⟩

/-- The ladder takes the `Z`-string on `l ++ [k]` to `Z_k`. -/
lemma ladder_conj (l : List (Mode m L)) (k : Mode m L) (hnd : (l ++ [k]).Nodup)
    (F : Mode m L → M2) (hF : ∀ j ∈ l, F j = sz) (hk : F k = sz) :
    circOp (ladder l k) * tensO F * (circOp (ladder l k))ᴴ =
      tensO fun j => if j ∈ l then 1 else F j := by
  induction l generalizing F with
  | nil => simp [ladder]
  | cons a l ih =>
    rw [List.cons_append, List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    have hb : l.headD k ∈ l ++ [k] := by cases l <;> simp
    have hab : a ≠ l.headD k := fun h => ha (h ▸ hb)
    have hFb : F (l.headD k) = sz := by
      rcases List.mem_append.mp hb with h | h
      · exact hF _ (List.mem_cons_of_mem _ h)
      · rw [List.mem_singleton.mp h, hk]
    have hFa : F a = sz := hF a List.mem_cons_self
    rw [ladder, dite_eq_right_of_eq_false (eq_false hab), circOp_append, circOp_cons, circOp_nil, Matrix.mul_one, Gate.op,
      conjTranspose_mul, cnot_herm hab]
    have hka : k ≠ a := fun h => ha (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
    calc _ = circOp (ladder l k) * (cnot a (l.headD k) * tensO F * cnot a (l.headD k)) *
          (circOp (ladder l k))ᴴ := by simp only [Matrix.mul_assoc]
      _ = circOp (ladder l k) * tensO (Function.update F a 1) * (circOp (ladder l k))ᴴ := by
          rw [cnot_conj hab hFb (by rw [hFa]; simp [sz]) (by rw [hFa]; simp [sz]), hFa, sz_sq]
      _ = _ := by
          rw [ih hnd' _ (fun j hj => by
              rw [Function.update_of_ne (fun h : j = a => ha (List.mem_append_left _ (h ▸ hj)))]
              exact hF j (List.mem_cons_of_mem _ hj))
            (by rw [Function.update_of_ne hka, hk])]
          congr 1
          funext j
          by_cases hj : j = a
          · subst hj; simp
          · simp [hj]

/-- Two `CNOT`s move `Z_k` to `Z_o`. -/
def mvGates (k o : Mode m L) (h : k ≠ o) : List (Gate m L) := [.cnot k o h, .cnot o k h.symm]

lemma mv_conj {k o : Mode m L} (h : k ≠ o) {F : Mode m L → M2} (hk : F k = sz) (ho : F o = 1) :
    circOp (mvGates k o h) * tensO F * (circOp (mvGates k o h))ᴴ =
      tensO (Function.update (Function.update F o sz) k 1) := by
  simp only [mvGates, circOp_cons, circOp_nil, Matrix.mul_one, Gate.op, conjTranspose_mul,
    cnot_herm h, cnot_herm h.symm]
  have e1 := cnot_conj h.symm hk (by rw [ho]; simp) (by rw [ho]; simp) (F := F)
  rw [ho, Matrix.mul_one] at e1
  have e2 := cnot_conj h (F := Function.update F o sz) (Function.update_self o sz F)
    (by rw [Function.update_of_ne h, hk]; simp [sz]) (by rw [Function.update_of_ne h, hk]; simp [sz])
  rw [Function.update_of_ne h, hk, sz_sq] at e2
  calc _ = cnot k o * (cnot o k * tensO F * cnot o k) * cnot k o := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, e2]

lemma exists_enum (A : Finset (Mode m L)) {k : Mode m L} (hk : k ∈ A) :
    ∃ l : List (Mode m L), (l ++ [k]).Nodup ∧ ∀ j, j ∈ l ++ [k] ↔ j ∈ A := by
  refine ⟨(A.erase k).toList, ?_, fun j => ?_⟩
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_singleton k, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact fun h => by simp [h] at ha
  · simp only [List.mem_append, Finset.mem_toList, Finset.mem_erase, List.mem_singleton]
    by_cases h : j = k
    · subst h; simp [hk]
    · simp [h]

lemma card_supp (a : Mode m L → Fin 4) {l : List (Mode m L)} {k : Mode m L}
    (hnd : (l ++ [k]).Nodup) (hmem : ∀ j, j ∈ l ++ [k] ↔ a j ≠ 0) :
    (supp a).card = l.length + 1 := by
  have : supp a = (l ++ [k]).toFinset := by
    ext j; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hmem]
  rw [this, List.toFinset_card_of_nodup hnd]; simp

/-- `W = L B` takes the Pauli string `a` to `Z_k`. -/
noncomputable def wGates (a : Mode m L → Fin 4) (l : List (Mode m L)) (k : Mode m L) :
    List (Gate m L) := ladder l k ++ basisGates a allModes

lemma w_conj (a : Mode m L → Fin 4) {l : List (Mode m L)} {k : Mode m L}
    (hnd : (l ++ [k]).Nodup) (hmem : ∀ j, j ∈ l ++ [k] ↔ a j ≠ 0) :
    circOp (wGates a l k) * pstr a * (circOp (wGates a l k))ᴴ = gate k sz := by
  have hk : k ∉ l := fun h => by
    rw [List.nodup_append] at hnd
    exact hnd.2.2 k h k (List.mem_singleton_self k) rfl
  rw [wGates, circOp_append, circOp_basis, conjTranspose_mul]
  calc _ = circOp (ladder l k) * (tensO (fun j => bmat (a j)) * pstr a *
        (tensO fun j => bmat (a j))ᴴ) * (circOp (ladder l k))ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [basis_conj, ladder_conj l k hnd]
      · rw [gate]
        congr 1
        funext j
        by_cases hj : j ∈ l
        · rw [ite_eq_left_iff.mpr (fun h' => absurd hj h'),
            Function.update_of_ne (fun h : j = k => hk (h ▸ hj))]; rfl
        · have := hmem j
          simp only [List.mem_append, hj, false_or, List.mem_singleton] at this
          by_cases hjk : j = k
          · subst hjk; simp [zs, supp, this.mp rfl, hj]
          · have h0 : a j = 0 := by by_contra h'; exact hjk (this.mpr h')
            simp [zs, supp, hjk, hj, h0]
      · intro j hj
        simp [zs, supp, (hmem j).mp (List.mem_append_left _ hj)]
      · simp [zs, supp, (hmem k).mp (List.mem_append_right _ (List.mem_singleton_self _))]

/-- The circuit `B† L† R_z(2θ) L B`. -/
noncomputable def rotGates (a : Mode m L → Fin 4) (l : List (Mode m L)) (k : Mode m L) (θ : ℝ) :
    List (Gate m L) :=
  circDag (wGates a l k) ++ .rz k (2 * θ) :: wGates a l k

/-- **Compiling a Pauli rotation.** For a Pauli string `P` and an enumeration `l ++ [k]` of the
    qubits on which it acts, `e^{-iθP} = B† L† R_z(2θ) L B`. -/
theorem rotGates_op (a : Mode m L → Fin 4) {l : List (Mode m L)} {k : Mode m L}
    (hnd : (l ++ [k]).Nodup) (hmem : ∀ j, j ∈ l ++ [k] ↔ a j ≠ 0) (θ : ℝ) :
    circOp (rotGates a l k θ) = stepE (pstr a) θ := by
  set W := circOp (wGates a l k)
  have hW := circOp_unitary (wGates a l k)
  have hW' := circOp_unitary' (wGates a l k)
  have hP : pstr a = Wᴴ * gate k sz * W := by
    rw [← w_conj a hnd hmem, conj_cancel hW]
  rw [hP, stepE_conj hW, stepE_gate, stepE_sz, rotGates, circOp_append, circOp_dag, circOp_cons]
  simp only [Gate.op, Matrix.mul_assoc]

lemma rotGates_counts (a : Mode m L → Fin 4) (l : List (Mode m L)) (k : Mode m L) (θ : ℝ) :
    (rotGates a l k θ).length ≤ 2 * l.length + 4 * (supp a).card + 1 ∧
      (rotGates a l k θ).countP Gate.isCnot ≤ 2 * l.length ∧
        (rotGates a l k θ).countP Gate.isRz = 1 := by
  obtain ⟨b1, b2, b3⟩ := basis_counts a
  obtain ⟨l1, l2, l3⟩ := ladder_counts l k
  simp only [rotGates, List.length_append, List.length_cons, length_circDag, List.countP_append,
    List.countP_cons, cnot_circDag, rz_circDag, wGates, Gate.isCnot, Gate.isRz]
  refine ⟨by omega, by simp; omega, by simp; omega⟩

/-- `e^{-iθP}` as a circuit (empty if `P = 1`). -/
noncomputable def rotC (a : Mode m L → Fin 4) (θ : ℝ) : List (Gate m L) :=
  if h : (supp a).Nonempty then
    rotGates a (Classical.choose (exists_enum (supp a) h.choose_spec)) h.choose θ
  else []

/-- **Pauli rotation from one- and two-qubit gates.** For a Pauli string `P ≠ 1` of weight `w`,
    `e^{-iθP}` is a circuit of at most `6w - 1` gates: `2 (w - 1)` `CNOT`s, one `R_z(2θ)` and
    at most `4w` gates `H`, `S`, `S†`. -/
theorem rotC_spec (a : Mode m L → Fin 4) (ha : (supp a).Nonempty) (θ : ℝ) :
    circOp (rotC a θ) = stepE (pstr a) θ ∧ (rotC a θ).length + 1 ≤ 6 * (supp a).card ∧
      (rotC a θ).countP Gate.isCnot + 2 ≤ 2 * (supp a).card ∧
        (rotC a θ).countP Gate.isRz = 1 := by
  have h := Classical.choose_spec (exists_enum (supp a) ha.choose_spec)
  have hmem : ∀ j, j ∈ Classical.choose (exists_enum (supp a) ha.choose_spec) ++ [ha.choose] ↔
      a j ≠ 0 := fun j => by rw [h.2 j]; simp [supp]
  have hc := card_supp a h.1 hmem
  obtain ⟨c1, c2, c3⟩ := rotGates_counts a (Classical.choose (exists_enum (supp a) ha.choose_spec))
    ha.choose θ
  rw [rotC, dite_eq_left_of_eq_true (eq_true ha)]
  exact ⟨rotGates_op a h.1 hmem θ, by omega, by omega, c3⟩

/-! ## Preparing the clean-qubit states -/

lemma zop_eq_gate (o : Fin m) : (imp (zop o) : Op m L) = gate (.inl o) sz := by
  have h : zop o = tens (Function.update (1 : Fin m → M2) o sz) := by
    ext S T
    rw [tens_diag (fun q => by
      by_cases hq : q = o
      · subst hq; simp [sz]
      · simp [Function.update_of_ne hq])]
    rw [zop, diagonal_apply]
    by_cases hST : S = T
    · simp only [hST, ↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o), Function.update_self, sz_bit,
        Finset.prod_eq_one fun q hq => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]; simp, mul_one]
    · simp only [hST, ↓reduceIte]
  rw [h, imp_tens, gate]
  congr 1
  funext j
  cases j with
  | inl q =>
    by_cases hq : q = o
    · subst hq; simp
    · simp [Function.update_of_ne hq, Function.update_of_ne (Sum.inl_injective.ne hq)]
  | inr p => simp

lemma x_conj (j : Mode m L) : gate j sx * gate j sz * (gate j sx)ᴴ = -gate j sz := by
  rw [gate_conj, sx_herm, gate_mul, gate_mul, sx_sz_sx, gate_smul, neg_one_smul]

/-- `W` with `W P W† = Z_o` for the Pauli string `b`. -/
noncomputable def prepW' (b : Mode m L → Fin 4) (o : Mode m L) : List (Gate m L) :=
  if h : o ∈ supp b then wGates b (Classical.choose (exists_enum _ h)) o
  else if h' : (supp b).Nonempty then
    mvGates h'.choose o (fun e => h (e ▸ h'.choose_spec)) ++
      wGates b (Classical.choose (exists_enum _ h'.choose_spec)) h'.choose
  else []

lemma prepW'_spec (b : Mode m L → Fin 4) (hne : (supp b).Nonempty) (o : Mode m L) :
    circOp (prepW' b o) * pstr b * (circOp (prepW' b o))ᴴ = gate o sz ∧
      (prepW' b o).length + 1 ≤ 3 * (supp b).card + 2 ∧ (prepW' b o).countP Gate.isRz = 0 := by
  unfold prepW'
  split_ifs with h
  · have e := Classical.choose_spec (exists_enum _ h)
    have hmem : ∀ j, j ∈ Classical.choose (exists_enum _ h) ++ [o] ↔ b j ≠ 0 :=
      fun j => by rw [e.2 j]; simp [supp]
    have hc := card_supp b e.1 hmem
    obtain ⟨b1, -, b3⟩ := basis_counts b
    obtain ⟨l1, -, l3⟩ := ladder_counts (Classical.choose (exists_enum _ h)) o
    refine ⟨w_conj b e.1 hmem, ?_, ?_⟩
    · simp only [wGates, List.length_append]; omega
    · simp only [wGates, List.countP_append, b3, l3]
  · have e := Classical.choose_spec (exists_enum _ hne.choose_spec)
    have hmem : ∀ j, j ∈ Classical.choose (exists_enum _ hne.choose_spec) ++ [hne.choose] ↔
        b j ≠ 0 := fun j => by rw [e.2 j]; simp [supp]
    have hc := card_supp b e.1 hmem
    obtain ⟨b1, -, b3⟩ := basis_counts b
    obtain ⟨l1, -, l3⟩ := ladder_counts (Classical.choose (exists_enum _ hne.choose_spec))
      hne.choose
    have hko : hne.choose ≠ o := fun e' => h (e' ▸ hne.choose_spec)
    refine ⟨?_, ?_, ?_⟩
    · rw [circOp_append, conjTranspose_mul]
      calc _ = circOp (mvGates hne.choose o hko) *
            (circOp (wGates b (Classical.choose (exists_enum _ hne.choose_spec)) hne.choose) *
              pstr b * (circOp (wGates b (Classical.choose (exists_enum _ hne.choose_spec))
                hne.choose))ᴴ) * (circOp (mvGates hne.choose o hko))ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [w_conj b e.1 hmem, gate, mv_conj hko (Function.update_self _ _ _)
            (Function.update_of_ne hko.symm _ _), gate]
          congr 1
          funext j
          by_cases hj : j = hne.choose
          · subst hj; simp [Function.update_of_ne hko]
          · by_cases hjo : j = o
            · subst hjo; simp [Function.update_of_ne hj]
            · simp [Function.update_of_ne hj, Function.update_of_ne hjo]
    · simp only [mvGates, wGates, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [mvGates, wGates, List.countP_append, List.countP_cons, List.countP_nil, b3, l3,
        Gate.isRz]; simp

/-- `W` with `W P W† = Z_o` for the impurity Pauli string `a`. -/
noncomputable def prepW (a : Fin m → Fin 4) (o : Fin m) : List (Gate m L) :=
  prepW' (Sum.elim a 0) (.inl o)

/-- The preparation circuit `V` with `V Z_o V† = s P`. -/
noncomputable def prepC (a : Fin m → Fin 4) (s : ℝ) (o : Fin m) : List (Gate m L) :=
  circDag (prepW a o) ++ if s = 1 then [] else [.x (.inl o)]

lemma card_supp_imp (a : Fin m → Fin 4) : (supp (Sum.elim a 0 : Mode m L → Fin 4)).card ≤ m := by
  have : supp (Sum.elim a 0 : Mode m L → Fin 4) ⊆ Finset.univ.map Function.Embedding.inl := by
    intro j hj
    cases j with
    | inl q => simp
    | inr p => simp [supp] at hj
  exact (Finset.card_le_card this).trans (by simp)

lemma prepW_spec (a : Fin m → Fin 4) (ha : a ≠ 0) (o : Fin m) :
    circOp (prepW (L := L) a o) * pstr (Sum.elim a 0) * (circOp (prepW (L := L) a o))ᴴ =
      gate (.inl o) sz ∧ (prepW (L := L) a o).length ≤ 3 * m + 2 ∧
        (prepW (L := L) a o).countP Gate.isRz = 0 := by
  have hne : (supp (Sum.elim a 0 : Mode m L → Fin 4)).Nonempty := by
    obtain ⟨q, hq⟩ := Function.ne_iff.mp ha
    exact ⟨.inl q, by simpa [supp] using hq⟩
  obtain ⟨h1, h2, h3⟩ := prepW'_spec _ hne (.inl o)
  have hcard := card_supp_imp (L := L) a
  exact ⟨h1, by rw [prepW]; omega, h3⟩

/-- **Clifford preparation.** For an impurity Pauli string `P ≠ 1` and a sign `s = ±1`, a circuit
    `V` of at most `3m + 3` gates `CNOT`, `H`, `S`, `S†`, `X`, with no `R_z`, satisfies
    `V Z_o V† = s P`: it prepares `(1 + s P)/d` from one clean qubit. -/
theorem prepC_spec (a : Fin m → Fin 4) (ha : a ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (o : Fin m) :
    circOp (prepC (L := L) a s o) * imp (zop o) * (circOp (prepC (L := L) a s o))ᴴ =
      (s : ℂ) • imp (pw a) ∧ (prepC (L := L) a s o).length ≤ 3 * m + 3 ∧
        (prepC (L := L) a s o).countP Gate.isRz = 0 := by
  obtain ⟨h1, h2, h3⟩ := prepW_spec (L := L) a ha o
  have hW := circOp_unitary (prepW (L := L) a o)
  have hP : (circOp (prepW (L := L) a o))ᴴ * gate (.inl o) sz * circOp (prepW (L := L) a o) =
      pstr (Sum.elim a 0) := by
    rw [← h1, conj_cancel hW]
  rw [zop_eq_gate, imp_pw]
  rcases hs with rfl | rfl
  · simp only [prepC, ite_true, List.append_nil, circOp_dag, conjTranspose_conjTranspose,
      Complex.ofReal_one, one_smul, length_circDag, rz_circDag]
    exact ⟨hP, by omega, h3⟩
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [prepC, hne, ite_false, circOp_append, circOp_dag, circOp_cons, circOp_nil,
      Matrix.mul_one, Gate.op, List.length_append, length_circDag, List.length_cons,
      List.length_nil, List.countP_append, rz_circDag, List.countP_cons, List.countP_nil,
      Gate.isRz]
    refine ⟨?_, by omega, by simp [h3]⟩
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = (circOp (prepW (L := L) a o))ᴴ * (gate (.inl o) sx * gate (.inl o) sz *
          (gate (.inl o) sx)ᴴ) * circOp (prepW (L := L) a o) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [x_conj, Matrix.mul_neg, Matrix.neg_mul, hP]
          simp

end Qubit

end ImpurityComplexity
