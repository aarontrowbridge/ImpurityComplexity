import ImpurityComplexity.Dqc1Majorana
import ImpurityComplexity.DriveProp
import ImpurityComplexity.ProductFormula
import ImpurityComplexity.KernelZero
import ImpurityComplexity.QuenchCounter

/-!
# One-clean-qubit circuits for the correlator at infinite temperature

`exists_rotation`: for every Hermitian impurity monomial `P_S ≠ 1` at most two rotations
`(X + Y)/√2` between anticommuting Majorana words of the impurity (Clifford gates on its `m` modes)
take `Z = 1 - 2 n_o` to `P_S`, and so the clean-qubit state `(1 + Z)/d` to `(1 + P_S)/d`
(`prep_state`). `trotter_error`: the first-order product formula with `r` steps is within
`2 (Λ t)²/r` of `e^{-iHt}`, `Λ = ∑_j ‖H_j‖`, if `r ≥ Λ |t|`; for the discrete model the terms are
the impurity, the `m L` hoppings and the `L` bath levels (`terms`), so a run is a product of
at most `4 + r (1 + m L + L)` gates (`circ_gates`). `prop_dqc1_containment` puts these together
with `dqc1_majorana`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix NormedSpace Majorana Exchange DiscreteModel MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix.Norms.L2Operator

/-! ## Rotations between reflections -/

section Rotation

variable {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}

/-- The rotation `(X + Y)/√2`. -/
noncomputable def crot (X Y : Matrix n n ℂ) : Matrix n n ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (X + Y)

lemma inv_sqrt_two_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; norm_num

lemma crot_herm (hX : X.IsHermitian) (hY : Y.IsHermitian) : (crot X Y)ᴴ = crot X Y := by
  rw [crot, conjTranspose_smul, conjTranspose_add, hX.eq, hY.eq, ← Complex.ofReal_inv,
    Complex.star_def, Complex.conj_ofReal]

/-- **A rotation between anticommuting reflections** is a unitary that takes `X` to `Y`. -/
theorem crot_spec (hX : X.IsHermitian) (hY : Y.IsHermitian) (hX2 : X * X = 1) (hY2 : Y * Y = 1)
    (hXY : X * Y = -(Y * X)) :
    (crot X Y)ᴴ * crot X Y = 1 ∧ crot X Y * X * (crot X Y)ᴴ = Y := by
  have hY' : ∀ Z : Matrix n n ℂ, Y * (Y * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hY2, Matrix.one_mul]
  have e1 : (X + Y) * (X + Y) = (2 : ℂ) • 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hX2, hY2, hXY, two_smul]; abel
  have e2 : (X + Y) * X * (X + Y) = (2 : ℂ) • Y := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hX2, Matrix.mul_one, hXY,
      Matrix.mul_neg, hY', Matrix.one_mul]
    rw [two_smul]; abel
  rw [crot_herm hX hY]
  constructor
  · rw [crot, smul_mul_smul_comm, e1, smul_smul, inv_sqrt_two_mul, one_smul]
  · rw [crot, smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, smul_smul, e2, smul_smul,
      inv_sqrt_two_mul, one_smul]

end Rotation

/-! ## Preparing `(1 + P_S)/d` from one clean qubit -/

namespace Majorana.IsMajorana

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {γ : κ → Matrix n n ℂ} (hγ : IsMajorana γ)
include hγ

lemma mul_mono_comm (j : κ) (T : Finset κ) :
    γ j * mono γ T = (-1 : ℂ) ^ (T.card + if j ∈ T then 1 else 0) • (mono γ T * γ j) := by
  have h := hγ.mul_lprod j (ord T) (ord_nodup T)
  simp only [length_ord, mem_ord] at h
  exact h

lemma pair_mul_mono (i j : κ) (T : Finset κ) :
    γ i * γ j * mono γ T =
      (-1 : ℂ) ^ ((if i ∈ T then 1 else 0) + if j ∈ T then 1 else 0) •
        (mono γ T * (γ i * γ j)) := by
  rw [Matrix.mul_assoc, hγ.mul_mono_comm j, mul_smul_comm, ← Matrix.mul_assoc,
    hγ.mul_mono_comm i, smul_mul_assoc, smul_smul, ← pow_add, Matrix.mul_assoc]
  congr 1
  rw [show T.card + (if j ∈ T then 1 else 0) + (T.card + if i ∈ T then 1 else 0) =
    2 * T.card + ((if i ∈ T then 1 else 0) + if j ∈ T then 1 else 0) by ring, pow_add, pow_mul]
  simp

lemma sq_mul (i j : κ) : γ i * (γ i * γ j) = γ j := by
  rw [← Matrix.mul_assoc, hγ.sq, Matrix.one_mul]

lemma anti_pair_left {i j : κ} (h : i ≠ j) : γ i * (γ i * γ j) = -(γ i * γ j * γ i) := by
  rw [hγ.sq_mul, Matrix.mul_assoc, hγ.anti j i h.symm, Matrix.mul_neg, hγ.sq_mul, neg_neg]

lemma anti_pairs {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    γ i * γ k * (γ i * γ j) = -(γ i * γ j * (γ i * γ k)) := by
  have e : ∀ a b : κ, a ≠ i → γ i * γ a * (γ i * γ b) = -(γ a * γ b) := fun a b ha => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ a), hγ.anti a i ha, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (γ i), hγ.sq, Matrix.one_mul]
  rw [e k j hik.symm, e j k hij.symm, hγ.anti k j hjk.symm, neg_neg]

end Majorana.IsMajorana

namespace DiscreteModel

variable {m L : ℕ}

/-- `Z = 1 - 2 n_o` on the impurity spin-orbital `o`. -/
def zop (o : Fin m) : IOp m := diagonal fun S => if o ∈ S then -1 else 1

lemma zop_herm (o : Fin m) : (zop o).IsHermitian := by
  rw [IsHermitian, zop, diagonal_conjTranspose]
  congr 1; ext S; by_cases h : o ∈ S <;> simp [h]

lemma zop_sq (o : Fin m) : zop o * zop o = 1 := by
  rw [zop, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext S; split_ifs <;> simp

/-- `Z = -i γ_{o,0} γ_{o,1}`. -/
lemma zop_eq (o : Fin m) : zop o = (-Complex.I) • (majImp m (o, 0) * majImp m (o, 1)) := by
  have h1 : jw o * jw o = 0 := DiscreteModel.jw_sq o
  have h2 : (jw o)ᴴ * (jw o)ᴴ = 0 := by rw [← conjTranspose_mul, h1, conjTranspose_zero]
  have h3 := jw_car o o
  rw [ite_eq_left rfl] at h3
  have e : (jw o + (jw o)ᴴ) * ((jw o)ᴴ - jw o) = 1 - (2 : ℂ) • ((jw o)ᴴ * jw o) := by
    have : (jw o + (jw o)ᴴ) * ((jw o)ᴴ - jw o) =
        jw o * (jw o)ᴴ - jw o * jw o + (jw o)ᴴ * (jw o)ᴴ - (jw o)ᴴ * jw o := by noncomm_ring
    rw [this, h1, h2, eq_sub_of_add_eq' h3, two_smul]; abel
  rw [majImp, majOf_zero, majOf_one, mul_smul_comm, smul_smul, e, jw_number, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, zop]
  ext S T
  rcases eq_or_ne S T with rfl | h
  · by_cases hS : o ∈ S <;> norm_num [hS]
  · simp [h, Matrix.one_apply_ne h]

/-- Words in the impurity Majorana operators, with a phase `c`, `c⁴ = 1`. -/
def IsWord (X : IOp m) : Prop :=
  ∃ (c : ℂ) (l : List (Fin m × Fin 2)), c ^ 4 = 1 ∧ X = c • lprod (majImp m) l

/-- Rotations `(X + Y)/√2` between two words: Clifford gates on the impurity. -/
def IsRot (g : IOp m) : Prop := ∃ X Y : IOp m, IsWord X ∧ IsWord Y ∧ g = crot X Y

lemma isWord_pair (c : ℂ) (hc : c ^ 4 = 1) (i j : Fin m × Fin 2) :
    IsWord (c • (majImp m i * majImp m j)) :=
  ⟨c, [i, j], hc, by simp [lprod]⟩

lemma isWord_one (i : Fin m × Fin 2) : IsWord (majImp m i) := ⟨1, [i], by simp, by simp [lprod]⟩

lemma isWord_pimp (S : Finset (Fin m × Fin 2)) : IsWord (pimp S) := by
  refine ⟨hph S, ord S, ?_, rfl⟩
  unfold hph; split_ifs <;> simp [pow_succ, Complex.I_mul_I]

lemma zop_isWord (o : Fin m) : IsWord (zop o) := by
  rw [zop_eq]; exact isWord_pair _ (by simp [pow_succ]) _ _

/-- The conjugations by one or two rotations. -/
lemma conj_rot₁ {Z Q : IOp m} (hZ : Z.IsHermitian) (hQ : Q.IsHermitian) (hZ2 : Z * Z = 1)
    (hQ2 : Q * Q = 1) (hZQ : Z * Q = -(Q * Z)) (hw : IsWord Z ∧ IsWord Q) :
    ∃ l : List (IOp m), l.length ≤ 2 ∧ (∀ g ∈ l, IsRot g) ∧ (l.prod)ᴴ * l.prod = 1 ∧
      l.prod * Z * (l.prod)ᴴ = Q := by
  obtain ⟨h1, h2⟩ := crot_spec hZ hQ hZ2 hQ2 hZQ
  refine ⟨[crot Z Q], by simp, ?_, by simpa using h1, by simpa using h2⟩
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact ⟨Z, Q, hw.1, hw.2, rfl⟩

lemma conj_rot₂ {Z M Q : IOp m} (hZ : Z.IsHermitian) (hM : M.IsHermitian) (hQ : Q.IsHermitian)
    (hZ2 : Z * Z = 1) (hM2 : M * M = 1) (hQ2 : Q * Q = 1) (hZM : Z * M = -(M * Z))
    (hMQ : M * Q = -(Q * M)) (hw : IsWord Z ∧ IsWord M ∧ IsWord Q) :
    ∃ l : List (IOp m), l.length ≤ 2 ∧ (∀ g ∈ l, IsRot g) ∧ (l.prod)ᴴ * l.prod = 1 ∧
      l.prod * Z * (l.prod)ᴴ = Q := by
  obtain ⟨a1, a2⟩ := crot_spec hZ hM hZ2 hM2 hZM
  obtain ⟨b1, b2⟩ := crot_spec hM hQ hM2 hQ2 hMQ
  refine ⟨[crot M Q, crot Z M], by simp, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_pair.mp hg with rfl | rfl
    exacts [⟨M, Q, hw.2.1, hw.2.2, rfl⟩, ⟨Z, M, hw.1, hw.2.1, rfl⟩]
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (crot M Q)ᴴ, b1, Matrix.one_mul, a1]
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one, conjTranspose_mul]
    rw [show crot M Q * crot Z M * Z * ((crot Z M)ᴴ * (crot M Q)ᴴ) =
      crot M Q * (crot Z M * Z * (crot Z M)ᴴ) * (crot M Q)ᴴ by simp only [Matrix.mul_assoc],
      a2, b2]

/-- **Clifford preparation.** For every nonempty `S` at most two rotations between Majorana words
    of the impurity give a unitary `V` with `V Z V† = P_S`. -/
theorem exists_rotation (o : Fin m) {T : Finset (Fin m × Fin 2)} (hT : T ≠ ∅) :
    ∃ l : List (IOp m), l.length ≤ 2 ∧ (∀ g ∈ l, IsRot g) ∧ (l.prod)ᴴ * l.prod = 1 ∧
      l.prod * zop o * (l.prod)ᴴ = pimp T := by
  have hγ := majImp_majorana (m := m)
  set γ := majImp m
  set a : Fin m × Fin 2 := (o, 0)
  set b : Fin m × Fin 2 := (o, 1)
  have hab : a ≠ b := by simp [a, b]
  have hQ := pimp_isHermitian T
  have hQ2 := pimp_sq T
  have hZ := zop_herm o
  have hZ2 := zop_sq o
  have hwZ := zop_isWord o
  have hwQ := isWord_pimp T
  have anti : ∀ A : IOp m, A * mono γ T = -(mono γ T * A) → A * pimp T = -(pimp T * A) :=
    fun A h => by rw [pimp, hmono, Matrix.mul_smul, h, smul_neg, smul_mul_assoc]
  have hZa : zop o * γ a = -(γ a * zop o) := by
    have e1 : γ a * γ b * γ a = -(γ a * (γ a * γ b)) := by
      rw [Matrix.mul_assoc, hγ.anti b a hab.symm, Matrix.mul_neg]
    rw [zop_eq, smul_mul_assoc, Matrix.mul_smul, e1, smul_neg]
  by_cases hx : (a ∈ T ↔ b ∈ T)
  · by_cases hodd : Odd (T.card + if a ∈ T then 1 else 0)
    · have hMQ : γ a * pimp T = -(pimp T * γ a) :=
        anti _ (by rw [hγ.mul_mono_comm, hodd.neg_one_pow, neg_one_smul])
      exact conj_rot₂ hZ (hγ.herm a) hQ hZ2 (hγ.sq a) hQ2 hZa hMQ ⟨hwZ, isWord_one a, hwQ⟩
    · obtain ⟨j, hja, hjb, hjT⟩ : ∃ j, j ≠ a ∧ j ≠ b ∧ (j ∈ T ↔ a ∉ T) := by
        by_cases haT : a ∈ T
        · have hbT : b ∈ T := hx.mp haT
          have hcard : Odd T.card := by
            rw [ite_eq_left haT, Nat.odd_add_one, not_not] at hodd
            exact hodd
          have hne : T ≠ Finset.univ := fun h => by
            rw [h, Finset.card_univ] at hcard
            exact (Nat.not_even_iff_odd.mpr hcard) even_card_maj
          obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by
            by_contra hc
            push Not at hc
            exact hne (Finset.eq_univ_of_forall hc)
          exact ⟨j, fun h => hj (h ▸ haT), fun h => hj (h ▸ hbT), by simp [hj, haT]⟩
        · have hbT : b ∉ T := fun h => haT (hx.mpr h)
          obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty hT
          exact ⟨j, fun h => haT (h ▸ hj), fun h => hbT (h ▸ hj), by simp [hj, haT]⟩
      have hM : (Complex.I • (γ a * γ j)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, hγ.herm, hγ.herm,
          hγ.anti j a hja, smul_neg, ← neg_smul, Complex.star_def, Complex.conj_I, neg_neg]
      have hM2 : Complex.I • (γ a * γ j) * (Complex.I • (γ a * γ j)) = 1 := by
        rw [smul_mul_smul_comm, Complex.I_mul_I, Matrix.mul_assoc, ← Matrix.mul_assoc (γ j),
          hγ.anti j a hja, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hγ.sq,
          Matrix.mul_one, hγ.sq, neg_one_smul, neg_neg]
      have hZM : zop o * (Complex.I • (γ a * γ j)) = -(Complex.I • (γ a * γ j) * zop o) := by
        rw [zop_eq, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-Complex.I),
          hγ.anti_pairs hja.symm hab hjb, smul_neg]
      have hk : (-1 : ℂ) ^ ((if a ∈ T then 1 else 0) + if j ∈ T then 1 else 0) = -1 := by
        by_cases haT : a ∈ T
        · have hj : j ∉ T := fun h => hjT.mp h haT
          rw [ite_eq_left haT, ite_eq_right hj]; norm_num
        · have hj : j ∈ T := hjT.mpr haT
          rw [ite_eq_right haT, ite_eq_left hj]; norm_num
      have hMQ : Complex.I • (γ a * γ j) * pimp T = -(pimp T * (Complex.I • (γ a * γ j))) := by
        refine anti _ ?_
        rw [smul_mul_assoc, hγ.pair_mul_mono, hk, neg_one_smul, smul_neg, Matrix.mul_smul]
      exact conj_rot₂ hZ hM hQ hZ2 hM2 hQ2 hZM hMQ
        ⟨hwZ, isWord_pair _ (by simp [pow_succ]) a j, hwQ⟩
  · have hZQ : zop o * pimp T = -(pimp T * zop o) := by
      refine anti _ ?_
      have hZT : zop o * mono γ T =
          (-1 : ℂ) ^ ((if a ∈ T then 1 else 0) + if b ∈ T then 1 else 0) • (mono γ T * zop o) := by
        rw [zop_eq, smul_mul_assoc, hγ.pair_mul_mono, smul_comm, Matrix.mul_smul]
      rw [hZT]
      by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;> simp_all
    exact conj_rot₁ hZ hQ hZ2 hQ2 hZQ ⟨hwZ, hwQ⟩

/-- The projector `|0⟩⟨0|` on the spin-orbital `o`, on the Fock space. -/
noncomputable def pzero (o : Fin m) : Op m L := (2⁻¹ : ℂ) • (1 + imp (zop o))

/-- One clean qubit: `|0⟩⟨0|` on `o`, the other modes maximally mixed. -/
noncomputable def rhoOne (o : Fin m) : Op m L :=
  (Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp (zop o))

lemma pzero_eq (o : Fin m) :
    (pzero o : Op m L) = imp (diagonal fun S => if o ∈ S then 0 else 1) := by
  have h : (2⁻¹ : ℂ) • (1 + zop o) = diagonal fun S => if o ∈ S then 0 else 1 := by
    rw [zop, ← diagonal_one, diagonal_add, ← diagonal_smul]
    congr 1; ext S; by_cases hS : o ∈ S <;> norm_num [hS]
  rw [pzero, ← h, imp_smul, imp, imp, add_kronecker, one_kronecker_one]

lemma rhoOne_eq (o : Fin m) :
    (rhoOne o : Op m L) = (2 * (Fintype.card (Occ m L) : ℂ)⁻¹) • pzero o := by
  rw [rhoOne, pzero, smul_smul]
  congr 1
  ring

/-- **The prepared state.** If `V Z V† = Q` then `V (1 + Z)/d V† = (1 + Q)/d`, and likewise for the
    projector: the run starts in `(1 + Q)/d` and measuring `Q` is measuring the clean qubit
    after `V†`. -/
theorem prep_state {V Q : IOp m} (hV : Vᴴ * V = 1) (o : Fin m) (hVZ : V * zop o * Vᴴ = Q) (c : ℂ) :
    imp V * (c • (1 + imp (zop o))) * (imp V)ᴴ = c • (1 + (imp Q : Op m L)) := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  rw [imp_conj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    ← imp_mul, ← imp_mul, ← imp_mul, hV', hVZ, imp_one']

/-- **One run.** With `V_r Z V_r† = P_r`, `V_s Z V_s† = P_s`, the probability of `P_r = 1` at time
    `t` in `(1 + P_s)/d` is the probability that the clean qubit is found in `|0⟩` after the circuit
    `C = V_r† U V_s` acts on `ρ_DQC1`. -/
theorem run_eq {U : Op m L} {Vr Vs P Q : IOp m} (o : Fin m) (hr : Vrᴴ * Vr = 1)
    (hs : Vsᴴ * Vs = 1) (hrZ : Vr * zop o * Vrᴴ = P) (hsZ : Vs * zop o * Vsᴴ = Q) :
    (Uᴴ * ((2⁻¹ : ℂ) • (1 + imp P)) * U * ((Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp Q))).trace =
      (pzero o * ((imp Vr)ᴴ * U * imp Vs) * rhoOne o *
        ((imp Vr)ᴴ * U * imp Vs)ᴴ).trace := by
  rw [← prep_state hr o hrZ, ← prep_state hs o hsZ, ← pzero, ← rhoOne]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (imp Vr)]
  simp only [Matrix.mul_assoc]

end DiscreteModel

/-! ## The product formula -/

section Trotter

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

lemma norm_exp_sub_sum_le (R : ℕ) (x : A) :
    ‖exp x - ∑ k ∈ Finset.range R, ((k.factorial : ℂ))⁻¹ • x ^ k‖ ≤
      Real.exp ‖x‖ - ∑ k ∈ Finset.range R, ‖x‖ ^ k / k.factorial := by
  have h1 := (hasSum_nat_add_iff' R).mpr (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  have h0 : HasSum (fun k => ‖x‖ ^ k / k.factorial) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖x‖
  have h2 := (hasSum_nat_add_iff' R).mpr h0
  refine h1.norm_le_of_bounded h2 fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  gcongr
  exact norm_pow_le _ _

lemma norm_exp_sub_one_le (x : A) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  simpa using norm_exp_sub_sum_le 1 x

lemma norm_exp_sub_one_sub_le (x : A) : ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h := norm_exp_sub_sum_le 2 x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one, zero_add, div_one, Nat.succ_eq_add_one, mul_one] at h
  rwa [sub_sub, sub_sub]

lemma norm_list_sum_le (xs : List A) : ‖xs.sum‖ ≤ (xs.map norm).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

lemma exp_sub_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have h1 : Real.exp a * (1 + (b - a)) ≤ Real.exp b := by
    rw [show Real.exp b = Real.exp a * Real.exp (b - a) by rw [← Real.exp_add]; ring_nf]
    gcongr
    linarith [Real.add_one_le_exp (b - a)]
  have h2 : 1 ≤ Real.exp a := Real.one_le_exp ha
  nlinarith

/-- Products of exponentials, to second order. -/
lemma prod_exp_le : ∀ xs : List A,
    ‖(xs.map exp).prod‖ ≤ Real.exp (xs.map norm).sum ∧
      ‖(xs.map exp).prod - 1‖ ≤ Real.exp (xs.map norm).sum - 1 ∧
      ‖(xs.map exp).prod - 1 - xs.sum‖ ≤
        Real.exp (xs.map norm).sum - 1 - (xs.map norm).sum
  | [] => by simp
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := prod_exp_le xs
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e1 := ModeWords.norm_exp_le' x
    have e2 := norm_exp_sub_one_le x
    have e3 := norm_exp_sub_one_sub_le x
    have ha : 0 ≤ Real.exp ‖x‖ - 1 := by linarith [Real.add_one_le_exp ‖x‖, norm_nonneg x]
    have ha' : 0 ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
    have hs : 0 ≤ Real.exp (xs.map norm).sum - 1 := (norm_nonneg _).trans h2
    rw [Real.exp_add]
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul e1 h1 (norm_nonneg _) (Real.exp_pos _).le), ?_, ?_⟩
    · rw [show exp x * (xs.map exp).prod - 1 =
          (exp x - 1) * (xs.map exp).prod + ((xs.map exp).prod - 1) by noncomm_ring]
      calc _ ≤ ‖exp x - 1‖ * ‖(xs.map exp).prod‖ + ‖(xs.map exp).prod - 1‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ (Real.exp ‖x‖ - 1) * Real.exp (xs.map norm).sum +
            (Real.exp (xs.map norm).sum - 1) := by gcongr
        _ = _ := by ring
    · rw [show exp x * (xs.map exp).prod - 1 - (x + xs.sum) =
          (exp x - 1 - x) * (xs.map exp).prod + x * ((xs.map exp).prod - 1) +
            ((xs.map exp).prod - 1 - xs.sum) by noncomm_ring]
      calc _ ≤ ‖exp x - 1 - x‖ * ‖(xs.map exp).prod‖ + ‖x‖ * ‖(xs.map exp).prod - 1‖ +
            ‖(xs.map exp).prod - 1 - xs.sum‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)
        _ ≤ (Real.exp ‖x‖ - 1 - ‖x‖) * Real.exp (xs.map norm).sum +
            ‖x‖ * (Real.exp (xs.map norm).sum - 1) +
            (Real.exp (xs.map norm).sum - 1 - (xs.map norm).sum) := by gcongr
        _ = _ := by ring

/-- **One step of the product formula.** `‖∏ e^{x_j} - e^{∑ x_j}‖ ≤ 2 (e^s - 1 - s)`,
    `s = ∑ ‖x_j‖`. -/
theorem norm_prod_exp_sub_exp_le (xs : List A) :
    ‖(xs.map exp).prod - exp xs.sum‖ ≤
      2 * (Real.exp (xs.map norm).sum - 1 - (xs.map norm).sum) := by
  have h1 := (prod_exp_le xs).2.2
  have h2 := (norm_exp_sub_one_sub_le xs.sum).trans
    (exp_sub_one_sub_mono (norm_nonneg _) (norm_list_sum_le xs))
  rw [show (xs.map exp).prod - exp xs.sum =
    ((xs.map exp).prod - 1 - xs.sum) - (exp xs.sum - 1 - xs.sum) by abel]
  exact (norm_sub_le _ _).trans (by linarith)

lemma exp_natCast_smul (y : A) : ∀ r : ℕ, exp ((r : ℂ) • y) = exp y ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Nat.cast_succ, add_smul, one_smul, exp_add_commute ((Commute.refl y).smul_left _),
      exp_natCast_smul y r, pow_succ]

end Trotter

section TrotterMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step `∏_j e^{-i τ H_j}` of the first-order product formula. -/
noncomputable def trotterStep (l : List (Matrix n n ℂ)) (τ : ℝ) : Matrix n n ℂ :=
  (l.map fun K => stepE K τ).prod

/-- `r` steps of length `t/r`. -/
noncomputable def trotter (l : List (Matrix n n ℂ)) (t : ℝ) (r : ℕ) : Matrix n n ℂ :=
  trotterStep l (t / r) ^ r

lemma stepE_unitary {K : Matrix n n ℂ} (hK : K.IsHermitian) (τ : ℝ) :
    (stepE K τ)ᴴ * stepE K τ = 1 := by
  rw [stepE, ← Matrix.exp_conjTranspose, conjTranspose_smul, hK.eq]
  have : star (-(Complex.I * τ)) = Complex.I * τ := by simp
  rw [this, neg_smul]
  exact exp_mul_exp_neg _

lemma unitary_mul {U V : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hV]

lemma trotterStep_unitary {l : List (Matrix n n ℂ)} (hl : ∀ K ∈ l, K.IsHermitian) (τ : ℝ) :
    (trotterStep l τ)ᴴ * trotterStep l τ = 1 := by
  induction l with
  | nil => simp [trotterStep]
  | cons K l ih =>
    rw [trotterStep, List.map_cons, List.prod_cons]
    exact unitary_mul (stepE_unitary (hl K List.mem_cons_self) τ)
      (ih fun K' hK' => hl K' (List.mem_cons_of_mem _ hK'))

lemma unitary_pow {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ∀ r : ℕ, (U ^ r)ᴴ * U ^ r = 1
  | 0 => by simp
  | r + 1 => by rw [pow_succ]; exact unitary_mul (unitary_pow hU r) hU

lemma trotter_unitary {l : List (Matrix n n ℂ)} (hl : ∀ K ∈ l, K.IsHermitian) (t : ℝ) (r : ℕ) :
    (trotter l t r)ᴴ * trotter l t r = 1 :=
  unitary_pow (trotterStep_unitary hl _) r

lemma isHermitian_list_sum {l : List (Matrix n n ℂ)} (hl : ∀ K ∈ l, K.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil => exact isHermitian_zero
  | cons K l ih =>
    rw [List.sum_cons]
    exact (hl K List.mem_cons_self).add (ih fun K' hK' => hl K' (List.mem_cons_of_mem _ hK'))

/-- **Error of the first-order product formula.** For Hermitian `H_j` with `Λ = ∑_j ‖H_j‖` and
    `r ≥ Λ |t|` steps, `‖(∏_j e^{-i H_j t/r})^r - e^{-i H t}‖ ≤ 2 (Λ t)²/r`. -/
theorem trotter_error [Nonempty n] {l : List (Matrix n n ℂ)} (hl : ∀ K ∈ l, K.IsHermitian)
    (t : ℝ) {r : ℕ} (hr0 : r ≠ 0) (hr : (l.map norm).sum * |t| ≤ r) :
    ‖trotter l t r - stepE l.sum t‖ ≤ 2 * ((l.map norm).sum * t) ^ 2 / r := by
  set Λ := (l.map norm).sum
  have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  set τ : ℝ := t / r
  set c : ℂ := -(Complex.I * τ)
  have hc : ‖c‖ = |τ| := by simp [c]
  have hstep : trotterStep l τ = ((l.map fun K => c • K).map exp).prod := by
    rw [trotterStep, List.map_map]; rfl
  have hsum : (l.map fun K => c • K).sum = c • l.sum := (List.smul_sum).symm
  have hnorm : ((l.map fun K => c • K).map norm).sum = |τ| * Λ := by
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun K _ => ?_
    simp [norm_smul, hc]
  have hs0 : 0 ≤ |τ| * Λ := mul_nonneg (abs_nonneg _) (List.sum_nonneg (by simp))
  have hs1 : |τ| * Λ ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_mul_eq_mul_div, div_le_one hrpos, mul_comm]; exact hr
  have h1 : ‖trotterStep l τ - stepE l.sum τ‖ ≤ 2 * (|τ| * Λ) ^ 2 := by
    have h := norm_prod_exp_sub_exp_le (l.map fun K => c • K)
    rw [← hstep, hsum, hnorm] at h
    refine h.trans ?_
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := |τ| * Λ) (by rwa [abs_of_nonneg hs0])
    linarith [le_abs_self (Real.exp (|τ| * Λ) - 1 - |τ| * Λ)]
  have hpow : stepE l.sum t = stepE l.sum τ ^ r := by
    rw [stepE, stepE, ← exp_natCast_smul, smul_smul]
    congr 2
    simp only [τ]; push_cast; field_simp
  have hU : ‖trotterStep l τ‖ ≤ 1 := norm_le_of_star_mul (trotterStep_unitary hl τ)
  have hE : ‖stepE l.sum τ‖ ≤ 1 := norm_stepE (isHermitian_list_sum hl) τ
  rw [trotter, hpow]
  refine (norm_pow_sub_pow_le hU hE r).trans ?_
  rw [one_pow, mul_one]
  calc (r : ℝ) * ‖trotterStep l τ - stepE l.sum τ‖ ≤ r * (2 * (|τ| * Λ) ^ 2) := by gcongr
    _ = _ := by
      simp only [τ]
      rw [abs_div, Nat.abs_cast, mul_pow, mul_pow, div_pow, sq_abs]
      field_simp

end TrotterMatrix

/-! ## The terms of the discrete model -/

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)

/-- Labels of the terms of the Hamiltonian: the impurity, the hoppings `(α, p)`, the bath levels. -/
abbrev Term (m L : ℕ) := Unit ⊕ (Fin m × Fin L) ⊕ Fin L

/-- The terms: `H_imp`, `d_α† V_αp c_p + h.c.` and `ε_p c_p† c_p`. -/
noncomputable def term : Term m L → Op m L
  | .inl _ => imp D.Himp
  | .inr (.inl (α, p)) => (d α)ᴴ * (D.V α p • D.c p) + (D.V α p • D.c p)ᴴ * d α
  | .inr (.inr p) => (D.ε p : ℂ) • ((D.c p)ᴴ * D.c p)

/-- The terms in a fixed order. -/
noncomputable def terms : List (Op m L) := (Finset.univ : Finset (Term m L)).toList.map D.term

/-- `Λ = ‖H_imp‖ + 2 ∑_{α p} |V_αp| + ∑_p |ε_p|`. -/
noncomputable def lam : ℝ := ‖D.Himp‖ + 2 * ∑ α, ∑ p, ‖D.V α p‖ + ∑ p, |D.ε p|

lemma sum_terms : D.terms.sum = D.Ham := by
  have hhyb : D.Hhyb = ∑ α, ∑ p, D.term (.inr (.inl (α, p))) := by
    rw [Hhyb]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [term]
    rw [B, Matrix.mul_sum, conjTranspose_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [terms, Finset.sum_map_toList, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Ham, hhyb, Hbath, add_assoc]
  rfl

lemma length_terms : D.terms.length = 1 + m * L + L := by
  rw [terms, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

lemma term_herm (hH : D.Himp.IsHermitian) : ∀ x : Term m L, (D.term x).IsHermitian
  | .inl _ => by rw [term, IsHermitian, imp_conj, hH.eq]
  | .inr (.inl (α, p)) => by
    rw [term, IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  | .inr (.inr p) => by
    rw [term, IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp

lemma terms_herm (hH : D.Himp.IsHermitian) : ∀ K ∈ D.terms, K.IsHermitian := by
  intro K hK
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hK
  exact D.term_herm hH x

lemma norm_d_le (α : Fin m) : ‖(d α : Op m L)‖ ≤ 1 := (norm_imp_le _).trans (norm_jw_le α)

lemma norm_c_le (p : Fin L) : ‖D.c p‖ ≤ 1 := by
  refine Quench.norm_kron_le (norm_le_of_star_mul (by rw [parity_conj, parity_sq])) ?_
  unfold c₀
  split_ifs
  · exact norm_jw_le p
  · rw [Matrix.l2_opNorm_conjTranspose]; exact norm_jw_le p

lemma norm_term_le : ∀ x : Term m L, ‖D.term x‖ ≤
    match x with
    | .inl _ => ‖D.Himp‖
    | .inr (.inl (α, p)) => 2 * ‖D.V α p‖
    | .inr (.inr p) => |D.ε p|
  | .inl _ => norm_imp_le _
  | .inr (.inl (α, p)) => by
    have hd := norm_d_le (L := L) α
    have hc := D.norm_c_le p
    have hd' : ‖(d α : Op m L)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hd
    have hVc : ‖D.V α p • D.c p‖ ≤ ‖D.V α p‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) hc
    have hVc' : ‖(D.V α p • D.c p)ᴴ‖ ≤ ‖D.V α p‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hVc
    calc ‖D.term (.inr (.inl (α, p)))‖ ≤ ‖(d α : Op m L)ᴴ‖ * ‖D.V α p • D.c p‖ +
          ‖(D.V α p • D.c p)ᴴ‖ * ‖(d α : Op m L)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * ‖D.V α p‖ + ‖D.V α p‖ * 1 := by gcongr
      _ = 2 * ‖D.V α p‖ := by ring
  | .inr (.inr p) => by
    have hc := D.norm_c_le p
    have hcc : ‖(D.c p)ᴴ * D.c p‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self]; nlinarith [norm_nonneg (D.c p)]
    show ‖(D.ε p : ℂ) • ((D.c p)ᴴ * D.c p)‖ ≤ |D.ε p|
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hcc

/-- **The terms have total norm at most `Λ`.** -/
lemma norm_terms_le : (D.terms.map norm).sum ≤ D.lam := by
  rw [terms, List.map_map, Finset.sum_map_toList]
  refine (Finset.sum_le_sum fun x _ => D.norm_term_le x).trans_eq ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton, lam, Finset.mul_sum, add_assoc]
  simp only [Finset.mul_sum]

end DiscreteModel

/-! ## The containment -/

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_trace_div_le [Nonempty n] (M : Matrix n n ℂ) : ‖M.trace / Fintype.card n‖ ≤ ‖M‖ := by
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd, trace]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_apply_le_l2_opNorm M i i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma norm_heis_sub_le {U V A : Matrix n n ℂ} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖Uᴴ * A * U - Vᴴ * A * V‖ ≤ 2 * ‖U - V‖ * ‖A‖ := by
  rw [show Uᴴ * A * U - Vᴴ * A * V = (U - V)ᴴ * A * U + Vᴴ * A * (U - V) by
    rw [conjTranspose_sub]; noncomm_ring]
  have h1 : ‖(U - V)ᴴ * A * U‖ ≤ ‖U - V‖ * ‖A‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [← mul_one (‖U - V‖ * ‖A‖)]
    refine mul_le_mul ((norm_mul_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])) hU
      (norm_nonneg _) (by positivity)
  have h2 : ‖Vᴴ * A * (U - V)‖ ≤ ‖U - V‖ * ‖A‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm ‖U - V‖]
    refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) hV
  linarith [norm_add_le ((U - V)ᴴ * A * U) (Vᴴ * A * (U - V))]

end Norms

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)

lemma ham_herm (hH : D.Himp.IsHermitian) : D.Ham.IsHermitian := by
  rw [← D.sum_terms]; exact isHermitian_list_sum (D.terms_herm hH)

/-- The rotations that prepare `(1 + P_S)/d` (`exists_rotation`). -/
noncomputable def prep (o : Fin m) (S : Sub m) : List (IOp m) :=
  Classical.choose (exists_rotation o S.2)

lemma prep_spec (o : Fin m) (S : Sub m) :
    (prep o S).length ≤ 2 ∧ (∀ g ∈ prep o S, IsRot g) ∧
      ((prep o S).prod)ᴴ * (prep o S).prod = 1 ∧
      (prep o S).prod * zop o * ((prep o S).prod)ᴴ = pimp S.1 :=
  Classical.choose_spec (exists_rotation o S.2)

/-- The circuit of the run for `k = (r, s)`: `V_r† U V_s` with `U` the product formula with `r`
    steps. -/
noncomputable def circ (o : Fin m) (t : ℝ) (r : ℕ) (k : Sub m × Sub m) : Op m L :=
  (imp (prep o k.1).prod)ᴴ * trotter D.terms t r * imp (prep o k.2).prod

lemma isWord_conj {X : IOp m} (h : IsWord X) : IsWord Xᴴ := by
  obtain ⟨c, l, hc, rfl⟩ := h
  refine ⟨star c, l.reverse, by rw [← star_pow, hc, star_one], ?_⟩
  rw [conjTranspose_smul, majImp_majorana.conjTranspose_lprod]

lemma isRot_conj {G : IOp m} (h : IsRot G) : IsRot Gᴴ := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := h
  refine ⟨Xᴴ, Yᴴ, isWord_conj hX, isWord_conj hY, ?_⟩
  rw [crot, crot, conjTranspose_smul, conjTranspose_add, ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]

lemma imp_list_prod (l : List (IOp m)) : (imp l.prod : Op m L) = (l.map imp).prod := by
  induction l with
  | nil => exact imp_one'
  | cons G l ih => rw [List.prod_cons, imp_mul, ih, List.map_cons, List.prod_cons]

lemma trotter_eq_prod {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ)) (t : ℝ)
    (r : ℕ) : trotter l t r = (List.replicate r (l.map fun K => stepE K (t / r))).flatten.prod := by
  rw [trotter, trotterStep, List.prod_flatten, List.map_replicate, List.prod_replicate]

/-- **The gates of one run:** at most two Clifford rotations of the impurity, `r (1 + m L + L)`
    exponentials `e^{-i H_j t/r}` of single terms, and at most two more rotations. -/
theorem circ_gates (o : Fin m) (t : ℝ) (r : ℕ) (k : Sub m × Sub m) :
    ∃ gs : List (Op m L), gs.length ≤ 4 + r * (1 + m * L + L) ∧ D.circ o t r k = gs.prod ∧
      ∀ g ∈ gs, (∃ G : IOp m, IsRot G ∧ g = imp G) ∨
        ∃ x : Term m L, g = stepE (D.term x) (t / r) := by
  obtain ⟨h1, h2, -, -⟩ := prep_spec o k.1
  obtain ⟨h3, h4, -, -⟩ := prep_spec o k.2
  refine ⟨((prep o k.1).map conjTranspose).reverse.map imp ++
    (List.replicate r (D.terms.map fun K => stepE K (t / r))).flatten ++
      (prep o k.2).map imp, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_reverse, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul, length_terms]
    omega
  · rw [circ, imp_conj, conjTranspose_list_prod, imp_list_prod, imp_list_prod, trotter_eq_prod,
      List.prod_append, List.prod_append]
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_flatten,
      List.mem_replicate] at hg
    rcases hg with (⟨G, ⟨G', hG', rfl⟩, rfl⟩ | ⟨l, ⟨-, rfl⟩, hl⟩) | ⟨G, hG, rfl⟩
    · exact Or.inl ⟨G'ᴴ, isRot_conj (h2 G' hG'), rfl⟩
    · obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hl
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hK
      exact Or.inr ⟨x, rfl⟩
    · exact Or.inl ⟨G, h4 G hG, rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The clean-qubit estimate with Trotter error.** -/
theorem dqc1_trotter (hH : D.Himp.IsHermitian) (o : Fin m) (X Y : IOp m) (t : ℝ) {r : ℕ}
    (hr0 : r ≠ 0) (hr : D.lam * |t| ≤ r) {Xs : Sub m × Sub m → ℕ → Ω → ℝ}
    (hind : ∀ k, iIndepFun (Xs k) μ) (hm : ∀ k i, Measurable (Xs k i))
    (hb : ∀ k i, ∀ᵐ ω ∂μ, Xs k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ k i, μ[Xs k i] = (pzero o * D.circ o t r k * rhoOne o * (D.circ o t r k)ᴴ).trace.re)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ}
    (hn : 2 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖aimp ∅ X * aimp ∅ Y + ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (Xs k) n ω - 1 : ℝ) : ℂ) -
          ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace / Fintype.card (Occ m L)‖ <
        δ + 4 * ‖X‖ * ‖Y‖ * (D.lam * t) ^ 2 / r} := by
  set U := trotter D.terms t r
  set E := stepE D.Ham t
  have hU : Uᴴ * U = 1 := trotter_unitary (D.terms_herm hH) t r
  have hp' : ∀ k i, μ[Xs k i] = (Uᴴ * ((2⁻¹ : ℂ) • (1 + imp (pimp k.1.1))) * U *
      ((Fintype.card (Occ m L) : ℂ)⁻¹ • (1 + imp (pimp k.2.1)))).trace.re := fun k i => by
    rw [hp, circ, ← run_eq o (prep_spec o k.1).2.2.1 (prep_spec o k.2).2.2.1
      (prep_spec o k.1).2.2.2 (prep_spec o k.2).2.2.2]
  have h := dqc1_majorana hU X Y hind hm hb hp' hδ hη hn
  have hΛ0 : 0 ≤ (D.terms.map norm).sum := List.sum_nonneg (by simp)
  have hT : ‖U - E‖ ≤ 2 * (D.lam * t) ^ 2 / r := by
    have h1 := trotter_error (D.terms_herm hH) t hr0
      ((mul_le_mul_of_nonneg_right D.norm_terms_le (abs_nonneg t)).trans hr)
    rw [D.sum_terms] at h1
    refine h1.trans ?_
    rw [mul_pow, mul_pow]
    gcongr
    exact D.norm_terms_le
  have hE : ‖E‖ ≤ 1 := norm_stepE (D.ham_herm hH) t
  have hC : ‖(Uᴴ * imp X * U * imp Y).trace / (Fintype.card (Occ m L) : ℂ) -
      (Eᴴ * imp X * E * imp Y).trace / (Fintype.card (Occ m L) : ℂ)‖ ≤
        4 * ‖X‖ * ‖Y‖ * (D.lam * t) ^ 2 / r := by
    rw [← sub_div, ← trace_sub, ← Matrix.sub_mul]
    refine (norm_trace_div_le _).trans ((norm_mul_le _ _).trans ?_)
    have h1 := norm_heis_sub_le (A := (imp X : Op m L)) (norm_le_of_star_mul hU) hE
    have hX := norm_imp_le (L := L) X
    have hY := norm_imp_le (L := L) Y
    calc _ ≤ 2 * (2 * (D.lam * t) ^ 2 / r) * ‖X‖ * ‖Y‖ := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  refine h.trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add_of_lt_of_le hω hC)

/-- **Proposition 4 (`DQC1` containment).** Let `H_imp` be Hermitian, `o` an impurity
    spin-orbital, `A = X ⊗ 1`, `B = Y ⊗ 1`, and `Λ = ‖H_imp‖ + 2 ∑ |V_αp| + ∑ |ε_p|`. Take
    `r ≥ Λ |t|` Trotter steps with `8 ‖X‖ ‖Y‖ (Λ t)² ≤ δ r`. For each of the `K ≤ 16^m` pairs `k`
    of nonempty sets of impurity Majorana operators, run
    `n ≥ 8 (4^m ‖X‖ ‖Y‖)² log (2·16^m/η)/δ²` times the circuit `circ k`: start from one clean
    qubit `ρ_DQC1`, apply at most two Clifford rotations on the impurity, `r (1 + m L + L)`
    exponentials of single terms and at most two more rotations (`circ_gates`), and record whether
    the clean qubit is in `|0⟩`. Then `a_∅ b_∅ + ∑_k a_r b_s (2 X̄_k - 1)` is within `δ` of
    `C_AB(t) = 2^{-N} Tr (e^{iHt} A e^{-iHt} B)` with probability at least `1 - η`. -/
theorem prop_dqc1_containment (hH : D.Himp.IsHermitian) (o : Fin m) (X Y : IOp m) (t : ℝ)
    {r : ℕ} (hr0 : r ≠ 0) (hr : D.lam * |t| ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hrδ : 8 * ‖X‖ * ‖Y‖ * (D.lam * t) ^ 2 ≤ δ * r) {Xs : Sub m × Sub m → ℕ → Ω → ℝ}
    (hind : ∀ k, iIndepFun (Xs k) μ) (hm : ∀ k i, Measurable (Xs k i))
    (hb : ∀ k i, ∀ᵐ ω ∂μ, Xs k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ k i, μ[Xs k i] = (pzero o * D.circ o t r k * rhoOne o * (D.circ o t r k)ᴴ).trace.re)
    {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : 8 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / δ ^ 2 ≤ n) :
    1 - η ≤ μ.real {ω | ‖aimp ∅ X * aimp ∅ Y + ∑ k : Sub m × Sub m, aimp k.1.1 X * aimp k.2.1 Y *
        ((2 * sampleMean (Xs k) n ω - 1 : ℝ) : ℂ) -
          ((stepE D.Ham t)ᴴ * imp X * stepE D.Ham t * imp Y).trace /
            Fintype.card (Occ m L)‖ < δ} := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hn' : 2 * (4 ^ m * ‖X‖ * ‖Y‖) ^ 2 * Real.log (2 * 16 ^ m / η) / (δ / 2) ^ 2 ≤ n := by
    refine le_trans (le_of_eq ?_) hn
    field_simp
    ring
  have h := D.dqc1_trotter hH o X Y t hr0 hr hind hm hb hp (half_pos hδ) hη hn'
  refine h.trans (measureReal_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans_le ?_
  have : 4 * ‖X‖ * ‖Y‖ * (D.lam * t) ^ 2 / r ≤ δ / 2 := by
    rw [div_le_iff₀ hrpos]; linarith
  linarith

end DiscreteModel

end ImpurityComplexity
