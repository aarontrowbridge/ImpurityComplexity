import ImpurityComplexity.GroundIso

/-!
# The swap step

`swapStep` couples the ancilla mode `a` to the orbital `e a` of the bath by `C_a† b_a + b_a† C_a` for
a time `π/2`. This turns `C_a†` into `-i b_a†`, so the ancilla quanta move into the orbitals and each
of them gives a factor `-i` (`swap_ket`). `swap_state` is the statement for density matrices,
`swap_few` the one for the dynamics with fewer than `K` quanta in the bath: the total number of
quanta is conserved, so the truncation has no effect.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {m L M n₀ : ℕ}

namespace Swap

lemma bmode_H (v : EuclideanSpace ℂ (Fin L)) : (bmode v)ᴴ = ∑ p, v p • (jw p)ᴴ := by
  simp [bmode, conjTranspose_sum]

lemma bmode_car (v w : EuclideanSpace ℂ (Fin L)) :
    bmode v * (bmode w)ᴴ + (bmode w)ᴴ * bmode v = ⟪v, w⟫_ℂ • 1 := by
  rw [bmode_H, bmode]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun x y => (conj (v x) * w y) • ((jw y)ᴴ * jw x)), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have h : ∀ p q : Fin L, (w p * conj (v q)) • (jw q * (jw p)ᴴ) +
      (conj (v q) * w p) • ((jw p)ᴴ * jw q) = if p = q then (w p * conj (v q)) • 1 else 0 := by
    intro p q
    rw [mul_comm (conj (v q)), ← smul_add, add_comm, jw_car]
    split_ifs <;> simp
  rw [PiLp.inner_apply, Finset.sum_smul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun q _ => h q p]
  simp

lemma bmode_anti (v w : EuclideanSpace ℂ (Fin L)) : bmode v * bmode w = -(bmode w * bmode v) := by
  simp only [bmode, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [jw_anticomm q p, smul_neg, smul_neg, smul_comm, neg_neg]

end Swap

open Swap

/-! ## The orbitals of `OrbIso` -/

section orbitals
variable {e : Fin M → EuclideanSpace ℂ (Fin L)} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}

/-- One ancilla quantum goes to the orbital `e a`. -/
lemma OrbIso.single (hΦ : OrbIso e Φ) (a : Fin M) (p : Fin L) : Φ {p} {a} = e a p := by
  have h1 : bmode (EuclideanSpace.single p (1 : ℂ)) = jw p := by
    rw [bmode, Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]; simp
  have h : (jw p * Φ) ∅ {a} = (Φ * ∑ b, ⟪EuclideanSpace.single p (1 : ℂ), e b⟫_ℂ • jw b) ∅ {a} := by
    rw [← h1, hΦ.ann]
  have h2 : ∀ S, S ≠ ∅ → Φ ∅ S = 0 := fun S hS => by
    by_contra h0
    exact hS (Finset.card_eq_zero.mp (hΦ.card _ _ h0).symm)
  have h3 : ∀ b : Fin M, jw b ∅ {a} = if b = a then (1 : ℂ) else 0 := fun b => by
    simp [jw, sgn, eq_comm]
  rw [Matrix.mul_apply, Finset.sum_eq_single {p} (fun S _ hS => by simp [jw, hS]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single ∅ (fun S _ hS => by rw [h2 S hS, zero_mul])
    (by simp), hΦ.vac] at h
  simpa [jw, sgn, Matrix.sum_apply, h3, EuclideanSpace.inner_single_left] using h

/-- The orbitals are orthonormal. -/
lemma OrbIso.orthonormal (hΦ : OrbIso e Φ) (a b : Fin M) : ⟪e a, e b⟫_ℂ = if a = b then 1 else 0 := by
  have h := congrFun (congrFun hΦ.iso {a}) {b}
  have h1 : ∑ p, star (Φ {p} {a}) * Φ {p} {b} = ∑ S, star (Φ S {a}) * Φ S {b} := by
    refine Finset.sum_of_injOn (fun p => {p}) (fun p _ q _ h => by simpa using h) (by simp) ?_
      fun _ _ => rfl
    intro S _ hS
    have : Φ S {b} = 0 := by
      by_contra h0
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (hΦ.card _ _ h0)
      exact hS ⟨p, by simp⟩
    rw [this, mul_zero]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [conjTranspose_apply] at h
  rw [← h1] at h
  simp only [hΦ.single, Finset.singleton_inj] at h
  rw [← h, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]

/-- `Φ` also intertwines the creators. -/
lemma OrbIso.create (hΦ : OrbIso e Φ) (a : Fin M) : (bmode (e a))ᴴ * Φ = Φ * (jw a)ᴴ := by
  have h1 : bmode (e a) * Φ = Φ * jw a := by
    rw [hΦ.ann]; congr 1; simp [hΦ.orthonormal]
  have h2 : Φᴴ * (bmode (e a))ᴴ = (jw a)ᴴ * Φᴴ := by
    rw [← conjTranspose_mul, h1, conjTranspose_mul]
  have h3 : bmode (e a) * (bmode (e a))ᴴ = 1 - (bmode (e a))ᴴ * bmode (e a) := by
    refine eq_sub_of_add_eq ?_
    rw [bmode_car, hΦ.orthonormal]; simp
  have h4 : jw a * (jw a)ᴴ = 1 - (jw a)ᴴ * jw a := by
    refine eq_sub_of_add_eq' ?_
    rw [jw_car]; simp
  rw [← sub_eq_zero, ← conjTranspose_mul_self_eq_zero]
  have e1 : (bmode (e a) * Φ)ᴴ * (bmode (e a) * Φ) = (jw a)ᴴ * jw a := by
    rw [h1, conjTranspose_mul]
    calc _ = (jw a)ᴴ * (Φᴴ * Φ) * jw a := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΦ.iso, Matrix.mul_one]
  have e2 : Φᴴ * bmode (e a) * (bmode (e a))ᴴ * Φ = 1 - (jw a)ᴴ * jw a := by
    rw [Matrix.mul_assoc Φᴴ, h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hΦ.iso, ← e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e3 : Φᴴ * bmode (e a) * (Φ * (jw a)ᴴ) = 1 - (jw a)ᴴ * jw a := by
    rw [← h4]
    calc _ = Φᴴ * (bmode (e a) * Φ) * (jw a)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (Φᴴ * Φ) * (jw a * (jw a)ᴴ) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΦ.iso, Matrix.one_mul]
  have e4 : jw a * Φᴴ * ((bmode (e a))ᴴ * Φ) = 1 - (jw a)ᴴ * jw a := by
    rw [← h4]
    calc _ = jw a * (Φᴴ * (bmode (e a))ᴴ) * Φ := by simp only [Matrix.mul_assoc]
      _ = jw a * (jw a)ᴴ * (Φᴴ * Φ) := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΦ.iso, Matrix.mul_one]
  have e5 : jw a * Φᴴ * (Φ * (jw a)ᴴ) = 1 - (jw a)ᴴ * jw a := by
    rw [← h4]
    calc _ = jw a * (Φᴴ * Φ) * (jw a)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΦ.iso, Matrix.mul_one]
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e3, e4, e5,
    ← Matrix.mul_assoc, e2]
  abel

end orbitals

/-! ## The Hamiltonian -/

namespace Swap

/-- Commuting a creator with the swap Hamiltonian of anticommuting modes `c` and `b`. -/
lemma swap_comm {R : Type*} [Ring R] {c cd b bd : Fin M → R}
    (h1 : ∀ a k, c a * cd k = (if a = k then 1 else 0) - cd k * c a)
    (h2 : ∀ a k, b a * cd k = -(cd k * b a)) (h3 : ∀ a k, cd a * cd k = -(cd k * cd a))
    (h4 : ∀ a k, bd a * cd k = -(cd k * bd a)) (k : Fin M) :
    (∑ a, (cd a * b a + bd a * c a)) * cd k = cd k * ∑ a, (cd a * b a + bd a * c a) + bd k := by
  have h : ∀ a, (cd a * b a + bd a * c a) * cd k =
      cd k * (cd a * b a + bd a * c a) + if a = k then bd a else 0 := fun a => by
    rw [add_mul, mul_assoc, h2, mul_neg, ← mul_assoc, h3, mul_assoc, h1, mul_sub, ← mul_assoc, h4]
    split_ifs <;> noncomm_ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- The annihilator of the ancilla mode `a` on the full system. -/
noncomputable def ancC (m M L : ℕ) (a : Fin M) : Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ :=
  ext (Fin L) (ef (parity (Fin m)) a)

end Swap

/-- The swap Hamiltonian `∑ (C_a† b_a + b_a† C_a)`, `b_a` the mode of the orbital `e a`. -/
noncomputable def swapH (m : ℕ) (e : Fin M → EuclideanSpace ℂ (Fin L)) :
    Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ :=
  ∑ a, ((ancC m M L a)ᴴ * orbMode (aP m M) (e a) + (orbMode (aP m M) (e a))ᴴ * ancC m M L a)

namespace Swap

lemma orbMode_eq {i : Type*} [Fintype i] [DecidableEq i] (P : Matrix i i ℂ)
    (v : EuclideanSpace ℂ (Fin L)) : orbMode P v = P ⊗ₖ bmode v := by
  ext ⟨a, S⟩ ⟨b, T⟩
  simp only [orbMode, bmode, ef, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma orbMode_H {i : Type*} [Fintype i] [DecidableEq i] {P : Matrix i i ℂ} (hP : Par P)
    (v : EuclideanSpace ℂ (Fin L)) : (orbMode P v)ᴴ = P ⊗ₖ (bmode v)ᴴ := by
  rw [orbMode_eq, conjTranspose_kronecker, hP.herm]

end Swap

lemma swapH_herm (e : Fin M → EuclideanSpace ℂ (Fin L)) : (swapH m e)ᴴ = swapH m e := by
  rw [swapH, conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, add_comm]

/-- The Hamiltonian of `swapStep`. -/
lemma HS_swap (D : DiscreteModel m L) (E : ℝ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) {u : ℝ}
    (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (B : IOp m) (o : Bool) (hB : HasPar (parity (Fin m)) B o)
    (w : Fin L → ℝ) :
    HS w (gamp D E n₀) (swapStep U hu hU B o hB) = (u : ℂ)⁻¹ • swapH m (corb D E U) := by
  have h1 : ∀ a, orbMode (aP m M) (corb D E U a) = ∑ c, U a c • bf (aP m M) (gamp D E n₀) c := by
    intro a
    have h2 : ∀ p, conj (corb D E U a p) = ∑ c, U a c * gamp D E n₀ c p := fun p => by
      simp [corb, orbV]
    simp only [orbMode, bf, h2, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  have h3 : ∀ c, ext (Fin L) (swapO U u c : Matrix (Occ m M) (Occ m M) ℂ) =
      ∑ a, ((u : ℂ)⁻¹ * conj (U a c)) • ancC m M L a := fun c => by
    simp only [swapO, ext_sum, ext_smul]; rfl
  have h4 : HS w (gamp D E n₀) (swapStep U hu hU B o hB) =
      ∑ c, ((ext (Fin L) (swapO U u c))ᴴ * bf (aP m M) (gamp D E n₀) c +
        (bf (aP m M) (gamp D E n₀) c)ᴴ * ext (Fin L) (swapO U u c)) := by
    show ext (Fin L) (0 : Matrix (Occ m M) (Occ m M) ℂ) + _ + (if false = true then _ else 0) = _
    rw [ext_zero, zero_add, ite_eq_right (by simp), add_zero]; rfl
  rw [h4, swapH, Finset.smul_sum]
  simp only [h1, h3, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2; simp

/-! ## Rotation of the creators -/

namespace Swap

section rotation
variable {e : Fin M → EuclideanSpace ℂ (Fin L)}

lemma anc_relations (a b : Fin M) :
    ancC m M L a * (ancC m M L b)ᴴ = (if a = b then 1 else 0) - (ancC m M L b)ᴴ * ancC m M L a ∧
    (ancC m M L a)ᴴ * (ancC m M L b)ᴴ = -((ancC m M L b)ᴴ * (ancC m M L a)ᴴ) := by
  have hP := par_parity m
  constructor
  · refine eq_sub_of_add_eq ?_
    rw [ancC, ancC, ext_H, efd_eq hP, ← ext_mul, ← ext_mul, ← ext_add, ef_car hP.sq]
    split_ifs
    · exact ext_one
    · exact ext_zero
  · refine eq_neg_of_add_eq_zero_left ?_
    rw [ancC, ancC, ext_H, ext_H, efd_eq hP, efd_eq hP, ← ext_mul, ← ext_mul, ← ext_add,
      efd_efd hP.sq, ext_zero]

lemma orb_relations (he : ∀ a b, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0) (a b : Fin M) :
    orbMode (aP m M) (e a) * (orbMode (aP m M) (e b))ᴴ =
      (if a = b then 1 else 0) - (orbMode (aP m M) (e b))ᴴ * orbMode (aP m M) (e a) ∧
    (orbMode (aP m M) (e a))ᴴ * (orbMode (aP m M) (e b))ᴴ =
      -((orbMode (aP m M) (e b))ᴴ * (orbMode (aP m M) (e a))ᴴ) := by
  have hP := aP_par (m := m) (M := M)
  constructor
  · refine eq_sub_of_add_eq ?_
    rw [orbMode_H hP, orbMode_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, hP.sq, ← kronecker_add,
      bmode_car, he]
    split_ifs <;> simp
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_neg, orbMode_eq, orbMode_eq,
      ← mul_kronecker_mul, ← mul_kronecker_mul, bmode_anti, kron_neg']

lemma mixed_relations (v : EuclideanSpace ℂ (Fin L)) (b : Fin M) :
    orbMode (aP m M) v * (ancC m M L b)ᴴ = -((ancC m M L b)ᴴ * orbMode (aP m M) v) ∧
    (orbMode (aP m M) v)ᴴ * (ancC m M L b)ᴴ = -((ancC m M L b)ᴴ * (orbMode (aP m M) v)ᴴ) := by
  have h : aP m M * (ef (parity (Fin m)) b)ᴴ = -((ef (parity (Fin m)) b)ᴴ * aP m M) :=
    TP_efd (par_parity m) b
  constructor
  · rw [ancC, ext_H, orbMode_eq, kron_ext, ext_kron, h, neg_kron']
  · rw [ancC, ext_H, orbMode_H aP_par, kron_ext, ext_kron, h, neg_kron']

/-- `[H, C_a†] = b_a†` and `[H, b_a†] = C_a†`. -/
lemma swapH_comm (he : ∀ a b, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0) (k : Fin M) :
    swapH m e * (ancC m M L k)ᴴ =
      (ancC m M L k)ᴴ * swapH m e + (orbMode (aP m M) (e k))ᴴ ∧
    swapH m e * (orbMode (aP m M) (e k))ᴴ =
      (orbMode (aP m M) (e k))ᴴ * swapH m e + (ancC m M L k)ᴴ := by
  constructor
  · exact swap_comm (c := ancC m M L) (cd := fun a => (ancC m M L a)ᴴ)
      (b := fun a => orbMode (aP m M) (e a)) (bd := fun a => (orbMode (aP m M) (e a))ᴴ)
      (fun a k => (anc_relations a k).1) (fun a k => (mixed_relations _ k).1)
      (fun a k => (anc_relations a k).2) (fun a k => (mixed_relations _ k).2) k
  · have h : swapH m e = ∑ a, ((orbMode (aP m M) (e a))ᴴ * ancC m M L a +
        (ancC m M L a)ᴴ * orbMode (aP m M) (e a)) := Finset.sum_congr rfl fun a _ => add_comm _ _
    rw [h]
    refine swap_comm (cd := fun a => (orbMode (aP m M) (e a))ᴴ) (c := fun a => orbMode (aP m M) (e a))
      (bd := fun a => (ancC m M L a)ᴴ) (b := ancC m M L)
      (fun a k => (orb_relations he a k).1) (fun a k => ?_)
      (fun a k => (orb_relations he a k).2) (fun a k => ?_) k
    · have := congrArg conjTranspose (mixed_relations (m := m) (e k) a).1
      rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this
    · show _ = -_
      rw [(mixed_relations (e k) a).2, neg_neg]

/-- An operator that raises the energy by `x`. -/
lemma exp_raise {n : Type*} [Fintype n] [DecidableEq n] {H X : Matrix n n ℂ} {x : ℂ}
    (h : H * X = X * H + x • X) (z : ℂ) : exp (z • H) * X = Complex.exp (z * x) • (X * exp (z • H)) := by
  have h1 : (z • H) * X = X * (z • H + (z * x) • 1) := by
    rw [smul_mul_assoc, h, Matrix.mul_add, mul_smul_comm, mul_smul_comm, Matrix.mul_one, smul_add,
      smul_smul]
  have h2 : exp ((z * x) • (1 : Matrix n n ℂ)) = Complex.exp (z * x) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
  rw [exp_intertwine h1, exp_add_commute ((Commute.one_right _).smul_right _), h2, mul_smul_comm,
    mul_smul_comm, Matrix.mul_one]

/-- After a time `π/2` the creator `C_a†` has become `-i b_a†`. -/
lemma swap_create (he : ∀ a b, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0) (k : Fin M) :
    exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * (ancC m M L k)ᴴ =
      (-Complex.I) • ((orbMode (aP m M) (e k))ᴴ *
        exp ((-(Complex.I * (Real.pi / 2))) • swapH m e)) := by
  obtain ⟨h1, h2⟩ := swapH_comm (m := m) he k
  set C := (ancC m M L k)ᴴ
  set b := (orbMode (aP m M) (e k))ᴴ
  set H := swapH m e
  set z : ℂ := -(Complex.I * (Real.pi / 2))
  have hp := exp_raise (H := H) (X := C + b) (x := 1) (by
    rw [Matrix.mul_add, h1, h2, Matrix.add_mul, one_smul]; abel) z
  have hm := exp_raise (H := H) (X := C - b) (x := -1) (by
    rw [Matrix.mul_sub, h1, h2, Matrix.sub_mul, neg_one_smul]; abel) z
  have e1 : Complex.exp (z * 1) = -Complex.I := by
    rw [show z * 1 = -Real.pi / 2 * Complex.I by simp only [z]; ring, Complex.exp_neg_pi_div_two_mul_I]
  have e2 : Complex.exp (z * -1) = Complex.I := by
    rw [show z * -1 = Real.pi / 2 * Complex.I by simp only [z]; ring, Complex.exp_pi_div_two_mul_I]
  rw [e1] at hp
  rw [e2] at hm
  have h3 : (2 : ℂ) • (exp (z • H) * C) = (2 : ℂ) • ((-Complex.I) • (b * exp (z • H))) := by
    calc _ = exp (z • H) * (C + b) + exp (z • H) * (C - b) := by
          rw [Matrix.mul_add, Matrix.mul_sub, two_smul]; abel
      _ = _ := by
          rw [hp, hm, Matrix.add_mul, Matrix.sub_mul]
          generalize C * exp (z • H) = X, b * exp (z • H) = Y
          module
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h3

end rotation

end Swap

/-! ## The states -/

namespace Swap

/-- Add an empty bath. -/
def emp (i : Type*) [DecidableEq i] (L : ℕ) : Matrix (St i L) i ℂ := fun a b =>
  if a.1 = b ∧ a.2 = ∅ then 1 else 0

lemma emp_mul {i c : Type*} [Fintype i] [DecidableEq i] (X : Matrix i c ℂ) (a : St i L) (b : c) :
    (emp i L * X) a b = if a.2 = ∅ then X a.1 b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.1 (fun x _ hx => by simp [emp, hx.symm]) (by simp)]
  simp [emp]

lemma noAnc_mul {c : Type*} (X : Matrix (Occ m L) c ℂ) (a : St (Occ m M) L) (b : c) :
    (noAnc m M L * X) a b = if a.1.2 = ∅ then X (a.1.1, a.2) b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.1.1, a.2) (fun x _ hx => ?_) (by simp)]
  · simp [noAnc]
  · have : ¬ (a.1.1 = x.1 ∧ a.1.2 = ∅ ∧ a.2 = x.2) := fun h => hx (Prod.ext h.1.symm h.2.2.symm)
    simp [noAnc, this]

/-- A state with an empty bath. -/
lemma kron_vacB {i : Type*} [Fintype i] [DecidableEq i] (X : Matrix i i ℂ) :
    X ⊗ₖ vacB L = emp i L * X * (emp i L)ᴴ := by
  ext a b
  have h : (emp i L * X * (emp i L)ᴴ) a b = star ((emp i L * (emp i L * X)ᴴ) b a) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, emp_mul, conjTranspose_apply, emp_mul, kroneckerMap_apply, vacB, Matrix.single_apply]
  by_cases h1 : a.2 = ∅ <;> by_cases h2 : b.2 = ∅ <;> simp [h1, h2, eq_comm]

lemma ext_emp {i : Type*} [Fintype i] [DecidableEq i] (X : Matrix i i ℂ) :
    ext (Fin L) X * emp i L = emp i L * X := by
  ext a b
  rw [emp_mul, Matrix.mul_apply, Finset.sum_eq_single (b, ∅) (fun x _ hx => ?_) (by simp)]
  · simp [ext, emp, Matrix.one_apply]
  · have : ¬ (x.1 = b ∧ x.2 = ∅) := fun h => hx (Prod.ext h.1 h.2)
    simp [emp, this]

/-- An empty bath has no quanta. -/
lemma orbMode_emp {i : Type*} [Fintype i] [DecidableEq i] (P : Matrix i i ℂ)
    (v : EuclideanSpace ℂ (Fin L)) : orbMode P v * emp i L = 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, ∅) (fun x _ hx => ?_) (by simp)]
  · have h : ∀ p : Fin L, jw p a.2 ∅ = 0 := fun p => by
      simp [jw, (Finset.insert_nonempty p a.2).ne_empty.symm]
    simp [orbMode_eq, bmode, Matrix.sum_apply, h]
  · have : ¬ (x.1 = b ∧ x.2 = ∅) := fun h => hx (Prod.ext h.1 h.2)
    simp [emp, this]

lemma kron_noAnc (X : IOp m) (Y : Fock L) :
    ((X ⊗ₖ parity (Fin M)) ⊗ₖ Y) * noAnc m M L = noAnc m M L * (X ⊗ₖ Y) := by
  ext a b
  rw [noAnc_mul, Matrix.mul_apply, Finset.sum_eq_single ((b.1, ∅), b.2) (fun x _ hx => ?_) (by simp)]
  · by_cases h : a.1.2 = ∅ <;> simp [noAnc, parity, h]
  · have : ¬ (x.1.1 = b.1 ∧ x.1.2 = ∅ ∧ x.2 = b.2) := fun h =>
      hx (Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    simp [noAnc, this]

/-- A creator of the ancillas gives a factor `-i` under the phase. -/
lemma phase_create (a : Fin M) : phase m M * (ef (parity (Fin m)) a)ᴴ =
    (-Complex.I) • ((ef (parity (Fin m)) a)ᴴ * phase m M) := by
  have h1 : phase m M = (1 : IOp m) ⊗ₖ diagonal fun S : Finset (Fin M) => (-Complex.I) ^ S.card := by
    rw [phase, ← diagonal_one, diagonal_kronecker_diagonal]; simp
  have h2 := jwH_card (fun k => (-Complex.I) ^ k) a
  have h3 : (diagonal fun S : Finset (Fin M) => (-Complex.I) ^ (S.card + 1)) =
      (-Complex.I) • diagonal fun S : Finset (Fin M) => (-Complex.I) ^ S.card := by
    ext S T
    by_cases h : S = T
    · subst h; simp [pow_succ']
    · simp [h]
  rw [efd_eq (par_parity m), efd, h1, ← mul_kronecker_mul, ← mul_kronecker_mul, ← h2, h3,
    Matrix.mul_smul, kronecker_smul, Matrix.one_mul, Matrix.mul_one]

/-- A map that intertwines the creators of the ancillas is given by its values on empty ancillas. -/
lemma eq_zero_of_create {c : Type*} [Fintype c] [DecidableEq c] {Y : Matrix c (Occ m M) ℂ}
    {B : Fin M → Matrix c c ℂ} (h0 : ∀ r S, Y r (S, ∅) = 0)
    (h : ∀ a, Y * (ef (parity (Fin m)) a)ᴴ = B a * Y) : Y = 0 := by
  have h1 : ∀ (T : Finset (Fin M)) r S, Y r (S, T) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact h0
    | insert a T ha ih =>
      intro r S
      have h2 := congrFun (congrFun (h a) r) (S, T)
      have h6 : ∑ x, B a r x * Y x (S, T) = 0 := Finset.sum_eq_zero fun x _ => by rw [ih, mul_zero]
      rw [Matrix.mul_apply, Matrix.mul_apply, h6,
        Finset.sum_eq_single (S, insert a T) (fun x _ hx => ?_) (by simp)] at h2
      · have h3 : star (ef (parity (Fin m)) a (S, T) (S, insert a T)) ≠ 0 := by
          simp [ef, parity, jw, ha, sgn]
        exact (mul_eq_zero.mp h2).resolve_right h3
      · have : ¬ (S = x.1 ∧ x.2 = insert a T) := fun h => hx (Prod.ext h.1.symm h.2)
        rw [conjTranspose_apply, ef, kroneckerMap_apply, parity, diagonal_apply, jw]
        by_cases h4 : S = x.1
        · have h5 : x.2 ≠ insert a T := fun h => this ⟨h4, h⟩
          simp [h5]
        · simp [h4]
  ext r ⟨S, T⟩
  exact h1 T r S

end Swap

section states
variable {e : Fin M → EuclideanSpace ℂ (Fin L)} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}

namespace Swap

/-- The state without quanta does not change. -/
lemma swap_empty (z : ℂ) (r : St (Occ m M) L) (S : Finset (Fin m)) :
    (exp (z • swapH m e) * emp (Occ m M) L) r (S, ∅) = emp (Occ m M) L r (S, ∅) := by
  let v : Matrix (Occ m M) (Finset (Fin m)) ℂ := fun x S => if x = (S, ∅) then 1 else 0
  have hv : ∀ {c : Type} [Fintype c] (X : Matrix c (Occ m M) ℂ) r S, (X * v) r S = X r (S, ∅) := by
    intro c _ X r S
    rw [Matrix.mul_apply, Finset.sum_eq_single (S, ∅) (fun x _ hx => by simp [v, hx]) (by simp)]
    simp [v]
  have h1 : ∀ a : Fin M, ef (parity (Fin m)) a * v = 0 := fun a => by
    ext x S
    rw [hv, ef, kroneckerMap_apply, jw]
    simp [(Finset.insert_nonempty a x.2).ne_empty.symm]
  have h2 : swapH m e * (emp (Occ m M) L * v) = 0 := by
    rw [swapH, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (orbMode _ _), orbMode_emp,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc, ← Matrix.mul_assoc (ancC _ _ _ _), ancC,
      ext_emp, Matrix.mul_assoc (emp _ _), h1, Matrix.mul_zero, Matrix.mul_zero, zero_add]
  have h3 := exp_intertwine (A := z • swapH m e) (B := (0 : Matrix (Finset (Fin m)) _ ℂ))
    (J := emp (Occ m M) L * v) (by rw [Matrix.smul_mul, h2, smul_zero, Matrix.mul_zero])
  rw [exp_zero, Matrix.mul_one, ← Matrix.mul_assoc] at h3
  rw [← hv (exp (z • swapH m e) * emp (Occ m M) L), h3, hv]

end Swap

/-- **The swap, for vectors.** The ancilla quanta move into the orbitals of the bath, with a factor
    `-i` each. -/
theorem swap_ket (hΦ : OrbIso e Φ) :
    exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L =
      noAnc m M L * orbJ Φ * phase m M := by
  rw [← sub_eq_zero]
  refine eq_zero_of_create (B := fun a => (-Complex.I) • (orbMode (aP m M) (e a))ᴴ)
    (fun r S => ?_) fun a => ?_
  · rw [Matrix.sub_apply, swap_empty, phase, mul_diagonal, noAnc_mul, orbJ, kroneckerMap_apply, hΦ.vac]
    by_cases h1 : r.1.2 = ∅ <;> by_cases h2 : r.2 = ∅ <;>
      simp [emp, h1, h2, Matrix.one_apply, Prod.ext_iff]
  · have h1 : exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L *
        (ef (parity (Fin m)) a)ᴴ = (-Complex.I) • (orbMode (aP m M) (e a))ᴴ *
          (exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L) := by
      have h4 := swap_create (m := m) hΦ.orthonormal a
      rw [ancC, ext_H] at h4
      rw [Matrix.mul_assoc, ← ext_emp, ← Matrix.mul_assoc, h4]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have h2 : orbJ (m := m) Φ * (ef (parity (Fin m)) a)ᴴ =
        (parity (Fin m) ⊗ₖ (bmode (e a))ᴴ) * orbJ Φ := by
      rw [efd_eq (par_parity m), efd, orbJ, ← mul_kronecker_mul, ← mul_kronecker_mul, hΦ.create,
        Matrix.one_mul, Matrix.mul_one]
    have h3 : noAnc m M L * orbJ (m := m) Φ * phase m M * (ef (parity (Fin m)) a)ᴴ =
        (-Complex.I) • (orbMode (aP m M) (e a))ᴴ * (noAnc m M L * orbJ (m := m) Φ * phase m M) := by
      simp only [Matrix.mul_assoc]
      rw [phase_create, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (orbJ Φ), h2,
        Matrix.smul_mul, orbMode_H aP_par]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [← kron_noAnc]; rfl
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h3]

namespace Swap

lemma phase_unitary : phase m M * (phase m M)ᴴ = 1 := by
  rw [phase, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  simp [← mul_pow]

end Swap

/-- **The swap, for density matrices**, without truncation. -/
theorem swap_state (hΦ : OrbIso e Φ) (σ : Matrix (Occ m M) (Occ m M) ℂ) :
    exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * (((phase m M)ᴴ * σ * phase m M) ⊗ₖ vacB L) *
        exp ((Complex.I * (Real.pi / 2)) • swapH m e) =
      noAnc m M L * (orbJ Φ * σ * (orbJ Φ)ᴴ) * (noAnc m M L)ᴴ := by
  have h1 : exp ((Complex.I * (Real.pi / 2)) • swapH m e) =
      (exp ((-(Complex.I * (Real.pi / 2))) • swapH m e))ᴴ := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, swapH_herm]; simp
  have h2 : exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L * (phase m M)ᴴ =
      noAnc m M L * orbJ Φ := by
    rw [swap_ket hΦ, Matrix.mul_assoc _ (phase m M), phase_unitary, Matrix.mul_one]
  rw [kron_vacB, h1]
  calc _ = (exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L * (phase m M)ᴴ) * σ *
        (exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * emp (Occ m M) L * (phase m M)ᴴ)ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [conjTranspose_mul, Matrix.mul_assoc]

end states

/-! ## The number of quanta is conserved -/

namespace Swap

/-- The number of quanta in the ancillas and the bath. -/
def tot (x : St (Occ m M) L) : ℕ := x.1.2.card + x.2.card

/-- `X` removes `d` quanta. -/
def Shift (d : ℤ) (X : Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ) : Prop :=
  ∀ x y, X x y ≠ 0 → (tot x : ℤ) + d = tot y

namespace Shift
variable {d d' : ℤ} {X Y : Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ}

lemma mul (h : Shift d X) (h' : Shift d' Y) : Shift (d + d') (X * Y) := by
  intro x y hxy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  have h1 := h x z (left_ne_zero_of_mul hz)
  have h2 := h' z y (right_ne_zero_of_mul hz)
  omega

lemma add (h : Shift d X) (h' : Shift d Y) : Shift d (X + Y) := by
  intro x y hxy
  by_cases hX : X x y = 0
  · rw [Matrix.add_apply, hX, zero_add] at hxy; exact h' x y hxy
  · exact h x y hX

lemma smul (h : Shift d X) (z : ℂ) : Shift d (z • X) := fun x y hxy =>
  h x y (right_ne_zero_of_mul hxy)

lemma sum {ι : Type*} (t : Finset ι) {X : ι → Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ}
    (h : ∀ a ∈ t, Shift d (X a)) : Shift d (∑ a ∈ t, X a) := by
  intro x y hxy
  rw [Matrix.sum_apply] at hxy
  obtain ⟨a, ha, hX⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact h a ha x y hX

lemma H (h : Shift d X) : Shift (-d) Xᴴ := by
  intro x y hxy
  have := h y x fun h0 => hxy (by rw [conjTranspose_apply, h0, star_zero])
  omega

end Shift

lemma shift_ancC (a : Fin M) : Shift 1 (ancC m M L a) := by
  intro x y h
  simp only [ancC, ext, ef, kroneckerMap_apply] at h
  have h1 := right_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h3 : x.2 = y.2 := by
    by_contra hne; exact h1 (Matrix.one_apply_ne hne)
  have h4 := Quench.jw_card h2
  simp only [tot, h3]
  omega

lemma shift_orbMode (v : EuclideanSpace ℂ (Fin L)) : Shift 1 (orbMode (aP m M) v) := by
  refine Shift.sum _ fun p _ => Shift.smul (fun x y h => ?_) _
  simp only [ef, aP, TP, kroneckerMap_apply] at h
  have h1 := Quench.jw_card (right_ne_zero_of_mul h)
  have h2 : x.1.2 = y.1.2 := by
    by_contra hne
    apply right_ne_zero_of_mul (left_ne_zero_of_mul h)
    exact diagonal_apply_ne _ hne
  simp only [tot, h2]
  omega

lemma shift_swapH (e : Fin M → EuclideanSpace ℂ (Fin L)) : Shift 0 (swapH m e) := by
  refine Shift.sum _ fun a _ => Shift.add ?_ ?_
  · simpa using (shift_ancC (m := m) (L := L) a).H.mul (shift_orbMode (e a))
  · simpa using (shift_orbMode (m := m) (M := M) (e a)).H.mul (shift_ancC a)

/-- The states with fewer than `K` quanta in the ancillas and the bath. -/
def trJ (m M L K : ℕ) : Matrix (Few (Occ m M) L K) (St (Occ m M) L) ℂ := fun a b =>
  if a.1 = b ∧ tot b < K then 1 else 0

lemma trJ_mul {K : ℕ} {c : Type*} (X : Matrix (St (Occ m M) L) c ℂ) (a : Few (Occ m M) L K) (r : c) :
    (trJ m M L K * X) a r = if tot a.1 < K then X a.1 r else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.1 (fun x _ hx => by simp [trJ, Ne.symm hx]) (by simp)]
  by_cases h : tot a.1 < K <;> simp [trJ, h]

lemma mul_trJ {K : ℕ} {c : Type*} (X : Matrix c (Few (Occ m M) L K) ℂ) (r : c) (b : St (Occ m M) L) :
    (X * trJ m M L K) r b =
      if h : tot b < K then X r ⟨b, lt_of_le_of_lt (Nat.le_add_left _ _) h⟩ else 0 := by
  split_ifs with h
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨b, lt_of_le_of_lt (Nat.le_add_left _ _) h⟩
      (fun x _ hx => ?_) (by simp)]
    · simp [trJ, h]
    · have : x.1 ≠ b := fun h' => hx (Subtype.ext h')
      simp [trJ, this]
  · exact Finset.sum_eq_zero fun x _ => by simp [trJ, h]

/-- The truncation does not see the swap. -/
lemma few_swapH (K : ℕ) (e : Fin M → EuclideanSpace ℂ (Fin L)) :
    few K (swapH m e) * trJ m M L K = trJ m M L K * swapH m e := by
  ext a b
  rw [mul_trJ, trJ_mul]
  by_cases hG : swapH m e a.1 b = 0
  · split_ifs <;> first | rfl | exact hG | exact hG.symm
  · have h1 := shift_swapH e a.1 b hG
    have h2 : tot a.1 = tot b := by omega
    by_cases h3 : tot b < K
    · rw [dite_eq_left h3, ite_eq_left (h2 ▸ h3)]; rfl
    · rw [dite_eq_right h3, ite_eq_right (h2 ▸ h3)]

/-! ## The truncated swap -/

/-- States with fewer than `K` ancilla quanta. -/
def keep (m M K : ℕ) : Matrix (Occ m M) (Kept m M K) ℂ := fun x y => if x = y.1 then 1 else 0

lemma mul_keep {K : ℕ} {c : Type*} [Fintype c] (X : Matrix c (Occ m M) ℂ) (r : c) (b : Kept m M K) :
    (X * keep m M K) r b = X r b.1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.1 (fun x _ hx => by simp [keep, hx]) (by simp)]
  simp [keep]

lemma keep_mul {K : ℕ} {c : Type*} (X : Matrix (Kept m M K) c ℂ) (a : Occ m M) (r : c) :
    (keep m M K * X) a r = if h : a.2.card < K then X ⟨a, h⟩ r else 0 := by
  split_ifs with h
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨a, h⟩ (fun x _ hx => ?_) (by simp)]
    · simp [keep]
    · have : a ≠ x.1 := fun h' => hx (Subtype.ext h'.symm)
      simp [keep, this]
  · refine Finset.sum_eq_zero fun x _ => ?_
    have : a ≠ x.1 := fun h' => h (h' ▸ x.2)
    simp [keep, this]

lemma fill_eq {K : ℕ} (σ : Matrix (Kept m M K) (Kept m M K) ℂ) :
    fill K σ = keep m M K * σ * (keep m M K)ᴴ := by
  ext a b
  have h : (keep m M K * σ * (keep m M K)ᴴ) a b = star ((keep m M K * (keep m M K * σ)ᴴ) b a) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, keep_mul, fill]
  by_cases hb : b.2.card < K
  · rw [dite_eq_left hb, conjTranspose_apply, star_star, keep_mul]
    by_cases ha : a.2.card < K
    · rw [dite_eq_left ha, dite_eq_left ⟨ha, hb⟩]
    · rw [dite_eq_right ha, dite_eq_right fun h => ha h.1]
  · rw [dite_eq_right hb, dite_eq_right fun h => hb h.2, star_zero]

lemma noAncK_mul {K : ℕ} {c : Type*} (X : Matrix (Kept m L K) c ℂ) (a : Few (Occ m M) L K) (r : c) :
    (noAncK m M L K * X) a r = if a.1.1.2 = ∅ then X ⟨(a.1.1.1, a.1.2), a.2⟩ r else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(a.1.1.1, a.1.2), a.2⟩ (fun x _ hx => ?_) (by simp)]
  · simp [noAncK, noAnc]
  · have : ¬ (a.1.1.1 = x.1.1 ∧ a.1.1.2 = ∅ ∧ a.1.2 = x.1.2) := fun h =>
      hx (Subtype.ext (Prod.ext h.1.symm h.2.2.symm))
    simp [noAncK, noAnc, this]

lemma few_sandwich {K : ℕ} {c : Type*} [Fintype c] (W : Matrix (St (Occ m M) L) c ℂ)
    (σ : Matrix c c ℂ) :
    few K (W * σ * Wᴴ) = W.submatrix Subtype.val id * σ * (W.submatrix Subtype.val id)ᴴ := by
  ext a b
  simp only [few, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply, id]

end Swap

section truncated
variable {e : Fin M → EuclideanSpace ℂ (Fin L)} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}
  {K : ℕ}

namespace Swap

/-- The initial state, restricted to fewer than `K` quanta. -/
noncomputable def iniW (m M L K : ℕ) : Matrix (St (Occ m M) L) (Kept m M K) ℂ :=
  emp (Occ m M) L * ((phase m M)ᴴ * keep m M K)

lemma iniW_trunc : (iniW m M L K).submatrix Subtype.val id = trJ m M L K * iniW m M L K := by
  ext a c
  rw [trJ_mul]
  split_ifs with h
  · rfl
  · show iniW m M L K a.1 c = 0
    rw [iniW, emp_mul, phase, diagonal_conjTranspose, diagonal_mul]
    by_cases h1 : a.1.2 = ∅
    · have h2 : a.1.1 ≠ c.1 := fun h2 => h (by
        simp only [tot, h1, h2, Finset.card_empty, add_zero]; exact c.2)
      simp [h1, h2, keep]
    · simp [h1]

/-- **The truncated swap, for vectors.** -/
theorem swap_few_ket (hΦ : OrbIso e Φ) :
    exp ((-(Complex.I * (Real.pi / 2))) • few K (swapH m e)) * (iniW m M L K).submatrix Subtype.val id =
      noAncK m M L K * orbK K Φ := by
  have h0 : ((-(Complex.I * (Real.pi / 2))) • few K (swapH m e)) * trJ m M L K =
      trJ m M L K * ((-(Complex.I * (Real.pi / 2))) • swapH m e) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, few_swapH]
  have h1 := exp_intertwine h0
  have h2 : exp ((-(Complex.I * (Real.pi / 2))) • swapH m e) * iniW m M L K =
      noAnc m M L * orbJ Φ * keep m M K := by
    rw [iniW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, swap_ket hΦ, Matrix.mul_assoc _ (phase m M),
      phase_unitary, Matrix.mul_one]
  rw [iniW_trunc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]
  ext a b
  rw [trJ_mul, noAncK_mul, mul_keep, noAnc_mul]
  by_cases h3 : a.1.1.2 = ∅
  · have h4 : tot a.1 < K := by simp only [tot, h3, Finset.card_empty, zero_add]; exact a.2
    rw [ite_eq_left h4, ite_eq_left h3, ite_eq_left h3]; rfl
  · rw [ite_eq_right h3]; split_ifs <;> rfl

end Swap

/-- **The truncated swap.** -/
theorem swap_few_state (hΦ : OrbIso e Φ) (σ : Matrix (Kept m M K) (Kept m M K) ℂ) :
    exp ((-(Complex.I * (Real.pi / 2))) • few K (swapH m e)) *
        few K (((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ vacB L) *
        exp ((Complex.I * (Real.pi / 2)) • few K (swapH m e)) =
      noAncK m M L K * (orbK K Φ * σ * (orbK K Φ)ᴴ) * (noAncK m M L K)ᴴ := by
  have h1 : exp ((Complex.I * (Real.pi / 2)) • few K (swapH m e)) =
      (exp ((-(Complex.I * (Real.pi / 2))) • few K (swapH m e)))ᴴ := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul]
    have : (few K (swapH m e))ᴴ = few K (swapH m e) := by
      rw [few, conjTranspose_submatrix, swapH_herm]
    rw [this]; simp
  have h2 : ((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ vacB L =
      iniW m M L K * σ * (iniW m M L K)ᴴ := by
    rw [kron_vacB, fill_eq, iniW]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : noAncK m M L K * (orbK K Φ * σ * (orbK K Φ)ᴴ) * (noAncK m M L K)ᴴ =
      noAncK m M L K * orbK (m := m) K Φ * σ * (noAncK m M L K * orbK (m := m) K Φ)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h2, few_sandwich, h1, h3, ← swap_few_ket hΦ]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end truncated

section step
variable (D : DiscreteModel m L) (E : ℝ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) {u : ℝ}
  (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (B : IOp m) (o : Bool)
  (hB : HasPar (parity (Fin m)) B o) (w : Fin L → ℝ)

namespace Swap

lemma swap_time (K : ℕ) (z : ℂ) :
    (z * (swapStep U hu hU B o hB).t) • few K (HS w (gamp D E n₀) (swapStep U hu hU B o hB)) =
      (z * (Real.pi / 2)) • few K (swapH m (corb D E U)) := by
  rw [HS_swap D E U hu hU B o hB w, few_smul, smul_smul]
  congr 1
  show z * ((Real.pi / 2 * u : ℝ) : ℂ) * (u : ℂ)⁻¹ = _
  have : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  push_cast
  field_simp

end Swap

/-- **The swap step moves the ancilla quanta into the orbitals of the bath**, with fewer than `K`
    quanta in the bath. -/
theorem swap_few {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ} (hΦ : OrbIso (corb D E U) Φ)
    {K : ℕ} (σ : Matrix (Kept m M K) (Kept m M K) ℂ) :
    exp ((-(Complex.I * (swapStep U hu hU B o hB).t)) •
        few K (HS w (gamp D E n₀) (swapStep U hu hU B o hB))) *
      few K (((phase m M)ᴴ * fill K σ * phase m M) ⊗ₖ vacB L) *
      exp ((Complex.I * (swapStep U hu hU B o hB).t) •
        few K (HS w (gamp D E n₀) (swapStep U hu hU B o hB))) =
      noAncK m M L K * (orbK K Φ * σ * (orbK K Φ)ᴴ) * (noAncK m M L K)ᴴ := by
  rw [← neg_mul, swap_time, swap_time, neg_mul]
  exact swap_few_state hΦ σ

/-- **The swap step** without truncation. -/
theorem swap_full {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ} (hΦ : OrbIso (corb D E U) Φ)
    (σ : Matrix (Occ m M) (Occ m M) ℂ) :
    exp ((-(Complex.I * (swapStep U hu hU B o hB).t)) •
        HS w (gamp D E n₀) (swapStep U hu hU B o hB)) *
      (((phase m M)ᴴ * σ * phase m M) ⊗ₖ vacB L) *
      exp ((Complex.I * (swapStep U hu hU B o hB).t) • HS w (gamp D E n₀) (swapStep U hu hU B o hB)) =
      noAnc m M L * (orbJ Φ * σ * (orbJ Φ)ᴴ) * (noAnc m M L)ᴴ := by
  have h : ∀ z : ℂ, (z * (swapStep U hu hU B o hB).t) • HS w (gamp D E n₀) (swapStep U hu hU B o hB) =
      (z * (Real.pi / 2)) • swapH m (corb D E U) := fun z => by
    rw [HS_swap D E U hu hU B o hB w, smul_smul]
    congr 1
    show z * ((Real.pi / 2 * u : ℝ) : ℂ) * (u : ℂ)⁻¹ = _
    have : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast
    field_simp
  rw [← neg_mul, h, h, neg_mul]
  exact swap_state hΦ σ

end step

end ImpurityComplexity.Quench
