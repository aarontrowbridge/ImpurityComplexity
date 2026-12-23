import ImpurityComplexity.JiangTheoremFiveCost

/-!
# Majorana monomials on bright ⊗ dark, explicitly

In the split basis of a dark form a Majorana operator `γ_q` of the rotated frame is
`(a(g) + a(g)†) ⊗ 1 + P ⊗ (a(h) + a(h)†)`, where the coefficients `g = brV q` on the impurity and
bright modes and `h = dkV q` on the dark modes are inner products of the mode with the Krylov basis
(`Uf_majU`). A monomial `P_S` is therefore a sum over the `4^|S|` choices of one term for each
factor (`terms`); a choice `z` contributes a word of bright operators, with a power of the parity
and a sign, tensored with a word of dark operators (`Uf_hmono_terms`). The bright words are words of
Jordan–Wigner modes of `m + a` sites (`brF`), so that their matrix elements are determinants.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange BD Majorana
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {m L a : ℕ}

/-! ## The bright Fock space as a Fock space of `m + a` modes -/

section Bright

lemma exists_occ_equiv (m a : ℕ) : ∃ e : Occ m a ≃ Finset (Fin (m + a)),
    (∀ α x y, jw (Fin.castAdd a α) (e x) (e y) = (d α : Op m a) x y) ∧
      ∀ k x y, jw (Fin.natAdd m k) (e x) (e y) = (parity (Fin m) ⊗ₖ jw k) x y := by
  have key : ∀ (n b : ℕ) (hm : m ≤ n) (hb : n - m = b), ∃ e : Occ m b ≃ Finset (Fin n),
      (∀ (α : Fin m) x y, jw (⟨α, by omega⟩ : Fin n) (e x) (e y) = (d α : Op m b) x y) ∧
      ∀ (k : Fin b) x y, jw (⟨m + k, by omega⟩ : Fin n) (e x) (e y) =
        (parity (Fin m) ⊗ₖ jw k) x y := by
    intro n b hm hb
    subst hb
    refine ⟨(spl hm).symm, fun α x y => ?_, fun k x y => ?_⟩
    · have := jw_lo hm α ((spl hm).symm x) ((spl hm).symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this
    · have := jw_hi hm k ((spl hm).symm x) ((spl hm).symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      refine this.trans ?_
      rw [kroneckerMap_apply, parity, diagonal_apply]
  exact key (m + a) a (Nat.le_add_right m a) (Nat.add_sub_cancel_left m a)

/-- The occupation of `m + a` modes of a bright basis state. -/
noncomputable def occE (m a : ℕ) : Occ m a ≃ Finset (Fin (m + a)) := (exists_occ_equiv m a).choose

/-- An operator of `m + a` modes as an operator on the bright Fock space. -/
noncomputable def brF (X : Fock (m + a)) : Op m a := X.submatrix (occE m a) (occE m a)

lemma brF_apply (X : Fock (m + a)) (x y : Occ m a) : brF X x y = X (occE m a x) (occE m a y) := rfl

lemma brF_one : brF (1 : Fock (m + a)) = 1 := submatrix_one_equiv _

lemma brF_mul (X Y : Fock (m + a)) : brF (X * Y) = brF X * brF Y :=
  (submatrix_mul_equiv _ _ _ _ _).symm

lemma brF_add (X Y : Fock (m + a)) : brF (X + Y) = brF X + brF Y := rfl

lemma brF_smul (c : ℂ) (X : Fock (m + a)) : brF (c • X) = c • brF X := rfl

lemma brF_sum {ι : Type*} (s : Finset ι) (X : ι → Fock (m + a)) :
    brF (∑ i ∈ s, X i) = ∑ i ∈ s, brF (X i) := by
  ext x y; simp [brF_apply, Matrix.sum_apply]

lemma brF_conj (X : Fock (m + a)) : brF Xᴴ = (brF X)ᴴ := rfl

lemma brF_imp (α : Fin m) : brF (jw (Fin.castAdd a α)) = d α := by
  ext x y; exact (exists_occ_equiv m a).choose_spec.1 α x y

lemma brF_bath (k : Fin a) : brF (jw (Fin.natAdd m k)) = parity (Fin m) ⊗ₖ jw k := by
  ext x y; exact (exists_occ_equiv m a).choose_spec.2 k x y

lemma norm_brF_le (X : Fock (m + a)) : ‖brF X‖ ≤ ‖X‖ := norm_submatrix_le X (occE m a).injective

lemma jw_pb (p : Fin (m + a)) : brF (jw p) * pb m a = -(pb m a * brF (jw p)) := by
  refine Fin.addCases (fun α => ?_) (fun k => ?_) p
  · rw [brF_imp, d, imp, pb, ← mul_kronecker_mul, ← mul_kronecker_mul, jw_parity, neg_kron,
      Matrix.one_mul, Matrix.mul_one]
  · rw [brF_bath]
    exact cs_pb (m := m) (fun _ => true) k

lemma op_pb (o : Free.Op (m + a)) : brF o.mat * pb m a = -(pb m a * brF o.mat) := by
  have han : ∀ v : Fin (m + a) → ℂ, brF (Free.an v) * pb m a = -(pb m a * brF (Free.an v)) := by
    intro v
    rw [Free.an, brF_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [brF_smul, Matrix.smul_mul, Matrix.mul_smul, jw_pb, smul_neg]
  rcases o with u | v
  · have h := congrArg conjTranspose (han (star u))
    simp only [conjTranspose_mul, conjTranspose_neg, pb_conj, ← brF_conj, Free.an_conjTranspose,
      star_star] at h
    rw [Free.Op.mat, h, neg_neg]
  · exact han v

end Bright

/-! ## The terms of a monomial -/

section Terms

variable {κ : Type*} {n : ℕ}

/-- A choice of one of the four terms for each factor of a product: the pair `(dark, creator)`. -/
abbrev Choice (κ : Type*) := List (κ × Bool × Bool)

/-- All choices for the factors `l`. -/
def terms : List κ → List (Choice κ)
  | [] => [[]]
  | q :: l => (terms l).flatMap fun z =>
      [(q, false, false) :: z, (q, false, true) :: z, (q, true, false) :: z, (q, true, true) :: z]

lemma length_terms : ∀ l : List κ, (terms l).length = 4 ^ l.length
  | [] => rfl
  | q :: l => by
    have : ∀ Z : List (Choice κ), (Z.flatMap fun z => [(q, false, false) :: z,
        (q, false, true) :: z, (q, true, false) :: z, (q, true, true) :: z]).length =
        4 * Z.length := by
      intro Z
      induction Z with
      | nil => rfl
      | cons z Z ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring
    rw [terms, this, length_terms l, List.length_cons, pow_succ, mul_comm]

lemma length_of_mem_terms : ∀ {l : List κ} {z : Choice κ}, z ∈ terms l → z.length = l.length
  | [], z, h => by rw [List.mem_singleton.mp h]; rfl
  | q :: l, z, h => by
    obtain ⟨z', hz', h⟩ := List.mem_flatMap.mp h
    have := length_of_mem_terms hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [this]

lemma mem_of_mem_terms : ∀ {l : List κ} {z : Choice κ}, z ∈ terms l → ∀ x ∈ z, x.1 ∈ l
  | [], z, h, x, hx => by rw [List.mem_singleton.mp h] at hx; exact absurd hx List.not_mem_nil
  | q :: l, z, h, x, hx => by
    obtain ⟨z', hz', h⟩ := List.mem_flatMap.mp h
    have ih := mem_of_mem_terms hz' x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rcases List.mem_cons.mp hx with rfl | hx <;>
      first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ (ih hx)

/-- The operator with the coefficients `v`: the creator `a(v)†` or the annihilator `a(v)`. -/
def opv (b : Bool) (v : Fin n → ℂ) : Free.Op n := if b then .cr (star v) else .an v

/-- The bright word of a choice. -/
def brW (G : κ → Fin (m + a) → ℂ) (z : Choice κ) : List (Free.Op (m + a)) :=
  (z.filter fun t => !t.2.1).map fun t => opv t.2.2 (G t.1)

/-- The dark word of a choice. -/
def dkW (H : κ → Fin n → ℂ) (z : Choice κ) : List (Free.Op n) :=
  (z.filter fun t => t.2.1).map fun t => opv t.2.2 (H t.1)

/-- The number of dark factors of a choice. -/
def ndk (z : Choice κ) : ℕ := (z.filter fun t => t.2.1).length

/-- The sign of a choice, from moving the parities to the left. -/
def sgc : Choice κ → ℂ
  | [] => 1
  | t :: z => if t.2.1 then sgc z else (-1) ^ ndk z * sgc z

lemma norm_sgc : ∀ z : Choice κ, ‖sgc z‖ = 1
  | [] => by simp [sgc]
  | t :: z => by
    rw [sgc]
    split_ifs
    · exact norm_sgc z
    · rw [norm_mul, norm_sgc z]; simp

lemma sgc_gauss : ∀ z : Choice κ, sgc z ∈ Arith.gauss
  | [] => Arith.gauss.one_mem
  | t :: z => by
    rw [sgc]
    split_ifs
    · exact sgc_gauss z
    · exact Arith.gauss.mul_mem (Arith.gauss.pow_mem (Arith.gauss.neg_mem Arith.gauss.one_mem) _)
        (sgc_gauss z)

/-- The bright factor of a choice. -/
noncomputable def brT (G : κ → Fin (m + a) → ℂ) (z : Choice κ) : Op m a :=
  sgc z • (pb m a ^ ndk z * brF (Free.word (brW G z)))

/-- One factor `(a(g) + a(g)†) ⊗ 1 + P ⊗ (a(h) + a(h)†)`. -/
noncomputable def fac (g : Fin (m + a) → ℂ) (h : Fin n → ℂ) :
    Matrix (Occ m a × Finset (Fin n)) (Occ m a × Finset (Fin n)) ℂ :=
  brF (Free.an g + Free.cr (star g)) ⊗ₖ 1 + pb m a ⊗ₖ (Free.an h + Free.cr (star h))

lemma pow_pb_op (o : Free.Op (m + a)) (k : ℕ) :
    brF o.mat * pb m a ^ k = (-1 : ℂ) ^ k • (pb m a ^ k * brF o.mat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, op_pb, Matrix.mul_neg,
      ← Matrix.mul_assoc, smul_neg, pow_succ, mul_neg_one, neg_smul]

lemma brT_bright (G : κ → Fin (m + a) → ℂ) (q : κ) (c : Bool) (z : Choice κ) :
    brT G ((q, false, c) :: z) = brF (opv c (G q)).mat * brT G z := by
  have h1 : ndk ((q, false, c) :: z) = ndk z := by simp [ndk]
  have h2 : brW G ((q, false, c) :: z) = opv c (G q) :: brW G z := by simp [brW]
  rw [brT, brT, h1, h2, sgc, Free.word_cons, brF_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, pow_pb_op, Matrix.smul_mul, smul_smul, mul_comm (sgc z)]
  simp

lemma brT_dark (G : κ → Fin (m + a) → ℂ) (q : κ) (c : Bool) (z : Choice κ) :
    brT G ((q, true, c) :: z) = pb m a * brT G z := by
  have h1 : ndk ((q, true, c) :: z) = ndk z + 1 := by simp [ndk]
  have h2 : brW G ((q, true, c) :: z) = brW G z := by simp [brW]
  rw [brT, brT, h1, h2, sgc, Matrix.mul_smul, pow_succ', Matrix.mul_assoc]
  simp

lemma dkW_bright (H : κ → Fin n → ℂ) (q : κ) (c : Bool) (z : Choice κ) :
    dkW H ((q, false, c) :: z) = dkW H z := by simp [dkW]

lemma dkW_dark (H : κ → Fin n → ℂ) (q : κ) (c : Bool) (z : Choice κ) :
    dkW H ((q, true, c) :: z) = opv c (H q) :: dkW H z := by simp [dkW]

/-- **A product of factors is the sum over the choices.** -/
theorem prod_fac (G : κ → Fin (m + a) → ℂ) (H : κ → Fin n → ℂ) : ∀ l : List κ,
    (l.map fun q => fac (G q) (H q)).prod =
      ((terms l).map fun z => brT G z ⊗ₖ Free.word (dkW H z)).sum
  | [] => by simp [terms, brT, sgc, ndk, brW, dkW, Free.word, brF_one]
  | q :: l => by
    have hZ : ∀ Z : List (Choice κ), fac (G q) (H q) *
        (Z.map fun z => brT G z ⊗ₖ Free.word (dkW H z)).sum =
        ((Z.flatMap fun z => [(q, false, false) :: z, (q, false, true) :: z,
          (q, true, false) :: z, (q, true, true) :: z]).map fun z =>
            brT G z ⊗ₖ Free.word (dkW H z)).sum := by
      intro Z
      induction Z with
      | nil => simp
      | cons z Z ih =>
        rw [List.map_cons, List.sum_cons, Matrix.mul_add, ih, List.flatMap_cons, List.map_append,
          List.sum_append]
        congr 1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, brT_bright,
          brT_dark, dkW_bright, dkW_dark, Free.word_cons]
        rw [fac, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, brF_add,
          Matrix.add_mul, Matrix.add_mul, add_kronecker, kronecker_add]
        simp only [opv, Bool.false_eq_true, ite_false, ite_true, Free.Op.mat]
        abel
    rw [List.map_cons, List.prod_cons, prod_fac G H l, hZ]
    rfl

end Terms

/-! ## The factors of the rotated frame -/

namespace DarkForm

variable {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
  (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- The phase of the annihilator in a Majorana operator. -/
noncomputable def phm (s : Fin 2) : ℂ := if s = 0 then 1 else -Complex.I

/-- `z`, or its conjugate for a hole-like mode. -/
def tw (b : Bool) (z : ℂ) : ℂ := if b then z else star z

/-- The coefficients of `γ_q` on the impurity and bright modes. -/
noncomputable def brV (q : (Fin m ⊕ Fin L) × Fin 2) : Fin (m + T.a) → ℂ :=
  match q.1 with
  | .inl α => Fin.append (fun α' => if α' = α then phm q.2 else 0) 0
  | .inr p => Fin.append 0 fun j => tw (T.sb j) (phm q.2 * ⟪T.K.u (T.br j), u p⟫_ℂ)

/-- The coefficients of `γ_q` on the dark modes. -/
noncomputable def dkV (q : (Fin m ⊕ Fin L) × Fin 2) : Fin (L - T.a) → ℂ :=
  match q.1 with
  | .inl _ => 0
  | .inr p => fun k => tw (T.sd k) (phm q.2 * ⟪T.K.u (T.dk k), u p⟫_ℂ)

lemma majOf_eq {n ν : Type*} [Fintype n] [DecidableEq n] (f : ν → Matrix n n ℂ) (μ : ν)
    (s : Fin 2) : majOf f (μ, s) = phm s • f μ + star (phm s) • (f μ)ᴴ := by
  fin_cases s
  · simp [majOf, phm]
  · have h : majOf f (μ, 1) = Complex.I • ((f μ)ᴴ - f μ) := by simp [majOf]
    simp only [Fin.mk_one, Fin.isValue, h, phm, one_ne_zero, ite_false, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, smul_sub, neg_smul]
    rw [sub_eq_neg_add]

/-- A sum of standard modes and its adjoint, as an annihilator and a creator. -/
lemma sum_tw {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N] (s : Fin n → Bool) (c : Fin n → ℂ)
    (b : Fin n → Matrix N N ℂ) :
    ∑ j, c j • (if s j then b j else (b j)ᴴ) + (∑ j, c j • (if s j then b j else (b j)ᴴ))ᴴ =
      ∑ j, (tw (s j) (c j) • b j + star (tw (s j) (c j)) • (b j)ᴴ) := by
  rw [conjTranspose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : s j <;> simp [h, tw, add_comm]

lemma an_add_cr {n : ℕ} (v : Fin n → ℂ) : Free.an v + Free.cr (star v) =
    ∑ j, (v j • jw j + star (v j) • (jw j)ᴴ) := by
  rw [Free.an, Free.cr, ← Finset.sum_add_distrib]; rfl

lemma Uf_mode (p : Fin L) : T.Ufᴴ * D.ann (u p) * T.Uf =
    (∑ j, ⟪T.K.u (T.br j), u p⟫_ℂ • T.cb j) ⊗ₖ 1 +
      pb m T.a ⊗ₖ ∑ k, ⟪T.K.u (T.dk k), u p⟫_ℂ • T.xd k := by
  have hbr : ∀ j : Fin T.a, T.Ufᴴ * D.ann (T.K.u (T.br j)) * T.Uf = T.cb j ⊗ₖ 1 := fun j => by
    rw [← T.Uf_bright j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul,
      Matrix.mul_assoc, T.Uf_left, Matrix.mul_one]
  have hdk : ∀ j : Fin (L - T.a), T.Ufᴴ * D.ann (T.K.u (T.dk j)) * T.Uf =
      pb m T.a ⊗ₖ T.xd j := fun j => by
    rw [← T.Uf_dark j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul,
      Matrix.mul_assoc, T.Uf_left, Matrix.mul_one]
  conv_lhs => rw [← T.K.u.sum_repr' (u p)]
  rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_lohi T.le, sum_kron, kron_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker]
    exact congrArg _ (hbr j)
  · rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, kronecker_smul]
    exact congrArg _ (hdk j)

/-- **A Majorana operator of the rotated frame in the split basis.** -/
theorem Uf_majU (q : (Fin m ⊕ Fin L) × Fin 2) :
    T.Ufᴴ * D.majU u q * T.Uf = fac (T.brV u q) (T.dkV u q) := by
  obtain ⟨μ, s⟩ := q
  have hmaj : T.Ufᴴ * D.majU u (μ, s) * T.Uf = phm s • (T.Ufᴴ * D.modes u μ * T.Uf) +
      (phm s • (T.Ufᴴ * D.modes u μ * T.Uf))ᴴ := by
    rw [majU, majOf_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, conjTranspose_smul]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hmaj, fac, an_add_cr, an_add_cr]
  rcases μ with α | p
  · have hd : T.Ufᴴ * D.modes u (.inl α) * T.Uf = (d α : Op m T.a) ⊗ₖ 1 := by
      have hi : T.Uf * ((d α : Op m T.a) ⊗ₖ 1) * T.Ufᴴ = (d α : Op m L) := T.Uf_imp (jw α)
      show T.Ufᴴ * (d α : Op m L) * T.Uf = _
      rw [← hi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.Uf_left, Matrix.one_mul,
        Matrix.mul_assoc, T.Uf_left, Matrix.mul_one]
    have hB : brF (∑ j, (T.brV u (.inl α, s) j • jw j + star (T.brV u (.inl α, s) j) • (jw j)ᴴ)) =
        phm s • (d α : Op m T.a) + star (phm s) • (d α)ᴴ := by
      rw [Fin.sum_univ_add]
      simp only [brV, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, star_zero,
        add_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
      simp only [ite_true, brF_add, brF_smul, brF_conj, brF_imp]
    rw [hd, hB]
    simp only [dkV, Pi.zero_apply, zero_smul, star_zero, add_zero, Finset.sum_const_zero,
      kronecker_zero]
    rw [conjTranspose_smul, kron_one_conj, add_kronecker, smul_kronecker, smul_kronecker]
  · have hm : D.modes u (.inr p) = D.ann (u p) := rfl
    have hB : brF (∑ j, (T.brV u (.inr p, s) j • jw j + star (T.brV u (.inr p, s) j) • (jw j)ᴴ)) =
        phm s • (∑ j, ⟪T.K.u (T.br j), u p⟫_ℂ • T.cb j) +
          (phm s • ∑ j, ⟪T.K.u (T.br j), u p⟫_ℂ • T.cb j)ᴴ := by
      have h1 : phm s • (∑ j, ⟪T.K.u (T.br j), u p⟫_ℂ • T.cb (m := m) j) =
          ∑ j, (phm s * ⟪T.K.u (T.br j), u p⟫_ℂ) • (if T.sb j then
            (parity (Fin m) ⊗ₖ jw j : Op m T.a) else (parity (Fin m) ⊗ₖ jw j)ᴴ) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        show cs T.sb j = _
        unfold cs
        split_ifs
        · rfl
        · rw [conjTranspose_kronecker, parity_conj]
      rw [h1, sum_tw, Fin.sum_univ_add]
      simp only [brV, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, star_zero,
        add_zero, Finset.sum_const_zero, zero_add, brF_sum, brF_add, brF_smul, brF_conj, brF_bath]
    have hK : (∑ j, (T.dkV u (.inr p, s) j • jw j + star (T.dkV u (.inr p, s) j) • (jw j)ᴴ)) =
        phm s • (∑ k, ⟪T.K.u (T.dk k), u p⟫_ℂ • T.xd k) +
          (phm s • ∑ k, ⟪T.K.u (T.dk k), u p⟫_ℂ • T.xd k)ᴴ := by
      have h1 : phm s • (∑ k, ⟪T.K.u (T.dk k), u p⟫_ℂ • T.xd k) =
          ∑ k, (phm s * ⟪T.K.u (T.dk k), u p⟫_ℂ) • (if T.sd k then jw k else (jw k)ᴴ) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]; rfl
      rw [h1, sum_tw]
      rfl
    rw [hm, T.Uf_mode, hB, hK, smul_add, conjTranspose_add, add_kronecker, kronecker_add,
      conjTranspose_smul, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, pb_conj]
    simp only [smul_kronecker, kronecker_smul]
    abel

/-- **A Hermitian Majorana monomial in the split basis** is a sum over `4^|S|` choices of bright
    factors and dark words. -/
theorem Uf_hmono_terms (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    T.Ufᴴ * hmono (D.majU u) S * T.Uf = ∑ s : Fin (terms (ord S)).length,
      (hph S • brT (T.brV u) (terms (ord S))[s]) ⊗ₖ
        Free.word (dkW (T.dkV u) (terms (ord S))[s]) := by
  have hl : ∀ l : List ((Fin m ⊕ Fin L) × Fin 2), T.Ufᴴ * (l.map (D.majU u)).prod * T.Uf =
      (l.map fun q => fac (T.brV u q) (T.dkV u q)).prod := by
    intro l
    induction l with
    | nil => simp [T.Uf_left]
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih, ← T.Uf_majU u q]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T.Uf, T.Uf_right, Matrix.one_mul]
  rw [hmono, Matrix.mul_smul, Matrix.smul_mul, mono, lprod, hl, prod_fac]
  rw [← Fin.sum_univ_fun_getElem (terms (ord S)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => (smul_kronecker _ _ _).symm

lemma tw_norm (b : Bool) (z : ℂ) : ‖tw b z‖ = ‖z‖ := by
  unfold tw; split_ifs
  · rfl
  · exact norm_star z

lemma phm_norm (s : Fin 2) : ‖phm s‖ = 1 := by unfold phm; split_ifs <;> simp

lemma phm_gauss (s : Fin 2) : phm s ∈ Arith.gauss := by
  unfold phm; split_ifs
  exacts [Arith.gauss.one_mem, Arith.gauss.neg_mem Arith.I_mem_gauss]

lemma sum_inner_sq (p : Fin L) : ∑ j, ‖⟪T.K.u (T.br j), u p⟫_ℂ‖ ^ 2 +
    ∑ k, ‖⟪T.K.u (T.dk k), u p⟫_ℂ‖ ^ 2 = 1 := by
  have h := T.K.u.sum_sq_norm_inner_right (u p)
  rw [sum_lohi T.le, u.orthonormal.1 p, one_pow] at h
  exact h

/-- The bright coefficients are normalized. -/
lemma brV_norm (q : (Fin m ⊕ Fin L) × Fin 2) : ∑ j, ‖T.brV u q j‖ ^ 2 ≤ 1 := by
  obtain ⟨α | p, s⟩ := q
  · rw [Fin.sum_univ_add]
    simp only [brV, Fin.append_left, Fin.append_right, Pi.zero_apply, norm_zero]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp [phm_norm]
  · rw [Fin.sum_univ_add]
    simp only [brV, Fin.append_left, Fin.append_right, Pi.zero_apply, norm_zero, tw_norm, norm_mul,
      phm_norm, one_mul]
    have := T.sum_inner_sq u p
    have h0 : 0 ≤ ∑ k, ‖⟪T.K.u (T.dk k), u p⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_add]
    linarith

/-- The dark coefficients are normalized. -/
lemma dkV_norm (q : (Fin m ⊕ Fin L) × Fin 2) : ∑ k, ‖T.dkV u q k‖ ^ 2 ≤ 1 := by
  obtain ⟨α | p, s⟩ := q
  · simp [dkV]
  · simp only [dkV, tw_norm, norm_mul, phm_norm, one_mul]
    have := T.sum_inner_sq u p
    have h0 : 0 ≤ ∑ j, ‖⟪T.K.u (T.br j), u p⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

end DarkForm

end ImpurityComplexity.Jiang
