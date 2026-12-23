import ImpurityComplexity.FockRotation

/-!
# Free fermions

Creators `cr u = ∑ u_p b_p†` and annihilators `an v = ∑ v_p b_p` on the Fock space of `L` modes.
`G` is Gaussian with the single-particle matrix `M` (`IsGauss M G`) if `G c†(u) = c†(M u) G` and
`c(v) G = G c(Mᵀ v)`. The pull-through identities `exp_an` and `exp_cr` show that `e^{-z Q(h)}`,
`Q(h) = ∑ h_pq b_p† b_q`, is Gaussian with `M = e^{-z h}` (`isGauss_exp`), and products of Gaussians
are Gaussian. `IsGauss.trace_step` is Gaudin's identity: `Tr (G a₁ ⋯ a_n)` is a sum of two-point
contractions times traces with two operators fewer.
-/

namespace ImpurityComplexity.Free

set_option linter.unusedSectionVars false

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L : ℕ}

/-- The creator `c†(u) = ∑_p u_p b_p†`. -/
def cr (u : Fin L → ℂ) : Fock L := ∑ p, u p • (jw p)ᴴ

/-- The annihilator `c(v) = ∑_p v_p b_p`. -/
def an (v : Fin L → ℂ) : Fock L := ∑ p, v p • jw p

lemma cr_add (u u' : Fin L → ℂ) : cr (u + u') = cr u + cr u' := by
  simp [cr, add_smul, Finset.sum_add_distrib]

lemma an_add (v v' : Fin L → ℂ) : an (v + v') = an v + an v' := by
  simp [an, add_smul, Finset.sum_add_distrib]

lemma an_conjTranspose (v : Fin L → ℂ) : (an v)ᴴ = cr (star v) := by
  simp [an, cr, conjTranspose_sum, conjTranspose_smul]

lemma cr_single (p : Fin L) : cr (Pi.single p 1) = (jw p)ᴴ := by
  simp [cr, Pi.single_apply]

lemma an_single (p : Fin L) : an (Pi.single p 1) = jw p := by
  simp [an, Pi.single_apply]

/-- `{c(v), c†(u)} = v · u`. -/
lemma an_cr (v u : Fin L → ℂ) : an v * cr u + cr u * an v = (v ⬝ᵥ u) • 1 := by
  have h : ∀ p q, v p • jw p * u q • (jw q)ᴴ + u q • (jw q)ᴴ * v p • jw p =
      (v p * u q) • (if q = p then 1 else 0 : Fock L) := by
    intro p q
    rw [← jw_car q p, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (u q), smul_add, add_comm]
  simp only [an, cr, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => u i • (jw i)ᴴ * v x • jw x), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, h, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, dotProduct, Finset.sum_smul]

/-- `{c(v), c(v')} = 0`. -/
lemma an_an (v v' : Fin L → ℂ) : an v * an v' + an v' * an v = 0 := by
  have h : ∀ p q, v p • jw p * v' q • jw q + v' q • jw q * v p • jw p = 0 := by
    intro p q
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v' q), jw_anticomm, smul_neg,
      neg_add_cancel]
  simp only [an, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => v' i • jw i * v x • jw x), ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, h, Finset.sum_const_zero]

/-- `{c†(u), c†(u')} = 0`. -/
lemma cr_cr (u u' : Fin L → ℂ) : cr u * cr u' + cr u' * cr u = 0 := by
  have h := congrArg conjTranspose (an_an (star u') (star u))
  rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, an_conjTranspose,
    an_conjTranspose, star_star, star_star, conjTranspose_zero] at h

/-! ## Words -/

/-- A creator or an annihilator. -/
inductive Op (L : ℕ)
  | cr (u : Fin L → ℂ)
  | an (v : Fin L → ℂ)

namespace Op

/-- The operator on the Fock space. -/
def mat : Op L → Fock L
  | cr u => Free.cr u
  | an v => Free.an v

/-- The anticommutator, a multiple of the identity. -/
def anti : Op L → Op L → ℂ
  | cr u, an v => v ⬝ᵥ u
  | an v, cr u => v ⬝ᵥ u
  | _, _ => 0

lemma mat_anti (a b : Op L) : a.mat * b.mat + b.mat * a.mat = a.anti b • 1 := by
  cases a <;> cases b <;> simp [mat, anti, an_cr, cr_cr, an_an, add_comm]

end Op

/-- The product of the operators of a word. -/
def word (w : List (Op L)) : Fock L := (w.map Op.mat).prod

lemma word_cons (a : Op L) (w : List (Op L)) : word (a :: w) = a.mat * word w := by
  simp [word]

lemma sum_fin_cons {α β : Type*} [AddCommMonoid β] (b : α) (w : List α)
    (f : Fin (b :: w).length → β) : ∑ j, f j = f ⟨0, by simp⟩ + ∑ j : Fin w.length, f j.succ :=
  Fin.sum_univ_succ f

lemma getElem_cons_fin_succ {α : Type*} (b : α) (w : List α) (j : Fin w.length) :
    (b :: w)[j.succ] = w[j] := rfl

/-- Moving an operator through a word. -/
lemma mul_word (a : Op L) (w : List (Op L)) :
    a.mat * word w = ∑ j : Fin w.length, ((-1) ^ (j : ℕ) * a.anti w[j]) • word (w.eraseIdx j) +
      (-1 : ℂ) ^ w.length • (word w * a.mat) := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    have e : a.mat * b.mat = a.anti b • 1 - b.mat * a.mat := eq_sub_of_add_eq (a.mat_anti b)
    rw [sum_fin_cons, word_cons, ← Matrix.mul_assoc, e, sub_mul, Matrix.mul_assoc, ih]
    simp only [pow_zero, one_mul, List.eraseIdx_cons_zero, getElem_cons_fin_succ,
      Fin.val_succ, List.eraseIdx_cons_succ, word_cons, List.length_cons,
      Matrix.mul_add, Matrix.mul_sum, mul_smul_comm, smul_mul_assoc, pow_succ, Matrix.mul_assoc]
    rw [sub_eq_add_neg, add_assoc, neg_add, ← Finset.sum_neg_distrib]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul]; congr 1; ring
    · rw [← neg_smul]; congr 1; ring

/-! ## Gaussian operators -/

/-- `G` is Gaussian with the single-particle matrix `M`: `G c†(u) = c†(M u) G` and
    `c(v) G = G c(Mᵀ v)`. -/
structure IsGauss (M : Matrix (Fin L) (Fin L) ℂ) (G : Fock L) : Prop where
  cr : ∀ u, G * cr u = cr (M *ᵥ u) * G
  an : ∀ v, an v * G = G * an (Mᵀ *ᵥ v)

lemma isGauss_one : IsGauss (1 : Matrix (Fin L) (Fin L) ℂ) (1 : Fock L) :=
  ⟨fun u => by simp, fun v => by simp⟩

lemma IsGauss.mul {M₁ M₂ : Matrix (Fin L) (Fin L) ℂ} {G₁ G₂ : Fock L} (h₁ : IsGauss M₁ G₁)
    (h₂ : IsGauss M₂ G₂) : IsGauss (M₁ * M₂) (G₁ * G₂) where
  cr u := by rw [Matrix.mul_assoc, h₂.cr, ← Matrix.mul_assoc, h₁.cr, mulVec_mulVec,
    Matrix.mul_assoc]
  an v := by rw [← Matrix.mul_assoc, h₁.an, Matrix.mul_assoc, h₂.an, mulVec_mulVec,
    transpose_mul, Matrix.mul_assoc]

lemma quad_conjTranspose (h : Matrix (Fin L) (Fin L) ℂ) : (quad h)ᴴ = quad hᴴ := by
  simp only [quad, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [conjTranspose_apply]

/-- **Pull-through for annihilators.** `e^{-z Q(h)} c(v) = c((e^{z h})ᵀ v) e^{-z Q(h)}`. -/
theorem exp_an (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) (v : Fin L → ℂ) :
    exp (-(z • quad h)) * an v = an ((exp (z • h))ᵀ *ᵥ v) * exp (-(z • quad h)) := by
  simp only [an, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, exp_quad_jw,
    Finset.smul_sum, mulVec, dotProduct, transpose_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]

/-- **Pull-through for creators.** `c†(u) e^{-z Q(h)} = e^{-z Q(h)} c†(e^{z h} u)`. -/
theorem exp_cr (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) (u : Fin L → ℂ) :
    cr u * exp (-(z • quad h)) = exp (-(z • quad h)) * cr (exp (z • h) *ᵥ u) := by
  have e := congrArg conjTranspose (exp_an hᴴ (star z) (star u))
  have e1 : (exp (-(star z • quad hᴴ)))ᴴ = exp (-(z • quad h)) := by
    rw [← exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, quad_conjTranspose,
      conjTranspose_conjTranspose, star_star]
  have e2 : star ((exp (star z • hᴴ))ᵀ *ᵥ star u) = exp (z • h) *ᵥ u := by
    have : exp (star z • hᴴ) = (exp (z • h))ᴴ := by
      rw [← exp_conjTranspose, conjTranspose_smul]
    rw [this, star_mulVec, star_star]
    ext p
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rwa [conjTranspose_mul, conjTranspose_mul, an_conjTranspose, an_conjTranspose, star_star, e1,
    e2] at e

lemma exp_mul_exp_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    exp_zero]

lemma exp_neg_mul_exp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    exp (-A) * exp A = 1 := by
  simpa using exp_mul_exp_neg (-A)

/-- **`e^{-z Q(h)}` is Gaussian** with the single-particle matrix `e^{-z h}`. -/
theorem isGauss_exp (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) :
    IsGauss (exp (-(z • h))) (exp (-(z • quad h))) where
  cr u := by
    have e := exp_cr h z (exp (-(z • h)) *ᵥ u)
    rwa [mulVec_mulVec, exp_mul_exp_neg, one_mulVec, eq_comm] at e
  an v := by
    have e := exp_an h z ((exp (-(z • h)))ᵀ *ᵥ v)
    rwa [mulVec_mulVec, ← transpose_mul, exp_neg_mul_exp, transpose_one, one_mulVec,
      eq_comm] at e

/-- The exponentials fix the vacuum. -/
lemma exp_vac (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) :
    exp (-(z • quad h)) * Quench.vacB L = Quench.vacB L := by
  have h4 : SemiconjBy (Quench.vacB L) 0 (-(z • quad h)) := by
    show _ * _ = _ * _
    rw [neg_mul, smul_mul_assoc, quad_vacB]; simp
  have h5 : _ * _ = _ * _ := semiconj_exp h4
  rw [exp_zero, mul_one] at h5
  exact h5.symm

/-! ## Gaudin's identity -/

/-- The two-point contractions `⟨c†(u) c(v)⟩ = v · M (1 + M)⁻¹ u` and `⟨c(v) c†(u)⟩ =
    v · (1 + M)⁻¹ u` of a Gaussian operator with the single-particle matrix `M`. -/
noncomputable def contr (M : Matrix (Fin L) (Fin L) ℂ) : Op L → Op L → ℂ
  | .cr u, .an v => v ⬝ᵥ ((M * (1 + M)⁻¹) *ᵥ u)
  | .an v, .cr u => v ⬝ᵥ ((1 + M)⁻¹ *ᵥ u)
  | _, _ => 0

variable {M : Matrix (Fin L) (Fin L) ℂ} {G : Fock L}

lemma trace_pair {w : List (Op L)} (hw : Odd w.length) {a b : Op L} (hab : a.mat * G = G * b.mat) :
    trace (G * (a.mat * word w)) + trace (G * (b.mat * word w)) =
      ∑ j : Fin w.length, ((-1) ^ (j : ℕ) * a.anti w[j]) * trace (G * word (w.eraseIdx j)) := by
  have e : trace (G * (word w * a.mat)) = trace (G * (b.mat * word w)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hab, Matrix.mul_assoc]
  rw [mul_word, hw.neg_one_pow, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, e,
    Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- **Gaudin's identity.** For a word `a w` of even length,
    `Tr (G a w) = ∑_j (-1)^j ⟨a w_j⟩ Tr (G w_{≠ j})`. -/
theorem IsGauss.trace_step (hG : IsGauss M G) (hM : IsUnit (1 + M).det) (a : Op L)
    {w : List (Op L)} (hw : Odd w.length) :
    trace (G * word (a :: w)) =
      ∑ j : Fin w.length, ((-1) ^ (j : ℕ) * contr M a w[j]) * trace (G * word (w.eraseIdx j)) := by
  rw [word_cons]
  cases a with
  | cr u =>
    set x := (1 + M)⁻¹ *ᵥ u
    have hx : M *ᵥ x + x = u := by
      calc M *ᵥ x + x = (1 + M) *ᵥ x := by rw [add_mulVec, one_mulVec, add_comm]
        _ = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    have h1 : (Op.cr (M *ᵥ x)).mat * G = G * (Op.cr x).mat := (hG.cr x).symm
    have h2 := trace_pair hw h1
    have e : Free.cr u = Free.cr (M *ᵥ x) + Free.cr x := by rw [← cr_add, hx]
    simp only [Op.mat] at h2 ⊢
    rw [e, Matrix.add_mul, Matrix.mul_add, trace_add, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    cases w[j] with
    | cr u' => rfl
    | an v => simp only [Op.anti, contr, x, mulVec_mulVec]
  | an v =>
    set y := ((1 + M)⁻¹)ᵀ *ᵥ v
    have hy : y + Mᵀ *ᵥ y = v := by
      calc y + Mᵀ *ᵥ y = (1 + M)ᵀ *ᵥ y := by rw [transpose_add, transpose_one, add_mulVec,
            one_mulVec]
        _ = v := by rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hM, transpose_one,
            one_mulVec]
    have h1 : (Op.an y).mat * G = G * (Op.an (Mᵀ *ᵥ y)).mat := hG.an y
    have h2 := trace_pair hw h1
    have e : Free.an v = Free.an y + Free.an (Mᵀ *ᵥ y) := by rw [← an_add, hy]
    simp only [Op.mat] at h2 ⊢
    rw [e, Matrix.add_mul, Matrix.mul_add, trace_add, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    cases w[j] with
    | cr u => simp only [Op.anti, contr, y, mulVec_transpose, dotProduct_mulVec]
    | an v' => rfl

end ImpurityComplexity.Free
