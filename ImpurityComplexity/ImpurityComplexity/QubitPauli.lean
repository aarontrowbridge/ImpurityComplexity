import ImpurityComplexity.Dqc1Circuit

/-!
# Qubits, Pauli strings and the Jordan–Wigner relation

The occupation basis `Finset κ` is the computational basis of one qubit per mode, and
`tens f = ⊗_p f p` acts on it by the tensor-product formula; it is multiplicative, unital and
compatible with `ᴴ` (`tens_mul`, `tens_one`, `tens_conj`). The project's annihilators are
Jordan–Wigner strings: `b_p = Z_{<p} ⊗ |0⟩⟨1|_p` (`jw_eq`), and on the Fock space of the model,
with the impurity modes first, `d_α` and `c_p` are a `Z`-string times a lowering operator (for
`c_p`, a raising operator when `ε_p ≤ 0`) (`d_eq`, `c_eq`). The impurity Majorana monomials are
Pauli strings up to a sign (`pimp_pauli`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace Qubit

/-! ## One qubit -/

/-- Operators on one qubit; the basis vector `0` is the empty mode, `1` the occupied one. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrices. -/
def sx : M2 := !![0, 1; 1, 0]
def sy : M2 := !![0, -Complex.I; Complex.I, 0]
def sz : M2 := !![1, 0; 0, -1]

/-- The lowering operator `|0⟩⟨1|` and the projectors on `|0⟩` and `|1⟩`. -/
def lo : M2 := !![0, 1; 0, 0]
def p0 : M2 := !![1, 0; 0, 0]
def p1 : M2 := !![0, 0; 0, 1]

/-- The Hadamard and phase gates and `R_z(θ) = e^{-i θ Z/2}`. -/
noncomputable def hd : M2 := !![((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹; ((√2 : ℝ) : ℂ)⁻¹,
  -((√2 : ℝ) : ℂ)⁻¹]
def sgate : M2 := !![1, 0; 0, Complex.I]
noncomputable def rz (θ : ℝ) : M2 :=
  !![Complex.exp (-(θ / 2 * Complex.I)), 0; 0, Complex.exp (θ / 2 * Complex.I)]

/-- The Pauli matrices `1, X, Y, Z`. -/
def pauli : Fin 4 → M2 := ![1, sx, sy, sz]

lemma m2_ext {u v : M2} (h00 : u 0 0 = v 0 0) (h01 : u 0 1 = v 0 1) (h10 : u 1 0 = v 1 0)
    (h11 : u 1 1 = v 1 1) : u = v := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-! ## The tensor-product formula -/

section Tensor

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The occupation of the mode `p` in the basis state `S`. -/
def bit (p : κ) (S : Finset κ) : Fin 2 := if p ∈ S then 1 else 0

/-- The basis states are the bit strings. -/
def bits : Finset κ ≃ (κ → Fin 2) where
  toFun S p := bit p S
  invFun x := Finset.univ.filter fun p => x p = 1
  left_inv S := by ext p; by_cases h : p ∈ S <;> simp [bit, h]
  right_inv x := by
    funext p
    have : ∀ a : Fin 2, (if a = 1 then 1 else 0 : Fin 2) = a := by decide
    simpa [bit] using this (x p)

lemma bit_inj {S T : Finset κ} (h : ∀ p, bit p S = bit p T) : S = T :=
  bits.injective (funext h)

lemma sum_prod_bit {R : Type*} [CommSemiring R] (F : κ → Fin 2 → R) :
    ∑ S : Finset κ, ∏ p, F p (bit p S) = ∏ p, ∑ c, F p c := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv bits _ _ fun S => rfl

/-- **The tensor product** `⊗_p f p` on the space with basis `Finset κ`. -/
def tens (f : κ → M2) : Matrix (Finset κ) (Finset κ) ℂ := fun S T => ∏ p, f p (bit p S) (bit p T)

lemma tens_apply (f : κ → M2) (S T : Finset κ) : tens f S T = ∏ p, f p (bit p S) (bit p T) := rfl

lemma tens_mul (f g : κ → M2) : tens f * tens g = tens (f * g) := by
  ext S U
  rw [Matrix.mul_apply, tens_apply]
  simp only [tens_apply, ← Finset.prod_mul_distrib, Pi.mul_apply, Matrix.mul_apply]
  exact sum_prod_bit fun p c => f p (bit p S) c * g p c (bit p U)

lemma tens_one : tens (1 : κ → M2) = 1 := by
  ext S T
  rw [tens_apply, Matrix.one_apply]
  simp only [Pi.one_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : S = T
  · simp [h]
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h,
      ite_eq_right_iff.mpr fun h' => absurd (bit_inj h') h]

lemma tens_conj (f : κ → M2) : (tens f)ᴴ = tens fun p => (f p)ᴴ := by
  ext S T
  rw [conjTranspose_apply, tens_apply, tens_apply, star_prod]
  rfl

lemma tens_smul (c : κ → ℂ) (f : κ → M2) : tens (fun p => c p • f p) = (∏ p, c p) • tens f := by
  ext S T
  simp [tens_apply, Finset.prod_mul_distrib]

lemma tens_update_apply (f : κ → M2) (j : κ) (w : M2) (S T : Finset κ) :
    tens (Function.update f j w) S T =
      w (bit j S) (bit j T) * ∏ p ∈ Finset.univ.erase j, f p (bit p S) (bit p T) := by
  rw [tens_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]

lemma tens_update_add (f : κ → M2) (j : κ) (u v : M2) :
    tens (Function.update f j (u + v)) =
      tens (Function.update f j u) + tens (Function.update f j v) := by
  ext S T
  simp only [Matrix.add_apply, tens_update_apply, add_mul]

lemma tens_update_smul (f : κ → M2) (j : κ) (c : ℂ) (u : M2) :
    tens (Function.update f j (c • u)) = c • tens (Function.update f j u) := by
  ext S T
  simp only [Matrix.smul_apply, tens_update_apply, smul_eq_mul, mul_assoc]

lemma tens_update_zero (f : κ → M2) (j : κ) : tens (Function.update f j 0) = 0 := by
  ext S T
  simp [tens_update_apply]

lemma tens_update_eq (f : κ → M2) (j : κ) : tens (Function.update f j (f j)) = tens f := by
  rw [Function.update_eq_self]

lemma off_diag {u : M2} (h01 : u 0 1 = 0) (h10 : u 1 0 = 0) {a b : Fin 2} (h : a ≠ b) :
    u a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- A tensor product of diagonal operators is diagonal. -/
lemma tens_diag {f : κ → M2} (hf : ∀ p, f p 0 1 = 0 ∧ f p 1 0 = 0) (S T : Finset κ) :
    tens f S T = if S = T then ∏ p, f p (bit p S) (bit p S) else 0 := by
  split_ifs with h
  · rw [h, tens_apply]
  · obtain ⟨p, hp⟩ : ∃ p, bit p S ≠ bit p T := by
      by_contra hc; push Not at hc; exact h (bit_inj hc)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (off_diag (hf p).1 (hf p).2 hp)

lemma sz_bit (p : κ) (S : Finset κ) : sz (bit p S) (bit p S) = if p ∈ S then -1 else 1 := by
  by_cases h : p ∈ S <;> simp [bit, h, sz]

lemma one_bit (p : κ) (S : Finset κ) : (1 : M2) (bit p S) (bit p S) = 1 := by simp

end Tensor

/-! ## The Jordan–Wigner relation -/

section JW

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- `(-1)^{|S|} = ⊗_p Z_p`. -/
lemma parity_eq : parity κ = tens fun _ => sz := by
  ext S T
  rw [tens_diag (fun _ => ⟨by simp [sz], by simp [sz]⟩), parity, diagonal_apply]
  split_ifs with h
  · simp only [sz_bit]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · rfl

/-- The Jordan–Wigner string of the mode `p`: `Z` on the modes before `p`, `a` on `p`. -/
def jwStr (p : κ) (a : M2) : κ → M2 := Function.update (fun q => if q < p then sz else 1) p a

lemma jwStr_conj (p : κ) (a : M2) : (fun q => (jwStr p a q)ᴴ) = jwStr p aᴴ := by
  funext q
  rw [jwStr, jwStr, Function.update_apply, Function.update_apply]
  split_ifs <;> simp [sz, ← Matrix.ext_iff, Fin.forall_fin_two]

lemma zstr_bit (p q : κ) (S : Finset κ) :
    (if q < p then sz else 1 : M2) (bit q S) (bit q S) =
      if q ∈ S.filter (· < p) then -1 else 1 := by
  by_cases h : q < p <;> by_cases hq : q ∈ S <;> simp [h, hq, bit, sz]

/-- **Jordan–Wigner.** The project's annihilator is `b_p = Z_{<p} ⊗ |0⟩⟨1|_p`. -/
theorem jw_eq (p : κ) : jw p = tens (jwStr p lo) := by
  ext S T
  rw [jwStr, tens_update_apply]
  have hz : ∀ q, (if q < p then sz else 1 : M2) 0 1 = 0 ∧ (if q < p then sz else 1 : M2) 1 0 = 0 :=
    fun q => by split_ifs <;> simp [sz]
  by_cases hpS : p ∈ S
  · have h1 : ∀ x, lo 1 x = 0 := fun x => by fin_cases x <;> rfl
    have hb : bit p S = 1 := by simp [bit, hpS]
    simp [jw, hpS, hb, h1]
  by_cases hpT : p ∈ T
  · have hlo : lo (bit p S) (bit p T) = 1 := by simp [bit, hpS, hpT, lo]
    rw [hlo, one_mul]
    by_cases hT : T = insert p S
    · subst hT
      have e : ∀ q ∈ Finset.univ.erase p, (if q < p then sz else 1 : M2) (bit q S)
          (bit q (insert p S)) = if q ∈ S.filter (· < p) then -1 else 1 := fun q hq => by
        have hqp := Finset.ne_of_mem_erase hq
        have : bit q (insert p S) = bit q S := by simp [bit, hqp]
        rw [this, zstr_bit]
      have hset : Finset.univ.erase p ∩ S.filter (· < p) = S.filter (· < p) := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne, trivial⟩, h1, h2⟩
      rw [Finset.prod_congr rfl e, Finset.prod_ite_mem, Finset.prod_const, hset]
      simp [jw, hpS, sgn]
    · obtain ⟨q, hqp, hq⟩ : ∃ q, q ≠ p ∧ bit q S ≠ bit q T := by
        by_contra hc
        push Not at hc
        refine hT (bit_inj fun q => ?_)
        by_cases hqp : q = p
        · subst hqp; simp [bit, hpT]
        · rw [← hc q hqp]; simp [bit, hqp]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)
        (off_diag (hz q).1 (hz q).2 hq)]
      simp [jw, hT]
  · have : T ≠ insert p S := fun h => hpT (h ▸ Finset.mem_insert_self p S)
    have h0 : lo (bit p S) (bit p T) = 0 := by simp [bit, hpS, hpT, lo]
    rw [h0, zero_mul]
    simp only [jw]
    rw [ite_eq_right_iff]
    exact fun h => absurd h.2 this

lemma jw_conj_eq (p : κ) : (jw p)ᴴ = tens (jwStr p loᴴ) := by
  rw [jw_eq, tens_conj, jwStr_conj]

lemma lo_add : lo + loᴴ = sx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, sx]

lemma lo_sub : Complex.I • (loᴴ - lo) = sy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, sy]

end JW

/-! ## Pauli strings -/

section Pauli

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The product of two Pauli matrices is a Pauli matrix times `pph a b`. -/
def pmul : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The phase of the product of two Pauli matrices. -/
def pph : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

lemma pauli_mul (a b : Fin 4) : pauli a * pauli b = pph a b • pauli (pmul a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, pph, pmul, sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two]

lemma pph_pow (a b : Fin 4) : pph a b ^ 4 = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pph, pow_succ, Complex.I_mul_I]

lemma pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli, sx, sy, sz]

lemma pauli_sq (a : Fin 4) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli string `⊗_p σ_{a p}` on one register. -/
def pw (a : κ → Fin 4) : Matrix (Finset κ) (Finset κ) ℂ := tens fun p => pauli (a p)

lemma pw_herm (a : κ → Fin 4) : (pw a)ᴴ = pw a := by
  rw [pw, tens_conj]; simp only [pauli_herm]

lemma pw_sq (a : κ → Fin 4) : pw a * pw a = 1 := by
  rw [pw, tens_mul, ← tens_one]; congr 1; funext p; exact pauli_sq (a p)

lemma pw_mul (a b : κ → Fin 4) :
    pw a * pw b = (∏ p, pph (a p) (b p)) • pw fun p => pmul (a p) (b p) := by
  rw [pw, pw, tens_mul, pw, ← tens_smul]
  congr 1; funext p; exact pauli_mul _ _

lemma pw_zero : pw (0 : κ → Fin 4) = 1 := by
  rw [pw, ← tens_one]; rfl

/-- Pauli strings with a phase `c`, `c⁴ = 1`. -/
def IsPW (M : Matrix (Finset κ) (Finset κ) ℂ) : Prop :=
  ∃ (c : ℂ) (a : κ → Fin 4), c ^ 4 = 1 ∧ M = c • pw a

lemma isPW_one : IsPW (1 : Matrix (Finset κ) (Finset κ) ℂ) := ⟨1, 0, by simp, by simp [pw_zero]⟩

lemma IsPW.mul {M N : Matrix (Finset κ) (Finset κ) ℂ} (hM : IsPW M) (hN : IsPW N) :
    IsPW (M * N) := by
  obtain ⟨c, a, hc, rfl⟩ := hM
  obtain ⟨c', b, hc', rfl⟩ := hN
  refine ⟨c * c' * ∏ p, pph (a p) (b p), fun p => pmul (a p) (b p), ?_, ?_⟩
  · rw [mul_pow, mul_pow, hc, hc', ← Finset.prod_pow]; simp [pph_pow]
  · rw [smul_mul_smul_comm, pw_mul, smul_smul]

lemma IsPW.smul {M : Matrix (Finset κ) (Finset κ) ℂ} (hM : IsPW M) {c : ℂ} (hc : c ^ 4 = 1) :
    IsPW (c • M) := by
  obtain ⟨c', a, hc', rfl⟩ := hM
  exact ⟨c * c', a, by rw [mul_pow, hc, hc', one_mul], by rw [smul_smul]⟩

/-- A Hermitian Pauli string with a phase has the sign `±1`. -/
lemma IsPW.sign {M : Matrix (Finset κ) (Finset κ) ℂ} (hM : IsPW M) (hH : Mᴴ = M) :
    ∃ (s : ℝ) (a : κ → Fin 4), (s = 1 ∨ s = -1) ∧ M = (s : ℂ) • pw a := by
  obtain ⟨c, a, hc, rfl⟩ := hM
  have h1 : (star c - c) • (1 : Matrix (Finset κ) (Finset κ) ℂ) = 0 := by
    have e := congrArg (· * pw a) hH
    simp only [conjTranspose_smul, pw_herm, smul_mul_assoc, pw_sq] at e
    rw [sub_smul, e, sub_self]
  have h2 : star c = c := by
    have h3 := congrFun (congrFun h1 ∅) ∅
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
      sub_eq_zero] at h3
    exact h3
  have hre : c = (c.re : ℂ) := (Complex.conj_eq_iff_re.mp h2).symm
  have h4 : c.re ^ 4 = 1 := by
    have := hc; rw [hre, ← Complex.ofReal_pow] at this; exact_mod_cast this
  have h5 : c.re * c.re = 1 := by
    have h6 : (c.re * c.re - 1) * (c.re * c.re + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h6 with h | h
    · linarith
    · nlinarith [mul_self_nonneg c.re]
  exact ⟨c.re, a, mul_self_eq_one_iff.mp h5, by rw [← hre]⟩

end Pauli

/-! ## Impurity Majorana monomials -/

section Majorana

variable {m : ℕ}

/-- The Pauli string of the Majorana operator `γ_{α a}`: `Z` before `α`, `X` or `Y` on `α`. -/
def mjIdx (i : Fin m × Fin 2) : Fin m → Fin 4 :=
  fun q => if q = i.1 then (if i.2 = 0 then 1 else 2) else if q < i.1 then 3 else 0

lemma jwStr_pauli (α : Fin m) (a : Fin 2) (u : M2) (hu : u = pauli (if a = 0 then 1 else 2)) :
    jwStr α u = fun q => pauli (mjIdx (α, a) q) := by
  funext q
  rw [jwStr, Function.update_apply, mjIdx]
  by_cases h : q = α
  · simp [h, hu]
  · by_cases h' : q < α <;> simp [h, h', pauli]

/-- **The impurity Majorana operators are Pauli strings:** `γ_{α 0} = Z_{<α} X_α`,
    `γ_{α 1} = Z_{<α} Y_α`. -/
theorem majImp_eq (i : Fin m × Fin 2) : majImp m i = pw (mjIdx i) := by
  obtain ⟨α, a⟩ := i
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [pw, majImp, majOf_zero, jw_conj_eq, jw_eq, jwStr, jwStr, ← tens_update_add, ← jwStr,
      lo_add, jwStr_pauli α 0 sx (by simp [pauli])]
  · rw [pw, majImp, majOf_one, jw_conj_eq, jw_eq, jwStr, jwStr, sub_eq_add_neg,
      ← neg_one_smul ℂ (tens _), ← tens_update_smul, ← tens_update_add, ← tens_update_smul,
      ← jwStr, neg_one_smul, ← sub_eq_add_neg, lo_sub, jwStr_pauli α 1 sy (by simp [pauli])]

lemma isPW_mono (S : Finset (Fin m × Fin 2)) : IsPW (mono (majImp m) S) := by
  rw [mono, lprod]
  induction (ord S) with
  | nil => exact isPW_one
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact IsPW.mul ⟨1, mjIdx i, by simp, by rw [one_smul, majImp_eq]⟩ ih

/-- **Impurity Majorana monomials are signed Pauli strings**, and not the identity for
    `S ≠ ∅`. -/
theorem pimp_pauli (S : Finset (Fin m × Fin 2)) :
    ∃ (s : ℝ) (a : Fin m → Fin 4), (s = 1 ∨ s = -1) ∧ pimp S = (s : ℂ) • pw a ∧
      (S ≠ ∅ → a ≠ 0) := by
  have hW : IsPW (pimp S) := by
    refine (isPW_mono S).smul ?_
    unfold hph; split_ifs <;> simp [pow_succ, Complex.I_mul_I]
  obtain ⟨s, a, hs, he⟩ := hW.sign (pimp_isHermitian S).eq
  refine ⟨s, a, hs, he, fun hS ha => ?_⟩
  have ht := majImp_majorana.trace_hmono even_card_maj hS
  rw [← pimp, he, ha, pw_zero, trace_smul, trace_one, smul_eq_mul] at ht
  have hd : (Fintype.card (Finset (Fin m)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rcases hs with rfl | rfl <;> simp_all

end Majorana

/-! ## The Fock space of the model -/

section Fock

variable {m L : ℕ}

/-- The modes of the model: the impurity spin-orbitals, then the bath levels. -/
abbrev Mode (m L : ℕ) := Fin m ⊕ Fin L

/-- `⊗_j F j` on the Fock space of the model. -/
def tensO (F : Mode m L → M2) : Op m L := tens (F ∘ Sum.inl) ⊗ₖ tens (F ∘ Sum.inr)

lemma upd_inl_inl (F : Mode m L → M2) (α : Fin m) (w : M2) :
    Function.update F (.inl α) w ∘ Sum.inl = Function.update (F ∘ Sum.inl) α w :=
  Function.update_comp_eq_of_injective F Sum.inl_injective α w

lemma upd_inl_inr (F : Mode m L → M2) (α : Fin m) (w : M2) :
    Function.update F (.inl α) w ∘ Sum.inr = F ∘ Sum.inr :=
  Function.update_comp_eq_of_forall_ne F w fun _ => Sum.inr_ne_inl

lemma upd_inr_inr (F : Mode m L → M2) (p : Fin L) (w : M2) :
    Function.update F (.inr p) w ∘ Sum.inr = Function.update (F ∘ Sum.inr) p w :=
  Function.update_comp_eq_of_injective F Sum.inr_injective p w

lemma upd_inr_inl (F : Mode m L → M2) (p : Fin L) (w : M2) :
    Function.update F (.inr p) w ∘ Sum.inl = F ∘ Sum.inl :=
  Function.update_comp_eq_of_forall_ne F w fun _ => Sum.inl_ne_inr

lemma tensO_mul (F G : Mode m L → M2) : tensO F * tensO G = tensO (F * G) := by
  rw [tensO, tensO, tensO, ← mul_kronecker_mul, tens_mul, tens_mul]; rfl

lemma tensO_one : tensO (1 : Mode m L → M2) = 1 := by
  rw [tensO]
  exact (congrArg₂ (· ⊗ₖ ·) tens_one tens_one).trans one_kronecker_one

lemma tensO_conj (F : Mode m L → M2) : (tensO F)ᴴ = tensO fun j => (F j)ᴴ := by
  rw [tensO, tensO, conjTranspose_kronecker, tens_conj, tens_conj]; rfl

lemma tensO_update_add (F : Mode m L → M2) (j : Mode m L) (u v : M2) :
    tensO (Function.update F j (u + v)) =
      tensO (Function.update F j u) + tensO (Function.update F j v) := by
  cases j with
  | inl α => simp only [tensO, upd_inl_inl, upd_inl_inr, tens_update_add, add_kronecker]
  | inr p => simp only [tensO, upd_inr_inr, upd_inr_inl, tens_update_add, kronecker_add]

lemma tensO_update_smul (F : Mode m L → M2) (j : Mode m L) (c : ℂ) (u : M2) :
    tensO (Function.update F j (c • u)) = c • tensO (Function.update F j u) := by
  cases j with
  | inl α => simp only [tensO, upd_inl_inl, upd_inl_inr, tens_update_smul, smul_kronecker]
  | inr p => simp only [tensO, upd_inr_inr, upd_inr_inl, tens_update_smul, kronecker_smul]

lemma tensO_update_zero (F : Mode m L → M2) (j : Mode m L) :
    tensO (Function.update F j 0) = 0 := by
  cases j with
  | inl α => simp only [tensO, upd_inl_inl, upd_inl_inr, tens_update_zero, zero_kronecker]
  | inr p => simp only [tensO, upd_inr_inr, upd_inr_inl, tens_update_zero, kronecker_zero]

lemma tensO_smul (c : Mode m L → ℂ) (F : Mode m L → M2) :
    tensO (fun j => c j • F j) = (∏ j, c j) • tensO F := by
  rw [tensO, tensO, Fintype.prod_sum_type]
  have h1 := tens_smul (fun α => c (.inl α)) (F ∘ Sum.inl)
  have h2 := tens_smul (fun p => c (.inr p)) (F ∘ Sum.inr)
  simp only [Function.comp_def] at h1 h2 ⊢
  rw [h1, h2, smul_kronecker, kronecker_smul, smul_smul]

/-- An impurity operator `X ⊗ 1`. -/
lemma imp_tens (f : Fin m → M2) : (imp (tens f) : Op m L) = tensO (Sum.elim f 1) := by
  rw [imp, tensO, Sum.elim_comp_inl, Sum.elim_comp_inr, tens_one]

/-- The position of a mode in the Jordan–Wigner order: the impurity modes first. -/
def jwPos : Mode m L → ℕ
  | .inl α => α
  | .inr p => m + p

/-- The Jordan–Wigner string of the mode `j`: `Z` on the modes before `j`, `a` on `j`. -/
def jwO (j : Mode m L) (a : M2) : Mode m L → M2 :=
  Function.update (fun k => if jwPos k < jwPos j then sz else 1) j a

/-- **Jordan–Wigner relation for the impurity modes:** `d_α = Z_{<α} ⊗ |0⟩⟨1|_α`. -/
theorem d_eq (α : Fin m) : (d α : Op m L) = tensO (jwO (.inl α) lo) := by
  rw [d, jw_eq, imp_tens]
  congr 1
  funext k
  cases k with
  | inl β =>
    simp only [Sum.elim_inl, jwO, jwStr, Function.update_apply, Sum.inl.injEq, jwPos, Fin.lt_def]
    split_ifs <;> simp_all
  | inr q =>
    have : ¬ m + (q : ℕ) < α := by omega
    simp [jwO, jwPos, this]

/-- **Jordan–Wigner relation for the bath modes:** `c_p = Z_{imp} Z_{<p} ⊗ |0⟩⟨1|_p`, with the
    raising operator `|1⟩⟨0|_p` for `ε_p ≤ 0`. -/
theorem c_eq (D : DiscreteModel m L) (p : Fin L) :
    D.c p = tensO (jwO (.inr p) (if 0 < D.ε p then lo else loᴴ)) := by
  have e : D.c₀ p = tens (jwStr p (if 0 < D.ε p then lo else loᴴ)) := by
    rw [c₀]; split_ifs
    · exact jw_eq p
    · exact jw_conj_eq p
  rw [c, e, parity_eq, tensO]
  congr 2
  · funext β
    have : jwPos (.inl β : Mode m L) < jwPos (.inr p : Mode m L) := by simp [jwPos]; omega
    simp [jwO, this]
  · funext q
    simp only [Function.comp_apply, jwO, jwStr, Function.update_apply, Sum.inr.injEq, jwPos,
      Fin.lt_def, Nat.add_lt_add_iff_left]

/-- The Pauli string `⊗_j σ_{a j}` on the Fock space. -/
def pstr (a : Mode m L → Fin 4) : Op m L := tensO fun j => pauli (a j)

lemma imp_pw (a : Fin m → Fin 4) : (imp (pw a) : Op m L) = pstr (Sum.elim a 0) := by
  rw [pw, imp_tens, pstr]
  congr 1; funext j; cases j <;> rfl

lemma pstr_herm (a : Mode m L → Fin 4) : (pstr a)ᴴ = pstr a := by
  rw [pstr, tensO_conj]; simp only [pauli_herm]

lemma pstr_sq (a : Mode m L → Fin 4) : pstr a * pstr a = 1 := by
  rw [pstr, tensO_mul, ← tensO_one]; congr 1; funext j; exact pauli_sq (a j)

end Fock

end Qubit

end ImpurityComplexity
