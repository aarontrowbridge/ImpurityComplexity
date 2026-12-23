import ImpurityComplexity.DMFTFullModel

/-!
# Unitaries with prescribed overlaps of rows

For vectors `v_s ∈ ℂ^m`, `s ≤ N`, of norm at most one there are unitaries `W_s` on one finite
dimensional space and basis vectors `f`, `g_1, …, g_m` such that `W_s W_s'†` has the entries
`v_s(α) v̄_s'(α')` at `(g_α, g_α')` whenever `s ≠ s'`, and the entry `1` at `(f, f)`
(`exists_frames`). `W_s` is a reflection followed by a permutation. These unitaries replace the
clock at `β = 0`, where no state of a clock is preferred.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Complex ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-- The basis: two vectors `e`, `f`, and `N + 2` copies of a register with `m + 1` states. -/
abbrev Reg (N m : ℕ) : Type := Fin 2 ⊕ (Fin (N + 2) × Option (Fin m))

variable {N m : ℕ}

/-- The vector `f`. -/
def rf (N m : ℕ) : Reg N m := Sum.inl 1

/-- The vector `g_α`. -/
def rg (N : ℕ) (α : Fin m) : Reg N m := Sum.inr (0, some α)

/-- The number of the copy that belongs to `s`. -/
def cpy (N s : ℕ) : Fin (N + 2) := if h : s + 1 < N + 2 then ⟨s + 1, h⟩ else 0

/-- The normal vector `e - q` of the reflection that exchanges `e` with the unit vector
    `q = ∑ v(α) g_α + r g_0`. -/
def nvec (N : ℕ) (v : Fin m → ℂ) : Reg N m → ℂ
  | Sum.inl i => if i = 0 then 1 else 0
  | Sum.inr (i, r) => if i = 0 then
      match r with
      | none => -((Real.sqrt (1 - ∑ α, ‖v α‖ ^ 2) : ℝ) : ℂ)
      | some α => -v α
    else 0

lemma nvec_sq {v : Fin m → ℂ} (hv : ∑ α, ‖v α‖ ^ 2 ≤ 1) :
    star (nvec N v) ⬝ᵥ nvec N v = 2 := by
  have h : ∀ i : Fin (N + 2), i ≠ 0 → ∀ r : Option (Fin m), nvec N v (Sum.inr (i, r)) = 0 := by
    intro i hi r; simp [nvec, hi]
  have h1 : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : Fin (N + 2))]
  · rw [Fintype.sum_option]
    simp only [Pi.star_apply, RCLike.star_def, h1]
    simp only [nvec, ite_true, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by linarith), ← Complex.ofReal_sum]
    simp
    ring
  · intro i _ hi
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [h i hi, mul_zero]
  · simp

/-- The reflection. -/
def hrefl (N : ℕ) (v : Fin m → ℂ) : Matrix (Reg N m) (Reg N m) ℂ :=
  1 - vecMulVec (nvec N v) (star (nvec N v))

lemma hrefl_unit {v : Fin m → ℂ} (hv : ∑ α, ‖v α‖ ^ 2 ≤ 1) :
    (hrefl N v)ᴴ * hrefl N v = 1 := by
  have h1 : (hrefl N v)ᴴ = hrefl N v := by
    rw [hrefl, conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]
  rw [h1, hrefl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, vecMulVec_mul_vecMulVec, nvec_sq hv]
  ext i j
  simp only [Matrix.sub_apply, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The permutation that exchanges the copy `0` of the register with the copy `i`. -/
def swc (N m : ℕ) (i : Fin (N + 2)) : Reg N m ≃ Reg N m :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.swap 0 i) (Equiv.refl _))

/-- The unitary `W_s`. -/
def frm (N : ℕ) (v : ℕ → Fin m → ℂ) (s : ℕ) : Matrix (Reg N m) (Reg N m) ℂ :=
  (hrefl N (v s)).submatrix id (swc N m (cpy N s))

lemma frm_unit {v : ℕ → Fin m → ℂ} (hv : ∀ s, ∑ α, ‖v s α‖ ^ 2 ≤ 1) (s : ℕ) :
    (frm N v s)ᴴ * frm N v s = 1 := by
  rw [frm, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv, hrefl_unit (hv s),
    submatrix_one_equiv]

lemma hrefl_f (v : Fin m → ℂ) (j : Reg N m) :
    hrefl N v (rf N m) j = if rf N m = j then 1 else 0 := by
  have h : nvec N v (rf N m) = 0 := by simp [nvec, rf]
  rw [hrefl, Matrix.sub_apply, vecMulVec_apply, h, zero_mul, sub_zero, Matrix.one_apply]

lemma swc_f (i : Fin (N + 2)) (k : Reg N m) : rf N m = swc N m i k ↔ rf N m = k := by
  have h : swc N m i (rf N m) = rf N m := rfl
  constructor
  · intro h1; rw [← h] at h1; exact (swc N m i).injective h1
  · rintro rfl; exact h.symm

lemma frm_f (v : ℕ → Fin m → ℂ) (s s' : ℕ) :
    (frm N v s * (frm N v s')ᴴ) (rf N m) (rf N m) = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (rf N m)]
  · simp only [frm, conjTranspose_apply, submatrix_apply, id, hrefl_f, swc_f, ite_true, star_one,
      mul_one]
  · intro k _ hk
    simp only [frm, submatrix_apply, id, hrefl_f, swc_f, hk.symm, ite_false, zero_mul]
  · simp

lemma hrefl_g0 (v : Fin m → ℂ) (α : Fin m) :
    hrefl N v (rg N α) (Sum.inl 0) = v α := by
  simp [hrefl, rg, vecMulVec_apply, nvec]

lemma hrefl_g1 (v : Fin m → ℂ) (α : Fin m) :
    hrefl N v (rg N α) (Sum.inl 1) = 0 := by
  simp [hrefl, rg, vecMulVec_apply, nvec]

lemma hrefl_gr (v : Fin m → ℂ) (α : Fin m) {i : Fin (N + 2)} (hi : i ≠ 0) (r : Option (Fin m)) :
    hrefl N v (rg N α) (Sum.inr (i, r)) = 0 := by
  have h : rg N α ≠ Sum.inr (i, r) := by
    intro h; simp only [rg, Sum.inr.injEq, Prod.mk.injEq] at h; exact hi h.1.symm
  rw [hrefl, Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply_ne h]
  simp [nvec, hi]

lemma cpy_val {s : ℕ} (hs : s ≤ N) : (cpy N s).val = s + 1 := by
  have h : s + 1 < N + 2 := by omega
  simp [cpy, h]

/-- A row of `W_s` in the copy `i` of the register. -/
lemma frm_row (v : ℕ → Fin m → ℂ) {s : ℕ} (hs : s ≤ N) (α : Fin m) {i : Fin (N + 2)}
    (hi : i.val ≠ s + 1) (r : Option (Fin m)) :
    frm N v s (rg N α) (Sum.inr (i, r)) = 0 := by
  have h : swc N m (cpy N s) (Sum.inr (i, r)) = Sum.inr (Equiv.swap 0 (cpy N s) i, r) := rfl
  rw [frm, submatrix_apply, h]
  refine hrefl_gr _ _ (fun h0 => ?_) r
  have h1 : i = cpy N s := by
    have h2 := congrArg (Equiv.swap 0 (cpy N s)) h0
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h2
  exact hi (by rw [h1, cpy_val hs])

/-- **The overlaps of the rows.** -/
lemma frm_g (v : ℕ → Fin m → ℂ) {s s' : ℕ} (hs : s ≤ N) (hs' : s' ≤ N) (h : s ≠ s')
    (α α' : Fin m) :
    (frm N v s * (frm N v s')ᴴ) (rg N α) (rg N α') = v s α * conj (v s' α') := by
  have e0 : ∀ i : Fin (N + 2), swc N m i (Sum.inl 0) = Sum.inl 0 := fun _ => rfl
  have e1 : ∀ i : Fin (N + 2), swc N m i (Sum.inl 1) = Sum.inl 1 := fun _ => rfl
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.sum_eq_zero, add_zero]
  · simp only [frm, conjTranspose_apply, submatrix_apply, id, e0, e1, hrefl_g0, hrefl_g1, zero_mul,
      add_zero]
    rfl
  · rintro ⟨i, r⟩ _
    rw [conjTranspose_apply]
    by_cases hi : i.val = s + 1
    · rw [frm_row v hs' α' (by omega) r, star_zero, mul_zero]
    · rw [frm_row v hs α hi r, zero_mul]

end

end ImpurityComplexity.Hyb
