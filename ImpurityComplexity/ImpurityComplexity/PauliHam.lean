import ImpurityComplexity.PauliCompile

/-!
# The discrete model as a sum of Pauli strings

With the modes as qubits in Jordan–Wigner order, impurity first, `H = E₀ + ∑_x c_x P_x` with real
`c_x` and Pauli strings `P_x ≠ 1` (`ham_pauli`, `supp_str`). The impurity part comes from the
Majorana expansion (`4^m - 1` strings), each hopping `α p` gives four strings `X/Y Z ⋯ Z X/Y`,
and each level gives `∓ ε_p Z_p / 2`. The weights satisfy `∑ |c_x| ≤ 2^m Λ` (`sum_abs_coef_le`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Qubit

variable {m L : ℕ}

section Herm

variable {n ι : Type*} [Fintype n] [DecidableEq n]

lemma add_conj_sum (s : Finset ι) (z : ι → ℂ) (P : ι → Matrix n n ℂ) (hP : ∀ i, (P i)ᴴ = P i) :
    (∑ i ∈ s, z i • P i) + (∑ i ∈ s, z i • P i)ᴴ = ∑ i ∈ s, ((2 * (z i).re : ℝ) : ℂ) • P i := by
  rw [conjTranspose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, hP, ← add_smul, Complex.star_def, Complex.add_conj]

end Herm

lemma tensO_update_sum {ι : Type*} (s : Finset ι) (F : Mode m L → M2) (j : Mode m L)
    (c : ι → ℂ) (u : ι → M2) :
    tensO (Function.update F j (∑ i ∈ s, c i • u i)) =
      ∑ i ∈ s, c i • tensO (Function.update F j (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensO_update_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensO_update_add, tensO_update_smul, ih]

lemma pstr_update2 (a : Mode m L → Fin 4) (i j : Mode m L) (x y : Fin 4) :
    pstr (Function.update (Function.update a i x) j y) =
      tensO (Function.update (Function.update (fun k => pauli (a k)) i (pauli x)) j (pauli y)) := by
  rw [pstr]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    by_cases hi : k = i
    · subst hi; simp
    · simp [Function.update_of_ne hi]

lemma pstr_update (a : Mode m L → Fin 4) (j : Mode m L) (b : Fin 4) :
    pstr (Function.update a j b) = tensO (Function.update (fun k => pauli (a k)) j (pauli b)) := by
  rw [pstr]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-! ## The impurity -/

/-- The sign `s` in `P_S = s σ_a` (`pimp_pauli`). -/
noncomputable def isgn (S : Finset (Fin m × Fin 2)) : ℝ := Classical.choose (pimp_pauli S)

/-- The Pauli string `a` in `P_S = s σ_a` (`pimp_pauli`). -/
noncomputable def istr (S : Finset (Fin m × Fin 2)) : Fin m → Fin 4 :=
  Classical.choose (Classical.choose_spec (pimp_pauli S))

lemma istr_spec (S : Finset (Fin m × Fin 2)) :
    (isgn S = 1 ∨ isgn S = -1) ∧ pimp S = (isgn S : ℂ) • pw (istr S) ∧ (S ≠ ∅ → istr S ≠ 0) :=
  Classical.choose_spec (Classical.choose_spec (pimp_pauli S))

lemma abs_isgn (S : Finset (Fin m × Fin 2)) : |isgn S| = 1 := by
  rcases (istr_spec S).1 with h | h <;> simp [h]

lemma imp_pimp_pstr (S : Finset (Fin m × Fin 2)) :
    (imp (pimp S) : Op m L) = (isgn S : ℂ) • pstr (Sum.elim (istr S) 0) := by
  rw [(istr_spec S).2.1, imp_smul, imp_pw]

lemma imp_herm_expansion {X : IOp m} (hX : X.IsHermitian) :
    (imp X : Op m L) = ((aimp ∅ X).re : ℂ) • 1 +
      ∑ S : Sub m, (((aimp S.1 X).re * isgn S.1 : ℝ) : ℂ) • pstr (Sum.elim (istr S.1) 0) := by
  have hM : (imp X : Op m L)ᴴ = imp X := by rw [imp_conj, hX.eq]
  have h2 : (imp X : Op m L) = (2⁻¹ : ℂ) • (imp X + (imp X)ᴴ) := by
    rw [hM, ← two_smul ℂ (imp X : Op m L), smul_smul]; norm_num
  have e1 : (aimp ∅ X • (1 : Op m L)) + (aimp ∅ X • (1 : Op m L))ᴴ =
      ((2 * (aimp ∅ X).re : ℝ) : ℂ) • 1 := by
    have := add_conj_sum {()} (fun _ => aimp ∅ X) (fun _ => (1 : Op m L))
      (fun _ => conjTranspose_one)
    simpa using this
  have e2 := add_conj_sum Finset.univ (fun S : Sub m => aimp S.1 X)
    (fun S => (imp (pimp S.1) : Op m L)) (fun S => (imp_pimp_isHermitian S.1).eq)
  rw [h2]
  conv_lhs => rw [imp_expansion X]
  rw [conjTranspose_add, add_add_add_comm, e1, e2, smul_add, smul_smul, Finset.smul_sum]
  congr 1
  · rw [show (2⁻¹ : ℂ) * ((2 * (aimp ∅ X).re : ℝ) : ℂ) = ((aimp ∅ X).re : ℂ) by push_cast; ring]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_smul, imp_pimp_pstr, smul_smul, show (2⁻¹ : ℂ) * ((2 * (aimp S.1 X).re : ℝ) : ℂ) *
      (isgn S.1 : ℂ) = (((aimp S.1 X).re * isgn S.1 : ℝ) : ℂ) by push_cast; ring]

/-! ## The hoppings -/

/-- `X` or `Y`. -/
def two : Fin 2 → Fin 4 := ![1, 2]

lemma two_ne (b : Fin 2) : two b ≠ 0 := by fin_cases b <;> decide

/-- The `Z`-string strictly between the impurity mode `α` and the bath mode `p`. -/
def zmid (α : Fin m) (p : Fin L) : Mode m L → Fin 4 :=
  fun j => if (α : ℕ) < jwPos j ∧ jwPos j < m + p then 3 else 0

/-- The hopping strings `X/Y Z ⋯ Z X/Y`. -/
def hstr (α : Fin m) (p : Fin L) (b₁ b₂ : Fin 2) : Mode m L → Fin 4 :=
  Function.update (Function.update (zmid α p) (.inl α) (two b₁)) (.inr p) (two b₂)

/-- `lo† = X/2 - i Y/2`. -/
noncomputable def xc : Fin 2 → ℂ := ![2⁻¹, -(Complex.I / 2)]

/-- `lo = X/2 + i Y/2` and `lo† = X/2 - i Y/2`, the bath factor of the hopping `α p`. -/
noncomputable def yc (D : DiscreteModel m L) (p : Fin L) : Fin 2 → ℂ :=
  if 0 < D.ε p then ![2⁻¹, Complex.I / 2] else xc

lemma loH_eq : loᴴ = ∑ b : Fin 2, xc b • pauli (two b) := by
  rw [Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, xc, two, pauli, sx, sy] <;>
    first
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq

lemma lo_eq : lo = ∑ b : Fin 2, ![2⁻¹, Complex.I / 2] b • pauli (two b) := by
  rw [Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, two, pauli, sx, sy] <;>
    first
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq

lemma bath_eq (D : DiscreteModel m L) (p : Fin L) :
    (if 0 < D.ε p then lo else loᴴ) = ∑ b : Fin 2, yc D p b • pauli (two b) := by
  unfold yc; split_ifs
  · exact lo_eq
  · exact loH_eq

lemma loH_sz : loᴴ * sz = loᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo, sz, Matrix.mul_apply, Fin.sum_univ_two]

lemma hop_fun (α : Fin m) (p : Fin L) (u : M2) :
    (fun j => (jwO (.inl α) lo j)ᴴ * jwO (.inr p) u j) =
      Function.update (Function.update (fun j => pauli (zmid α p j)) (.inl α) loᴴ) (.inr p) u := by
  funext j
  rcases j with β | q
  · rw [Function.update_of_ne Sum.inl_ne_inr]
    have hβ : (β : ℕ) < m + p := by omega
    by_cases h : β = α
    · subst h
      simp [jwO, jwPos, hβ, loH_sz]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e))]
      simp only [jwO, Function.update_of_ne (fun e => h (Sum.inl_injective e)),
        Function.update_of_ne (Sum.inl_ne_inr (b := p)), jwPos, hβ, ite_true, zmid, and_true]
      rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with h' | h'
      · simp [h', not_lt.mpr h'.le, sz_herm, sz_sq, pauli]
      · simp [h', not_lt.mpr h'.le, pauli]
  · have h1 : ¬ m + (q : ℕ) < α := by omega
    by_cases h : q = p
    · subst h; simp [jwO, jwPos, h1]
    · rw [Function.update_of_ne (fun e => h (Sum.inr_injective e)),
        Function.update_of_ne Sum.inr_ne_inl]
      have e1 : jwO (.inl α) lo (.inr q : Mode m L) = 1 := by
        rw [jwO, Function.update_of_ne Sum.inr_ne_inl]; simp [jwPos, h1]
      have e2 : jwO (.inr p) u (.inr q : Mode m L) = if (q : ℕ) < p then sz else 1 := by
        rw [jwO, Function.update_of_ne (fun e => h (Sum.inr_injective e))]; simp [jwPos]
      rw [e1, e2, conjTranspose_one, Matrix.one_mul]
      have h2 : (α : ℕ) < m + q := by omega
      by_cases h3 : (q : ℕ) < p
      · simp [zmid, jwPos, h2, h3, pauli]
      · simp [zmid, jwPos, h3, pauli]

/-- **The hopping `α p`** is `d_α† V c_p + h.c. = ∑_{b₁ b₂} 2 Re (V x_{b₁} y_{b₂}) P_{b₁ b₂}`,
    four Pauli strings `X/Y Z ⋯ Z X/Y`. -/
lemma hop_eq (D : DiscreteModel m L) (α : Fin m) (p : Fin L) :
    (d α)ᴴ * (D.V α p • D.c p) = ∑ b : Fin 2 × Fin 2,
      (D.V α p * xc b.1 * yc D p b.2) • pstr (hstr α p b.1 b.2) := by
  have hne : (.inl α : Mode m L) ≠ .inr p := Sum.inl_ne_inr
  rw [d_eq, c_eq, Matrix.mul_smul, tensO_conj, tensO_mul]
  rw [show ((fun j => (jwO (.inl α) lo j)ᴴ) * jwO (.inr p) (if 0 < D.ε p then lo else loᴴ)) =
    fun j => (jwO (.inl α) lo j)ᴴ * jwO (.inr p) (if 0 < D.ε p then lo else loᴴ) j from rfl,
    hop_fun, bath_eq, tensO_update_sum, Finset.smul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Function.update_comm hne, loH_eq, tensO_update_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [smul_smul, smul_smul, hstr, pstr_update2, Function.update_comm hne.symm]
  dsimp only
  congr 1
  ring

lemma hop_term (D : DiscreteModel m L) (α : Fin m) (p : Fin L) :
    D.term (.inr (.inl (α, p))) = ∑ b : Fin 2 × Fin 2,
      ((2 * (D.V α p * xc b.1 * yc D p b.2).re : ℝ) : ℂ) • pstr (hstr α p b.1 b.2) := by
  have h := add_conj_sum Finset.univ (fun b : Fin 2 × Fin 2 => D.V α p * xc b.1 * yc D p b.2)
    (fun b => pstr (hstr α p b.1 b.2)) (fun b => pstr_herm _)
  rw [← hop_eq] at h
  rw [term, ← h, conjTranspose_mul, conjTranspose_conjTranspose]

/-! ## The levels -/

/-- `Z_p`. -/
def lstr (p : Fin L) : Mode m L → Fin 4 := Function.update 0 (.inr p) 3

/-- The weight `∓ ε_p / 2` of `Z_p`. -/
noncomputable def levc (D : DiscreteModel m L) (p : Fin L) : ℝ :=
  if 0 < D.ε p then -(D.ε p / 2) else D.ε p / 2

lemma lev_fun (p : Fin L) (u : M2) :
    (fun j => (jwO (.inr p) u j)ᴴ * jwO (.inr p) u j) =
      Function.update (1 : Mode m L → M2) (.inr p) (uᴴ * u) := by
  funext j
  by_cases h : j = .inr p
  · subst h; simp [jwO]
  · rw [Function.update_of_ne h]
    simp only [jwO, Function.update_of_ne h]
    split_ifs <;> simp [sz_herm, sz_sq]

/-- **The level `p`** is `ε_p c_p† c_p = ε_p/2 ∓ ε_p Z_p / 2`. -/
lemma lev_term (D : DiscreteModel m L) (p : Fin L) :
    D.term (.inr (.inr p)) = ((D.ε p / 2 : ℝ) : ℂ) • 1 + (levc D p : ℂ) • pstr (lstr p) := by
  have hZ : tensO (Function.update (1 : Mode m L → M2) (.inr p) sz) = pstr (lstr p) := by
    rw [lstr, pstr_update]
    congr 2
  have hu : ((if 0 < D.ε p then lo else loᴴ)ᴴ * if 0 < D.ε p then lo else loᴴ) =
      (2⁻¹ : ℂ) • 1 + ((if 0 < D.ε p then -2⁻¹ else 2⁻¹ : ℝ) : ℂ) • sz := by
    split_ifs <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [lo, sz, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h1 : Function.update (1 : Mode m L → M2) (.inr p) 1 = 1 := by simp
  rw [term, c_eq, tensO_conj, tensO_mul]
  rw [show ((fun j => (jwO (.inr p) (if 0 < D.ε p then lo else loᴴ) j)ᴴ) *
      jwO (.inr p) (if 0 < D.ε p then lo else loᴴ)) = fun j =>
      (jwO (.inr p) (if 0 < D.ε p then lo else loᴴ) j)ᴴ *
        jwO (.inr p) (if 0 < D.ε p then lo else loᴴ) j from rfl,
    lev_fun, hu, tensO_update_add, tensO_update_smul, tensO_update_smul,
    h1, tensO_one, hZ, smul_add, smul_smul, smul_smul, levc]
  congr 2
  · push_cast; ring
  · split_ifs <;> push_cast <;> ring

/-! ## The whole Hamiltonian -/

/-- Labels of the Pauli terms: impurity strings, hopping strings, levels. -/
abbrev QTerm (m L : ℕ) := Sub m ⊕ (Fin m × Fin L × Fin 2 × Fin 2) ⊕ Fin L

/-- The real weights `c_x`. -/
noncomputable def coef (D : DiscreteModel m L) : QTerm m L → ℝ
  | .inl S => (aimp S.1 D.Himp).re * isgn S.1
  | .inr (.inl (α, p, b₁, b₂)) => 2 * (D.V α p * xc b₁ * yc D p b₂).re
  | .inr (.inr p) => levc D p

/-- The Pauli strings `P_x`. -/
noncomputable def str : QTerm m L → Mode m L → Fin 4
  | .inl S => Sum.elim (istr S.1) 0
  | .inr (.inl (α, p, b₁, b₂)) => hstr α p b₁ b₂
  | .inr (.inr p) => lstr p

/-- The constant `E₀`. -/
noncomputable def E0 (D : DiscreteModel m L) : ℝ := (aimp ∅ D.Himp).re + ∑ p, D.ε p / 2

/-- **The Hamiltonian in Pauli strings.** `H = E₀ + ∑_x c_x P_x` with real `c_x`. -/
theorem ham_pauli (D : DiscreteModel m L) (hH : D.Himp.IsHermitian) :
    D.Ham = (E0 D : ℂ) • 1 + ∑ x : QTerm m L, (coef D x : ℂ) • pstr (str x) := by
  have h0 : D.Ham = ∑ x : Term m L, D.term x := by
    rw [← D.sum_terms, terms, Finset.sum_map_toList]
  have hA : D.term (.inl ()) = ((aimp ∅ D.Himp).re : ℂ) • 1 +
      ∑ S : Sub m, (coef D (.inl S) : ℂ) • pstr (str (.inl S)) := imp_herm_expansion hH
  have hB : ∑ x : Fin m × Fin L, D.term (.inr (.inl x)) =
      ∑ y : Fin m × Fin L × Fin 2 × Fin 2, (coef D (.inr (.inl y)) : ℂ) •
        pstr (str (.inr (.inl y))) := by
    simp only [Fintype.sum_prod_type, hop_term]
    rfl
  have hC : ∑ p : Fin L, D.term (.inr (.inr p)) = ((∑ p, D.ε p / 2 : ℝ) : ℂ) • 1 +
      ∑ p, (coef D (.inr (.inr p)) : ℂ) • pstr (str (.inr (.inr p))) := by
    simp only [lev_term, Finset.sum_add_distrib, ← Finset.sum_smul, Complex.ofReal_sum]
    rfl
  rw [h0, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sum_type,
    Fintype.sum_sum_type (f := fun x : QTerm m L => (coef D x : ℂ) • pstr (str x)),
    Fintype.sum_sum_type, show (default : Unit) = () from rfl, hA, hB, hC, E0,
    Complex.ofReal_add, add_smul]
  abel

/-! ## The weights -/

lemma norm_xc (b : Fin 2) : ‖xc b‖ = 2⁻¹ := by
  fin_cases b <;> simp [xc]

lemma norm_yc (D : DiscreteModel m L) (p : Fin L) (b : Fin 2) : ‖yc D p b‖ = 2⁻¹ := by
  unfold yc; split_ifs
  · fin_cases b <;> simp
  · exact norm_xc b

lemma abs_hop_le (D : DiscreteModel m L) (α : Fin m) (p : Fin L) (b₁ b₂ : Fin 2) :
    |2 * (D.V α p * xc b₁ * yc D p b₂).re| ≤ ‖D.V α p‖ / 2 := by
  rw [abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans_eq ?_
  rw [norm_mul, norm_mul, norm_xc, norm_yc]; ring

/-- **The weights.** `∑_x |c_x| ≤ 2^m ‖H_imp‖ + 2 ∑ |V_αp| + ∑ |ε_p|/2 ≤ 2^m Λ`. -/
theorem sum_abs_coef_le (D : DiscreteModel m L) :
    ∑ x : QTerm m L, |coef D x| ≤ 2 ^ m * D.lam := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coef]
  have h1 : ∑ S : Sub m, |(aimp S.1 D.Himp).re * isgn S.1| ≤ 2 ^ m * ‖D.Himp‖ := by
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) (sum_norm_aimp_sub_le D.Himp)
    rw [abs_mul, abs_isgn, mul_one]
    exact Complex.abs_re_le_norm _
  have h2 : ∑ x : Fin m × Fin L × Fin 2 × Fin 2, |2 * (D.V x.1 x.2.1 * xc x.2.2.1 *
      yc D x.2.1 x.2.2.2).re| ≤ 2 * ∑ α, ∑ p, ‖D.V α p‖ := by
    refine (Finset.sum_le_sum fun x _ => abs_hop_le D x.1 x.2.1 x.2.2.1 x.2.2.2).trans_eq ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have h3 : ∑ p, |levc D p| ≤ ∑ p, |D.ε p| := by
    refine Finset.sum_le_sum fun p _ => ?_
    unfold levc
    split_ifs <;> simp [abs_div]
  have hV : 0 ≤ 2 * ∑ α, ∑ p, ‖D.V α p‖ := by positivity
  have hε : 0 ≤ ∑ p, |D.ε p| := by positivity
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  rw [lam]
  nlinarith

lemma card_qterm : Fintype.card (QTerm m L) ≤ 4 ^ m + 4 * m * L + L := by
  have h : Fintype.card (Sub m) ≤ 4 ^ m := by
    refine (Fintype.card_subtype_le (fun S : Finset (Fin m × Fin 2) => S ≠ ∅)).trans_eq ?_
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul']
    norm_num
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- Every `P_x` is a nontrivial Pauli string. -/
lemma supp_str (x : QTerm m L) : (supp (str x)).Nonempty := by
  rcases x with S | ⟨α, p, b₁, b₂⟩ | p
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp ((istr_spec S.1).2.2 S.2)
    exact ⟨.inl q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  · refine ⟨.inl α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    show hstr α p b₁ b₂ (.inl α) ≠ 0
    rw [hstr, Function.update_of_ne Sum.inl_ne_inr, Function.update_self]
    exact two_ne b₁
  · refine ⟨.inr p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    show lstr p (.inr p) ≠ 0
    rw [lstr, Function.update_self]
    decide

lemma coef_pstr_herm (D : DiscreteModel m L) (x : QTerm m L) :
    ((coef D x : ℂ) • pstr (str x)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, pstr_herm]; simp

end Qubit

end ImpurityComplexity
