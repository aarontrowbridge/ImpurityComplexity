import ImpurityComplexity.GroundApprox
import ImpurityComplexity.GramRule
import ImpurityComplexity.GroundSize

/-!
# The number of operations for Theorem 2

`cost_auxGround`: one program computes the auxiliary correlator `auxGround` from the data of the
bath at the nodes, `E`, `π`, the rows, `h`, `A`, `B`, the times and the state on the kept sector.
`cost_ground` adds the overlaps and energies by the rule, the rows by Newton–Schulz, the static
matrix and the power method, and `ground_power_close` bounds the error. `theorem_two_cost`: with
the parameters of `GroundSize` at the error `δ/(c₀ X)`, one program for all instances of Theorem 2
in at most `X^K` operations.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m M n₀ : ℕ} {Ω : Type u} {S : Set (Ω → ℂ)}

/-! ## The multipliers at the nodes -/

/-- `x⁻¹ ^ j` from `x`. -/
lemma cost_invpow {x : Ω → ℂ} {k : ℕ} (hx : Computes S {x} k) (h0 : ∀ ω, x ω ≠ 0) (j : ℕ) :
    Computes S {fun ω => (x ω)⁻¹ ^ j} (k + (2 + (1 + j * 1))) := by
  refine hx.bind fun S₁ _ h1 => ?_
  have c1 : Computes S₁ {fun ω => (x ω)⁻¹} 2 := by
    refine (cost_rat (S := S₁) 1).bind (k' := 1) fun S₂ h2 h3 => ?_
    have := Computes.op (Op.div (sub_single.mp h3) (h2 (sub_single.mp h1)) h0)
    simpa only [Rat.cast_one, one_div] using this
  refine c1.bind fun S₂ _ h2 => (cost_rat (S := S₂) 1).bind fun S₃ h3 h4 => ?_
  refine Computes.loop (T := fun i => {fun ω => (x ω)⁻¹ ^ i}) j (by simpa using h4)
    fun i _ S' h5 h6 => ?_
  have := Computes.op (Op.mul (sub_single.mp h6) (h5 (h3 (sub_single.mp h2))))
  simpa only [pow_succ] using this

lemma re_IE (E : ℝ) : (Complex.I * (E : ℂ)).re = 0 := by simp

/-- The numbers of the modes of the rule with multipliers, from the data at the nodes and `E`. -/
lemma cost_ruleG {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) :
    Computes S (famEnt fun _ : Ω => ruleG Γ q E n₀)
      (2 + (q.length * m * 3 + (Nch m n₀ * (q.length * m) * (n₀ + 12) +
        Nch m n₀ * (q.length * m) * (n₀ + 12)))) := by
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have c0 : Computes S {fun _ : Ω => Complex.I * (E : ℂ)} 2 := by
    have := (cost_const (S := S) 0 1).bind (k' := 1) fun S' h1 h2 =>
      Computes.op (Op.mul (sub_single.mp h2) (h1 hE))
    simpa using this
  refine c0.bind fun S₁ h1 h2 => ?_
  have hy : (fun _ : Ω => Complex.I * (E : ℂ)) ∈ S₁ := sub_single.mp h2
  have node : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).1) ∈ S₁ :=
    fun j => h1 (hS ⟨_, List.get_mem _ _, .inl rfl⟩)
  have wt : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).2) ∈ S₁ :=
    fun j => h1 (hS ⟨_, List.get_mem _ _, .inr (.inl rfl)⟩)
  have gv : ∀ (j : Lex (Fin q.length × Fin m)) α β,
      (fun _ : Ω => Γ (q.get (ofLex j).1).1 α β) ∈ S₁ :=
    fun j α β => h1 (hS ⟨_, List.get_mem _ _, .inr (.inr ⟨α, β, rfl⟩)⟩)
  have inv : ∀ {x : ℂ} {k : ℕ}, Computes S₁ {fun _ : Ω => x} k → x ≠ 0 → ∀ j : ℕ, j ≤ n₀ →
      Computes S₁ {fun _ : Ω => x⁻¹ ^ j} (k + (n₀ + 3)) :=
    fun hx h0 j hj => (cost_invpow hx (fun _ => h0) j).le (by omega)
  have cw : ∀ j : Lex (Fin q.length × Fin m),
      Computes S₁ {fun _ : Ω => (ruleG Γ q E n₀).w j} 3 := by
    intro j
    show Computes S₁ {fun _ => qw (q.get (ofLex j).1).1} 3
    unfold qw
    split_ifs
    · exact Computes.of_subset (sub_single.mpr (node j)) 3
    · exact (Computes.of_subset (sub_single.mpr (node j)) 0).star.neg
  have ca : ∀ p : Fin (Nch m n₀) × Lex (Fin q.length × Fin m),
      Computes S₁ {fun _ : Ω => (ruleG Γ q E n₀).a p.1 p.2} (n₀ + 12) := by
    rintro ⟨c, j⟩
    have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
    show Computes S₁ {(fun _ => if (gch c).2 = (ofLex j).2 then
      qmul (gch c).1 (gφ E c) (gφ' E c) (q.get (ofLex j).1).1 else 0)} _
    unfold qmul gφ gφ'
    split_ifs with h3 h4 h5 h6
    · refine (inv (Computes.op (Op.sub (node j) hy)) ?_ _ hj).le (by omega)
      intro h0; have := congrArg Complex.re h0
      rw [Complex.sub_re, re_IE, Complex.zero_re] at this; linarith
    · exact cost_zero.le (by omega)
    · have e : -(q.get (ofLex j).1).1 + Complex.I * E =
          Complex.I * E - (q.get (ofLex j).1).1 := by ring
      rw [e]
      refine ((inv (Computes.op (Op.sub hy (node j))) ?_ _ hj).star).le (by omega)
      intro h0; have := congrArg Complex.re h0
      rw [Complex.sub_re, re_IE, Complex.zero_re] at this; linarith
    · exact cost_zero.le (by omega)
    · exact cost_zero.le (by omega)
  have cb : ∀ p : Fin (Nch m n₀) × Lex (Fin q.length × Fin m),
      Computes S₁ {fun _ : Ω => (ruleG Γ q E n₀).b p.1 p.2} (n₀ + 12) := by
    rintro ⟨c, j⟩
    have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
    show Computes S₁ {(fun _ => qconj (gch c).1 ((q.get (ofLex j).1).2 *
      Γ (q.get (ofLex j).1).1 (ofLex j).2 (gch c).2) *
      qmul (gch c).1 (gφ' E c) (gφ E c) (q.get (ofLex j).1).1)} _
    have p1 : Computes S₁ {(fun _ : Ω => qconj (gch c).1 ((q.get (ofLex j).1).2 *
        Γ (q.get (ofLex j).1).1 (ofLex j).2 (gch c).2))} 2 := by
      have := Computes.op (Op.mul (wt j) (gv j (ofLex j).2 (gch c).2))
      unfold qconj; split_ifs
      · exact this.le (by omega)
      · exact this.star
    have p2 : Computes S₁ {(fun _ : Ω => qmul (gch c).1 (gφ' E c) (gφ E c)
        (q.get (ofLex j).1).1)} (n₀ + 9) := by
      unfold qmul gφ gφ'
      split_ifs with h4 h5 h6
      · refine (inv (Computes.op (Op.add (node j) hy)) ?_ _ hj).le (by omega)
        intro h0; have := congrArg Complex.re h0
        rw [Complex.add_re, re_IE, Complex.zero_re] at this; linarith
      · exact cost_zero.le (by omega)
      · have e : -(q.get (ofLex j).1).1 - Complex.I * E =
            -((q.get (ofLex j).1).1 + Complex.I * E) := by ring
        rw [e]
        refine ((inv (Computes.op (Op.add (node j) hy)).neg ?_ _ hj).star).le (by omega)
        intro h0; have := congrArg Complex.re h0
        rw [Complex.neg_re, Complex.add_re, re_IE, Complex.zero_re] at this; linarith
      · exact cost_zero.le (by omega)
    exact (p1.mul p2).le (by omega)
  have := (Computes.range cw).union ((Computes.range ca).union (Computes.range cb))
  rw [Fintype.card_prod, Fintype.card_fin, hD] at this
  exact this

/-! ## The data of the two steps -/

/-- `X ↦ ext X`. -/
noncomputable def extL (m M : ℕ) : IOp m →ₗ[ℂ] Matrix (Occ m M) (Occ m M) ℂ where
  toFun X := ext (Fin M) X
  map_add' := ext_add
  map_smul' := ext_smul

/-- The initial state of `auxGround` from a state on the kept sector. -/
noncomputable def stateL (m M k : ℕ) :
    Matrix (Kept m M k) (Kept m M k) ℂ →ₗ[ℂ] Matrix (Occ m M) (Occ m M) ℂ where
  toFun X := (phase m M)ᴴ * fill k X * phase m M
  map_add' X Y := by
    have : fill k (X + Y) = fill k X + fill k Y := by
      ext a b; simp only [fill, Matrix.add_apply]; split_ifs <;> simp
    rw [this, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    have : fill k (c • X) = c • fill k X := by
      ext a b; simp only [fill, Matrix.smul_apply]; split_ifs <;> simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma gmat_phase : GMat (phase m M) := fun a b => by
  rw [phase, diagonal_apply]
  exact g_ite (gauss.pow_mem (gauss.neg_mem I_mem_gauss) _) gauss.zero_mem

lemma gmat_stateL {k : ℕ} (p r : Kept m M k) : GMat (stateL m M k (Matrix.single p r 1)) := by
  refine (gmat_phase.H.mul fun a b => ?_).mul gmat_phase
  simp only [fill]
  split_ifs
  · exact GMat.single p r _ _
  · exact gauss.zero_mem

lemma gmat_evolO (c : Fin (Nch m n₀)) : GMat (evolO m M n₀ c) := by
  classical
  unfold evolO; split_ifs
  · exact GMat.ext (gmat_chO _)
  · exact fun _ _ => gauss.zero_mem

/-- The entries of a density matrix are at most one. -/
lemma norm_entry_le' {a : Type*} [Fintype a] [DecidableEq a] {σ : Matrix a a ℂ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) (p r : a) : ‖σ p r‖ ≤ 1 := by
  have := trOne_density hσ h1 (Matrix.single r p 1) (norm_single_le' r p)
  have e : (Matrix.single r p (1 : ℂ) * σ).trace = σ p r := by
    rw [trace, Finset.sum_eq_single r (fun b _ hb => by simp [Matrix.single_mul_apply_of_ne, hb])
      (by simp)]
    simp [Matrix.single_mul_apply_same]
  rwa [e] at this

lemma norm_stateL_le {k : ℕ} {σ : Matrix (Kept m M k) (Kept m M k) ℂ} (hσ : σ.PosSemidef)
    (h1 : σ.trace = 1) (a b : Occ m M) : ‖stateL m M k σ a b‖ ≤ 1 := by
  show ‖((phase m M)ᴴ * fill k σ * phase m M) a b‖ ≤ 1
  rw [phase, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, norm_mul, norm_star, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, mul_one, fill]
  split_ifs
  · exact norm_entry_le' hσ h1 _ _
  · simp

/-! ## The auxiliary correlator -/

section aux
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ} {k : ℕ}

/-- The numbers computed before the evolution: the modes of the rule, the data of the two steps
    and the initial state. -/
noncomputable def auxPreIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ) (k : ℕ)
    (u : ℝ) (U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (h A B : Ω → IOp m)
    (σ : Ω → Matrix (Kept m M k) (Kept m M k) ℂ) : Set (Ω → ℂ) :=
  famEnt (fun _ : Ω => ruleG Γ q E n₀) ∪ (mEnt (fun ω => extL m M (h ω)) ∪
    ((⋃ o, mEnt fun ω => ((extL m M).comp (partL m o)) (A ω)) ∪
    ((⋃ o, mEnt fun ω => ((extL m M).comp (partL m o)) (B ω)) ∪
    ((⋃ c, mEnt fun _ : Ω => evolO m M n₀ c) ∪
    ((⋃ c, mEnt fun ω => swapO (U ω) u c) ∪
    (mEnt (fun _ : Ω => (0 : Matrix (Occ m M) (Occ m M) ℂ)) ∪
    mEnt fun ω => stateL m M k (σ ω)))))))

/-- Operations for `auxPreIn`. -/
def auxPre (m M n₀ D k : ℕ) : ℕ :=
  2 + (D * 3 + (Nch m n₀ * D * (n₀ + 12) + Nch m n₀ * D * (n₀ + 12))) +
    ((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * (2 ^ m * 2 ^ m) + 1) +
    (2 * ((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * (2 ^ m * 2 ^ m) + 1)) +
    (2 * ((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * (2 ^ m * 2 ^ m) + 1)) +
    (Nch m n₀ * ((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * 1) +
    (Nch m n₀ * (M * 2 + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * M + 1)) +
    ((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * 1 + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) *
      (3 * (Fintype.card (Kept m M k) * Fintype.card (Kept m M k)) + 1)))))))

lemma cost_auxPre (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) {u : ℝ}
    (hu1 : (fun _ => ((u : ℂ))⁻¹) ∈ S) {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hUS : mEnt U ⊆ S) {h A B : Ω → IOp m} (hhS : mEnt h ⊆ S) (hAS : mEnt A ⊆ S)
    (hBS : mEnt B ⊆ S) {σ : Ω → Matrix (Kept m M k) (Kept m M k) ℂ} (hσS : mEnt σ ⊆ S) :
    Computes S (auxPreIn Γ q E k u U h A B σ) (auxPre m M n₀ (q.length * m) k) := by
  have c1 := cost_ruleG (n₀ := n₀) hS hE
  have c2 := cost_linear (extL m M) (fun i j => GMat.ext (GMat.single i j)) hhS
  have c3 := Computes.iUnion' fun o => cost_linear ((extL m M).comp (partL m o))
    (fun i j => GMat.ext (gmat_part o i j)) hAS
  have c4 := Computes.iUnion' fun o => cost_linear ((extL m M).comp (partL m o))
    (fun i j => GMat.ext (gmat_part o i j)) hBS
  have c5 := Computes.iUnion' (S := S) fun c : Fin (Nch m n₀) =>
    Computes.range (f := fun p : Occ m M × Occ m M => fun _ : Ω => evolO m M n₀ c p.1 p.2)
      fun p => cost_gauss (gmat_evolO c p.1 p.2)
  have c6 := Computes.iUnion' (S := S) fun c : Fin (Nch m n₀) =>
    cost_lincomb (x := fun a ω => ((u : ℂ))⁻¹ * star (U ω a c)) (k := 2)
      (fun a => (Computes.op (Op.conj (mEnt_sub.mp hUS a c))).bind fun S' h1 h2 =>
        Computes.op (Op.mul (h1 hu1) (sub_single.mp h2)))
      (R := fun a => ef (parity (Fin m)) a) fun a => GMat.ef GMat.parity a
  have c7 := Computes.range (S := S) (f := fun p : Occ m M × Occ m M => fun _ : Ω => (0 : ℂ))
    fun p => cost_zero
  have c8 := cost_linear (stateL m M k) (fun p r => gmat_stateL p r) hσS
  have := c1.union (c2.union (c3.union (c4.union (c5.union (c6.union (c7.union c8))))))
  refine this.mono subset_rfl (fun x hx => hx) (le_of_eq ?_)
  simp only [auxPre, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]
/-- **Cost of the auxiliary ground-state correlator.** From the data of the bath at the nodes,
    `E`, `1/u`, the swap time `π u/2`, the entries of the rows `U`, of `h`, `A`, `B`, the times `t`
    and the entries of the state `σ` on the kept sector, one program computes `auxGround` up to
    `4δ`. The generators of the two steps have norm at most `g` on the sector. -/
theorem cost_auxGround (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) {u : ℝ}
    (hu : 0 < u) (hu1 : (fun _ => ((u : ℂ))⁻¹) ∈ S)
    (hu2 : (fun _ => ((Real.pi / 2 * u : ℝ) : ℂ)) ∈ S)
    {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hU : ∀ ω c, ∑ a, ‖U ω a c‖ ≤ u)
    (hUS : mEnt U ⊆ S) {h A B : Ω → IOp m} (hh : ∀ ω, HasPar (parity (Fin m)) (h ω) false)
    (hhS : mEnt h ⊆ S) (hAS : mEnt A ⊆ S) (hBS : mEnt B ⊆ S) (hA : ∀ ω, ‖A ω‖ ≤ 1)
    (hB : ∀ ω, ‖B ω‖ ≤ 1) {t : Ω → ℝ} (ht : ∀ ω, 0 ≤ t ω) (htS : (fun ω => (t ω : ℂ)) ∈ S)
    {T : ℝ} (htT : ∀ ω, t ω ≤ T) {σ : Ω → Matrix (Kept m M k) (Kept m M k) ℂ}
    (hσS : mEnt σ ⊆ S) (hσ : ∀ ω, (σ ω).PosSemidef ∧ (σ ω).trace = 1)
    {g δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg1 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k (ext (Fin M) (h ω)) (evolO m M n₀)
      true‖ ≤ g)
    (hg2 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k 0 (swapO (U ω) u) false‖ ≤ g) :
    ∃ (z : Ω → ℂ) (n : ℕ), Computes S {z} n ∧
      (n : ℝ) ≤ auxPre m M n₀ (q.length * m) k + 4 * (qsecCost
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k)) (2 ^ m * 2 ^ M)
        (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ + 1) + 9 ∧
      ∀ ω, ‖z ω - auxGround Γ q E k (U ω) hu (hU ω) (h ω) (hh ω) (fill k (σ ω)) (A ω) (B ω)
        (ht ω)‖ ≤ 4 * δ := by
  have hd : Fintype.card (Occ m M) = 2 ^ m * 2 ^ M := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  set S₁ := S ∪ auxPreIn Γ q E k u U h A B σ with hS₁
  have hP : ∀ x ∈ auxPreIn Γ q E k u U h A B σ, x ∈ S₁ := fun x hx => .inr hx
  have hin : ∀ x ∈ S, x ∈ S₁ := fun x hx => .inl hx
  set sA : Bool → Ω → QStep (aP m M) (Nch m n₀) := fun o ω =>
    evolStep M n₀ (h ω) (hh ω) (ht ω) (part (A ω) o) o (part_par _ o) with hsA
  set sB : Bool → Ω → QStep (aP m M) (Nch m n₀) := fun o ω =>
    swapStep (U ω) hu (hU ω) (part (B ω) o) o (part_par _ o) with hsB
  have hT' : 0 ≤ T + Real.pi / 2 * u := by positivity
  have parts : ∀ o o', ∃ (z : Ω → ℂ) (n : ℕ), Computes S₁ {z} n ∧
      (n : ℝ) ≤ qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
        (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ ∧
      ∀ ω, ‖z ω - qsec (· = 0) (ruleG Γ q E n₀) (stateL m M k (σ ω) ⊗ₖ zeroK k)
        ([sA o, sB o'].map fun s => s ω)‖ ≤ δ := by
    intro o o'
    have hl : ∀ s ∈ [sA o, sB o'], qIn s ⊆ S₁ ∧ QKind s := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · refine ⟨?_, true, true, o, fun ω => ⟨rfl, rfl, rfl⟩⟩
        rintro x (hx | hx | hx | hx)
        · rw [Set.mem_singleton_iff.mp hx]; exact hin _ htS
        · exact hP x (.inr (.inl hx))
        · exact hP x (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o, hx⟩))))
        · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
          exact hP x (.inr (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨c, hc⟩))))))
      · refine ⟨?_, false, true, o', fun ω => ⟨rfl, rfl, rfl⟩⟩
        rintro x (hx | hx | hx | hx)
        · rw [Set.mem_singleton_iff.mp hx]; exact hin _ hu2
        · exact hP x (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
        · exact hP x (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o', hx⟩)))))
        · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
          exact hP x (.inr (.inr (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨c, hc⟩)))))))
    obtain ⟨z, n, c1, c2, c3⟩ := cost_qsec (R := (· = 0)) (K := k) aP_par
      (GMat.parity.kron GMat.parity) gmat_zeroK (fun a b => by unfold zeroK; split_ifs <;> simp)
      (G' := fun _ : Ω => ruleG Γ q E n₀) (fun x hx => hP x (.inl hx))
      (σ := fun ω => stateL m M k (σ ω))
      (fun x hx => hP x (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx))))))))
      hl hg hT' le_rfl hδ hδ1 (by
        intro ω s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨hg1 ω, (norm_ext_le _).trans (norm_part_le (hA ω) o)⟩
        · exact ⟨hg2 ω, (norm_ext_le _).trans (norm_part_le (hB ω) o')⟩) (by
        intro ω
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        show t ω + (Real.pi / 2 * u + 0) ≤ T + Real.pi / 2 * u
        linarith [htT ω]) fun ω a b => norm_stateL_le (hσ ω).1 (hσ ω).2 a b
    rw [hd, hD] at c2
    exact ⟨z, n, c1, c2, c3⟩
  choose zz nn c1 c2 c3 using parts
  set Q := qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
    (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ with hQ
  have c4 := cost_sum4 (S := S₁) (k := ⌈Q⌉₊)
    fun o o' => (c1 o o').le (Nat.cast_le.mp ((c2 o o').trans (Nat.le_ceil Q)))
  refine ⟨fun ω => ∑ o, ∑ o', zz o o' ω, auxPre m M n₀ (q.length * m) k + (4 * ⌈Q⌉₊ + 9),
    (cost_auxPre hS hE hu1 hUS hhS hAS hBS hσS).bind fun S' h1 h2 =>
      c4.mono (Set.union_subset h1 h2) subset_rfl le_rfl, ?_, fun ω => ?_⟩
  · have := Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (c2 true true))
    push_cast
    linarith
  · exact sum_parts fun o o' => c3 o o' ω
end aux

open Power GappedHam Sectorial
open scoped InnerProductSpace

/-! ## The whole program -/

/-- `statH` as a linear combination of fixed operators. -/
lemma statH_eq (h : IOp m) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ)
    (G W : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ) :
    statH h U G W = ext (Fin M) h +
      ((∑ p : Fin (m + m) × Fin M, (G * Uᴴ) (ch0 n₀ p.1) p.2 •
        ((ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)) +
      (∑ p : Fin (m + m) × Fin M, star ((G * Uᴴ) (ch0 n₀ p.1) p.2) •
        ((ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1)))) +
      ∑ p : Fin M × Fin M, (U * W * Uᴴ) p.1 p.2 •
        ((ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2) := by
  simp only [statH, bf, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- Operations for the static matrix. -/
def statCost (m M N : ℕ) : ℕ :=
  N * M * 1 + (N * M * (2 * N + 1) + (M * N * (2 * N + 1) + (M * M * (2 * N + 1) +
    (((2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * (2 ^ m * 2 ^ m) + 1) +
      (((m + m) * M * 0 + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * ((m + m) * M) + 1) +
        (((m + m) * M * 1 + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * ((m + m) * M) + 1)) +
          (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M))) + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M))) +
    ((M * M * 0 + (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M) * (3 * (M * M) + 1)) +
      (2 ^ m * 2 ^ M) * (2 ^ m * 2 ^ M))))))

/-- **Cost of the static matrix.** From the entries of `h`, `U`, `G` and `W` a program computes
    the entries of `keep K (statH h U G W)`. -/
lemma cost_statH {h : Ω → IOp m} {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    {G W : Ω → Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} (hh : mEnt h ⊆ S) (hU : mEnt U ⊆ S)
    (hG : mEnt G ⊆ S) (hW : mEnt W ⊆ S) (K : ℕ) :
    Computes S (mEnt fun ω => keep K (statH (h ω) (U ω) (G ω) (W ω)))
      (statCost m M (Nch m n₀)) := by
  have c1 : Computes S (mEnt fun ω => (U ω)ᴴ) (Nch m n₀ * M * 1) := by
    have := cost_ent (S := S) (X := fun ω => (U ω)ᴴ) (c := 1) fun i j =>
      Computes.op (Op.conj (mEnt_sub.mp hU j i))
    simpa only [Fintype.card_fin] using this
  unfold statCost
  refine c1.bind fun S₁ s1 g1 => ?_
  have c2 := cost_mmul (fun x hx => s1 (hG hx)) g1
  simp only [Fintype.card_fin] at c2
  refine c2.bind fun S₂ s2 g2 => ?_
  have c3 := cost_mmul (X := U) (Y := W) (fun x hx => s2 (s1 (hU hx))) (fun x hx => s2 (s1 (hW hx)))
  simp only [Fintype.card_fin] at c3
  refine c3.bind fun S₃ s3 g3 => ?_
  have c4 := cost_mmul g3 (fun x hx => s3 (s2 (g1 hx)))
  simp only [Fintype.card_fin] at c4
  refine c4.bind fun S₄ s4 g4 => ?_
  have hGU : mEnt (fun ω => G ω * (U ω)ᴴ) ⊆ S₄ := fun x hx => s4 (s3 (g2 hx))
  have c5 := cost_linear (S := S₄) (extL m M) (fun i j => GMat.ext (GMat.single i j))
    fun x hx => s4 (s3 (s2 (s1 (hh hx))))
  have c6 := cost_lincomb (S := S₄) (k := 0)
    (x := fun (p : Fin (m + m) × Fin M) ω => (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2)
    (fun p => Computes.of_subset (sub_single.mpr (mEnt_sub.mp hGU _ _)) 0)
    (R := fun p => (ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)
    fun p => (GMat.ext (gmat_chO p.1)).H.mul (GMat.ef GMat.parity p.2)
  have c7 := cost_lincomb (S := S₄) (k := 1)
    (x := fun (p : Fin (m + m) × Fin M) ω => star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2))
    (fun p => Computes.op (Op.conj (mEnt_sub.mp hGU _ _)))
    (R := fun p => (ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1))
    fun p => (GMat.ef GMat.parity p.2).H.mul (GMat.ext (gmat_chO p.1))
  have c8 := cost_lincomb (S := S₄) (k := 0)
    (x := fun (p : Fin M × Fin M) ω => (U ω * W ω * (U ω)ᴴ) p.1 p.2)
    (fun p => Computes.of_subset (sub_single.mpr (mEnt_sub.mp g4 _ _)) 0)
    (R := fun p => (ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)
    fun p => (GMat.ef GMat.parity p.1).H.mul (GMat.ef GMat.parity p.2)
  have c9 := cost_madd (cost_madd c5 (cost_madd c6 c7)) c8
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at c9
  have e : (fun ω => keep K (statH (h ω) (U ω) (G ω) (W ω))) = fun ω => keep K
      (extL m M (h ω) + ((∑ p : Fin (m + m) × Fin M, (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2 •
        ((ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)) +
      (∑ p : Fin (m + m) × Fin M, star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2) •
        ((ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1)))) +
      ∑ p : Fin M × Fin M, (U ω * W ω * (U ω)ᴴ) p.1 p.2 •
        ((ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)) := by
    funext ω; rw [statH_eq]; rfl
  rw [e]
  refine c9.mono subset_rfl ?_ le_rfl
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨(i.1, j.1), rfl⟩

/-- The Hermitian part of a matrix, entrywise. -/
lemma cost_hermM {N : ℕ} {X : Ω → Matrix (Fin N) (Fin N) ℂ} (hS : mEnt X ⊆ S) :
    Computes S (mEnt fun ω => herm (X ω)) (N * N * 4) := by
  have := cost_ent (S := S) (X := fun ω => herm (X ω)) (c := 4) fun i j => by
    have e : (fun ω => herm (X ω) i j) = fun ω =>
        (fun _ => (((1 / 2 : ℚ) : ℝ) : ℂ)) ω * (X ω i j + star (X ω j i)) := by
      funext ω
      simp only [herm, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, Complex.real_smul]
      push_cast; ring
    rw [e]
    exact ((cost_gauss (rat_gauss _)).mul (comp_add (comp_mem (mEnt_sub.mp hS _ _))
      (comp_mem (mEnt_sub.mp hS _ _)).star)).le (by norm_num)
  rwa [Fintype.card_fin] at this

/-- The input numbers of Theorem 2: the times, `E`, `π`, the entries of `h`, `A`, `B` and the data
    of the bath at the nodes. -/
noncomputable def groundIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ)
    (h A B : Ω → IOp m) (t : Ω → ℝ) : Set (Ω → ℂ) :=
  {fun ω => (t ω : ℂ)} ∪ ({fun _ => (E : ℂ)} ∪ ({fun _ => (Real.pi : ℂ)} ∪ (mEnt h ∪
    (mEnt A ∪ (mEnt B ∪ bathIn Ω Γ q)))))

/-- The data computed from `Γ` alone: overlaps, energies, rows, `1/u` and the swap time. -/
noncomputable def groundData (Ω : Type u) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ))
    (E : ℝ) (n₀ R : ℕ) (p : Fin M → Fin (Nch m n₀)) (r kN u : ℕ) : Set (Ω → ℂ) :=
  mEnt (fun _ : Ω => ruleGram Γ q E n₀) ∪ (mEnt (fun _ : Ω => ruleEmom Γ q E n₀ R) ∪
    (mEnt (fun _ : Ω => herm (ruleEmom Γ q E n₀ R)) ∪
    (mEnt (fun _ : Ω => nsRows p r kN (ruleGram Γ q E n₀))))) ∪
    ({fun _ => ((u : ℝ) : ℂ)⁻¹} ∪ {fun _ => ((Real.pi / 2 * u : ℝ) : ℂ)})

/-- Operations for `groundData`. -/
def dataCost (N L n₀ kN : ℕ) : ℕ :=
  N * N * (L * (2 * n₀ + 22) + 2) + (N * N * (L * (2 * n₀ + 27) + 2) +
    (N * N * 4 + ((kN + 2) * (8 * (N + 1) ^ 3) + (0 + (1 + 2)))))

lemma cost_groundData {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ}
    {h A B : Ω → IOp m} {t : Ω → ℝ} (n₀ R : ℕ) {p : Fin M → Fin (Nch m n₀)}
    (hMN : M ≤ Nch m n₀) (r kN u : ℕ) :
    Computes (groundIn Γ q E h A B t) (groundData Ω Γ q E n₀ R p r kN u)
      (dataCost (Nch m n₀) q.length n₀ kN) := by
  have hb : bathIn Ω Γ q ⊆ groundIn Γ q E h A B t :=
    fun x hx => .inr (.inr (.inr (.inr (.inr (.inr hx)))))
  have hE : (fun _ => (E : ℂ)) ∈ groundIn Γ q E h A B t := .inr (.inl rfl)
  have hπ : (fun _ => (Real.pi : ℂ)) ∈ groundIn Γ q E h A B t := .inr (.inr (.inl rfl))
  unfold dataCost
  refine (cost_ruleGram (n₀ := n₀) hb hE).bind fun S₁ s1 g1 => ?_
  refine ((cost_ruleEmom (n₀ := n₀) hb hE R).mono s1 subset_rfl le_rfl).bind fun S₂ s2 g2 => ?_
  refine (cost_hermM g2).bind fun S₃ s3 g3 => ?_
  refine (cost_nsRows p hMN r kN fun x hx => s3 (s2 (g1 hx))).bind fun S₄ s4 g4 => ?_
  refine (Computes.of_subset (T := mEnt (fun _ : Ω => ruleGram Γ q E n₀) ∪
    (mEnt (fun _ : Ω => ruleEmom Γ q E n₀ R) ∪ (mEnt (fun _ : Ω => herm (ruleEmom Γ q E n₀ R)) ∪
    (mEnt (fun _ : Ω => nsRows p r kN (ruleGram Γ q E n₀)))))) ?_ 0).union
    (((cost_rat (S := S₄) (1 / u : ℚ)).mono subset_rfl ?_ le_rfl).union
    ((cost_rat (S := S₄) (u / 2 : ℚ)).bind fun S₅ s5 g5 =>
      (Computes.op (Op.mul (s5 (s4 (s3 (s2 (s1 hπ))))) (sub_single.mp g5))).mono
        subset_rfl ?_ le_rfl))
  · exact Set.union_subset (fun x hx => s4 (s3 (s2 (g1 hx)))) (Set.union_subset
      (fun x hx => s4 (s3 (g2 hx))) (Set.union_subset (fun x hx => s4 (g3 hx)) g4))
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    funext ω; push_cast; ring
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    funext ω; push_cast; ring

/-- The computed static matrix on the kept sector. -/
noncomputable def groundT (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ)
    (n₀ R : ℕ) (p : Fin M → Fin (Nch m n₀)) (r kN k : ℕ) (h : IOp m) :
    Matrix (Kept m M k) (Kept m M k) ℂ :=
  keep k (statH h (nsRows p r kN (ruleGram Γ q E n₀)) (ruleGram Γ q E n₀)
    (herm (ruleEmom Γ q E n₀ R)))

/-- **Cost of Theorem 2.** From `groundIn`, one program computes the overlaps and energies by the
    rule, the rows by Newton–Schulz, the static matrix, the state by the power method and the
    auxiliary correlator up to `4δ`, provided the traces of the power method do not vanish, its
    states are density matrices and the generators of the two steps have norm at most `g`. -/
theorem cost_ground {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {E : ℝ} {k : ℕ}
    (n₀ R : ℕ) {p : Fin M → Fin (Nch m n₀)} (hMN : M ≤ Nch m n₀) (r kN : ℕ) {u : ℕ}
    (hu : 0 < (u : ℝ)) (hU : ∀ c, ∑ a, ‖nsRows p r kN (ruleGram Γ q E n₀) a c‖ ≤ u)
    {h A B : Ω → IOp m} (hh : ∀ ω, HasPar (parity (Fin m)) (h ω) false) (hA : ∀ ω, ‖A ω‖ ≤ 1)
    (hB : ∀ ω, ‖B ω‖ ≤ 1) {t : Ω → ℝ} (ht : ∀ ω, 0 ≤ t ω) {T : ℝ} (htT : ∀ ω, t ω ≤ T)
    (c : ℚ) (kp : ℕ)
    (h0 : ∀ ω, (((((c : ℝ) : ℂ)) • 1 - groundT Γ q E n₀ R p r kN k (h ω)) ^ 2 ^ kp).trace ≠ 0)
    (hσ : ∀ ω, (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)).PosSemidef ∧
      (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)).trace = 1)
    {g δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg1 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k (ext (Fin M) (h ω)) (evolO m M n₀)
      true‖ ≤ g)
    (hg2 : ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k 0
      (swapO (nsRows p r kN (ruleGram Γ q E n₀)) u) false‖ ≤ g) :
    ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
      (n : ℝ) ≤ dataCost (Nch m n₀) q.length n₀ kN + (statCost m M (Nch m n₀) +
        (powCost (Fintype.card (Kept m M k)) kp + (auxPre m M n₀ (q.length * m) k +
        4 * (qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
          (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ + 1) + 9))) ∧
      ∀ ω, ‖z ω - auxGround Γ q E k (nsRows p r kN (ruleGram Γ q E n₀)) hu hU (h ω) (hh ω)
        (fill k (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp))) (A ω) (B ω)
        (ht ω)‖ ≤ 4 * δ := by
  set S₀ := groundIn Γ q E h A B t
  set P₁ := groundData Ω Γ q E n₀ R p r kN u
  set P₂ := mEnt fun ω => groundT Γ q E n₀ R p r kN k (h ω)
  set P₃ := mEnt fun ω => powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)
  have i1 : ∀ x ∈ S₀, x ∈ ((S₀ ∪ P₁) ∪ P₂) ∪ P₃ := fun x hx => .inl (.inl (.inl hx))
  have i2 : ∀ x ∈ P₁, x ∈ ((S₀ ∪ P₁) ∪ P₂) ∪ P₃ := fun x hx => .inl (.inl (.inr hx))
  have c1 : Computes S₀ P₁ (dataCost (Nch m n₀) q.length n₀ kN) :=
    cost_groundData (Γ := Γ) (q := q) (E := E) (p := p) n₀ R hMN r kN u
  have c2 : Computes (S₀ ∪ P₁) P₂ (statCost m M (Nch m n₀)) :=
    cost_statH (S := S₀ ∪ P₁) (h := h) (U := fun _ => nsRows p r kN (ruleGram Γ q E n₀))
      (G := fun _ => ruleGram Γ q E n₀) (W := fun _ => herm (ruleEmom Γ q E n₀ R))
      (fun x hx => .inl (.inr (.inr (.inr (.inl hx)))))
      (fun x hx => .inr (.inl (.inr (.inr (.inr hx)))))
      (fun x hx => .inr (.inl (.inl hx))) (fun x hx => .inr (.inl (.inr (.inr (.inl hx))))) k
  have c3 : Computes ((S₀ ∪ P₁) ∪ P₂) P₃ (powCost (Fintype.card (Kept m M k)) kp) :=
    cost_powState (S := (S₀ ∪ P₁) ∪ P₂) (T := fun ω => groundT Γ q E n₀ R p r kN k (h ω))
      (fun x hx => .inr hx) c kp h0
  obtain ⟨z, n, c4, c5, c6⟩ := cost_auxGround (S := ((S₀ ∪ P₁) ∪ P₂) ∪ P₃) (k := k)
    (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
    (i1 _ (.inr (.inl rfl))) hu (i2 _ (.inr (.inl rfl))) (i2 _ (.inr (.inr rfl)))
    (U := fun _ => nsRows p r kN (ruleGram Γ q E n₀)) (fun _ => hU)
    (fun x hx => i2 x (.inl (.inr (.inr (.inr hx))))) hh
    (fun x hx => i1 x (.inr (.inr (.inr (.inl hx)))))
    (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inl hx))))))
    (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inr (.inl hx))))))) hA hB ht (i1 _ (.inl rfl))
    htT (σ := fun ω => powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp))
    (fun x hx => .inr hx) hσ hg hT hδ hδ1 hg1 fun _ => hg2
  refine ⟨z, _, c1.bind fun S₁ s1 g1 => (c2.mono (Set.union_subset s1 g1) subset_rfl le_rfl).bind
    fun S₂ s2 g2 => (c3.mono (Set.union_subset (Set.union_subset s1 g1 |>.trans s2) g2) subset_rfl
      le_rfl).bind fun S₃ s3 g3 => c4.mono (Set.union_subset
        (Set.union_subset (Set.union_subset s1 g1 |>.trans s2) g2 |>.trans s3) g3)
          subset_rfl le_rfl,
    ?_, c6⟩
  push_cast
  linarith

/-! ## The error of the computed model -/

section close
variable {Δ E Λ : ℝ} {K : ℕ} {h : IOp m}

/-- The constant of `static_sub_le`. -/
noncomputable def statC (m M n₀ : ℕ) (E v b : ℝ) : ℝ :=
  (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
    ((2 * b) ^ 2 * (gamC E v n₀ + 1))

/-- `|l| ≤ ‖T‖` for the lowest eigenvalue. -/
lemma abs_lowest_le {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ} {l : ℝ}
    (hl : GappedHam.IsLowest (op T) l) : |l| ≤ ‖T‖ := by
  obtain ⟨ψ, h1, h2⟩ := hl.attained
  rw [← h2]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [h1, one_mul]
  refine ((op T).le_opNorm ψ).trans ?_
  rw [h1, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

/-- **Theorem 2 with the computed static matrix and the power method.** The hypotheses of
    `ground_close_approx` for rows `U'`, overlaps `G'` and Hermitian energies `W'` within `ε₁` of
    the exact ones, and a shift `c ≥ 2‖T‖ + g` for the computed static matrix `T`. The state of the
    power method with `r` steps gives the correlator up to
    `2δ + 8π N M (1+2/E)^n₀ v ε₁ + 2 r g δ/c + 3 d e^{-r g/(3c)}`. -/
theorem ground_power_close {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hi : MeasureTheory.Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {T g δ : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (hg : 0 < g) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hb : 1 ≤ b) (hO : OrbData (gramΓ Γ E n₀) U (s ^ 2) b) {u : ℝ} (hu : 0 < u)
    (hu2 : 2 * Nch m n₀ * b ≤ u) {U' : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    (hU' : ∀ c, ∑ a, ‖U' a c‖ ≤ u) {G' W' : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ}
    (hWh : W'.IsHermitian) {ε₁ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hUU : ∀ a c, ‖U' a c - U a c‖ ≤ ε₁) (hGG : ∀ c c', ‖G' c c' - gramΓ Γ E n₀ c c'‖ ≤ ε₁)
    (hWW : ∀ c c', ‖W' c c' - emomΓ Γ E n₀ c c'‖ ≤ ε₁)
    (hsT : statC m M n₀ E (vΓ Γ) b * ε₁ ≤ g * δ / 64)
    {ℓ : ℝ} (hℓ : 4 ≤ ℓ) (hK : cutoffConst Δ E Λ (vΓ Γ) * (ℓ / Real.log ℓ) ≤ K) (hK0 : 0 < K)
    (hW : ((1 + vΓ Γ * T) + (Λ + E * K + vΓ Γ) / g) *
      (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef)
    (h2 : ((Λ : ℂ) • 1 - h).PosSemidef) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op h χ = 0) {q : List (ℂ × ℂ)} {εq : ℝ} (hεq0 : 0 ≤ εq)
    (hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * εq + Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε'))
    (hεq : ((1 + 2 / E) ^ n₀) ^ 2 * εq * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2 ≤ δ / 128)
    {c : ℝ} (hc : 2 * ‖keep K (statH h U' G' W')‖ + g ≤ c) (r : ℕ) :
    ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀, IsGround (op D.Ham) P₀ e₀ g → P₀ ≠ 0 →
      ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
        ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E K U' hu hU' h hh
          (fill K (powState c (keep K (statH h U' G' W')) r)) A B ht‖ ≤
          2 * δ + 8 * Real.pi * (Nch m n₀ * M) * ((1 + 2 / E) ^ n₀ * vΓ Γ) * ε₁ +
            (2 * r * g * δ / c +
              3 * Fintype.card (Kept m M K) * Real.exp (-(r * g / (3 * c)))) := by
  set ζ₀ := g * δ / 64 with hζ₀def
  have hζ₀ : 0 < ζ₀ := by positivity
  set Tm := keep K (statH h U' G' W') with hTmdef
  set ζT := statC m M n₀ E (vΓ Γ) b * ε₁ with hζT
  set ρ := (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) + (ζ₀ + ζT) with hρ
  have hTh : Tm.IsHermitian := (statH_herm h1.1 G' hWh).submatrix _
  have : Nonempty (Kept m M K) := ⟨⟨(∅, ∅), by simpa using hK0⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hTh g
  have hTm : ‖Tm - keep K (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))‖ ≤ ζT :=
    static_sub_le hi hp h0 hΔ hE hb hO.bound hε₁0 hε₁1 hUU hGG hWW K
  have hn := norm_nonneg Tm
  have hl1 := abs_le.mp (abs_lowest_le hl)
  have hc0 : 0 < c := by linarith
  have hcT : ‖Tm‖ ≤ c := by linarith
  have hcl : c / 2 ≤ c - l := by linarith
  have hcl' : c - l ≤ 3 * c / 2 := by linarith
  have hcl0 : 0 < c - l := by linarith
  -- the energies are small
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hE0 : 0 < E := hΔ.trans_le hE
  have hθ0 : 0 ≤ thErr m n₀ Δ E (vΓ Γ) s := by rw [thErr]; positivity
  have ha0 : 0 ≤ (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) := by
    have := Real.exp_pos (-ℓ); positivity
  have haτ : (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ g * δ / 64 := by
    have h3 : (Λ + E * K + vΓ Γ) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) ≤ δ / 64 := by
      have : 0 ≤ (1 + vΓ Γ * T) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) := by
        have := Real.exp_pos (-ℓ); positivity
      have h4 := hW
      rw [add_mul] at h4
      linarith
    have e : (Λ + E * K + vΓ Γ) * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s) =
        g * ((Λ + E * K + vΓ Γ) / g * (Real.exp (-ℓ) + thErr m n₀ Δ E (vΓ Γ) s)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hg.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 hg.le
    linarith
  have hζT0 : 0 ≤ ζT := (norm_nonneg _).trans hTm
  have hρ0 : 0 ≤ ρ := by positivity
  have hρg : 7 * ρ ≤ g := by
    have : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
    linarith
  -- the power method
  have htr := trace_pow_ge hTh hl hcT r
  have htr0 : ((((c : ℂ) • 1 - Tm) ^ r).trace) ≠ 0 := by
    rw [htr.2]
    have : 0 < (c - l) ^ r := pow_pos hcl0 r
    exact_mod_cast (this.trans_le htr.1).ne'
  obtain ⟨hσ0, hσ1⟩ := powState_density (sub_psd hTh hcT) r htr0
  set ηs := 28 * r * ρ / c + 3 * Fintype.card (Kept m M K) * Real.exp (-(r * g / (3 * c)))
    with hηs
  have hηs0 : 0 ≤ ηs := by positivity
  have hσ' : (∀ ψ, op Ph ψ = ψ → (⟪ψ, op Tm ψ⟫_ℂ).re ≤ (l + 7 * ρ) * ‖ψ‖ ^ 2) →
      ∀ X, ‖((powState c Tm r - Ph.trace⁻¹ • Ph) * X).trace‖ ≤ ηs * ‖X‖ := by
    intro hw X
    refine (power_close' hTh hl hP hcT hw (by linarith) (by linarith)
      (by linarith) r X).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
    have k1 : 2 * r * (7 * ρ) / (c - l) ≤ 28 * r * ρ / c := by
      rw [div_le_div_iff₀ hcl0 hc0]
      have : 0 ≤ (r : ℝ) * ρ := by positivity
      nlinarith
    have k2 : Real.exp (-(r * (l + g / 2 - l) / (c - l))) ≤ Real.exp (-(r * g / (3 * c))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_div_iff₀ (by positivity) hcl0]
      have : 0 ≤ (r : ℝ) * g := by positivity
      nlinarith
    have k3 := mul_le_mul_of_nonneg_left k2
      (by positivity : (0 : ℝ) ≤ 3 * Fintype.card (Kept m M K))
    linarith
  have hsT' : ζT ≤ g / 24 := by
    have : g * δ ≤ g * (1 / 2) := mul_le_mul_of_nonneg_left hδ2.le hg.le
    linarith
  obtain ⟨ε, hε, H⟩ := ground_close_approx hi hp h0 hΔ hE hΛ hT hg hδ hδ2 hs hs1 hb hO hu hu2 hU'
    hε₁0 hUU hℓ hK hK0 hW hh h1 h2 hχ hχ0 hTm hsT' hζ₀ le_rfl hl hP hσ0 hσ1 hηs0 hσ' hεq0 hq hεq
  refine ⟨ε, hε, fun L D hD hA P₀ e₀ hG hP0 A B hA1 hB1 t ht htT =>
    (H L D hD hA P₀ e₀ hG hP0 A B hA1 hB1 t ht htT).trans ?_⟩
  have k1 : 16 * ζT / g ≤ δ / 4 := by rw [div_le_iff₀ hg]; linarith
  have k2 : 28 * r * ρ / c ≤ 2 * r * g * δ / c := by
    refine div_le_div_of_nonneg_right ?_ hc0.le
    have : ρ ≤ 3 * (g * δ / 64) := by linarith
    have : 0 ≤ (r : ℝ) * g * δ := by positivity
    calc 28 * r * ρ ≤ 28 * r * (3 * (g * δ / 64)) := by gcongr
      _ = 84 / 64 * (r * g * δ) := by ring
      _ ≤ 2 * r * g * δ := by linarith
  clear_value ζT ρ ηs ζ₀
  linarith

end close

/-! ## Bounds for the program -/

section bounds
variable {Δ E B M₀ : ℝ}

/-- The power method gives a state. -/
lemma pow_state {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {T : Matrix n n ℂ}
    (hT : T.IsHermitian) {c : ℝ} (hc : ‖T‖ < c) (r : ℕ) :
    (((c : ℂ) • 1 - T) ^ r).trace ≠ 0 ∧ (powState c T r).PosSemidef ∧
      (powState c T r).trace = 1 := by
  obtain ⟨l, Ph, hl, -⟩ := exists_spectral_matrix hT 1
  have hl1 := abs_le.mp (abs_lowest_le hl)
  have htr := trace_pow_ge hT hl hc.le r
  have h0 : (((c : ℂ) • 1 - T) ^ r).trace ≠ 0 := by
    rw [htr.2]
    have hcl : 0 < c - l := by linarith
    exact_mod_cast ((pow_pos hcl r).trans_le htr.1).ne'
  exact ⟨h0, powState_density (sub_psd hT hc.le) r h0⟩

/-- The multiplier at a node off the axis is bounded. -/
lemma qmul_le {f f' : ℂ → ℂ} (hf : Mult Δ E B M₀ f f') (hB : 0 ≤ B) {z : ℂ}
    (hz : |z.im| < |z.re|) (t : Bool) : ‖qmul t f f' z‖ ≤ B := by
  unfold qmul
  split_ifs with h1 h2 h3
  · exact hf.bound z h2 (by rw [abs_of_pos h2] at hz; exact hz.le)
  · simpa using hB
  · rw [Complex.norm_conj]
    refine hf.bound' (-z) (by simp; linarith) ?_
    rw [Complex.neg_im, abs_neg, Complex.neg_re]
    rw [abs_of_neg h3] at hz; exact hz.le
  · simpa using hB

variable {S : Finset ℝ} {σ Rn : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)}

lemma ruleG_w_le (hq : GoodNodes S σ Rn q) (j) : ‖(ruleG Γ q E n₀).w j‖ ≤ Rn := by
  have h1 : ‖(ruleG Γ q E n₀).w j‖ = ‖(q.get (ofLex j).1).1‖ := by
    show ‖qw _‖ = _
    unfold qw; split_ifs <;> simp
  rw [h1]; exact (hq _ (List.get_mem _ _)).2.2

lemma ruleG_a_le (hS : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes S σ Rn q)
    (hΔ : 0 < Δ) (hE : 0 < E) (c j) : ‖(ruleG Γ q E n₀).a c j‖ ≤ (1 + 2 / E) ^ n₀ := by
  show ‖if _ then qmul _ _ _ _ else 0‖ ≤ _
  split_ifs
  · exact qmul_le (mult_gφ hΔ hE c) (by positivity)
      (dom_sub hS hσ hσ1 (hq _ (List.get_mem _ _)).1) _
  · simp; positivity

lemma ruleG_b_le (hS : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes S σ Rn q)
    (hΔ : 0 < Δ) (hE : 0 < E) (c j) :
    ‖(ruleG Γ q E n₀).b c j‖ ≤ mass Γ q * (1 + 2 / E) ^ n₀ := by
  set p := q.get (ofLex j).1
  have hm : ‖p.2‖ * ‖Γ p.1‖ ≤ mass Γ q := by
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨p, List.get_mem _ _, rfl⟩)
    intro x hx; obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; positivity
  show ‖qconj _ (p.2 * Γ p.1 _ _) * qmul _ _ _ _‖ ≤ _
  rw [norm_mul]
  have : ∀ t (x : ℂ), ‖qconj t x‖ = ‖x‖ := fun t x => by unfold qconj; split_ifs <;> simp
  rw [this, norm_mul]
  refine mul_le_mul ((mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _)
    (norm_nonneg _)).trans hm) (qmul_le (mult_gφ hΔ hE c).symm (by positivity)
      (dom_sub hS hσ hσ1 (hq _ (List.get_mem _ _)).1) _) (norm_nonneg _)
    ((by positivity : (0 : ℝ) ≤ ‖p.2‖ * ‖Γ p.1‖).trans hm)

lemma norm_evolO_le (c : Fin (Nch m n₀)) : ‖evolO m M n₀ c‖ ≤ 1 := by
  unfold evolO; split_ifs
  · exact (Exchange.norm_ext_le _).trans (chO_le _)
  · simp

lemma norm_swapO_le {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {u : ℝ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (c : Fin (Nch m n₀)) : ‖swapO U u c‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖((u : ℂ)⁻¹ * conj (U a c)) • ef (parity (Fin m)) a‖ ≤ ∑ a, u⁻¹ * ‖U a c‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, norm_mul, norm_inv, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hu.le]
        exact mul_le_of_le_one_right (by positivity) (norm_ef_le norm_parity_le a)
    _ = u⁻¹ * ∑ a, ‖U a c‖ := by rw [Finset.mul_sum]
    _ ≤ u⁻¹ * u := by gcongr; exact hU c
    _ = 1 := inv_mul_cancel₀ hu.ne'

/-- The bound on the generators of the two steps. -/
noncomputable def genB (Λ : ℝ) (L m N : ℕ) (Rn B μ : ℝ) : ℝ :=
  2 * Λ + (L * m : ℕ) * (2 * Rn + 4 * N * (B + μ * B))

/-- **The generators of the two steps are bounded** by the nodes, the mass of the rule and `‖h‖`. -/
lemma norm_gens_le (hS : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes S σ Rn q)
    (hΔ : 0 < Δ) (hE : 0 < E) {Λ : ℝ} {h : IOp m} (hh : ‖h‖ ≤ Λ) (k : ℕ)
    {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {u : ℝ} (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) :
    ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k (ext (Fin M) h) (evolO m M n₀) true‖ ≤
      genB Λ q.length m (Nch m n₀) Rn ((1 + 2 / E) ^ n₀) (mass Γ q) ∧
    ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k 0 (swapO U u) false‖ ≤
      genB Λ q.length m (Nch m n₀) Rn ((1 + 2 / E) ^ n₀) (mass Γ q) := by
  have hc : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hh
  have g1 := norm_secGen_le (· = 0) (ruleG Γ q E n₀) aP_par (K := k) norm_evolO_le
    (ruleG_w_le hq)
    (ruleG_a_le hS hσ hσ1 hq hΔ hE) (ruleG_b_le hS hσ hσ1 hq hΔ hE) true (h := ext (Fin M) h)
  have g2 := norm_secGen_le (· = 0) (ruleG Γ q E n₀) aP_par (K := k) (norm_swapO_le hu hU)
    (ruleG_w_le hq)
    (ruleG_a_le hS hσ hσ1 hq hΔ hE) (ruleG_b_le hS hσ hσ1 hq hΔ hE) false (h := 0)
  rw [hc] at g1 g2
  have e1 := (Exchange.norm_ext_le (κ := Fin M) h).trans hh
  have hB : 0 ≤ (1 + 2 / E) ^ n₀ := by positivity
  unfold genB
  constructor
  · rw [mul_comm (mass Γ q)]; linarith
  · rw [norm_zero, mul_zero, zero_add] at g2; rw [mul_comm (mass Γ q)]; linarith

/-- A bound on the static Hamiltonian from its coefficients. -/
lemma norm_statH_le (h : IOp m) {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    {G W : Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} {b γ : ℝ} (hb : 0 ≤ b) (hγ : 1 ≤ γ)
    (hU : ∀ a c, ‖U a c‖ ≤ b + 1) (hG : ∀ c c', ‖G c c'‖ ≤ γ) (hW : ∀ c c', ‖W c c'‖ ≤ γ) :
    ‖statH h U G W‖ ≤ ‖h‖ + (8 * m * M * Nch m n₀ + 3 * (M : ℝ) ^ 2 * (Nch m n₀ : ℝ) ^ 2) *
      ((b + 1) ^ 2 * γ * ((b + 1) * γ)) := by
  have hκ : 0 ≤ (b + 1) * γ := by positivity
  have h1 := statH_sub_le h (U := U) (U' := 0) (G := G) (W := W) (G' := 0) (W' := 0)
    (by linarith) hγ hU (fun _ _ => by simp; linarith) (fun _ _ => by simp; linarith) hW
    (fun _ _ => by simp; linarith) hκ
    (fun a c => by
      rw [Matrix.zero_apply, sub_zero]
      exact (hU a c).trans (le_mul_of_one_le_right (by linarith) hγ))
    (fun c c' => by
      rw [Matrix.zero_apply, sub_zero]
      exact (hG c c').trans (le_mul_of_one_le_left (by linarith) (by linarith)))
    (fun c c' => by
      rw [Matrix.zero_apply, sub_zero]
      exact (hW c c').trans (le_mul_of_one_le_left (by linarith) (by linarith)))
  have e : statH h (0 : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) 0 0 = ext (Fin M) h := by
    simp [statH, bf]
  rw [e] at h1
  have h2 := Exchange.norm_ext_le (κ := Fin M) h
  have h3 := norm_sub_norm_le (statH h U G W) (ext (Fin M) h)
  linarith

end bounds

section final

/-! ## The reduced error -/

section reduce
variable {T g δ c₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}

/-- The error `δ' = δ/(c₀ X)` at which the parameters of `GroundSize` are taken. -/
noncomputable def dl (c₀ T g δ : ℝ) : ℝ := δ / (c₀ * gX T g δ)

lemma gX_dl (hc : 1 ≤ c₀) (hd : Dom T g δ) : gX T g (dl c₀ T g δ) = c₀ * gX T g δ ^ 2 := by
  have h4 := hd.four_le
  have hδ := hd.2.2.1
  rw [dl, gX, gX] at *
  field_simp

lemma Dom.red (hc : 1 ≤ c₀) (hd : Dom T g δ) : Dom T g (dl c₀ T g δ) := by
  have h4 := hd.four_le
  obtain ⟨hT, hg, hδ, hδ2⟩ := hd
  refine ⟨hT, hg, by rw [dl]; positivity, ?_⟩
  rw [dl, div_lt_iff₀ (by positivity)]
  nlinarith

lemma dl_le (hc : 1 ≤ c₀) (hd : Dom T g δ) : dl c₀ T g δ ≤ δ / 4 := by
  have h4 := hd.four_le
  rw [dl]
  exact div_le_div_of_nonneg_left hd.2.2.1.le (by norm_num) (by nlinarith)

lemma lxg_dl (hc : 1 ≤ c₀) (hd : Dom T g δ) :
    lxg T g (dl c₀ T g δ) ≤ (Real.log c₀ + 2) * lxg T g δ := by
  have h4 := hd.four_le
  have h1 := hd.one_le
  have h0 := Real.log_nonneg hc
  rw [lxg, gX_dl hc hd, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [← lxg]; push_cast; nlinarith

lemma lxg_le_dl (hc : 1 ≤ c₀) (hd : Dom T g δ) : lxg T g δ ≤ lxg T g (dl c₀ T g δ) := by
  have h4 := hd.four_le
  rw [lxg, lxg, gX_dl hc hd]
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma LogX.red (hc : 1 ≤ c₀) (hf : LogX f) : LogX fun T g δ => f T g (dl c₀ T g δ) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨|a| * (Real.log c₀ + 2), fun T g δ hd => ?_⟩
  have h1 := ha T g _ (hd.red hc)
  have h2 := lxg_dl hc hd
  have h3 := (hd.red hc).one_le
  calc _ ≤ |a| * lxg T g (dl c₀ T g δ) := h1.trans (by gcongr; exact le_abs_self a)
    _ ≤ |a| * ((Real.log c₀ + 2) * lxg T g δ) := by gcongr
    _ = _ := by ring

lemma PowX.red (hc : 1 ≤ c₀) (hf : PowX f) : PowX fun T g δ => f T g (dl c₀ T g δ) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨|a| * (Real.log c₀ + 2), fun T g δ hd => (ha T g _ (hd.red hc)).trans ?_⟩
  have h2 := lxg_dl hc hd
  have h3 := (hd.red hc).one_le
  refine Real.exp_le_exp.mpr ?_
  calc a * lxg T g (dl c₀ T g δ) ≤ |a| * lxg T g (dl c₀ T g δ) := by
        gcongr; exact le_abs_self a
    _ ≤ |a| * ((Real.log c₀ + 2) * lxg T g δ) := by gcongr
    _ = _ := by ring

lemma LogX.exp (hf : LogX f) {a : ℝ} (ha : 0 ≤ a) :
    PowX fun T g δ => Real.exp (a * f T g δ) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨a * c, fun T g δ hd => Real.exp_le_exp.mpr ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc T g δ hd) ha

lemma powX_inv_g : PowX fun _ g _ => 1 / g := by
  refine powX_X.mono fun T g δ hd => ?_
  obtain ⟨hT, hg, hδ, hδ2⟩ := hd
  rw [gX, le_div_iff₀ hδ]
  have : 0 ≤ 1 / g := by positivity
  nlinarith

lemma powX_T : PowX fun T _ _ => T := powX_X.mono fun _ _ _ hd => hd.T_le

lemma powX_inv_δ : PowX fun _ _ δ => 1 / δ := powX_X.mono fun _ _ _ hd => hd.inv_le

lemma LogX.of_powX_log {h : ℝ → ℝ → ℝ → ℝ} (hh : PowX h) (h0 : ∀ T g δ, Dom T g δ → 0 < h T g δ)
    (hf : ∀ T g δ, Dom T g δ → f T g δ ≤ Real.log (h T g δ)) : LogX f :=
  (hh.log h0).mono hf

end reduce

/-! ## The parameters of the program -/

/-- `⌈log₂ y⌉`. -/
noncomputable def lg (y : ℝ) : ℕ := ⌈Real.log y / Real.log 2⌉₊

lemma two_pow_eq (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]

lemma le_two_pow_lg {y : ℝ} (hy : 0 < y) : y ≤ 2 ^ lg y := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [two_pow_eq]
  calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
        have := Nat.le_ceil (Real.log y / Real.log 2)
        rw [div_le_iff₀ h2] at this; exact this)

lemma two_pow_lg_le {y : ℝ} (hy : 1 ≤ y) : (2 : ℝ) ^ lg y ≤ 2 * y := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h0 : 0 ≤ Real.log y / Real.log 2 := div_nonneg (Real.log_nonneg hy) h2.le
  have h1 := Nat.ceil_lt_add_one h0
  have h3 : (lg y : ℝ) * Real.log 2 ≤ Real.log y + Real.log 2 := by
    have := mul_le_mul_of_nonneg_right h1.le h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul] at this; exact this
  rw [two_pow_eq]
  calc _ ≤ Real.exp (Real.log y + Real.log 2) := Real.exp_le_exp.mpr h3
    _ = 2 * y := by rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by norm_num)]; ring

lemma lg_le {y : ℝ} (hy : 1 ≤ y) : (lg y : ℝ) ≤ 2 * Real.log y + 1 := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hy0 := Real.log_nonneg hy
  have h0 : 0 ≤ Real.log y / Real.log 2 := div_nonneg hy0 h2.le
  refine (Nat.ceil_lt_add_one h0).le.trans ?_
  have : Real.log y / Real.log 2 ≤ 2 * Real.log y := by
    rw [div_le_iff₀ h2]
    have : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith
  linarith

/-- The constants of Theorem 2: the band `Δ ≤ E`, the bound `Λ` on `h`, `v = vΓ`, the constant `Kq`
    of the rule and the factor `c₀` of the reduced error. -/
structure GConst where
  m : ℕ
  Δ : ℝ
  E : ℝ
  Λ : ℝ
  v : ℝ
  Kq : ℝ
  c₀ : ℝ
  hΔ : 0 < Δ
  hE : Δ ≤ E
  hΛ : 0 ≤ Λ
  hv : 1 ≤ v
  hKq : 0 < Kq
  hc₀ : 1 ≤ c₀

namespace GConst
variable (C : GConst) (T g δ : ℝ)

/-- The reduced error. -/
noncomputable def dr : ℝ := dl C.c₀ T g δ
/-- The number of powers. -/
noncomputable def n0 : ℕ := n0P C.Δ C.E C.Λ C.v T g (C.dr T g δ)
/-- The number of channels. -/
noncomputable def N : ℕ := Nch C.m (C.n0 T g δ)
/-- The cutoff. -/
noncomputable def k : ℕ := kP C.Δ C.E C.Λ C.v T g (C.dr T g δ)
/-- The cutoff parameter. -/
noncomputable def ell : ℝ := ellP C.Δ C.E C.Λ C.v T g (C.dr T g δ)
/-- The size of the dropped orbitals. -/
noncomputable def s : ℝ := sP C.m C.Δ C.E C.Λ C.v T g (C.dr T g δ)
/-- The bound on the rows. -/
noncomputable def b : ℝ := 2 ^ C.N T g δ * √((C.N T g δ + 1) / C.s T g δ ^ 2)
/-- The bound on the column sums of the rows. -/
noncomputable def u : ℕ := ⌈2 * (C.N T g δ + 1) * (C.b T g δ + 1)⌉₊
/-- The bound on the multipliers. -/
noncomputable def B : ℝ := (1 + 2 / C.E) ^ C.n0 T g δ
/-- The bound on the overlaps and energies, plus one. -/
noncomputable def gam : ℝ := gamC C.E C.v (C.n0 T g δ) + 1
/-- The constant of `static_sub_le`. -/
noncomputable def sc : ℝ := statC C.m (C.N T g δ) (C.n0 T g δ) C.E C.v (C.b T g δ)
/-- The precision of the overlaps, energies and rows. -/
noncomputable def e1 : ℝ := C.dr T g δ * min 1 g /
  (64 * (C.sc T g δ + 8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ * C.v + 1))
/-- The cutoff of the energies. -/
noncomputable def R : ℕ := ⌈2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ⌉₊ + 1
/-- The time scale of the exchange. -/
noncomputable def Z : ℝ := (4 * C.N T g δ * (T + Real.pi / 2 * C.u T g δ)) ^ 2
/-- The scale of the pivots. -/
noncomputable def mu : ℝ := orbμ (C.N T g δ) (C.s T g δ ^ 2)
/-- The error of the rule. -/
noncomputable def eq : ℝ := C.e1 T g δ * C.mu T g δ ^ 2 * C.dr T g δ /
  (256 * C.B T g δ ^ 2 * (C.R T g δ : ℝ) ^ 2 * ((C.N T g δ : ℝ) + 1) ^ 2 * (1 + C.Z T g δ))
/-- `log (1/εq)`. -/
noncomputable def lq : ℝ := Real.log (1 / C.eq T g δ)
/-- The scale of Newton–Schulz. -/
noncomputable def rN : ℕ := (C.N T g δ + 1) * ⌈C.B T g δ ^ 2 * C.v ^ 2 + 1⌉₊
/-- The number of Newton–Schulz steps. -/
noncomputable def kN : ℕ :=
  lg (4 * (C.rN T g δ : ℝ) ^ 2 / (C.e1 T g δ * C.mu T g δ ^ 2))
/-- The bound on the static matrix. -/
noncomputable def sB : ℝ := C.Λ + (8 * C.m * C.N T g δ * C.N T g δ +
  3 * (C.N T g δ : ℝ) ^ 2 * (C.N T g δ : ℝ) ^ 2) *
    ((C.b T g δ + 1) ^ 2 * C.gam T g δ * ((C.b T g δ + 1) * C.gam T g δ))
/-- The shift of the power method. -/
noncomputable def c : ℕ := ⌈2 * C.sB T g δ + g⌉₊
/-- `log (24 · 2^m 2^N/δ)`. -/
noncomputable def Lp : ℝ := Real.log (24 * (2 ^ C.m * 2 ^ C.N T g δ) / δ)
/-- The number of squarings of the power method. -/
noncomputable def kp : ℕ := lg (3 * (C.c T g δ / g) * C.Lp T g δ + 1)
/-- The bound on the generators. -/
noncomputable def gG : ℝ := 2 * C.Λ + C.Kq * C.lq T g δ ^ 2 * C.m *
  (2 * Real.exp (C.Kq * C.lq T g δ) + 4 * C.N T g δ * (C.B T g δ + C.Kq * C.lq T g δ * C.B T g δ))

/-! ### The parameters are admissible -/

variable (C : GConst) {T g δ : ℝ}

lemma E_pos : 0 < C.E := C.hΔ.trans_le C.hE
lemma v_nonneg : 0 ≤ C.v := zero_le_one.trans C.hv

lemma dom_dr (hd : Dom T g δ) : Dom T g (C.dr T g δ) := hd.red C.hc₀
lemma dr_pos (hd : Dom T g δ) : 0 < C.dr T g δ := (C.dom_dr hd).2.2.1
lemma dr_le (hd : Dom T g δ) : C.dr T g δ ≤ δ / 4 := dl_le C.hc₀ hd

lemma s_pos (hd : Dom T g δ) : 0 < C.s T g δ :=
  (small_params (m := C.m) C.hΔ C.hE C.hΛ C.v_nonneg (C.dom_dr hd)).2.1
lemma s_le (hd : Dom T g δ) : C.s T g δ ≤ 1 :=
  (small_params (m := C.m) C.hΔ C.hE C.hΛ C.v_nonneg (C.dom_dr hd)).2.2.1

lemma B_one : 1 ≤ C.B T g δ :=
  one_le_pow₀ (by have := C.E_pos; linarith [show 0 < 2 / C.E by positivity])

lemma B_sq : (1 + 2 / C.E) ^ (2 * C.n0 T g δ) = C.B T g δ ^ 2 := by
  rw [B, ← pow_mul, mul_comm]

lemma b_one (hd : Dom T g δ) : 1 ≤ C.b T g δ := by
  have hs := C.s_pos hd
  have hs1 := C.s_le hd
  have h1 : 1 ≤ ((C.N T g δ : ℝ) + 1) / C.s T g δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : C.s T g δ ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    have : (0 : ℝ) ≤ C.N T g δ := Nat.cast_nonneg _
    linarith
  have h2 : 1 ≤ √(((C.N T g δ : ℝ) + 1) / C.s T g δ ^ 2) := Real.one_le_sqrt.mpr h1
  have h3 : (1 : ℝ) ≤ 2 ^ C.N T g δ := one_le_pow₀ (by norm_num)
  rw [b]; nlinarith

lemma gam_one : 1 ≤ C.gam T g δ := by
  have := C.E_pos; have := C.v_nonneg
  rw [gam, gamC]; have : 0 ≤ (1 + C.E) * ((1 + 2 / C.E) ^ (2 * C.n0 T g δ) * C.v ^ 2) := by
    positivity
  linarith

lemma sc_nonneg : 0 ≤ C.sc T g δ := by
  have := C.E_pos; have := C.v_nonneg
  rw [sc, statC, gamC]; positivity

lemma e1_pos (hd : Dom T g δ) : 0 < C.e1 T g δ := by
  have := C.dr_pos hd; have : 0 ≤ C.sc T g δ := C.sc_nonneg
  have := C.v_nonneg; have : 1 ≤ C.B T g δ := C.B_one
  have hg := hd.2.1
  rw [e1]; have : 0 < min 1 g := lt_min one_pos hg
  positivity

lemma e1_bounds (hd : Dom T g δ) : C.e1 T g δ ≤ 1 / 128 ∧
    C.sc T g δ * C.e1 T g δ ≤ g * C.dr T g δ / 64 ∧
    8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ * C.v * C.e1 T g δ ≤ C.dr T g δ / 64 := by
  have hdr := C.dr_pos hd; have hdr1 := C.dr_le hd; have hδ2 := hd.2.2.2
  have hsc : 0 ≤ C.sc T g δ := C.sc_nonneg
  have hv := C.v_nonneg; have hB : 1 ≤ C.B T g δ := C.B_one
  have hg := hd.2.1
  have hm0 : 0 < min 1 g := lt_min one_pos hg
  have hm1 : min 1 g ≤ 1 := min_le_left _ _
  have hmg : min 1 g ≤ g := min_le_right _ _
  set Y := 8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ * C.v with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  set D := C.sc T g δ + Y + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have he : C.e1 T g δ = C.dr T g δ * min 1 g / (64 * D) := rfl
  have hdm : C.dr T g δ * min 1 g ≤ C.dr T g δ * 1 := mul_le_mul_of_nonneg_left hm1 hdr.le
  refine ⟨?_, ?_, ?_⟩
  · rw [he, div_le_iff₀ (by positivity)]; nlinarith
  · rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : C.dr T g δ * min 1 g ≤ C.dr T g δ * g := mul_le_mul_of_nonneg_left hmg hdr.le
    have : 0 ≤ C.dr T g δ * min 1 g := by positivity
    nlinarith
  · rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ C.dr T g δ * min 1 g := by positivity
    nlinarith

lemma mu_pos (hd : Dom T g δ) : 0 < C.mu T g δ := by
  have := C.s_pos hd; rw [mu, orbμ]; positivity

lemma mu_le (hd : Dom T g δ) : C.mu T g δ ≤ 1 / 2 := by
  have hs := C.s_pos hd; have hs1 := C.s_le hd
  rw [mu, orbμ, div_le_iff₀ (by positivity)]
  have h1 : C.s T g δ ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have h2 : (1 : ℝ) ≤ 4 ^ C.N T g δ := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ C.N T g δ := Nat.cast_nonneg _
  nlinarith

lemma R_one : (1 : ℝ) ≤ C.R T g δ := by
  rw [R]; push_cast
  have : (0 : ℝ) ≤ (⌈2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ⌉₊ : ℕ) := Nat.cast_nonneg _
  linarith

lemma R_sq : 2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ ≤ (C.R T g δ : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ C.R T g δ := C.R_one
  have h2 : 2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ ≤ C.R T g δ := by
    rw [R]; push_cast; linarith [Nat.le_ceil (2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ)]
  nlinarith

lemma Z_nonneg : 0 ≤ C.Z T g δ := sq_nonneg _

lemma eq_bounds (hd : Dom T g δ) : 0 < C.eq T g δ ∧ C.eq T g δ < 1 / 2 ∧
    C.B T g δ ^ 2 * C.eq T g δ ≤ C.e1 T g δ * C.mu T g δ ^ 2 / (4 * ((C.N T g δ : ℝ) + 1) ^ 2) ∧
    C.B T g δ ^ 2 * C.eq T g δ ≤ C.e1 T g δ ∧
    C.B T g δ ^ 2 * ((C.R T g δ : ℝ) ^ 2 * C.eq T g δ + C.E ^ 3 * C.v ^ 2 / (C.R T g δ : ℝ) ^ 2)
      ≤ C.e1 T g δ ∧
    C.B T g δ ^ 2 * C.eq T g δ * C.Z T g δ ≤ C.dr T g δ / 128 := by
  have he := C.e1_pos hd; have he1 := (C.e1_bounds hd).1
  have hm := C.mu_pos hd; have hm1 := C.mu_le hd
  have hdr := C.dr_pos hd; have hdr1 := C.dr_le hd; have hδ2 := hd.2.2.2
  have hB : 1 ≤ C.B T g δ := C.B_one
  have hR : (1 : ℝ) ≤ C.R T g δ := C.R_one
  have hR2 := C.R_sq (T := T) (g := g) (δ := δ)
  have hZ : 0 ≤ C.Z T g δ := C.Z_nonneg
  have hN : (1 : ℝ) ≤ (C.N T g δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (C.N T g δ)]
  set B := C.B T g δ; set R : ℝ := (C.R T g δ : ℝ); set N1 : ℝ := (C.N T g δ : ℝ) + 1
  set e := C.e1 T g δ; set μ := C.mu T g δ; set d := C.dr T g δ; set Z := C.Z T g δ
  have hq : C.eq T g δ = e * μ ^ 2 * d / (256 * B ^ 2 * R ^ 2 * N1 ^ 2 * (1 + Z)) := rfl
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hR2' : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hN2 : 1 ≤ N1 ^ 2 := one_le_pow₀ hN
  have hμ2 : μ ^ 2 ≤ 1 / 4 := by nlinarith
  have hD : 0 < 256 * B ^ 2 * R ^ 2 * N1 ^ 2 * (1 + Z) := by positivity
  have hZ1 : 1 ≤ 1 + Z := by linarith
  have p1 : 1 ≤ N1 ^ 2 * (1 + Z) := one_le_mul_of_one_le_of_one_le hN2 hZ1
  have p2 : 1 ≤ R ^ 2 * (N1 ^ 2 * (1 + Z)) := one_le_mul_of_one_le_of_one_le hR2' p1
  have p3 : 1 ≤ B ^ 2 * (R ^ 2 * (N1 ^ 2 * (1 + Z))) := one_le_mul_of_one_le_of_one_le hB2 p2
  have hδ' : d ≤ 1 / 8 := by linarith
  have k1 : B ^ 2 * C.eq T g δ = e * μ ^ 2 * d / (256 * R ^ 2 * N1 ^ 2 * (1 + Z)) := by
    rw [hq]; field_simp
  have k0 : 0 ≤ e * μ ^ 2 * d := by positivity
  have k2 : B ^ 2 * C.eq T g δ ≤ e * μ ^ 2 / (4 * N1 ^ 2) := by
    rw [k1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : d * (4 * N1 ^ 2) ≤ 256 * R ^ 2 * N1 ^ 2 * (1 + Z) := by
      have a1 : d * (4 * N1 ^ 2) ≤ N1 ^ 2 := by nlinarith
      have a2 : N1 ^ 2 ≤ R ^ 2 * (N1 ^ 2 * (1 + Z)) := by
        have := mul_le_mul_of_nonneg_left p1 (sq_nonneg N1)
        have := mul_le_mul_of_nonneg_right hR2' (by positivity : 0 ≤ N1 ^ 2 * (1 + Z))
        nlinarith
      nlinarith
    have : 0 ≤ e * μ ^ 2 := by positivity
    nlinarith
  have k3 : e * μ ^ 2 / (4 * N1 ^ 2) ≤ e := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨by rw [hq]; positivity, ?_, k2, k2.trans k3, ?_, ?_⟩
  · rw [hq, div_lt_iff₀ hD]
    have a1 : e * μ ^ 2 ≤ 1 * (1 / 4) := by nlinarith
    have a2 : e * μ ^ 2 * d ≤ 1 / 4 * 1 := by nlinarith
    have a3 : 256 * B ^ 2 * R ^ 2 * N1 ^ 2 * (1 + Z) =
        256 * (B ^ 2 * (R ^ 2 * (N1 ^ 2 * (1 + Z)))) := by
      ring
    rw [a3]; linarith
  · have k4 : B ^ 2 * (R ^ 2 * C.eq T g δ) ≤ e / 2 := by
      have e1 : B ^ 2 * (R ^ 2 * C.eq T g δ) = e * μ ^ 2 * d / (256 * N1 ^ 2 * (1 + Z)) := by
        rw [hq]; field_simp
      rw [e1, div_le_iff₀ (by positivity)]
      have a1 : μ ^ 2 * d ≤ 1 := by nlinarith
      have a2 : e * μ ^ 2 * d ≤ e * 1 := by
        have := mul_le_mul_of_nonneg_left a1 he.le; linarith [mul_assoc e (μ ^ 2) d]
      have a3 : e / 2 * (256 * N1 ^ 2 * (1 + Z)) = 128 * e * (N1 ^ 2 * (1 + Z)) := by ring
      rw [a3]
      have := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ 128 * e)
      nlinarith
    have k5 : B ^ 2 * (C.E ^ 3 * C.v ^ 2 / R ^ 2) ≤ e / 2 := by
      have h := C.R_sq (T := T) (g := g) (δ := δ)
      rw [div_le_iff₀ he] at h
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    rw [mul_add]; linarith
  · rw [k1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have a1 : e * μ ^ 2 ≤ 1 := by nlinarith
    have a2 : e * μ ^ 2 * d * Z ≤ d * (1 + Z) := by
      have b1 : 0 ≤ d * Z := by positivity
      have b2 : e * μ ^ 2 * (d * Z) ≤ 1 * (d * Z) := mul_le_mul_of_nonneg_right a1 b1
      have b3 : e * μ ^ 2 * d * Z = e * μ ^ 2 * (d * Z) := by ring
      linarith only [b2, b3, hdr]
    have a3 : d * (1 + Z) ≤ d * (R ^ 2 * (N1 ^ 2 * (1 + Z))) := by
      have q1 : 1 ≤ R ^ 2 * N1 ^ 2 := one_le_mul_of_one_le_of_one_le hR2' hN2
      have q2 := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ 1 + Z)
      have q3 : R ^ 2 * N1 ^ 2 * (1 + Z) = R ^ 2 * (N1 ^ 2 * (1 + Z)) := by ring
      rw [one_mul, q3] at q2
      exact mul_le_mul_of_nonneg_left q2 hdr.le
    have a4 : d * (256 * R ^ 2 * N1 ^ 2 * (1 + Z)) =
        256 * (d * (R ^ 2 * (N1 ^ 2 * (1 + Z)))) := by ring
    have a5 : 0 ≤ d * (1 + Z) := by positivity
    rw [a4]; linarith only [a2, a3, a5]

lemma rN_sq : ((C.N T g δ : ℝ) + 1) ^ 2 * (C.B T g δ ^ 2 * C.v ^ 2 + 1) ≤ (C.rN T g δ : ℝ) ^ 2 := by
  have h0 : 0 ≤ C.B T g δ ^ 2 * C.v ^ 2 := by positivity
  have h1 : 1 ≤ C.B T g δ ^ 2 * C.v ^ 2 + 1 := by linarith
  have h2 := Nat.le_ceil (C.B T g δ ^ 2 * C.v ^ 2 + 1)
  have h3 : (1 : ℝ) ≤ ⌈C.B T g δ ^ 2 * C.v ^ 2 + 1⌉₊ := h1.trans h2
  rw [rN]; push_cast
  have : C.B T g δ ^ 2 * C.v ^ 2 + 1 ≤ (⌈C.B T g δ ^ 2 * C.v ^ 2 + 1⌉₊ : ℝ) ^ 2 := by nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma rN_one : (1 : ℝ) ≤ C.rN T g δ := by
  have h0 : 0 ≤ C.B T g δ ^ 2 * C.v ^ 2 := by positivity
  have h1 : 1 ≤ C.B T g δ ^ 2 * C.v ^ 2 + 1 := by linarith
  have h3 : (1 : ℝ) ≤ ⌈C.B T g δ ^ 2 * C.v ^ 2 + 1⌉₊ := h1.trans (Nat.le_ceil _)
  rw [rN]; push_cast
  have : (1 : ℝ) ≤ (C.N T g δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (C.N T g δ)]
  nlinarith

lemma kN_arg (hd : Dom T g δ) :
    1 ≤ 4 * (C.rN T g δ : ℝ) ^ 2 / (C.e1 T g δ * C.mu T g δ ^ 2) := by
  have he := C.e1_pos hd; have he1 := (C.e1_bounds hd).1
  have hm := C.mu_pos hd; have hm1 := C.mu_le hd
  have hr : (1 : ℝ) ≤ C.rN T g δ := C.rN_one
  rw [le_div_iff₀ (by positivity)]
  have : C.e1 T g δ * C.mu T g δ ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma kN_spec (hd : Dom T g δ) :
    4 * (C.rN T g δ : ℝ) ^ 2 ≤ 2 ^ C.kN T g δ * C.e1 T g δ * C.mu T g δ ^ 2 := by
  have he := C.e1_pos hd; have hm := C.mu_pos hd
  have h := le_two_pow_lg (lt_of_lt_of_le one_pos (C.kN_arg hd))
  rw [div_le_iff₀ (by positivity)] at h
  rw [kN, mul_assoc]; exact h

lemma c_ge : 2 * C.sB T g δ + g ≤ C.c T g δ := Nat.le_ceil _

lemma Lp_pos (hd : Dom T g δ) : 0 < C.Lp T g δ := by
  have hδ := hd.2.2.1; have hδ2 := hd.2.2.2
  refine Real.log_pos ?_
  rw [one_lt_div hδ]
  have : (1 : ℝ) ≤ 2 ^ C.m * 2 ^ C.N T g δ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  linarith

lemma kp_spec (hd : Dom T g δ) :
    3 * (C.c T g δ / g) * C.Lp T g δ + 1 ≤ 2 ^ C.kp T g δ ∧
      (2 : ℝ) ^ C.kp T g δ ≤ 2 * (3 * (C.c T g δ / g) * C.Lp T g δ + 1) := by
  have hg := hd.2.1
  have hL := C.Lp_pos hd
  have h1 : 1 ≤ 3 * (C.c T g δ / g) * C.Lp T g δ + 1 := by
    have : 0 ≤ 3 * (C.c T g δ / g) * C.Lp T g δ := by positivity
    linarith
  exact ⟨le_two_pow_lg (by linarith), two_pow_lg_le h1⟩

lemma u_ge : 2 * ((C.N T g δ : ℝ) + 1) * (C.b T g δ + 1) ≤ C.u T g δ :=
  Nat.le_ceil _

/-! ### The parameters are powers of `X` -/

lemma logX_n0 : LogX fun T g δ => (C.n0 T g δ : ℝ) :=
  (logX_n0P C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma logX_k : LogX fun T g δ => (C.k T g δ : ℝ) :=
  (logX_kP C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma logX_N : LogX fun T g δ => (C.N T g δ : ℝ) + 1 :=
  (Quench.logX_N (m := C.m) C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma logX_ell : LogX fun T g δ => C.ell T g δ :=
  (logX_ellP C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma powX_four : PowX fun T g δ => (4 : ℝ) ^ C.N T g δ :=
  (powX_four_N (m := C.m) C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma powX_two : PowX fun T g δ => (2 : ℝ) ^ C.N T g δ :=
  C.powX_four.mono fun T g δ _ => pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma powX_inv_s : PowX fun T g δ => 1 / C.s T g δ :=
  (powX_inv_sP (m := C.m) C.hΔ C.hE C.hΛ C.v_nonneg).red C.hc₀

lemma powX_N : PowX fun T g δ => (C.N T g δ : ℝ) + 1 := C.logX_N.powX

lemma powX_b : PowX fun T g δ => C.b T g δ := by
  refine (C.powX_two.mul (C.powX_N.mul C.powX_inv_s fun T g δ hd => (one_div_pos.mpr
    (C.s_pos hd)).le) fun T g δ hd => by have := C.s_pos hd; positivity).mono fun T g δ hd => ?_
  have hs := C.s_pos hd
  have hN : (1 : ℝ) ≤ (C.N T g δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (C.N T g δ)]
  rw [b]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

lemma powX_u : PowX fun T g δ => (C.u T g δ : ℝ) := by
  refine ((((powX_const 2).mul C.powX_N fun _ _ _ _ => by positivity).mul
    (C.powX_b.add (powX_const 1)) fun T g δ hd => by linarith [C.b_one hd]).add
      (powX_const 1)).mono fun T g δ hd => (Nat.ceil_lt_add_one ?_).le
  have := C.b_one hd; positivity

lemma powX_B : PowX fun T g δ => C.B T g δ :=
  LogX.pow (n := C.n0) C.logX_n0 (by have := C.E_pos; linarith [show 0 < 2 / C.E by positivity])

lemma powX_gam : PowX fun T g δ => C.gam T g δ := by
  have := C.E_pos
  refine ((((powX_const (1 + C.E)).mul ((C.powX_B.mul C.powX_B fun T g δ _ => by
    have : 1 ≤ C.B T g δ := C.B_one; linarith).mul (powX_const (C.v ^ 2))
      fun _ _ _ _ => by positivity) fun T g δ _ => by
        have : 1 ≤ C.B T g δ := C.B_one; positivity)).add (powX_const 1)).mono
          fun T g δ _ => le_of_eq ?_
  rw [gam, gamC, B_sq]; ring

lemma powX_sc : PowX fun T g δ => C.sc T g δ := by
  have hN := C.powX_N
  have hNN : PowX fun T g δ => (C.N T g δ : ℝ) := hN.mono fun _ _ _ _ => by linarith
  have h1 : PowX fun T g δ => 8 * C.m * (C.N T g δ : ℝ) * C.N T g δ +
      3 * (C.N T g δ : ℝ) ^ 2 * (C.N T g δ : ℝ) ^ 2 := by
    refine ((((powX_const (8 * C.m)).mul hNN fun _ _ _ _ => by positivity).mul hNN
      fun _ _ _ _ => by positivity).add ((((powX_const 3).mul (hNN.mul hNN fun _ _ _ _ => by
        positivity) fun _ _ _ _ => by positivity)).mul (hNN.mul hNN fun _ _ _ _ => by positivity)
          fun _ _ _ _ => by positivity)).mono fun _ _ _ _ => le_of_eq (by ring)
  have h2 : PowX fun T g δ => (2 * C.b T g δ) ^ 2 * C.gam T g δ := by
    refine ((((powX_const 2).mul C.powX_b fun T g δ hd => by linarith [C.b_one hd]).mul
      ((powX_const 2).mul C.powX_b fun T g δ hd => by linarith [C.b_one hd])
        fun T g δ hd => by linarith [C.b_one hd]).mul C.powX_gam
          fun T g δ _ => by linarith [C.gam_one (T := T) (g := g) (δ := δ)]).mono
            fun _ _ _ _ => le_of_eq (by ring)
  refine (h1.mul h2 fun T g δ hd => by
    have := C.gam_one (T := T) (g := g) (δ := δ); positivity).mono fun T g δ _ => le_of_eq ?_
  rw [sc, statC, ← gam]; rfl

lemma powX_inv_dr : PowX fun T g δ => 1 / C.dr T g δ := by
  refine (((powX_const C.c₀).mul powX_X fun T g δ hd => by linarith [hd.four_le]).mul
    powX_inv_δ fun T g δ hd => by have := hd.2.2.1; positivity).mono fun T g δ hd => le_of_eq ?_
  have := hd.2.2.1; have := hd.four_le; have := C.hc₀
  rw [dr, dl]; field_simp

lemma powX_inv_e1 : PowX fun T g δ => 1 / C.e1 T g δ := by
  have hNN : PowX fun T g δ => (C.N T g δ : ℝ) := C.powX_N.mono fun _ _ _ _ => by linarith
  have h1 : PowX fun T g δ => 64 * (C.sc T g δ + 8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ *
      C.v + 1) := by
    refine (powX_const 64).mul ((C.powX_sc.add ((((powX_const (8 * Real.pi)).mul
      (hNN.mul hNN fun _ _ _ _ => by positivity) fun _ _ _ _ => by positivity).mul C.powX_B
        fun T g δ _ => by linarith [C.B_one (T := T) (g := g) (δ := δ)]).mul (powX_const C.v)
          fun _ _ _ _ => C.v_nonneg)).add (powX_const 1) |>.mono fun _ _ _ _ => le_of_eq
            (by ring)) fun T g δ _ => by
              have := C.sc_nonneg (T := T) (g := g) (δ := δ)
              have : 1 ≤ C.B T g δ := C.B_one; have := C.v_nonneg; positivity
  refine ((h1.mul C.powX_inv_dr fun T g δ hd => (one_div_pos.mpr (C.dr_pos hd)).le).mul
    ((powX_const 1).add powX_inv_g) fun T g δ hd => by have := hd.2.1; positivity).mono
      fun T g δ hd => ?_
  have hg := hd.2.1; have hdr := C.dr_pos hd
  have hm : 0 < min 1 g := lt_min one_pos hg
  have h2 := inv_min_le hg
  have h3 : 0 ≤ 64 * (C.sc T g δ + 8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ * C.v + 1) := by
    have := C.sc_nonneg (T := T) (g := g) (δ := δ)
    have : 1 ≤ C.B T g δ := C.B_one; have := C.v_nonneg; positivity
  calc 1 / C.e1 T g δ =
        64 * (C.sc T g δ + 8 * Real.pi * (C.N T g δ : ℝ) ^ 2 * C.B T g δ * C.v + 1) *
          (1 / C.dr T g δ) * (1 / min 1 g) := by rw [e1]; field_simp
    _ ≤ _ := by gcongr

lemma powX_R : PowX fun T g δ => (C.R T g δ : ℝ) := by
  have := C.E_pos
  refine ((((powX_const (2 * C.E ^ 3 * C.v ^ 2)).mul (C.powX_B.mul C.powX_B fun T g δ _ => by
    linarith [C.B_one (T := T) (g := g) (δ := δ)]) fun T g δ _ => by
      have : 1 ≤ C.B T g δ := C.B_one; positivity).mul C.powX_inv_e1 fun T g δ hd =>
        (one_div_pos.mpr (C.e1_pos hd)).le).add (powX_const 2)).mono fun T g δ hd => ?_
  have he := C.e1_pos hd
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ by
    have := C.v_nonneg; positivity)
  rw [R]; push_cast
  have e : 2 * C.B T g δ ^ 2 * C.E ^ 3 * C.v ^ 2 / C.e1 T g δ =
      2 * C.E ^ 3 * C.v ^ 2 * (C.B T g δ * C.B T g δ) * (1 / C.e1 T g δ) := by
    field_simp
  linarith

lemma powX_Tu : PowX fun T g δ => T + Real.pi / 2 * C.u T g δ :=
  powX_T.add ((powX_const (Real.pi / 2)).mul C.powX_u fun _ _ _ _ => Nat.cast_nonneg _)

lemma powX_Z : PowX fun T g δ => C.Z T g δ := by
  have hNN : PowX fun T g δ => (C.N T g δ : ℝ) := C.powX_N.mono fun _ _ _ _ => by linarith
  have h := ((powX_const 4).mul hNN fun _ _ _ _ => by positivity).mul C.powX_Tu
    fun T g δ hd => by have := hd.1; positivity
  exact (h.mul h fun T g δ hd => by have := hd.1; positivity).mono fun T g δ _ =>
    le_of_eq (by rw [Z]; ring)

lemma powX_inv_mu : PowX fun T g δ => 1 / C.mu T g δ := by
  refine ((((powX_const 2).mul C.powX_N fun _ _ _ _ => by positivity).mul C.powX_four
    fun _ _ _ _ => by positivity).mul (C.powX_inv_s.mul C.powX_inv_s fun T g δ hd => by
      have := C.s_pos hd; positivity) fun T g δ hd => by
        have := C.s_pos hd; positivity).mono fun T g δ hd => le_of_eq ?_
  have := C.s_pos hd
  rw [mu, orbμ]; field_simp

lemma powX_inv_eq : PowX fun T g δ => 1 / C.eq T g δ := by
  have hB2 : PowX fun T g δ => C.B T g δ ^ 2 :=
    (C.powX_B.mul C.powX_B fun T g δ _ => by linarith [C.B_one (T := T) (g := g) (δ := δ)]).mono
      fun _ _ _ _ => le_of_eq (by ring)
  have hR2 : PowX fun T g δ => (C.R T g δ : ℝ) ^ 2 :=
    (C.powX_R.mul C.powX_R fun _ _ _ _ => Nat.cast_nonneg _).mono
      fun _ _ _ _ => le_of_eq (by ring)
  have hN2 : PowX fun T g δ => ((C.N T g δ : ℝ) + 1) ^ 2 :=
    (C.powX_N.mul C.powX_N fun _ _ _ _ => by positivity).mono fun _ _ _ _ => le_of_eq (by ring)
  have hm2 : PowX fun T g δ => (1 / C.mu T g δ) ^ 2 :=
    (C.powX_inv_mu.mul C.powX_inv_mu fun T g δ hd => (one_div_pos.mpr (C.mu_pos hd)).le).mono
      fun _ _ _ _ => le_of_eq (by ring)
  refine (((((((powX_const 256).mul hB2 fun _ _ _ _ => by positivity).mul hR2
    fun _ _ _ _ => by positivity).mul hN2 fun _ _ _ _ => by positivity).mul
      ((powX_const 1).add C.powX_Z) fun T g δ _ => by
        have := C.Z_nonneg (T := T) (g := g) (δ := δ); positivity).mul C.powX_inv_e1
          fun T g δ hd => (one_div_pos.mpr (C.e1_pos hd)).le).mul
            (hm2.mul C.powX_inv_dr fun T g δ hd => (one_div_pos.mpr (C.dr_pos hd)).le)
              fun T g δ hd => by have := C.dr_pos hd; positivity).mono fun T g δ hd => le_of_eq ?_
  have := C.e1_pos hd; have := C.mu_pos hd; have := C.dr_pos hd
  rw [eq]; field_simp

lemma eq_pos' (hd : Dom T g δ) : 0 < C.eq T g δ := (C.eq_bounds hd).1

lemma logX_lq : LogX fun T g δ => C.lq T g δ :=
  (C.powX_inv_eq.log fun _ _ _ hd => one_div_pos.mpr (C.eq_pos' hd)).mono fun _ _ _ _ => le_rfl

lemma lq_nonneg (hd : Dom T g δ) : 0 ≤ C.lq T g δ := by
  have h := C.eq_bounds hd
  exact Real.log_nonneg ((one_le_div h.1).mpr (by linarith [h.2.1]))

lemma powX_rN : PowX fun T g δ => (C.rN T g δ : ℝ) := by
  refine (C.powX_N.mul ((((C.powX_B.mul C.powX_B fun T g δ _ => by
    linarith [C.B_one (T := T) (g := g) (δ := δ)]).mul (powX_const (C.v ^ 2)) fun _ _ _ _ => by
      positivity)).add (powX_const 2)) fun T g δ _ => by
        have : 1 ≤ C.B T g δ := C.B_one; positivity).mono fun T g δ _ => ?_
  have h := Nat.ceil_lt_add_one (show 0 ≤ C.B T g δ ^ 2 * C.v ^ 2 + 1 by positivity)
  rw [rN]; push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

lemma logX_kN : LogX fun T g δ => (C.kN T g δ : ℝ) := by
  have h1 : PowX fun T g δ => 4 * (C.rN T g δ : ℝ) ^ 2 / (C.e1 T g δ * C.mu T g δ ^ 2) := by
    refine ((((powX_const 4).mul (C.powX_rN.mul C.powX_rN fun _ _ _ _ => Nat.cast_nonneg _)
      fun _ _ _ _ => by positivity).mul C.powX_inv_e1 fun T g δ hd =>
        (one_div_pos.mpr (C.e1_pos hd)).le).mul (C.powX_inv_mu.mul C.powX_inv_mu
          fun T g δ hd => (one_div_pos.mpr (C.mu_pos hd)).le) fun T g δ hd => by
            have := C.mu_pos hd; positivity).mono fun T g δ hd => le_of_eq ?_
    have := C.e1_pos hd; have := C.mu_pos hd
    field_simp
  refine (((h1.log fun T g δ hd => by linarith [C.kN_arg hd]).const_mul (a := 2)
    (by norm_num)).add (logX_const 1)).mono fun T g δ hd => lg_le (C.kN_arg hd)

lemma powX_sB : PowX fun T g δ => C.sB T g δ := by
  have hNN : PowX fun T g δ => (C.N T g δ : ℝ) := C.powX_N.mono fun _ _ _ _ => by linarith
  have hb1 : PowX fun T g δ => C.b T g δ + 1 := C.powX_b.add (powX_const 1)
  have hb0 : ∀ T g δ, Dom T g δ → 0 ≤ C.b T g δ + 1 := fun T g δ hd => by
    linarith [C.b_one hd]
  have hg0 : ∀ T g δ, Dom T g δ → 0 ≤ C.gam T g δ := fun T g δ _ => by
    linarith [C.gam_one (T := T) (g := g) (δ := δ)]
  have h1 : PowX fun T g δ => 8 * C.m * (C.N T g δ : ℝ) * C.N T g δ +
      3 * (C.N T g δ : ℝ) ^ 2 * (C.N T g δ : ℝ) ^ 2 := by
    refine ((((powX_const (8 * C.m)).mul hNN fun _ _ _ _ => by positivity).mul hNN
      fun _ _ _ _ => by positivity).add ((((powX_const 3).mul (hNN.mul hNN fun _ _ _ _ => by
        positivity) fun _ _ _ _ => by positivity)).mul (hNN.mul hNN fun _ _ _ _ => by positivity)
          fun _ _ _ _ => by positivity)).mono fun _ _ _ _ => le_of_eq (by ring)
  have h2 : PowX fun T g δ => (C.b T g δ + 1) ^ 2 * C.gam T g δ * ((C.b T g δ + 1) * C.gam T g δ) :=
    ((((hb1.mul hb1 hb0).mul C.powX_gam hg0).mul (hb1.mul C.powX_gam hg0)
      fun T g δ hd => mul_nonneg (hb0 T g δ hd) (hg0 T g δ hd))).mono
        fun _ _ _ _ => le_of_eq (by ring)
  exact (powX_const C.Λ).add (h1.mul h2 fun T g δ hd => by
    have := hb0 T g δ hd; have := hg0 T g δ hd; positivity)

lemma sB_nonneg (hd : Dom T g δ) : 0 ≤ C.sB T g δ := by
  have := C.b_one hd; have := C.gam_one (T := T) (g := g) (δ := δ); have := C.hΛ
  rw [sB]; positivity

lemma powX_cg : PowX fun T g δ => (C.c T g δ : ℝ) / g := by
  refine ((((powX_const 2).mul C.powX_sB fun T g δ hd => C.sB_nonneg hd).mul powX_inv_g
    fun T g δ hd => by have := hd.2.1; positivity).add ((powX_const 1).add powX_inv_g)).mono
      fun T g δ hd => ?_
  have hg := hd.2.1
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * C.sB T g δ + g by
    have := C.sB_nonneg hd; positivity)
  rw [c, div_le_iff₀ hg]
  have e : (2 * C.sB T g δ * (1 / g) + (1 + 1 / g)) * g = 2 * C.sB T g δ + g + 1 := by
    field_simp; ring
  rw [e]; linarith

lemma logX_Lp : LogX fun T g δ => C.Lp T g δ := by
  have h0 : PowX fun T g δ => 24 * 2 ^ C.m * 2 ^ C.N T g δ * (1 / δ) :=
    ((powX_const (24 * 2 ^ C.m)).mul C.powX_two fun _ _ _ _ => by positivity).mul powX_inv_δ
      fun T g δ hd => by have := hd.2.2.1; positivity
  have h : PowX fun T g δ => 24 * (2 ^ C.m * 2 ^ C.N T g δ) * (1 / δ) :=
    h0.mono fun _ _ _ _ => le_of_eq (by ring)
  exact (h.log fun T g δ hd => by have := hd.2.2.1; positivity).mono fun T g δ hd =>
    le_of_eq (by rw [Lp, div_eq_mul_one_div])

lemma kp_arg (hd : Dom T g δ) : 1 ≤ 3 * (C.c T g δ / g) * C.Lp T g δ + 1 := by
  have := C.Lp_pos hd; have := hd.2.1
  have : 0 ≤ 3 * (C.c T g δ / g) * C.Lp T g δ := by positivity
  linarith

lemma logX_kp : LogX fun T g δ => (C.kp T g δ : ℝ) := by
  have h : PowX fun T g δ => 3 * (C.c T g δ / g) * C.Lp T g δ + 1 :=
    ((((powX_const 3).mul C.powX_cg fun T g δ hd => by have := hd.2.1; positivity).mul
      C.logX_Lp.powX fun T g δ hd => (C.Lp_pos hd).le)).add (powX_const 1)
  exact (((h.log fun T g δ hd => by linarith [C.kp_arg hd]).const_mul (a := 2)
    (by norm_num)).add (logX_const 1)).mono fun T g δ hd => lg_le (C.kp_arg hd)

lemma powX_gG : PowX fun T g δ => C.gG T g δ := by
  have hK := C.hKq
  have hl : PowX fun T g δ => C.lq T g δ := C.logX_lq.powX
  have hl0 : ∀ T g δ, Dom T g δ → 0 ≤ C.lq T g δ := fun T g δ hd => C.lq_nonneg hd
  have hNN : PowX fun T g δ => (C.N T g δ : ℝ) := C.powX_N.mono fun _ _ _ _ => by linarith
  have hB0 : ∀ T g δ, Dom T g δ → 0 ≤ C.B T g δ := fun T g δ _ => by
    linarith [C.B_one (T := T) (g := g) (δ := δ)]
  have h1 : PowX fun T g δ => C.Kq * C.lq T g δ ^ 2 * C.m :=
    ((powX_const C.Kq).mul (hl.mul hl hl0) fun T g δ hd => by
      have := hl0 T g δ hd; positivity).mul (powX_const C.m) (fun _ _ _ _ => by positivity)
      |>.mono fun _ _ _ _ => le_of_eq (by ring)
  have h2 : PowX fun T g δ => 2 * Real.exp (C.Kq * C.lq T g δ) +
      4 * C.N T g δ * (C.B T g δ + C.Kq * C.lq T g δ * C.B T g δ) :=
    ((powX_const 2).mul (C.logX_lq.exp hK.le) fun _ _ _ _ => (Real.exp_pos _).le).add
      (((powX_const 4).mul hNN fun _ _ _ _ => by positivity).mul (C.powX_B.add
        (((powX_const C.Kq).mul hl hl0).mul C.powX_B hB0)) fun T g δ hd => by
          have := hl0 T g δ hd; have := hB0 T g δ hd; positivity)
  exact (powX_const (2 * C.Λ)).add (h1.mul h2 fun T g δ hd => by
    have := hl0 T g δ hd; have := hB0 T g δ hd; positivity)

end GConst

/-! ## The count is a power of `X` -/

section count
open Folds

variable {Θ : Type*} {X f : Θ → ℝ}

lemma PolyLe.pow (hX : ∀ θ, 2 ≤ X θ) (hf : PolyLe X f) (n : ℕ) : PolyLe X fun θ => f θ ^ n := by
  induction n with
  | zero => simpa using PolyLe.const hX zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hX hf

set_option hygiene false in
/-- Combine polynomial bounds, with `hX : ∀ θ, 2 ≤ X θ` in the context. -/
macro "poly_le" : tactic => `(tactic| repeat' (first
  | exact PolyLe.const hX (by positivity)
  | with_reducible apply PolyLe.add hX
  | with_reducible apply PolyLe.mul hX
  | with_reducible apply PolyLe.pow hX
  | with_reducible assumption))

/-- The sizes in the count of Theorem 2. -/
structure GCount (m : ℕ) (K : ℝ) where
  X : ℝ
  N : ℕ
  M : ℕ
  L : ℕ
  n₀ : ℕ
  kN : ℕ
  kp : ℕ
  k : ℕ
  Ns : ℕ
  gG : ℝ
  T' : ℝ
  δc : ℝ
  X_ge : 4 ≤ X
  M_le : M ≤ N
  N_le : (N : ℝ) ≤ X ^ K
  pM_le : (2 : ℝ) ^ M ≤ X ^ K
  L_le : (L : ℝ) ≤ X ^ K
  n₀_le : (n₀ : ℝ) ≤ X ^ K
  kN_le : (kN : ℝ) ≤ X ^ K
  kp_le : (kp : ℝ) ≤ X ^ K
  Ns_le : (Ns : ℝ) ≤ X ^ K
  gG_nonneg : 0 ≤ gG
  gG_le : gG ≤ X ^ K
  T'_nonneg : 0 ≤ T'
  T'_le : T' ≤ X ^ K
  δc_pos : 0 < δc
  δc_le : δc ≤ 1
  δc_inv : 1 / δc ≤ X ^ K

namespace GCount
variable {K : ℝ} (θ : GCount m K)

/-- The count of the program of Theorem 2. -/
noncomputable def F : ℝ :=
  (dataCost θ.N θ.L θ.n₀ θ.kN : ℝ) + ((statCost m θ.M θ.N : ℝ) +
    ((powCost (Fintype.card (Kept m θ.M θ.k)) θ.kp : ℝ) + ((auxPre m θ.M θ.n₀ (θ.L * m) θ.k : ℝ) +
      4 * (qsecCost (θ.Ns) (2 ^ m * 2 ^ θ.M) (θ.L * m) θ.N 2 θ.gG θ.T' 1 θ.δc + 1) + 9)))

lemma rpow_le {y : ℝ} (hy : y ≤ θ.X ^ K) : y ≤ θ.X ^ ⌈K⌉₊ := by
  refine hy.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [θ.X_ge]) (Nat.le_ceil K)

lemma card_kept_le : Fintype.card (Kept m θ.M θ.k) ≤ 2 ^ m * 2 ^ θ.M := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fin]

end GCount

/-- **The count is a power of `X`.** -/
lemma gcount_poly {m : ℕ} {K : ℝ} : ∃ k : ℕ, ∀ θ : GCount m K, θ.F ≤ θ.X ^ k := by
  have hX : ∀ θ : GCount m K, 2 ≤ θ.X := fun θ => by linarith [θ.X_ge]
  have at1 : ∀ {f : GCount m K → ℝ}, (∀ θ, 0 ≤ f θ ∧ f θ ≤ θ.X ^ K) →
      PolyLe GCount.X f := fun h => ⟨⌈K⌉₊, fun θ => ⟨(h θ).1, θ.rpow_le (h θ).2⟩⟩
  have aN : PolyLe GCount.X fun θ : GCount m K => (θ.N : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.N_le⟩
  have aM : PolyLe GCount.X fun θ : GCount m K => (θ.M : ℝ) :=
    aN.mono fun θ => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr θ.M_le⟩
  have aL : PolyLe GCount.X fun θ : GCount m K => (θ.L : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.L_le⟩
  have an : PolyLe GCount.X fun θ : GCount m K => (θ.n₀ : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.n₀_le⟩
  have akN : PolyLe GCount.X fun θ : GCount m K => (θ.kN : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.kN_le⟩
  have akp : PolyLe GCount.X fun θ : GCount m K => (θ.kp : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.kp_le⟩
  have aNs : PolyLe GCount.X fun θ : GCount m K => (θ.Ns : ℝ) :=
    at1 fun θ => ⟨Nat.cast_nonneg _, θ.Ns_le⟩
  have agG : PolyLe GCount.X fun θ : GCount m K => θ.gG := at1 fun θ => ⟨θ.gG_nonneg, θ.gG_le⟩
  have aT : PolyLe GCount.X fun θ : GCount m K => θ.T' := at1 fun θ => ⟨θ.T'_nonneg, θ.T'_le⟩
  have apM : PolyLe GCount.X fun θ : GCount m K => (2 : ℝ) ^ θ.M :=
    at1 fun θ => ⟨by positivity, θ.pM_le⟩
  have aKe : PolyLe GCount.X fun θ : GCount m K => (Fintype.card (Kept m θ.M θ.k) : ℝ) := by
    have h := ((PolyLe.const hX (by positivity : (0 : ℝ) ≤ 2 ^ m)).mul hX apM)
    exact h.mono fun θ => ⟨Nat.cast_nonneg _, by exact_mod_cast θ.card_kept_le⟩
  have alN : PolyLe GCount.X fun θ : GCount m K => Real.log ((θ.Ns : ℝ) + 1) :=
    aNs.mono fun θ => ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) θ.Ns]), by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < θ.Ns + 1 by positivity)]⟩
  have alδ : PolyLe GCount.X fun θ : GCount m K => Real.log (1 / θ.δc) :=
    (at1 fun θ => ⟨(one_div_pos.mpr θ.δc_pos).le, θ.δc_inv⟩).mono fun θ =>
      ⟨Real.log_nonneg ((one_le_div θ.δc_pos).mpr θ.δc_le),
        by linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr θ.δc_pos)]⟩
  have p1 : PolyLe GCount.X fun θ : GCount m K => (dataCost θ.N θ.L θ.n₀ θ.kN : ℝ) := by
    unfold dataCost; push_cast; poly_le
  have p2 : PolyLe GCount.X fun θ : GCount m K => (statCost m θ.M θ.N : ℝ) := by
    unfold statCost; push_cast; poly_le
  have p3 : PolyLe GCount.X fun θ : GCount m K =>
      (powCost (Fintype.card (Kept m θ.M θ.k)) θ.kp : ℝ) := by
    unfold powCost; push_cast; poly_le
  have p4 : PolyLe GCount.X fun θ : GCount m K => (auxPre m θ.M θ.n₀ (θ.L * m) θ.k : ℝ) := by
    unfold auxPre; push_cast; poly_le
  have p5 : PolyLe GCount.X fun θ : GCount m K =>
      qsecCost (θ.Ns) (2 ^ m * 2 ^ θ.M) (θ.L * m) θ.N 2 θ.gG θ.T' 1 θ.δc := by
    unfold qsecCost order; push_cast
    simp only [Real.log_one, add_zero, mul_one]
    poly_le
  have hF : PolyLe GCount.X fun θ : GCount m K => θ.F := by
    unfold GCount.F; poly_le
  obtain ⟨k, hk⟩ := hF
  exact ⟨k, fun θ => (hk θ).2⟩

end count

namespace GConst
variable (C : GConst)

/-- **The sector is small**: its size is a power of `X`. -/
lemma sec_count : ∃ K₇ : ℝ, 0 ≤ K₇ ∧ ∀ T g δ, Dom T g δ → ∀ M Q : ℕ, M ≤ C.N T g δ →
    (Q : ℝ) ≤ C.Kq * C.lq T g δ ^ 2 →
    (((2 ^ C.m * 2 ^ M) ^ 2 * C.k T g δ ^ 2 * (Q * C.m + 1) ^ (2 * C.k T g δ) : ℕ) : ℝ) ≤
      Real.exp (K₇ * lxg T g δ) := by
  obtain ⟨c₃, hc₃⟩ := C.logX_lq
  obtain ⟨c₅, hc₅⟩ := logX_ellP C.hΔ C.hE C.hΛ C.v_nonneg
  obtain ⟨c₆, hc₆⟩ := C.powX_four
  have hKq := C.hKq.le
  obtain ⟨c₇, hc₇0, hc₇⟩ := poly_count (2 ^ C.m) Nat.one_le_two_pow (a := C.m * C.Kq * |c₃| ^ 2)
    (by positivity) (one_le_cutoffConst C.hΔ C.hE C.hΛ C.v_nonneg) (b := |c₅| + 1)
    (by linarith [abs_nonneg c₅])
  have hl0 := Real.log_nonneg C.hc₀
  refine ⟨c₇ * (Real.log C.c₀ + 2) + |c₆|, by positivity, fun T g δ hd M Q hM hQ => ?_⟩
  have hd' := C.dom_dr hd
  set x := lxg T g (C.dr T g δ) with hx
  have hx1 : 1 ≤ x := hd'.one_le
  have hxx : lxg T g δ ≤ x := lxg_le_dl C.hc₀ hd
  have hx2 : x ≤ (Real.log C.c₀ + 2) * lxg T g δ := lxg_dl C.hc₀ hd
  obtain ⟨hl4, hxl⟩ := four_le_ellP C.hΔ (C.hΔ.le.trans C.hE) C.hΛ C.v_nonneg hd'
  have hlb : ellP C.Δ C.E C.Λ C.v T g (C.dr T g δ) ≤ (|c₅| + 1) * x := by
    have := hc₅ T g _ hd'
    nlinarith [le_abs_self c₅]
  have hlq0 := C.lq_nonneg hd
  have hlq : C.lq T g δ ≤ |c₃| * x := by
    have := hc₃ T g δ hd
    have h1 : 0 ≤ lxg T g δ := by linarith [hd.one_le]
    calc C.lq T g δ ≤ c₃ * lxg T g δ := this
      _ ≤ |c₃| * lxg T g δ := by gcongr; exact le_abs_self c₃
      _ ≤ |c₃| * x := by gcongr
  have hQm : ((Q * C.m : ℕ) : ℝ) ≤ C.m * C.Kq * |c₃| ^ 2 * x ^ 2 := by
    push_cast
    have h2 : C.lq T g δ ^ 2 ≤ (|c₃| * x) ^ 2 := pow_le_pow_left₀ hlq0 hlq 2
    have h3 : (Q : ℝ) ≤ C.Kq * (|c₃| * x) ^ 2 :=
      hQ.trans (mul_le_mul_of_nonneg_left h2 hKq)
    have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) C.m)
    nlinarith
  have h1 : ((((2 ^ C.m) ^ 2 * C.k T g δ ^ 2 * (Q * C.m + 1) ^ (2 * C.k T g δ) : ℕ) : ℝ)) ≤
      Real.exp (c₇ * x) := hc₇ x _ hx1 hl4 hxl hlb (Q * C.m) hQm
  have h2 : ((2 ^ M : ℕ) : ℝ) ^ 2 ≤ Real.exp (|c₆| * lxg T g δ) := by
    refine le_trans ?_ ((hc₆ T g δ hd).trans (Real.exp_le_exp.mpr (by
      have := hd.one_le
      exact mul_le_mul_of_nonneg_right (le_abs_self c₆) (by linarith))))
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) hM
  have e : (((2 ^ C.m * 2 ^ M) ^ 2 * C.k T g δ ^ 2 * (Q * C.m + 1) ^ (2 * C.k T g δ) : ℕ) : ℝ)
      = ((((2 ^ C.m) ^ 2 * C.k T g δ ^ 2 * (Q * C.m + 1) ^ (2 * C.k T g δ) : ℕ) : ℝ)) *
        ((2 ^ M : ℕ) : ℝ) ^ 2 := by
    push_cast; ring
  rw [e]
  have h3 : Real.exp (c₇ * x) ≤ Real.exp (c₇ * (Real.log C.c₀ + 2) * lxg T g δ) :=
    Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx2 hc₇0.le)
  calc _ ≤ Real.exp (c₇ * (Real.log C.c₀ + 2) * lxg T g δ) * Real.exp (|c₆| * lxg T g δ) :=
        mul_le_mul (h1.trans h3) h2 (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

end GConst

/-! ## The error of the power method -/

lemma exists_c₀ {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ A + B * Real.log c₀ ≤ c₀ := by
  set y := A + 2 * B + 1 with hy
  have hy1 : 1 ≤ y := by linarith
  refine ⟨y ^ 2, one_le_pow₀ hy1, ?_⟩
  rw [Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
  have h2 : B * ((2 : ℕ) * Real.log y) ≤ 2 * B * y := by push_cast; nlinarith
  nlinarith

lemma herm_sub_le {N : ℕ} {W Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsHermitian) {ε : ℝ}
    (h : ∀ c c', ‖W c c' - Y c c'‖ ≤ ε) (c c' : Fin N) : ‖herm W c c' - Y c c'‖ ≤ ε := by
  have e : herm W c c' - Y c c' = (1 / 2 : ℂ) * ((W c c' - Y c c') + star (W c' c - Y c' c)) := by
    have hYc : Y c c' = star (Y c' c) := by
      rw [← conjTranspose_apply, hY.eq]
    simp only [herm, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, Complex.real_smul,
      star_sub]
    rw [← hYc]; push_cast; ring
  rw [e, norm_mul]
  have h1 := norm_add_le (W c c' - Y c c') (star (W c' c - Y c' c))
  rw [norm_star] at h1
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  linarith [h c c', h c' c]

namespace GConst
variable (C : GConst) {T g δ : ℝ}

lemma Lp_le (hd : Dom T g δ) {a : ℝ}
    (ha : ∀ T g δ, Dom T g δ → (Nch C.m (n0P C.Δ C.E C.Λ C.v T g δ) : ℝ) + 1 ≤ a * lxg T g δ) :
    96 * C.Lp T g δ + 32 ≤ (96 * (23 + C.m) + 32 + 192 * |a| + 96 + 96 * |a| * Real.log C.c₀) *
      gX T g δ := by
  have hδ := hd.2.2.1
  have hX4 := hd.four_le
  have hx1 := hd.one_le
  have hl0 := Real.log_nonneg C.hc₀
  have hxX : lxg T g δ ≤ gX T g δ := by
    rw [lxg]; linarith [Real.log_le_sub_one_of_pos (show 0 < gX T g δ by linarith)]
  have h24 : Real.log 24 ≤ 23 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by
    norm_num)]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by
    norm_num)]
  have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hinv : Real.log (1 / δ) ≤ lxg T g δ :=
    Real.log_le_log (by positivity) hd.inv_le
  have hN : (C.N T g δ : ℝ) + 1 ≤ |a| * ((Real.log C.c₀ + 2) * lxg T g δ) := by
    have h1 := ha T g _ (C.dom_dr hd)
    have h3 := (C.dom_dr hd).one_le
    calc (C.N T g δ : ℝ) + 1 ≤ a * lxg T g (C.dr T g δ) := h1
      _ ≤ |a| * lxg T g (C.dr T g δ) := by gcongr; exact le_abs_self a
      _ ≤ _ := by gcongr; exact lxg_dl C.hc₀ hd
  have hL : C.Lp T g δ ≤ 23 + C.m + C.N T g δ + lxg T g δ := by
    have e : C.Lp T g δ = Real.log 24 + C.m * Real.log 2 + C.N T g δ * Real.log 2 +
        Real.log (1 / δ) := by
      rw [Lp, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      ring
    rw [e]
    have : (C.m : ℝ) * Real.log 2 ≤ C.m := by nlinarith [Nat.cast_nonneg (α := ℝ) C.m]
    have : (C.N T g δ : ℝ) * Real.log 2 ≤ C.N T g δ := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (C.N T g δ)]
    linarith
  have hX1 : 1 ≤ gX T g δ := by linarith
  have hm : (0 : ℝ) ≤ C.m := Nat.cast_nonneg _
  have k1 : 96 * C.Lp T g δ + 32 ≤ 96 * (23 + C.m) + 32 +
      (96 * |a| * Real.log C.c₀ + 192 * |a| + 96) * lxg T g δ := by
    nlinarith
  have k2 : (96 * |a| * Real.log C.c₀ + 192 * |a| + 96) * lxg T g δ ≤
      (96 * |a| * Real.log C.c₀ + 192 * |a| + 96) * gX T g δ := by
    gcongr
  have k3 : 96 * (23 + (C.m : ℝ)) + 32 ≤ (96 * (23 + C.m) + 32) * gX T g δ :=
    le_mul_of_one_le_right (by positivity) hX1
  nlinarith

end GConst

lemma card_kept_le' (m M k : ℕ) : Fintype.card (Kept m M k) ≤ 2 ^ m * 2 ^ M := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fin]

namespace GConst
variable (C : GConst) {T g δ : ℝ}

/-- **The errors of the power method and of the computed data are small.** -/
lemma power_err (hd : Dom T g δ) (hpow : 96 * C.Lp T g δ + 32 ≤ C.c₀ * gX T g δ) {M k : ℕ}
    (hMN : M ≤ C.N T g δ) :
    2 * C.dr T g δ + 8 * Real.pi * ((C.N T g δ : ℝ) * M) * (C.B T g δ * C.v) * C.e1 T g δ +
      (2 * ((2 ^ C.kp T g δ : ℕ) : ℝ) * g * C.dr T g δ / ((C.c T g δ : ℚ) : ℝ) +
        3 * Fintype.card (Kept C.m M k) *
          Real.exp (-(((2 ^ C.kp T g δ : ℕ) : ℝ) * g / (3 * ((C.c T g δ : ℚ) : ℝ))))) ≤ δ := by
  have hg := hd.2.1; have hδ := hd.2.2.1; have hX4 := hd.four_le
  have hL := C.Lp_pos hd
  have hdr := C.dr_pos hd
  set L := C.Lp T g δ with hLdef
  set d := C.dr T g δ with hddef
  have hdX : d * (C.c₀ * gX T g δ) = δ := by
    rw [hddef, dr, dl]; have := C.hc₀; field_simp
  have k0 : (96 * L + 32) * d ≤ δ := by
    rw [← hdX]
    have := mul_le_mul_of_nonneg_left hpow hdr.le
    linarith
  have hMN' : (M : ℝ) ≤ C.N T g δ := by exact_mod_cast hMN
  have t2 : 8 * Real.pi * ((C.N T g δ : ℝ) * M) * (C.B T g δ * C.v) * C.e1 T g δ ≤ d / 64 := by
    have h := (C.e1_bounds hd).2.2
    have hB : 1 ≤ C.B T g δ := C.B_one
    have := C.v_nonneg; have := C.e1_pos hd
    have : ((C.N T g δ : ℝ) * M) ≤ (C.N T g δ : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hMN' (Nat.cast_nonneg _)
    calc _ = 8 * Real.pi * (C.B T g δ * C.v * C.e1 T g δ) * ((C.N T g δ : ℝ) * M) := by ring
      _ ≤ 8 * Real.pi * (C.B T g δ * C.v * C.e1 T g δ) * (C.N T g δ : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
      _ ≤ _ := h
  have hcc : ((C.c T g δ : ℚ) : ℝ) = (C.c T g δ : ℝ) := Rat.cast_natCast _
  rw [hcc]
  have hsB := C.sB_nonneg hd
  have hcg : g ≤ (C.c T g δ : ℝ) := by linarith [C.c_ge (T := T) (g := g) (δ := δ)]
  have hc0 : 0 < (C.c T g δ : ℝ) := by linarith
  obtain ⟨kp1, kp2⟩ := C.kp_spec hd
  have hr : ((2 ^ C.kp T g δ : ℕ) : ℝ) = (2 : ℝ) ^ C.kp T g δ := by push_cast; rfl
  rw [hr]
  set r := (2 : ℝ) ^ C.kp T g δ with hrdef
  set cc := (C.c T g δ : ℝ)
  have hcgg : cc / g * g = cc := div_mul_cancel₀ _ hg.ne'
  have t3 : 2 * r * g * d / cc ≤ δ / 8 := by
    rw [div_le_iff₀ hc0]
    have a1 : r * g ≤ 2 * (3 * cc * L + g) := by
      have := mul_le_mul_of_nonneg_right kp2 hg.le
      have e : 2 * (3 * (cc / g) * L + 1) * g = 2 * (3 * (cc / g * g) * L + g) := by ring
      rw [e, hcgg] at this; exact this
    have a2 : 2 * r * g * d ≤ 4 * (3 * cc * L + g) * d := by
      have := mul_le_mul_of_nonneg_right a1 hdr.le; nlinarith
    have a3 : 4 * (3 * cc * L + g) * d ≤ (96 * L + 32) * d / 8 * cc := by
      have : g * d ≤ cc * d := mul_le_mul_of_nonneg_right hcg hdr.le
      have : 0 ≤ cc * L * d := by positivity
      nlinarith
    have a4 : (96 * L + 32) * d / 8 * cc ≤ δ / 8 * cc := by
      have := mul_le_mul_of_nonneg_right k0 hc0.le; nlinarith
    linarith
  have t4 : 3 * (Fintype.card (Kept C.m M k) : ℝ) * Real.exp (-(r * g / (3 * cc))) ≤ δ / 8 := by
    have b1 : L ≤ r * g / (3 * cc) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right kp1 hg.le
      have e : (3 * (cc / g) * L + 1) * g = 3 * (cc / g * g) * L + g := by ring
      rw [e, hcgg] at this; linarith
    have b2 : Real.exp (-(r * g / (3 * cc))) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have hD : (0 : ℝ) < 2 ^ C.m * 2 ^ C.N T g δ := by positivity
    have b3 : Real.exp (-L) = δ / (24 * (2 ^ C.m * 2 ^ C.N T g δ)) := by
      rw [hLdef, Lp, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have b4 : (Fintype.card (Kept C.m M k) : ℝ) ≤ 2 ^ C.m * 2 ^ C.N T g δ := by
      have := card_kept_le' C.m M k
      have h2 : (2 : ℝ) ^ M ≤ 2 ^ C.N T g δ := pow_le_pow_right₀ (by norm_num) hMN
      calc (Fintype.card (Kept C.m M k) : ℝ) ≤ ((2 ^ C.m * 2 ^ M : ℕ) : ℝ) := by
            exact_mod_cast this
        _ ≤ _ := by push_cast; gcongr
    calc _ ≤ 3 * (2 ^ C.m * 2 ^ C.N T g δ) * Real.exp (-L) := by gcongr
      _ = δ / 8 := by rw [b3]; field_simp; ring
  have t1 : 2 * d ≤ δ / 16 := by nlinarith
  linarith

end GConst

namespace GConst
variable (C : GConst) {T g δ : ℝ}

lemma gG_le (hd : Dom T g δ) {L : ℕ} (hL : (L : ℝ) ≤ C.Kq * C.lq T g δ ^ 2) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ C.Kq * C.lq T g δ) :
    genB C.Λ L C.m (C.N T g δ) (Real.exp (C.Kq * C.lq T g δ)) (C.B T g δ) μ ≤ C.gG T g δ := by
  have hB : 1 ≤ C.B T g δ := C.B_one
  have hl := C.lq_nonneg hd
  have hK := C.hKq
  unfold genB gG
  push_cast
  have h1 : (L : ℝ) * C.m ≤ C.Kq * C.lq T g δ ^ 2 * C.m :=
    mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
  have h2 : 2 * Real.exp (C.Kq * C.lq T g δ) + 4 * C.N T g δ * (C.B T g δ + μ * C.B T g δ) ≤
      2 * Real.exp (C.Kq * C.lq T g δ) + 4 * C.N T g δ *
        (C.B T g δ + C.Kq * C.lq T g δ * C.B T g δ) := by
    gcongr
  have h3 : 0 ≤ 2 * Real.exp (C.Kq * C.lq T g δ) + 4 * C.N T g δ * (C.B T g δ + μ * C.B T g δ) :=
    by positivity
  have h4 : 0 ≤ C.Kq * C.lq T g δ ^ 2 * C.m := by positivity
  nlinarith [mul_le_mul h1 h2 h3 h4]

end GConst

namespace GConst
variable (C : GConst) {T g δ : ℝ}

lemma mono_MN {M : ℕ} (hMN : M ≤ C.N T g δ) {y : ℝ} (hy : 0 ≤ y) :
    (8 * C.m * M * Nch C.m (C.n0 T g δ) + 3 * (M : ℝ) ^ 2 * (Nch C.m (C.n0 T g δ) : ℝ) ^ 2) * y ≤
      (8 * C.m * C.N T g δ * C.N T g δ + 3 * (C.N T g δ : ℝ) ^ 2 * (C.N T g δ : ℝ) ^ 2) * y := by
  have e : (Nch C.m (C.n0 T g δ) : ℝ) = C.N T g δ := rfl
  rw [e]
  have h1 : (M : ℝ) ≤ C.N T g δ := by exact_mod_cast hMN
  have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h2 : (M : ℝ) ^ 2 ≤ (C.N T g δ : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
  gcongr

lemma statC_le (hd : Dom T g δ) {M : ℕ} (hMN : M ≤ C.N T g δ) :
    statC C.m M (C.n0 T g δ) C.E C.v (C.b T g δ) * C.e1 T g δ ≤ g * C.dr T g δ / 64 := by
  refine le_trans ?_ (C.e1_bounds hd).2.1
  have he := C.e1_pos hd
  have := C.E_pos; have := C.v_nonneg
  refine mul_le_mul_of_nonneg_right ?_ he.le
  have hγ := C.gam_one (T := T) (g := g) (δ := δ)
  unfold gam at hγ
  unfold sc statC
  exact C.mono_MN hMN (mul_nonneg (sq_nonneg _) (by linarith))

lemma keep_le (hd : Dom T g δ) {M : ℕ} (hMN : M ≤ C.N T g δ) {h : IOp C.m} (hh : ‖h‖ ≤ C.Λ)
    {U : Matrix (Fin M) (Fin (Nch C.m (C.n0 T g δ))) ℂ}
    {G W : Matrix (Fin (Nch C.m (C.n0 T g δ))) (Fin (Nch C.m (C.n0 T g δ))) ℂ}
    (hU : ∀ a c, ‖U a c‖ ≤ C.b T g δ + 1) (hG : ∀ c c', ‖G c c'‖ ≤ C.gam T g δ)
    (hW : ∀ c c', ‖W c c'‖ ≤ C.gam T g δ) (K : ℕ) : ‖keep K (statH h U G W)‖ ≤ C.sB T g δ := by
  have hb := C.b_one hd
  have hγ := C.gam_one (T := T) (g := g) (δ := δ)
  refine (norm_keep_le K _).trans ((norm_statH_le h (by linarith) hγ hU hG hW).trans ?_)
  rw [sB]
  have := C.mono_MN hMN (y := (C.b T g δ + 1) ^ 2 * C.gam T g δ * ((C.b T g δ + 1) * C.gam T g δ))
    (by positivity)
  linarith

end GConst


variable {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The instances of Theorem 2: `h` even with `0 ≤ h ≤ Λ` and a zero mode, contractions `A`, `B`
    and times in `[0, T]`. -/
structure GFam {Ω : Type*} (Λ T : ℝ) (h A B : Ω → IOp m) (t : Ω → ℝ) : Prop where
  even : ∀ ω, HasPar (parity (Fin m)) (h ω) false
  pos : ∀ ω, (h ω).PosSemidef
  le : ∀ ω, ((Λ : ℂ) • 1 - h ω).PosSemidef
  zero : ∀ ω, ∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op (h ω) χ = 0
  A_le : ∀ ω, ‖A ω‖ ≤ 1
  B_le : ∀ ω, ‖B ω‖ ≤ 1
  t_nonneg : ∀ ω, 0 ≤ t ω
  t_le : ∀ ω, t ω ≤ T

/-- **Theorem 2 as a statement about cost.** Under the hypotheses of `theorem_two` there is `K`
    such that for all `T ≥ 0`, `g > 0` and `δ < 1/2` one rule `q`, `n₀` powers and the cutoff `k`
    give one program for all instances `GFam Λ T`: from the data of the bath at the nodes, `E`, `π`,
    the entries of `h`, `A`, `B` and the times it computes the ground-state correlators up to `2δ`
    in at most `X^K` operations, `X = (2 + T + 1/g)/δ`. -/
theorem theorem_two_cost {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), GFam Λ T h A B t →
          ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            ∀ ω, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h ω → Approx D Γ Δ E ε →
              ∀ P₀ e₀, IsGround (op D.Ham) P₀ e₀ g → P₀ ≠ 0 →
                ‖corr D.Ham (imp (A ω)) (imp (B ω)) P₀ (t ω) - z ω‖ ≤ 2 * δ := by
  have hi := integrable_sectorial G
  have hE0 : 0 < E := hΔ.trans_le hE
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hv0 : 0 ≤ vΓ Γ := zero_le_one.trans hv1
  obtain ⟨Kq, hKq, hrule⟩ := quadrature G
  obtain ⟨a₀, ha₀⟩ := Quench.logX_N (m := m) hΔ hE hΛ hv0
  obtain ⟨c₀, hc₀1, hc₀⟩ := exists_c₀ (A := 96 * (23 + (m : ℝ)) + 32 + 192 * |a₀| + 96)
    (B := 96 * |a₀|) (by positivity) (by positivity)
  let C : GConst := ⟨m, Δ, E, Λ, vΓ Γ, Kq, c₀, hΔ, hE, hΛ, hv1, hKq, hc₀1⟩
  have hpow : ∀ T g δ, Dom T g δ → 96 * C.Lp T g δ + 32 ≤ C.c₀ * gX T g δ := fun T g δ hd => by
    refine (C.Lp_le hd ha₀).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [hd.four_le])
  obtain ⟨c₁, hc₁⟩ := C.logX_n0
  obtain ⟨c₂, hc₂⟩ := C.logX_k
  obtain ⟨c₃, hc₃⟩ := C.logX_lq
  obtain ⟨K₇, hK₇0, hK₇⟩ := C.sec_count
  obtain ⟨d₁, hd₁⟩ := C.powX_N
  obtain ⟨d₂, hd₂⟩ := C.powX_two
  obtain ⟨d₃, hd₃⟩ : PowX fun T g δ => C.Kq * C.lq T g δ ^ 2 :=
    ((powX_const C.Kq).mul (C.logX_lq.powX.mul C.logX_lq.powX fun T g δ hd => C.lq_nonneg hd)
      fun T g δ hd => by have := C.lq_nonneg hd; positivity).mono fun _ _ _ _ => le_of_eq (by ring)
  obtain ⟨d₄, hd₄⟩ := C.logX_n0.powX
  obtain ⟨d₅, hd₅⟩ := C.logX_kN.powX
  obtain ⟨d₆, hd₆⟩ := C.logX_kp.powX
  obtain ⟨d₈, hd₈⟩ := C.powX_gG
  obtain ⟨d₉, hd₉⟩ := C.powX_Tu
  obtain ⟨d₁₀, hd₁₀⟩ : PowX fun _ _ δ => 4 * (1 / δ) :=
    (powX_const 4).mul powX_inv_δ fun T g δ hd => by have := hd.2.2.1; positivity
  set K₀ := |d₁| + |d₂| + |d₃| + |d₄| + |d₅| + |d₆| + K₇ + |d₈| + |d₉| + |d₁₀| + 1 with hK₀
  obtain ⟨kc, hkc⟩ := gcount_poly (m := m) (K := K₀)
  have hKq' : 0 ≤ Kq * c₃ ^ 2 := by positivity
  refine ⟨|c₁| + |c₂| + Kq * c₃ ^ 2 + K₀ + kc + 1, by positivity,
    fun T g δ hT hg hδ hδ2 => ?_⟩
  have hd : Dom T g δ := ⟨hT, hg, hδ, hδ2⟩
  have hX4 := hd.four_le
  have hx1 := hd.one_le
  have pw : ∀ {K' c y : ℝ}, c ≤ K' → y ≤ Real.exp (c * lxg T g δ) → y ≤ gX T g δ ^ K' := by
    intro K' c y hc hy
    refine hy.trans ?_
    have e : gX T g δ ^ K' = Real.exp (K' * lxg T g δ) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]; rfl
    rw [e]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  obtain ⟨hℓ4, hs0, hs1, -, -, hW, -⟩ := small_params (m := m) hΔ hE hΛ hv0 (C.dom_dr hd)
  have hk0 : 0 < C.k T g δ := by
    have := one_le_cutoffConst hΔ hE hΛ hv0
    have := one_le_div_log hℓ4
    exact Nat.ceil_pos.mpr (by positivity)
  set n₀ := C.n0 T g δ with hn₀
  set N := C.N T g δ with hN
  obtain ⟨heq0, heq1, heqG, heqG', heqW, heqZ⟩ := C.eq_bounds hd
  obtain ⟨q, hql, hgood, hmass, hq4⟩ := hrule (C.eq T g δ) heq0 heq1
  have hql' : (q.length : ℝ) ≤ C.Kq * C.lq T g δ ^ 2 := hql
  have hrq : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤
      C.eq T g δ := fun F hF => (hq4 F hF).2
  have he1 := C.e1_pos hd
  obtain ⟨he11, hsc, hpi⟩ := C.e1_bounds hd
  obtain ⟨M, p, hMN, -, horb⟩ := orb_compute
    (gramΓ_posSemidef hi hp h0 hΔ hE (n₀ := n₀)) (ϑ := C.s T g δ ^ 2)
    (pow_pos (C.s_pos hd) 2) (pow_le_one₀ (C.s_pos hd).le (C.s_le hd))
  have hGG : ∀ c c', ‖ruleGram Γ q E n₀ c c' - gramΓ Γ E n₀ c c'‖ ≤
      C.B T g δ ^ 2 * C.eq T g δ := fun c c' => by
    have := ruleGram_close hi hp h0 hΔ hE hrq c c'
    rwa [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
  have hγ : ∀ c c', ‖gramΓ Γ E n₀ c c'‖ ≤ C.B T g δ ^ 2 * C.v ^ 2 := fun c c' => by
    have := norm_gramΓ_le hi hp h0 hΔ hE (n₀ := n₀) c c'
    rwa [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
  obtain ⟨U, hO, hUU⟩ := horb (ruleGram Γ q E n₀) _ _ (C.e1 T g δ) (C.rN T g δ)
    (C.kN T g δ) hγ hGG he1 (by linarith) heqG C.rN_sq (C.kN_spec hd)
  have hOb : ∀ a c, ‖U a c‖ ≤ C.b T g δ := hO.bound
  set G' := ruleGram Γ q E n₀ with hG'
  set W' := herm (ruleEmom Γ q E n₀ (C.R T g δ)) with hW'
  set U' := nsRows p (C.rN T g δ) (C.kN T g δ) G' with hU'
  have hb1 := C.b_one hd
  have hgam := C.gam_one (T := T) (g := g) (δ := δ)
  have hB1 : 1 ≤ C.B T g δ := C.B_one
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hWW : ∀ c c', ‖W' c c' - emomΓ Γ E n₀ c c'‖ ≤ C.e1 T g δ := by
    refine herm_sub_le (emomΓ_isHermitian hi hp h0 hΔ hE) fun c c' => ?_
    have := ruleEmom_close hi hp h0 hΔ hE hrq (n₀ := n₀) (C.R_one (T := T) (g := g) (δ := δ)) c c'
    rw [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at this
    exact this.trans heqW
  have hU'b : ∀ a c, ‖U' a c‖ ≤ C.b T g δ + 1 := fun a c => by
    have := norm_sub_norm_le (U' a c) (U a c)
    linarith [hOb a c, hUU a c]
  have hG'b : ∀ c c', ‖G' c c'‖ ≤ C.gam T g δ := fun c c' => by
    have := norm_sub_norm_le (G' c c') (gramΓ Γ E n₀ c c')
    have h2 : C.B T g δ ^ 2 * C.v ^ 2 + 1 ≤ C.gam T g δ := by
      have : 0 ≤ C.E * (C.B T g δ ^ 2 * C.v ^ 2) := by have := hE0; positivity
      have e : C.gam T g δ = (1 + C.E) * (C.B T g δ ^ 2 * C.v ^ 2) + 1 := by
        rw [GConst.gam, gamC, C.B_sq]
      linarith
    linarith [hGG c c', hγ c c', heqG']
  have hW'b : ∀ c c', ‖W' c c'‖ ≤ C.gam T g δ := fun c c' => by
    have := norm_sub_norm_le (W' c c') (emomΓ Γ E n₀ c c')
    have h1 := norm_emomΓ_le hi hp h0 hΔ hE (n₀ := n₀) c c'
    rw [show (1 + 2 / E) ^ (2 * n₀) = C.B T g δ ^ 2 from C.B_sq] at h1
    have e : C.gam T g δ = (1 + C.E) * (C.B T g δ ^ 2 * C.v ^ 2) + 1 := by
      rw [GConst.gam, gamC, C.B_sq]
    have : E * C.B T g δ ^ 2 * vΓ Γ ^ 2 = C.E * (C.B T g δ ^ 2 * C.v ^ 2) := by
      show E * C.B T g δ ^ 2 * vΓ Γ ^ 2 = E * (C.B T g δ ^ 2 * vΓ Γ ^ 2); ring
    have : 0 ≤ C.B T g δ ^ 2 * C.v ^ 2 := by positivity
    linarith [hWW c c']
  have hu := C.u_ge (T := T) (g := g) (δ := δ)
  have hu0 : 0 < (C.u T g δ : ℝ) := by
    have : 0 < 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by positivity
    linarith
  have hu2 : 2 * (N : ℝ) * C.b T g δ ≤ C.u T g δ := by
    have : 2 * (N : ℝ) * C.b T g δ ≤ 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    linarith
  have hUs : ∀ c, ∑ a, ‖U' a c‖ ≤ (C.u T g δ : ℝ) := fun c => by
    calc ∑ a, ‖U' a c‖ ≤ ∑ _a : Fin M, (C.b T g δ + 1) := Finset.sum_le_sum fun a _ => hU'b a c
      _ = M * (C.b T g δ + 1) := by simp; ring
      _ ≤ N * (C.b T g δ + 1) := mul_le_mul_of_nonneg_right hMN' (by linarith)
      _ ≤ 2 * ((N : ℝ) + 1) * (C.b T g δ + 1) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ N + 2) (by linarith : 0 ≤ C.b T g δ + 1)
        linarith
      _ ≤ _ := hu
  have hS0 := G.zero_mem; have hσ0 := G.σ_pos; have hσ1 := G.σ_le
  have hlx : 0 ≤ lxg T g δ := by linarith
  have hlxe : Real.log ((2 + T + 1 / g) / δ) = lxg T g δ := rfl
  have hmass0 : 0 ≤ mass Γ q := List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx; positivity
  have hgen : ∀ {h : IOp m}, ‖h‖ ≤ Λ →
      genB Λ q.length m (Nch m n₀) (Real.exp (Kq * C.lq T g δ)) ((1 + 2 / E) ^ n₀) (mass Γ q) ≤
        C.gG T g δ := fun _ => C.gG_le hd hql' hmass0 hmass
  have hNs : (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)) : ℝ)
      ≤ Real.exp (K₇ * lxg T g δ) := by
    have h1 := card_sec_le (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)
    have hO' : Fintype.card (Occ m M) = 2 ^ m * 2 ^ M := by
      simp only [Occ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    have hL : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
      rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hO', hL] at h1
    exact (Nat.cast_le.mpr h1).trans (hK₇ T g δ hd M q.length hMN hql')
  have hK0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hKle : |d₁| ≤ K₀ ∧ |d₂| ≤ K₀ ∧ |d₃| ≤ K₀ ∧ |d₄| ≤ K₀ ∧ |d₅| ≤ K₀ ∧ |d₆| ≤ K₀ ∧ K₇ ≤ K₀ ∧
      |d₈| ≤ K₀ ∧ |d₉| ≤ K₀ ∧ |d₁₀| ≤ K₀ := by
    have := abs_nonneg d₁; have := abs_nonneg d₂; have := abs_nonneg d₃; have := abs_nonneg d₄
    have := abs_nonneg d₅; have := abs_nonneg d₆; have := abs_nonneg d₈; have := abs_nonneg d₉
    have := abs_nonneg d₁₀
    rw [hK₀]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hkc0 : (0 : ℝ) ≤ kc := Nat.cast_nonneg _
  have hlq0 := C.lq_nonneg hd
  refine ⟨n₀, M, C.k T g δ, q, ?_, hMN, ?_, ?_, ?_, fun Ω h A B t hF => ?_⟩
  · rw [hlxe]
    refine (hc₁ T g δ hd).trans (mul_le_mul_of_nonneg_right ?_ hlx)
    linarith [le_abs_self c₁, abs_nonneg c₂]
  · rw [hlxe]
    refine (hc₂ T g δ hd).trans (mul_le_mul_of_nonneg_right ?_ hlx)
    linarith [le_abs_self c₂, abs_nonneg c₁]
  · rw [hlxe]
    have h1 : C.lq T g δ ≤ c₃ * lxg T g δ := hc₃ T g δ hd
    have h2 : C.lq T g δ ^ 2 ≤ (c₃ * lxg T g δ) ^ 2 := pow_le_pow_left₀ hlq0 h1 2
    calc (q.length : ℝ) ≤ Kq * C.lq T g δ ^ 2 := hql'
      _ ≤ Kq * (c₃ * lxg T g δ) ^ 2 := mul_le_mul_of_nonneg_left h2 hKq.le
      _ = Kq * c₃ ^ 2 * lxg T g δ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        linarith [abs_nonneg c₁, abs_nonneg c₂]
  · refine pw ?_ hNs
    linarith [hKle.2.2.2.2.2.2.1, abs_nonneg c₁, abs_nonneg c₂]
  obtain ⟨heven, hpos, hle, hzero, hA, hB, ht, htT⟩ := hF
  have hhΛ : ∀ ω, ‖h ω‖ ≤ Λ := fun ω => norm_of_psd (hpos ω) (hle ω)
  have hne : Nonempty (Kept m M (C.k T g δ)) := ⟨⟨(∅, ∅), by simpa using hk0⟩⟩
  set cq : ℚ := (C.c T g δ : ℚ) with hcq
  have hcR : ((cq : ℚ) : ℝ) = (C.c T g δ : ℝ) := by rw [hcq]; exact Rat.cast_natCast _
  have hsB := C.sB_nonneg hd
  have hcge := C.c_ge (T := T) (g := g) (δ := δ)
  have hkeep : ∀ ω, ‖keep (C.k T g δ) (statH (h ω) U' G' W')‖ ≤ C.sB T g δ := fun ω =>
    C.keep_le hd hMN (hhΛ ω) hU'b hG'b hW'b _
  have hTc : ∀ ω, 2 * ‖keep (C.k T g δ) (statH (h ω) U' G' W')‖ + g ≤ ((cq : ℚ) : ℝ) :=
    fun ω => by rw [hcR]; linarith [hkeep ω]
  have hTh : ∀ ω, (keep (C.k T g δ) (statH (h ω) U' G' W')).IsHermitian := fun ω =>
    (statH_herm (hpos ω).1 G' (herm_isHermitian _)).submatrix _
  have hps : ∀ ω, _ := fun ω => pow_state (hTh ω) (c := ((cq : ℚ) : ℝ))
    (by rw [hcR]; linarith [hkeep ω]) (2 ^ C.kp T g δ)
  have hg2 := (norm_gens_le hS0 hσ0 hσ1 hgood hΔ hE0 (h := (0 : IOp m)) (by simpa using hΛ)
    (C.k T g δ) hu0 hUs).2.trans (hgen (h := 0) (by simpa using hΛ))
  have hgG0 : 0 ≤ C.gG T g δ := by
    have := C.B_one (T := T) (g := g) (δ := δ); have := C.hKq; have := C.hΛ
    unfold GConst.gG; positivity
  obtain ⟨z, n, hz, hn, hzerr⟩ := cost_ground (Ω := Ω) (Γ := Γ) (q := q) (E := E)
    (k := C.k T g δ) n₀ (C.R T g δ) hMN (C.rN T g δ) (C.kN T g δ) hu0 hUs heven hA hB ht htT cq
    (C.kp T g δ) (fun ω => (hps ω).1) (fun ω => (hps ω).2) (g := C.gG T g δ) (δ := δ / 4) hgG0 hT
    (by positivity) (by linarith)
    (fun ω => ((norm_gens_le hS0 hσ0 hσ1 hgood hΔ hE0 (hhΛ ω) (C.k T g δ) hu0 hUs).1).trans
      (hgen (hhΛ ω))) hg2
  have hδ := hd.2.2.1
  let θ : GCount m K₀ :=
    { X := gX T g δ, N := N, M := M, L := q.length, n₀ := n₀, kN := C.kN T g δ,
      kp := C.kp T g δ, k := C.k T g δ,
      Ns := Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) (C.k T g δ)),
      gG := C.gG T g δ, T' := T + Real.pi / 2 * C.u T g δ, δc := δ / 4
      X_ge := hX4
      M_le := hMN
      N_le := pw ((le_abs_self _).trans hKle.1) (by linarith [hd₁ T g δ hd])
      pM_le := pw ((le_abs_self _).trans hKle.2.1)
        ((pow_le_pow_right₀ (by norm_num) hMN).trans (hd₂ T g δ hd))
      L_le := pw ((le_abs_self _).trans hKle.2.2.1) (hql'.trans (hd₃ T g δ hd))
      n₀_le := pw ((le_abs_self _).trans hKle.2.2.2.1) (hd₄ T g δ hd)
      kN_le := pw ((le_abs_self _).trans hKle.2.2.2.2.1) (hd₅ T g δ hd)
      kp_le := pw ((le_abs_self _).trans hKle.2.2.2.2.2.1) (hd₆ T g δ hd)
      Ns_le := pw hKle.2.2.2.2.2.2.1 hNs
      gG_nonneg := hgG0
      gG_le := pw ((le_abs_self _).trans hKle.2.2.2.2.2.2.2.1) (hd₈ T g δ hd)
      T'_nonneg := by positivity
      T'_le := pw ((le_abs_self _).trans hKle.2.2.2.2.2.2.2.2.1) (hd₉ T g δ hd)
      δc_pos := by positivity
      δc_le := by linarith
      δc_inv := pw ((le_abs_self _).trans hKle.2.2.2.2.2.2.2.2.2)
        ((le_of_eq (by field_simp)).trans (hd₁₀ T g δ hd)) }
  have hθ : (n : ℝ) ≤ θ.F := hn
  refine ⟨z, n, hz, ?_, fun ω => ?_⟩
  · refine hθ.trans ((hkc θ).trans ?_)
    show gX T g δ ^ kc ≤ _
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [abs_nonneg c₁, abs_nonneg c₂])
  obtain ⟨χ, hχ, hχ0⟩ := hzero ω
  have hdr2 : C.dr T g δ < 1 / 2 := by linarith [C.dr_le hd]
  have hGG1 : ∀ c c', ‖G' c c' - gramΓ Γ E n₀ c c'‖ ≤ C.e1 T g δ := fun c c' =>
    (hGG c c').trans heqG'
  have hq : ∀ (L : ℕ) (D : DiscreteModel m L) (ε' : ℝ), Approx D Γ Δ E ε' →
      Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T
        (((1 + 2 / E) ^ n₀) ^ 2 * C.eq T g δ +
          Cq ((1 + 2 / E) ^ n₀) (2 * (1 + 2 / E) ^ n₀ / Δ) Δ T * ε') :=
    fun L D ε' hD => quench_close hrq hD hΔ (by positivity) (by positivity)
      (fun c => mult_gφ hΔ hE0 c) T
  have hK : cutoffConst Δ E Λ (vΓ Γ) * (C.ell T g δ / Real.log (C.ell T g δ)) ≤
      (C.k T g δ : ℝ) := Nat.le_ceil _
  obtain ⟨ε, hε, hεD⟩ := ground_power_close hi hp h0 hΔ hE hΛ hT hg (C.dr_pos hd) hdr2
    (C.s_pos hd) (C.s_le hd) hb1 hO hu0 hu2 hUs (herm_isHermitian _) he1.le (by linarith) hUU
    hGG1 hWW (C.statC_le hd hMN) hℓ4 hK (by exact_mod_cast hk0) hW (heven ω) (hpos ω) (hle ω) hχ
    hχ0 heq0.le hq heqZ (hTc ω) (2 ^ C.kp T g δ)
  refine ⟨ε, hε, fun L D hD hA' P₀ e₀ hG hP => ?_⟩
  have e1 := hεD L D hD hA' P₀ e₀ hG hP (A ω) (B ω) (hA ω) (hB ω) (t ω) (ht ω) (htT ω)
  have e3 := C.power_err hd (hpow T g δ hd) hMN (k := C.k T g δ)
  have e2 := hzerr ω
  rw [norm_sub_rev] at e2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ (z ω)).trans
    ((add_le_add (e1.trans e3) e2).trans ?_)
  linarith

end final

end ImpurityComplexity.Quench
