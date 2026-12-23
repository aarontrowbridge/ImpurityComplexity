import ImpurityComplexity.QuenchCost
import ImpurityComplexity.QuenchTheorem

/-!
# The number of operations in Theorem 3

`theorem_three_cost`: one program computes the correlators after a quench into a gapped continuous
bath up to `2δ` for all impurities, initial states, operators and times up to `T`, in at most
`((2+T)/δ)^K` operations from the entries of the matrices, the times and the data of the bath at the
nodes of the rule of `theorem_three`. It applies `cost_qsec` to the four parts of `auxQuench`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Sectorial MeasureTheory Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m : ℕ} {Ω : Type u} {S : Set (Ω → ℂ)} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
  {q : List (ℂ × ℂ)}

/-! ## The modes of the rule -/

/-- Nodes, weights and the values of `Γ` at the nodes. -/
def bathIn (Ω : Type u) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) : Set (Ω → ℂ) :=
  {f | ∃ p ∈ q, (f = fun _ => p.1) ∨ (f = fun _ => p.2) ∨ ∃ α α', f = fun _ => Γ p.1 α α'}

lemma qmul_gauss (t : Bool) (z : ℂ) : qmul t (fun _ => (1 : ℂ)) (fun _ => 1) z ∈ gauss := by
  unfold qmul
  split_ifs
  all_goals first | exact gauss.one_mem | exact gauss.zero_mem

/-- The numbers of the modes of the rule. -/
lemma cost_ruleQ (hS : bathIn Ω Γ q ⊆ S) :
    Computes S (famEnt fun _ : Ω => ruleQ Γ q)
      (q.length * m * 3 + ((m + m) * (q.length * m) * 1 + (m + m) * (q.length * m) * 4)) := by
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have node : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).1) ∈ S :=
    fun j => hS ⟨_, List.get_mem _ _, .inl rfl⟩
  have cw : ∀ j : Lex (Fin q.length × Fin m), Computes S {fun _ : Ω => (ruleQ Γ q).w j} 3 := by
    intro j
    show Computes S {fun _ => qw (q.get (ofLex j).1).1} 3
    unfold qw
    split_ifs
    · exact Computes.of_subset (sub_single.mpr (node j)) 3
    · exact (Computes.of_subset (sub_single.mpr (node j)) 0).star.neg
  have ca : ∀ p : Fin (m + m) × Lex (Fin q.length × Fin m),
      Computes S {fun _ : Ω => (ruleQ Γ q).a p.1 p.2} 1 := fun p =>
    cost_gauss (g_ite (qmul_gauss _ _) gauss.zero_mem)
  have cb : ∀ p : Fin (m + m) × Lex (Fin q.length × Fin m),
      Computes S {fun _ : Ω => (ruleQ Γ q).b p.1 p.2} 4 := by
    rintro ⟨c, j⟩
    have h1 := (Computes.of_subset (sub_single.mpr (hS ⟨_, List.get_mem _ (ofLex j).1, .inr (.inl rfl)⟩))
      0).mul (Computes.of_subset (sub_single.mpr (hS ⟨_, List.get_mem _ (ofLex j).1,
        .inr (.inr ⟨(ofLex j).2, (chan m c).2, rfl⟩)⟩)) 0)
    have h2 : Computes S {fun _ : Ω => qconj (chan m c).1 ((q.get (ofLex j).1).2 *
        Γ (q.get (ofLex j).1).1 (ofLex j).2 (chan m c).2)} 2 := by
      unfold qconj
      split_ifs
      · exact h1.le (by norm_num)
      · exact h1.star
    exact (h2.mul (cost_gauss (qmul_gauss _ _))).le (by norm_num)
  have := (Computes.range cw).union ((Computes.range ca).union (Computes.range cb))
  rw [Fintype.card_prod, Fintype.card_fin, hD] at this
  exact this

/-! ## The parts of the operators and the coupling operators -/

/-- `A ↦ part A o`. -/
noncomputable def partL (m : ℕ) (o : Bool) : IOp m →ₗ[ℂ] IOp m where
  toFun A := part A o
  map_add' A B := by
    simp only [part, Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  map_smul' c A := by
    rw [RingHom.id_apply, part, part, Matrix.mul_smul, Matrix.smul_mul, smul_comm (sg o) c,
      ← smul_add, smul_comm]

lemma sg_gauss (o : Bool) : sg o ∈ gauss := by
  cases o
  · simp only [sg, Bool.false_eq_true, ite_false]; exact gauss.one_mem
  · simp only [sg, ite_true]; exact g_neg1

lemma half_gauss : (1 / 2 : ℂ) ∈ gauss := ⟨1 / 2, 0, by push_cast; ring⟩

lemma gmat_part (o : Bool) (p r : Finset (Fin m)) : GMat (partL m o (Matrix.single p r 1)) :=
  (gmat_add (GMat.single p r) (((GMat.parity.mul (GMat.single p r)).mul GMat.parity).smul
    (sg_gauss o))).smul half_gauss

lemma gmat_chO (c : Fin (m + m)) : GMat (chO m c) := by
  refine Fin.addCases (fun α => ?_) (fun α => ?_) c
  · rw [chO, Fin.addCases_left]; exact (GMat.jw α).H.neg
  · rw [chO, Fin.addCases_right]; exact GMat.jw α

/-! ## The instances -/

/-- The instances of Theorem 3: `0 ≤ h ≤ Λ` even, `σ` a density matrix, contractions `A`, `B`, and
    times `0 ≤ t' ≤ t ≤ T`. -/
structure QFam (Λ T : ℝ) (h σ A B : Ω → IOp m) (t t' : Ω → ℝ) : Prop where
  even : ∀ ω, HasPar (parity (Fin m)) (h ω) false
  pos : ∀ ω, (h ω).PosSemidef
  le : ∀ ω, ((Λ : ℂ) • 1 - h ω).PosSemidef
  dens : ∀ ω, (σ ω).PosSemidef ∧ (σ ω).trace = 1
  op : ∀ ω, ‖A ω‖ ≤ 1 ∧ ‖B ω‖ ≤ 1
  time : ∀ ω, 0 ≤ t' ω ∧ t' ω ≤ t ω ∧ t ω ≤ T

/-- The input numbers: the times, the entries of `h`, `σ`, `A`, `B`, and the data of the bath. -/
def quenchIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (h σ A B : Ω → IOp m)
    (t t' : Ω → ℝ) : Set (Ω → ℂ) :=
  {fun ω => (t ω : ℂ)} ∪ ({fun ω => (t' ω : ℂ)} ∪ (mEnt h ∪ (mEnt σ ∪ (mEnt A ∪ (mEnt B ∪
    bathIn Ω Γ q)))))

/-- There are finitely many input numbers. -/
lemma quenchIn_finite (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (h σ A B : Ω → IOp m)
    (t t' : Ω → ℝ) : (quenchIn Γ q h σ A B t t').Finite := by
  have hM : ∀ X : Ω → IOp m, (mEnt X).Finite := fun X => Set.finite_range _
  refine (Set.finite_singleton _).union ((Set.finite_singleton _).union ((hM _).union ((hM _).union
    ((hM _).union ((hM _).union ?_)))))
  have hp : ∀ p : ℂ × ℂ, {f : Ω → ℂ | (f = fun _ => p.1) ∨ (f = fun _ => p.2) ∨
      ∃ α α', f = fun _ => Γ p.1 α α'}.Finite := fun p => by
    refine (((Set.finite_range fun x : Fin m × Fin m => fun _ : Ω => Γ p.1 x.1 x.2).insert
      fun _ => p.2).insert fun _ => p.1).subset ?_
    rintro f (h | h | ⟨α, α', h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨(α, α'), h.symm⟩)
  refine ((List.finite_toSet q).biUnion fun p _ => hp p).subset ?_
  rintro f ⟨p, hp, hf⟩
  exact Set.mem_biUnion hp hf

lemma norm_single_le' {a : Type*} [Fintype a] [DecidableEq a] (p r : a) :
    ‖Matrix.single p r (1 : ℂ)‖ ≤ 1 := by
  have h : ‖Matrix.single p r (1 : ℂ)‖ * ‖Matrix.single p r (1 : ℂ)‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_single, single_mul_single_same,
      ← diagonal_single, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
    rw [Pi.single_apply]; split_ifs <;> simp
  nlinarith [norm_nonneg (Matrix.single p r (1 : ℂ))]

/-- The entries of a density matrix are at most one. -/
lemma norm_entry_le {σ : IOp m} (hσ : σ.PosSemidef) (h1 : σ.trace = 1) (p r : Finset (Fin m)) :
    ‖σ p r‖ ≤ 1 := by
  have := trOne_density hσ h1 (Matrix.single r p 1) (norm_single_le' r p)
  have e : (Matrix.single r p (1 : ℂ) * σ).trace = σ p r := by
    rw [trace, Finset.sum_eq_single r (fun b _ hb => by simp [Matrix.single_mul_apply_of_ne, hb])
      (by simp)]
    simp [Matrix.single_mul_apply_same]
  rwa [e] at this

/-! ## The program -/

section program
variable {Λ T : ℝ} {h σ A B : Ω → IOp m} {t t' : Ω → ℝ} (H : QFam Λ T h σ A B t t')

/-- Evolve for `t - t'`, then act with the part `o` of `A`. -/
noncomputable def stA (o : Bool) : Ω → QStep (parity (Fin m)) (m + m) := fun ω =>
  mstep (h ω) (H.even ω) (t ω - t' ω) (sub_nonneg.mpr (H.time ω).2.1) (part (A ω) o) o (part_par _ o)

/-- Evolve for `t'`, then act with the part `o` of `B`. -/
noncomputable def stB (o : Bool) : Ω → QStep (parity (Fin m)) (m + m) := fun ω =>
  mstep (h ω) (H.even ω) (t' ω) (H.time ω).1 (part (B ω) o) o (part_par _ o)

omit H in
/-- The numbers computed first: the modes, `t - t'`, the parts of `A` and `B`, the coupling operators. -/
noncomputable def preIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (A B : Ω → IOp m)
    (t t' : Ω → ℝ) : Set (Ω → ℂ) :=
  famEnt (fun _ : Ω => ruleQ Γ q) ∪ ({fun ω => ((t ω - t' ω : ℝ) : ℂ)} ∪
    ((⋃ o, mEnt fun ω => part (A ω) o) ∪ ((⋃ o, mEnt fun ω => part (B ω) o) ∪
      ⋃ c, mEnt fun _ : Ω => chO m c)))

/-- Operations for `preIn`. -/
def preCost (m D : ℕ) : ℕ :=
  D * 3 + ((m + m) * D * 1 + (m + m) * D * 4) + (1 + (2 * (2 ^ m * 2 ^ m * (3 * (2 ^ m * 2 ^ m) + 1)) +
    (2 * (2 ^ m * 2 ^ m * (3 * (2 ^ m * 2 ^ m) + 1)) + (m + m) * (2 ^ m * 2 ^ m * 1))))

omit H in
lemma Computes.iUnion' {α : Type*} [Fintype α] {T : α → Set (Ω → ℂ)} {k : ℕ}
    (h : ∀ a, Computes S (T a) k) : Computes S (⋃ a, T a) (Fintype.card α * k) :=
  (Computes.biUnion Finset.univ fun a _ => h a).mono subset_rfl
    (fun x hx => by simpa using hx) le_rfl

omit H in
lemma cost_pre :
    Computes (quenchIn Γ q h σ A B t t') (preIn Γ q A B t t') (preCost m (q.length * m)) := by
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  have c1 := cost_ruleQ (Ω := Ω) (S := quenchIn Γ q h σ A B t t') (Γ := Γ) (q := q)
    fun x hx => .inr (.inr (.inr (.inr (.inr (.inr hx)))))
  have c2 : Computes (quenchIn Γ q h σ A B t t') {fun ω => ((t ω - t' ω : ℝ) : ℂ)} 1 :=
    (Computes.op (.sub (a := fun ω => (t ω : ℂ)) (b := fun ω => (t' ω : ℂ)) (Or.inl rfl)
      (Or.inr (Or.inl rfl)))).mono subset_rfl
        (Set.singleton_subset_singleton.mpr (funext fun ω => by push_cast; rfl)) le_rfl
  have hA : mEnt A ⊆ quenchIn Γ q h σ A B t t' := fun x hx => .inr (.inr (.inr (.inr (.inl hx))))
  have hB : mEnt B ⊆ quenchIn Γ q h σ A B t t' :=
    fun x hx => .inr (.inr (.inr (.inr (.inr (.inl hx)))))
  have c3 := Computes.iUnion' fun o => cost_linear (partL m o) (gmat_part o) hA
  have c4 := Computes.iUnion' fun o => cost_linear (partL m o) (gmat_part o) hB
  have c5 := Computes.iUnion' (S := quenchIn Γ q h σ A B t t') fun c : Fin (m + m) =>
    Computes.range (f := fun p : Finset (Fin m) × Finset (Fin m) => fun _ : Ω => chO m c p.1 p.2)
      fun p => cost_gauss (gmat_chO c p.1 p.2)
  rw [hd, Fintype.card_bool] at c3 c4
  rw [Fintype.card_fin, Fintype.card_prod, hd] at c5
  exact c1.union (c2.union (c3.union (c4.union c5)))

/-- Four programs for the four parts, and their sum. -/
lemma cost_sum4 {f : Bool → Bool → Ω → ℂ} {k : ℕ} (hf : ∀ o o', Computes S {f o o'} k) :
    Computes S {fun ω => ∑ o, ∑ o', f o o' ω} (4 * k + 9) := by
  have h1 := Computes.range (S := S) (f := fun p : Bool × Bool => f p.1 p.2) fun p => hf p.1 p.2
  rw [Fintype.card_prod, Fintype.card_bool] at h1
  refine (h1.bind fun S' _ h2 => (cost_sum Finset.univ fun o _ => cost_sum Finset.univ fun o' _ =>
    Computes.of_subset (sub_single.mpr (h2 ⟨(o, o'), rfl⟩)) 0)).le (by simp)

/-- One part of the correlator. -/
lemma cost_part {k : ℕ} {g δ : ℝ} (hg : 0 ≤ g) (hgen : ∀ ω, ‖smallGen Γ q k (h ω)‖ ≤ g)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1) {S₁ : Set (Ω → ℂ)}
    (hS : quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t' ⊆ S₁) (o o' : Bool) :
    ∃ (z : Ω → ℂ) (n : ℕ), Computes S₁ {z} n ∧
      (n : ℝ) ≤ qsecCost (Fintype.card (SmallIx m q k)) (2 ^ m) (q.length * m) (m + m) 2 g T 1 δ ∧
      ∀ ω, ‖z ω - qsec (· = 0) (ruleQ Γ q) (σ ω ⊗ₖ zeroK k) (twoS (h ω) (H.even ω) (A ω) (B ω) o o'
        (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1)‖ ≤ δ := by
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hpre : ∀ x ∈ preIn Γ q A B t t', x ∈ S₁ := fun x hx => hS (.inr hx)
  have hin : ∀ x ∈ quenchIn Γ q h σ A B t t', x ∈ S₁ := fun x hx => hS (.inl hx)
  have hchO : ∀ c, mEnt (fun _ : Ω => chO m c) ⊆ S₁ := fun c x hx =>
    hpre x (.inr (.inr (.inr (.inr (Set.mem_iUnion.mpr ⟨c, hx⟩)))))
  have hl : ∀ s ∈ [stA H o, stB H o'], qIn s ⊆ S₁ ∧ QKind s := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨?_, true, true, o, fun ω => ⟨rfl, rfl, rfl⟩⟩
      rintro x (hx | hx | hx | hx)
      · rw [Set.mem_singleton_iff.mp hx]; exact hpre _ (.inr (.inl rfl))
      · exact hin x (.inr (.inr (.inl hx)))
      · exact hpre x (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o, hx⟩))))
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx; exact hchO c hc
    · refine ⟨?_, true, true, o', fun ω => ⟨rfl, rfl, rfl⟩⟩
      rintro x (hx | hx | hx | hx)
      · rw [Set.mem_singleton_iff.mp hx]; exact hin _ (.inr (.inl rfl))
      · exact hin x (.inr (.inr (.inl hx)))
      · exact hpre x (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o', hx⟩)))))
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx; exact hchO c hc
  obtain ⟨z, n, c1, c2, c3⟩ := cost_qsec (R := (· = 0)) (K := k) (par_parity m) GMat.parity
    gmat_zeroK (fun a b => by unfold zeroK; split_ifs <;> simp)
    (G' := fun _ : Ω => ruleQ Γ q) (fun x hx => hpre x (.inl hx)) (σ := σ)
    (fun x hx => hin x (.inr (.inr (.inr (.inl hx))))) hl hg hT le_rfl hδ hδ1 (by
      intro ω s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨hgen ω, norm_part_le (H.op ω).1 o⟩
      · exact ⟨hgen ω, norm_part_le (H.op ω).2 o'⟩) (by
      intro ω
      have := (H.time ω).2.2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      show t ω - t' ω + (t' ω + 0) ≤ T
      linarith) fun ω p r => norm_entry_le (H.dens ω).1 (H.dens ω).2 p r
  rw [hd, hD] at c2
  exact ⟨z, n, c1, c2, c3⟩

end program

/-! ## The size of the count -/

/-- Parameters of the count: time, error, dimension `N`, bound `g` on the generator, `D` modes. -/
structure CPar (m : ℕ) (K : ℝ) where
  T : ℝ
  δ : ℝ
  N : ℕ
  g : ℝ
  D : ℕ
  T_nonneg : 0 ≤ T
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  N_le : (N : ℝ) ≤ ((2 + T) / δ) ^ K
  g_nonneg : 0 ≤ g
  g_le : g ≤ ((2 + T) / δ) ^ K
  D_le : (D : ℝ) ≤ m * K * Real.log ((2 + T) / δ) ^ 2

namespace CPar
variable {K : ℝ} (θ : CPar m K)

/-- `(2+T)/δ`. -/
noncomputable def X : ℝ := (2 + θ.T) / θ.δ

/-- The count of the program. -/
noncomputable def F : ℝ :=
  preCost m θ.D + 4 * (qsecCost θ.N (2 ^ m) θ.D (m + m) 2 θ.g θ.T 1 (θ.δ / 4) + 1) + 9

lemma X_ge : 4 ≤ θ.X := by
  have := θ.T_nonneg; have := θ.δ_pos; have := θ.δ_lt
  rw [X, le_div_iff₀ θ.δ_pos]; linarith

lemma inv_δ_le : 1 / θ.δ ≤ θ.X := by
  have := θ.T_nonneg; have := θ.δ_pos
  rw [X]; gcongr; linarith

lemma T_le : θ.T ≤ θ.X := by
  have := θ.T_nonneg; have := θ.δ_pos; have := θ.δ_lt
  rw [X, le_div_iff₀ θ.δ_pos]; nlinarith

lemma rpow_le {y : ℝ} (hy : y ≤ θ.X ^ K) : y ≤ θ.X ^ ⌈K⌉₊ := by
  refine hy.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [θ.X_ge]) (Nat.le_ceil K)

/-- The order of the Taylor polynomials is linear in the sizes. -/
lemma order_le : order θ.N 2 θ.g θ.T 1 1 (θ.δ / 4) + 3 ≤
    2 * θ.N + 2 * (θ.g * θ.T) + 4 * θ.X + 7 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < θ.N + 1 by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (θ.δ / 4) by have := θ.δ_pos; positivity)
  have h3 : 1 / (θ.δ / 4) = 4 * (1 / θ.δ) := by field_simp
  have h4 := θ.inv_δ_le
  unfold order
  rw [Real.log_one]
  push_cast
  linarith

/-- The count is bounded by an expression in the sizes. -/
lemma F_le : θ.F ≤ ((3 + 10 * m) * θ.D + (1 + 4 * ((2 ^ m * 2 ^ m) * (3 * (2 ^ m * 2 ^ m) + 1)) +
    2 * m * (2 ^ m * 2 ^ m))) + 4 * (3 * ((θ.N + 1) ^ 2 * (150 * (((2 ^ m * 2 ^ m + 1) * (2 * m + 1)) *
      (θ.D + 1)) + 4 * ((θ.g * θ.T + 2) * (2 * θ.N + 2 * (θ.g * θ.T) + 4 * θ.X + 7)))) + 1) + 9 := by
  have h1 := θ.order_le
  have hgT : 0 ≤ θ.g * θ.T := mul_nonneg θ.g_nonneg θ.T_nonneg
  have h2 : 0 ≤ θ.g * θ.T + 2 := by linarith
  have h3 : 0 ≤ ((θ.N : ℝ) + 1) ^ 2 := by positivity
  unfold F qsecCost preCost
  push_cast
  have h5 : 4 * (θ.g * θ.T + 2) * (order θ.N 2 θ.g θ.T 1 1 (θ.δ / 4) + 3) ≤
      4 * ((θ.g * θ.T + 2) * (2 * θ.N + 2 * (θ.g * θ.T) + 4 * θ.X + 7)) := by
    rw [mul_assoc]; gcongr
  have h6 : ((2 : ℝ) + 1) * (θ.N + 1) ^ 2 * (150 * (((2 : ℝ) ^ m * 2 ^ m + 1) * (θ.D + 1) *
      ((m : ℝ) + m + 1)) + 4 * (θ.g * θ.T + 2) * (order θ.N 2 θ.g θ.T 1 1 (θ.δ / 4) + 3)) ≤
      3 * ((θ.N + 1) ^ 2 * (150 * ((((2 : ℝ) ^ m * 2 ^ m + 1) * (2 * m + 1)) * (θ.D + 1)) +
        4 * ((θ.g * θ.T + 2) * (2 * θ.N + 2 * (θ.g * θ.T) + 4 * θ.X + 7)))) := by
    have e : (150 * (((2 : ℝ) ^ m * 2 ^ m + 1) * (θ.D + 1) * ((m : ℝ) + m + 1))) =
        150 * ((((2 : ℝ) ^ m * 2 ^ m + 1) * (2 * m + 1)) * (θ.D + 1)) := by ring
    calc _ = 3 * ((θ.N + 1) ^ 2 * (150 * ((((2 : ℝ) ^ m * 2 ^ m + 1) * (2 * m + 1)) * (θ.D + 1)) +
          4 * (θ.g * θ.T + 2) * (order θ.N 2 θ.g θ.T 1 1 (θ.δ / 4) + 3))) := by rw [e]; ring
      _ ≤ _ := by gcongr
  linarith

end CPar

/-- **The count is a power of `(2+T)/δ`.** -/
lemma count_poly {K : ℝ} (hK : 0 < K) : ∃ k : ℕ, ∀ θ : CPar m K, θ.F ≤ θ.X ^ k := by
  have hX : ∀ θ : CPar m K, 2 ≤ θ.X := fun θ => by linarith [θ.X_ge]
  have c : ∀ {c : ℝ}, 0 ≤ c → Folds.PolyLe (CPar.X (m := m) (K := K)) fun _ => c := .const hX
  have pX : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => θ.X :=
    .of_le fun θ => ⟨by linarith [θ.X_ge], le_rfl⟩
  have pN : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => (θ.N : ℝ) :=
    ⟨⌈K⌉₊, fun θ => ⟨Nat.cast_nonneg _, θ.rpow_le θ.N_le⟩⟩
  have pg : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => θ.g :=
    ⟨⌈K⌉₊, fun θ => ⟨θ.g_nonneg, θ.rpow_le θ.g_le⟩⟩
  have pT : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => θ.T :=
    .of_le fun θ => ⟨θ.T_nonneg, θ.T_le⟩
  have pD : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => (θ.D : ℝ) := by
    refine ((c (by positivity : (0 : ℝ) ≤ m * K)).mul hX (pX.mul hX pX)).mono fun θ =>
      ⟨Nat.cast_nonneg _, θ.D_le.trans ?_⟩
    have h0 : 4 ≤ (2 + θ.T) / θ.δ := θ.X_ge
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ (2 + θ.T) / θ.δ by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 + θ.T) / θ.δ by linarith)
    have h3 : Real.log ((2 + θ.T) / θ.δ) ^ 2 ≤ θ.X * θ.X := by
      rw [sq]; exact mul_le_mul (by rw [CPar.X]; linarith) (by rw [CPar.X]; linarith) h1
        (by linarith [θ.X_ge])
    have h4 : (0 : ℝ) ≤ m * K := by positivity
    calc _ = m * K * Real.log ((2 + θ.T) / θ.δ) ^ 2 := rfl
      _ ≤ m * K * (θ.X * θ.X) := by gcongr
  have pgT := pg.mul hX pT
  have a1 : (0 : ℝ) ≤ 1 + 4 * ((2 ^ m * 2 ^ m) * (3 * (2 ^ m * 2 ^ m) + 1)) + 2 * m * (2 ^ m * 2 ^ m) :=
    by positivity
  have a2 : (0 : ℝ) ≤ (2 ^ m * 2 ^ m + 1) * (2 * m + 1) := by positivity
  obtain ⟨k, hk⟩ := ((((c (by positivity : (0 : ℝ) ≤ 3 + 10 * m)).mul hX pD).add hX (c a1)).add hX
    ((c (by norm_num : (0 : ℝ) ≤ 4)).mul hX (((c (by norm_num : (0 : ℝ) ≤ 3)).mul hX
      (((pN.add hX (c zero_le_one)).mul hX (pN.add hX (c zero_le_one))).mul hX
        (((c (by norm_num : (0 : ℝ) ≤ 150)).mul hX ((c a2).mul hX
          (pD.add hX (c zero_le_one)))).add hX ((c (by norm_num : (0 : ℝ) ≤ 4)).mul hX
            ((pgT.add hX (c zero_le_two)).mul hX
              ((((c zero_le_two).mul hX pN).add hX ((c zero_le_two).mul hX pgT)).add hX
                (((c (by norm_num : (0 : ℝ) ≤ 4)).mul hX pX).add hX
                  (c (by norm_num : (0 : ℝ) ≤ 7))))))))).add hX (c zero_le_one)))).add hX
                    (c (by norm_num : (0 : ℝ) ≤ 9))
  refine ⟨k, fun θ => θ.F_le.trans (le_trans (le_of_eq ?_) (hk θ).2)⟩
  beta_reduce
  ring

/-! ## Theorem 3 with the number of operations -/

/-- **Theorem 3 as a statement about cost.** Under the hypotheses of `theorem_three` there is `K` such
    that for all `T ≥ 0` and `δ < 1/2` the rule `q` and cutoff `k` of `theorem_three` give one program
    for all instances `QFam Λ T`: from the finitely many `quenchIn` it computes the correlators after
    the quench up to `2δ` in at most `((2+T)/δ)^K` operations. -/
theorem theorem_three_cost {Δ E : ℝ} {S : Finset ℝ} {s C r a : ℝ}
    (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ (q : List (ℂ × ℂ)) (k : ℕ),
      GoodNodes S s (((2 + T) / δ) ^ K) q ∧
      (q.length : ℝ) ≤ K * Real.log ((2 + T) / δ) ^ 2 ∧
      (Fintype.card (SmallIx m q k) : ℝ) ≤ ((2 + T) / δ) ^ K ∧
      ∀ (Ω : Type u) (h σ A B : Ω → IOp m) (t t' : Ω → ℝ), QFam Λ T h σ A B t t' →
        ∃ (z : Ω → ℂ) (n : ℕ), Computes (quenchIn Γ q h σ A B t t') {z} n ∧
          (n : ℝ) ≤ ((2 + T) / δ) ^ K ∧
          ∀ ω, ∃ c, IsQuench Γ Δ E (h ω) (σ ω) (A ω) (B ω) (t ω) (t' ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, H3⟩ := theorem_three (m := m) G hp h0 hΔ hE hΛ
  obtain ⟨k₁, hk₁⟩ := count_poly (m := m) hK₀
  refine ⟨max K₀ k₁, lt_max_of_lt_left hK₀, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨q, k, g1, g2, g3, g4⟩ := H3 T δ hT hδ hδ2
  have hX : 1 ≤ (2 + T) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hmono : ((2 + T) / δ) ^ K₀ ≤ ((2 + T) / δ) ^ max K₀ k₁ :=
    Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)
  have hlog := sq_nonneg (Real.log ((2 + T) / δ))
  refine ⟨q, k, fun p hp => ⟨(g1 p hp).1, (g1 p hp).2.1, (g1 p hp).2.2.trans hmono⟩,
    g2.trans (by gcongr; exact le_max_left _ _), g3.trans hmono, fun Ω h σ A B t t' H => ?_⟩
  have hg : ∀ ω, ‖smallGen Γ q k (h ω)‖ ≤ ((2 + T) / δ) ^ K₀ := fun ω =>
    (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).1
  have hg0 : 0 ≤ ((2 + T) / δ) ^ K₀ := by positivity
  set Q := qsecCost (Fintype.card (SmallIx m q k)) (2 ^ m) (q.length * m) (m + m) 2
    (((2 + T) / δ) ^ K₀) T 1 (δ / 4)
  have parts := fun o o' => cost_part H hg0 hg hT (δ := δ / 4) (by positivity) (by linarith)
    (S₁ := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t') subset_rfl o o'
  choose zz nn c1 c2 c3 using parts
  have c4 := cost_sum4 (S := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t') (k := ⌈Q⌉₊)
    fun o o' => (c1 o o').le (Nat.cast_le.mp ((c2 o o').trans (Nat.le_ceil Q)))
  refine ⟨fun ω => ∑ o, ∑ o', zz o o' ω, preCost m (q.length * m) + (4 * ⌈Q⌉₊ + 9),
    cost_pre.bind fun S' h1 h2 => c4.mono (Set.union_subset h1 h2) subset_rfl le_rfl, ?_, fun ω => ?_⟩
  · let θ : CPar m K₀ := ⟨T, δ, Fintype.card (SmallIx m q k), ((2 + T) / δ) ^ K₀, q.length * m, hT, hδ,
      hδ2, g3, hg0, le_rfl, by push_cast; nlinarith [g2]⟩
    have h1 : ((preCost m (q.length * m) + (4 * ⌈Q⌉₊ + 9) : ℕ) : ℝ) ≤ θ.F := by
      have := Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (c2 true true))
      unfold CPar.F
      push_cast
      linarith
    refine h1.trans ((hk₁ θ).trans ?_)
    show ((2 + T) / δ) ^ k₁ ≤ _
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX (le_max_right _ _)
  · obtain ⟨c, hc1, hc2⟩ := (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).2 (σ ω) (A ω) (B ω)
      (H.dens ω).1 (H.dens ω).2 (H.op ω).1 (H.op ω).2 (t ω) (t' ω) (H.time ω).1 (H.time ω).2.1
      (H.time ω).2.2
    refine ⟨c, hc1, ?_⟩
    have h1 := sum_parts fun o o' => c3 o o' ω
    have e : ∑ o, ∑ o', qsec (· = 0) (ruleQ Γ q) (σ ω ⊗ₖ zeroK k) (twoS (h ω) (H.even ω) (A ω) (B ω)
        o o' (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1) =
        auxQuench Γ q k (h ω) (H.even ω) (σ ω) (A ω) (B ω) (sub_nonneg.mpr (H.time ω).2.1)
          (H.time ω).1 := rfl
    rw [e] at h1
    calc _ ≤ ‖(∑ o, ∑ o', zz o o' ω) - auxQuench Γ q k (h ω) (H.even ω) (σ ω) (A ω) (B ω)
          (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1‖ + ‖auxQuench Γ q k (h ω) (H.even ω) (σ ω)
            (A ω) (B ω) (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1 - c‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * (δ / 4) + δ := add_le_add h1 hc2
      _ = 2 * δ := by ring

end ImpurityComplexity.Quench
