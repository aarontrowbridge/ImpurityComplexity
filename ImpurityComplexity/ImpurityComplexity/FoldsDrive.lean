import ImpurityComplexity.FoldsAnalytic

/-!
# Theorem 1: several folds with time-dependent Hamiltonians

An `FLeg` is a driven stretch of physical time, common to all branches, followed by an operator on one
branch of one fold. `CwD` is the contour word built from the propagators of the legs. `refine N`
replaces each leg by `N` constant steps; the contour word changes by at most
`2 (P + 1) ℓ (1 + b) T²/N` (`CwD_sub_le`). `quad_driven` is the error bound for any quadrature rule.
`theorem_one_full` and `theorem_one_full_analytic` are Theorem 1 for sectorial and analytic sectorial
densities: `P + 1` folds, Lipschitz drives, and the dimension of the auxiliary model.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Set
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ}

/-- A driven stretch of physical time on all folds, then an operator on fold `fold`. -/
structure FLeg (m P : ℕ) extends Leg m where
  fold : Fin (P + 1)

/-- `N` constant steps, then the operator. -/
noncomputable def FLeg.refine (N : ℕ) (g : FLeg m P) : List (FStep m P) :=
  (g.toLeg.refine N).map fun s => ⟨s, g.fold⟩

/-! ## The driven contour word -/

/-- The forward branch of fold `k`; `U g` is the propagator of the leg `g`. -/
noncomputable def fwdD (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (FLeg m P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (if g.fold = k ∧ g.left = true then imp g.A else 1) * (U g * fwdD U l k)
/-- The backward branch of fold `k`. -/
noncomputable def bwdD (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (FLeg m P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (bwdD U l k * (U g)ᴴ) * (if g.fold = k ∧ g.left = false then imp g.A else 1)

/-- **The driven contour word** `B_P A_P ⋯ B_1 A_1 B_0 A_0`. -/
noncomputable def CwD (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) (l : List (FLeg m P)) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  oP (P + 1) fun k => bwdD U l k * fwdD U l k

/-- `U` gives the propagators of the legs `l`, by Schrödinger's equation. -/
def Props (D : DiscreteModel m L) (l : List (FLeg m P))
    (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∀ g ∈ l, IsProp (legH D g.toLeg) g.t (U g)

/-- The contour-ordered correlator for the propagators `U`, in the thermal state of `H(h₀)`. -/
noncomputable def corrD (D : DiscreteModel m L) (β : ℝ) (h₀ : IOp m) (l : List (FLeg m P))
    (U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ) : ℂ :=
  (CwD U l * heat (HW D h₀ fun _ => 1) β).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-- The propagators exist. -/
lemma exists_props (D : DiscreteModel m L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {l : List (FLeg m P)}
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) : ∃ U, Props D l U := by
  classical
  have h : ∀ g : FLeg m P, ∃ V, g ∈ l → IsProp (legH D g.toLeg) g.t V := by
    intro g
    by_cases hg : g ∈ l
    · have hv : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hc : ContinuousOn (legH D g.toLeg) (Icc 0 g.t) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := (ℓ * (1 + D.v)).toNNReal)
          fun s hs s' hs' => ?_).continuousOn
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact legH_lip D (hl g hg) hℓ le_rfl s hs s' hs'
      obtain ⟨V, hV⟩ := exists_isProp g.t_nonneg hc
      exact ⟨V, fun _ => hV⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose U hU using h
  exact ⟨U, hU⟩

/-! ## Constant steps -/

lemma imp_one : (imp 1 : Matrix (Occ m L) (Occ m L) ℂ) = 1 := one_kronecker_one

variable (D : DiscreteModel m L)

/-- The constant steps apply `prodE` on every branch. -/
lemma words_steps {g : Leg m} (hg : ∀ s, (legH D g s).IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ)
    (j : Fin (P + 1)) (l : List (FStep m P)) (i : Fin (P + 1)) : ∀ k : ℕ,
    fwd D ((g.steps τ hτ k).map (fun s => (⟨s, j⟩ : FStep m P)) ++ l) i =
        prodE (legH D g) τ k * fwd D l i ∧
      bwd D ((g.steps τ hτ k).map (fun s => (⟨s, j⟩ : FStep m P)) ++ l) i =
        bwd D l i * (prodE (legH D g) τ k)ᴴ
  | 0 => by simp [Leg.steps, prodE]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := words_steps hg τ hτ j l i k
    rw [Leg.steps, List.map_cons, List.cons_append, fwd, bwd, h1, h2, prodE_conj hg, prodE]
    simp only [imp_one, ite_self, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    exact ⟨rfl, rfl⟩

lemma words_refine {g : FLeg m P} (hg : ∀ s, (legH D g.toLeg s).IsHermitian) (N : ℕ)
    (l : List (FStep m P)) (i : Fin (P + 1)) :
    fwd D (g.refine N ++ l) i = (if g.fold = i ∧ g.left = true then imp g.A else 1) *
        (prodE (legH D g.toLeg) (g.t / N) N * fwd D l i) ∧
      bwd D (g.refine N ++ l) i = (bwd D l i * (prodE (legH D g.toLeg) (g.t / N) N)ᴴ) *
        (if g.fold = i ∧ g.left = false then imp g.A else 1) := by
  obtain ⟨h1, h2⟩ := words_steps D hg (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) g.fold l i N
  rw [FLeg.refine, Leg.refine, List.map_cons, List.cons_append, fwd, bwd, h1, h2]
  have e1 : uf D g.toLeg.last = 1 := by
    show exp ((-(Complex.I * (0 : ℝ))) • _) = _; simp
  have e2 : ub D g.toLeg.last = 1 := by
    show exp ((Complex.I * (0 : ℝ)) • _) = _; simp
  rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

lemma norm_op {A : IOp m} (hA : ‖A‖ ≤ 1) (p : Prop) [Decidable p] :
    ‖(if p then imp A else 1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := by
  split_ifs
  exacts [(norm_imp_le _).trans hA, norm_one_matrix_le]

/-- **Constant steps approximate every branch of the driven word.** -/
lemma words_near {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0)
    {U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ} (i : Fin (P + 1)) : ∀ l : List (FLeg m P),
      (∀ g ∈ l, g.toLeg.Good ℓ) → Props D l U →
      (‖fwdD U l i‖ ≤ 1 ∧ ‖bwdD U l i‖ ≤ 1) ∧ (‖fwd D (l.flatMap (FLeg.refine N)) i‖ ≤ 1 ∧
        ‖bwd D (l.flatMap (FLeg.refine N)) i‖ ≤ 1) ∧
      ‖fwdD U l i - fwd D (l.flatMap (FLeg.refine N)) i‖ ≤
          ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N ∧
        ‖bwdD U l i - bwd D (l.flatMap (FLeg.refine N)) i‖ ≤
          ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨⟨h0, h0⟩, ⟨h0, h0⟩, by simp [fwdD, fwd], by simp [bwdD, bwd]⟩
  | cons g l ih =>
    intro hl hU
    have hg := hl g List.mem_cons_self
    have hUg := hU g List.mem_cons_self
    have hH : ∀ s, (legH D g.toLeg s).IsHermitian := fun s => herm_HW D (hg.1 s) _
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      fun g hg => hU g (List.mem_cons_of_mem _ hg)
    have h2 := hUg.sub_prodE_le g.t_nonneg (fun s _ => hH s) (legH_lip D hg hℓ hb)
      (by positivity) hN
    have h3 := hUg.norm_le g.t_nonneg fun s _ => hH s
    have h4 : ‖prodE (legH D g.toLeg) (g.t / N) N‖ ≤ 1 := norm_prodE N fun j _ => hH _
    have h3' := (l2_opNorm_conjTranspose (U g)).trans_le h3
    have h4' := (l2_opNorm_conjTranspose (prodE (legH D g.toLeg) (g.t / N) N)).trans_le h4
    have h2' : ‖(U g)ᴴ - (prodE (legH D g.toLeg) (g.t / N) N)ᴴ‖ ≤ ℓ * (1 + b) * g.t ^ 2 / N := by
      rw [← conjTranspose_sub]; exact (l2_opNorm_conjTranspose _).trans_le h2
    have ht : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    have hs := steps_arith hℓ hb0 ht g.t_nonneg (N.cast_nonneg (α := ℝ))
    have o1 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = true)
    have o2 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = false)
    have hz : ∀ X : Matrix (Occ m L) (Occ m L) ℂ, ‖X - X‖ ≤ 0 := fun X => by simp
    obtain ⟨w1, w2⟩ := words_refine D hH N (l.flatMap (FLeg.refine N)) i
    rw [List.flatMap_cons, w1, w2, List.map_cons, List.sum_cons, fwdD, bwdD]
    refine ⟨⟨mul_contr o1 (mul_contr h3 a1), mul_contr (mul_contr a2 h3') o2⟩,
      ⟨mul_contr o1 (mul_contr h4 a3), mul_contr (mul_contr a4 h4') o2⟩, ?_, ?_⟩
    · have := sub_mul_le (mul_contr h3 a1) o1 (hz _) (sub_mul_le a1 h4 h2 a5)
      linarith
    · have := sub_mul_le o2 (mul_contr a4 h4') (sub_mul_le h3' a4 a6 h2') (hz _)
      linarith

/-- Ordered products of contractions. -/
lemma oP_near {e : ℝ} : ∀ (k : ℕ) (M M' : Fin k → Matrix (Occ m L) (Occ m L) ℂ),
    (∀ j, ‖M j‖ ≤ 1) → (∀ j, ‖M' j‖ ≤ 1) → (∀ j, ‖M j - M' j‖ ≤ e) →
      ‖oP k M‖ ≤ 1 ∧ ‖oP k M'‖ ≤ 1 ∧ ‖oP k M - oP k M'‖ ≤ k * e
  | 0, _, _, _, _, _ => ⟨norm_one_matrix_le, norm_one_matrix_le, by simp [oP]⟩
  | k + 1, M, M', h1, h2, h3 => by
    obtain ⟨a1, a2, a3⟩ := oP_near k (fun j => M j.succ) (fun j => M' j.succ) (fun j => h1 _)
      (fun j => h2 _) fun j => h3 _
    refine ⟨mul_contr a1 (h1 0), mul_contr a2 (h2 0), (sub_mul_le (h1 0) a2 a3 (h3 0)).trans_eq ?_⟩
    push_cast; ring

/-- **Constant steps approximate the driven contour word.** -/
lemma CwD_sub_le {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0) {l : List (FLeg m P)}
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) {U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ}
    (hU : Props D l U) : ‖CwD U l‖ ≤ 1 ∧ ‖Cw D (l.flatMap (FLeg.refine N))‖ ≤ 1 ∧
      ‖CwD U l - Cw D (l.flatMap (FLeg.refine N))‖ ≤
        2 * (P + 1) * (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N) := by
  have h := fun i => words_near D hℓ hb hN i l hl hU
  obtain ⟨a1, a2, a3⟩ := oP_near (P + 1) (fun k => bwdD U l k * fwdD U l k)
    (fun k => bwd D (l.flatMap (FLeg.refine N)) k * fwd D (l.flatMap (FLeg.refine N)) k)
    (fun k => mul_contr (h k).1.2 (h k).1.1) (fun k => mul_contr (h k).2.1.2 (h k).2.1.1)
    fun k => sub_mul_le (h k).1.1 (h k).2.1.2 (h k).2.2.2 (h k).2.2.1
  refine ⟨a1, a2, a3.trans_eq ?_⟩
  push_cast; ring

/-- Constant steps approximate the driven correlator. -/
lemma corrD_sub_le {β ℓ b T : ℝ} (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0)
    {h₀ : IOp m} (hh : h₀.IsHermitian) {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hT : (l.map fun g => g.t).sum ≤ T) {U : FLeg m P → Matrix (Occ m L) (Occ m L) ℂ}
    (hU : Props D l U) : ‖corrD D β h₀ l U - corrF D β h₀ (l.flatMap (FLeg.refine N))‖ ≤
      4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h1 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  have hH := herm_HW D hh fun _ => 1
  obtain ⟨hpos, him⟩ := partition_pos hH hβ
  have h0 : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  obtain ⟨a1, a2, a3⟩ := CwD_sub_le D hℓ hb hN hl hU
  have hn : Near (heat (HW D h₀ fun _ => 1) β) _ (CwD U l * heat (HW D h₀ fun _ => 1) β)
      (Cw D (l.flatMap (FLeg.refine N)) * heat (HW D h₀ fun _ => 1) β) :=
    ⟨_, 1, _, 1, by simp, by simp, a1, h1, a2, h1, a3, by simp; positivity⟩
  have h2 : ‖(heat (HW D h₀ fun _ => 1) β).trace‖ = (heat (HW D h₀ fun _ => 1) β).trace.re := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  rw [corrD, corrF, ← sub_div, norm_div, h2, div_le_iff₀ hpos]
  refine (hn.trace_le hH hβ).trans ?_
  have := N.cast_nonneg (α := ℝ)
  calc _ = 4 * (P + 1) * (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N) *
        (heat (HW D h₀ fun _ => 1) β).trace.re := by ring
    _ ≤ _ := by gcongr

lemma refine_okF {ℓ : ℝ} {N : ℕ} (hN : N ≠ 0) : ∀ l : List (FLeg m P), (∀ g ∈ l, g.toLeg.Good ℓ) →
    (∀ s ∈ l.flatMap (FLeg.refine N), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((l.flatMap (FLeg.refine N)).map fun s => s.t).sum = (l.map fun g => g.t).sum
  | [], _ => by simp
  | g :: l, h => by
    obtain ⟨h1, h2⟩ := refine_okF hN l fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨h3, h4⟩ := refine_ok hN [g.toLeg] (by simpa using h g List.mem_cons_self)
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h3 h4
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.flatMap_cons] at hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs; exact h3 s' hs'
      · exact h1 s hs
    · rw [List.flatMap_cons, List.map_append, List.sum_append, h2, FLeg.refine, List.map_map,
        List.map_cons, List.sum_cons]
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
      exact congrArg (· + _) h4
/-! ## The driven correlator of a continuous bath -/

variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {β T ε δ ℓ : ℝ} {q : List (ℂ × ℂ)} {h₀ : IOp m}
  {l : List (FLeg m P)}

/-- `c` is the correlator of the continuous bath `Γ` for the driven legs `l`: the limit over discrete
    baths that approximate `Γ` of the correlators given by Schrödinger's equation. -/
def IsDrivenCorrF (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T : ℝ) (h₀ : IOp m) (l : List (FLeg m P))
    (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
    ∀ U, Props D l U → ‖corrD D β h₀ l U - c‖ ≤ κ

/-- The driven correlator of the continuous bath is unique. -/
lemma IsDrivenCorrF.unique (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ) {c c' : ℂ} (h : IsDrivenCorrF Γ β T h₀ l c)
    (h' : IsDrivenCorrF Γ β T h₀ l c') : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨e, he, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨e', he', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min he he')
  obtain ⟨U, hU⟩ := exists_props D hℓ hl
  have a1 := h L D (hD.mono (min_le_left _ _)) U hU
  have a2 := h' L D (hD.mono (min_le_right _ _)) U hU
  rw [norm_sub_rev] at a1
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub c (corrD D β h₀ l U) c']

/-- Bound on the hybridization of the discrete baths that approximate `Γ`. -/
noncomputable def bΓ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) : ℝ := m * √(4 * (∫ x : ℝ, ‖Γ x‖) + 2)

lemma bΓ_nonneg (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) : 0 ≤ bΓ Γ := by unfold bΓ; positivity

lemma v_le_bΓ (hi : Integrable fun x : ℝ => Γ x) (hβ : 0 ≤ β) (hT : 0 ≤ T) {D : DiscreteModel m L}
    (hD : Approximates D Γ β T ε) (hε : ε ≤ 1) : D.v ≤ bΓ Γ := v_le hi hβ hT hD hε

/-- **The driven correlator of the continuous bath exists** for every positive integrable density. -/
theorem exists_corrD (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 < β) (hT : 0 ≤ T) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ)
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : (l.map fun g => g.t).sum ≤ T) :
    ∃ c, IsDrivenCorrF Γ β T h₀ l c := by
  obtain ⟨c, hc⟩ := exists_limit hi hp (β := β) (T := T)
    (fun L D x => ∃ U, Props D l U ∧ x = corrD D β h₀ l U)
    (fun L D => by obtain ⟨U, hU⟩ := exists_props D hℓ hl; exact ⟨_, U, hU, rfl⟩) (fun κ hκ => by
      have hb := bΓ_nonneg Γ
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2) / (κ / 2))
      have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      have hNne : N ≠ 0 := by rintro rfl; simp at hN0
      obtain ⟨r1, r2⟩ := refine_okF hNne l hl
      obtain ⟨z, e, he, h⟩ := corrF_cauchy hi hp hβ H hh r1 (r2.trans_le hlT) (κ / 2) (by positivity)
      refine ⟨z, min 1 e, lt_min one_pos he, ?_⟩
      rintro L D hD _ ⟨U, hU, rfl⟩
      have a1 := corrD_sub_le D hβ.le hℓ (v_le_bΓ hi hβ.le hT hD (min_le_left _ _)) hNne hh hl hlT hU
      have a2 := h L D (hD.mono (min_le_right _ _))
      have a3 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ κ / 2 := by
        rw [div_lt_iff₀ (by positivity)] at hN
        rw [mul_div_assoc', div_le_iff₀ hN0]; linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub (corrD D β h₀ l U)
        (corrF D β h₀ (l.flatMap (FLeg.refine N))) z])
  exact ⟨c, fun κ hκ => by
    obtain ⟨e, he, h⟩ := hc κ hκ
    exact ⟨e, he, fun L D hD U hU => h L D hD _ ⟨U, hU, rfl⟩⟩⟩

/-- **Error bound for any quadrature rule, with drives.** If the rule reproduces the kernels of a
    positive integrable density up to `ε`, the auxiliary correlator with `N` constant steps for each
    leg equals the one of the continuous bath up to `4 ε W² + 4 (P + 1) ℓ (1 + b) T²/N`,
    `W = 4 m (P + 1) (T + β)`, where `b` depends only on `Γ`. -/
theorem quad_driven (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 < β)
    (hT : 0 ≤ T) (hq : IsQuad Γ β T ε q) (hε : 0 ≤ ε)
    (h1 : 4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsDrivenCorrF Γ β T h₀ l c) :
    auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 →
      ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have key : ∀ (N : ℕ), N ≠ 0 → ∀ κ > 0,
      auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
    intro N hN κ hκ
    set W : ℝ := 4 * m * (P + 1) * (T + β)
    obtain ⟨r1, r2⟩ := refine_okF hN l hl
    obtain ⟨e, he, h⟩ := exists_err W (show 0 < min (κ / 2) (1 - 4 * (ε * W ^ 2)) from
      lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min he (lt_min he' one_pos))
    obtain ⟨U, hU⟩ := exists_props D hℓ hl
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hD' := hD.mono (min_le_right _ _)
    obtain ⟨a1, a2⟩ := quad_discrete (P := P) hq (hD.mono (min_le_left _ _)) hβ (by positivity)
      (by linarith) H hh r1 (r2.trans_le hlT)
    have a3 := h' L D (hD'.mono (min_le_left _ _)) U hU
    have a4 := corrD_sub_le D hβ.le hℓ (v_le_bΓ hi hβ.le hT hD' (min_le_right _ _)) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)))
      (corrF D β h₀ (l.flatMap (FLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF D β h₀ (l.flatMap (FLeg.refine N)))
      (corrD D β h₀ l U) c
    linarith
  exact ⟨(key 1 one_ne_zero 1 one_pos).1, fun N hN =>
    le_of_forall_pos_le_add fun κ hκ => (key N hN κ hκ).2⟩

/-! ## Constant drives -/

/-- A step as a leg with a constant drive. -/
def FStep.leg (s : FStep m P) : FLeg m P :=
  { h := fun _ => s.h, lam := fun _ => s.lam, t := s.t, A := s.A, left := s.left, o := s.o
    h_even := fun _ => s.h_even, lam_le := fun _ => s.lam_le, t_nonneg := s.t_nonneg
    A_par := s.A_par, fold := s.fold }

/-- The propagator of a constant Hamiltonian. -/
lemma isProp_const {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (t : ℝ) :
    IsProp (fun _ => K) t (stepE K t) := by
  refine ⟨stepE K, by simp [stepE], rfl, fun s _ => HasDerivAt.hasDerivWithinAt ?_⟩
  have e : stepE K = fun s : ℝ => exp (s • ((-Complex.I) • K)) := by
    funext s; rw [stepE, ← Complex.coe_smul, smul_smul]; congr 2; ring
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • K) s
  rw [smul_mul_assoc] at h
  rw [e]; exact h

lemma words_const (D : DiscreteModel m L) (k : Fin (P + 1)) : ∀ l : List (FStep m P),
    (∀ s ∈ l, s.h.IsHermitian) →
      fwdD (fun g => stepE (legH D g.toLeg 0) g.t) (l.map FStep.leg) k = fwd D l k ∧
      bwdD (fun g => stepE (legH D g.toLeg 0) g.t) (l.map FStep.leg) k = bwd D l k
  | [], _ => ⟨rfl, rfl⟩
  | s :: l, hl => by
    obtain ⟨h1, h2⟩ := words_const D k l fun s hs => hl s (List.mem_cons_of_mem _ hs)
    have h3 : (stepE (legH D s.leg.toLeg 0) s.leg.t)ᴴ = ub D s.toStep := by
      show (exp _)ᴴ = exp _
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul]
      show exp (_ • (HW D s.h s.lam)ᴴ) = _
      rw [(herm_HW D (hl s List.mem_cons_self) _).eq]
      congr 2; simp [FStep.leg]
    rw [List.map_cons, fwdD, bwdD, h1, h2, h3]
    exact ⟨rfl, rfl⟩

/-- For constant drives the driven correlator is the one of `IsCorrF`. -/
theorem IsDrivenCorrF.const {l : List (FStep m P)} (hl : ∀ s ∈ l, s.h.IsHermitian) {c : ℂ}
    (h : IsDrivenCorrF Γ β T h₀ (l.map FStep.leg) c) : IsCorrF Γ β T h₀ l c := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := h κ hκ
  refine ⟨e, he, fun L D hD => ?_⟩
  have e1 : corrD D β h₀ (l.map FStep.leg) (fun g => stepE (legH D g.toLeg 0) g.t) =
      corrF D β h₀ l := by
    rw [corrD, corrF, CwD, Cw]; simp only [words_const D _ l hl]
  rw [← e1]
  refine h L D hD _ fun g hg => ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
  exact isProp_const _ _

/-! ## Theorem 1 -/

/-- Theorem 1 from a rule with error `δ/(16 W²)` for the kernels. -/
lemma driven_of_rule {K : ℝ} (hK : 8 * (1 + bΓ Γ) ≤ K) (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hW : 1 ≤ 4 * m * (P + 1) * (T + β))
    (hq : IsQuad Γ β T (δ / (16 * (4 * m * (P + 1) * (T + β)) ^ 2)) q)
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) :
    ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧ auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
        ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨e1, -, e2⟩ := eps_ok hW hδ hδ2
  obtain ⟨c, hc⟩ := exists_corrD hi hp hβ hT H hh hℓ hl hlT
  obtain ⟨a1, a2⟩ := quad_driven hi hp hβ hT hq e1.le (e2.trans_lt (by linarith)) H hh hℓ hl hlT hc
  refine ⟨c, hc, a1, fun N hN hNK => (a2 N hN).trans ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have h2 : 8 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2) ≤ K * ((P + 1) * ℓ * T ^ 2) := by gcongr
    linarith
  rw [e2]; linarith

section dim
variable {K x : ℝ} {M : ℕ}

/-- Dimension of the auxiliary model for `M ≤ K x` nodes. -/
lemma card_le (hx : 1 ≤ 6 * x) (hM : (M : ℝ) ≤ K * x) :
    (Fintype.card (AuxIxF m P (Lex (Fin M × Fin m))) : ℝ) ≤
      4 ^ ((K + 6) * ((P + 1) * m) * x) := by
  rw [card_auxF]
  push_cast
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  calc ((P : ℝ) + 1) * m * (M + 1) ≤ (P + 1) * m * (K * x + 6 * x) := by gcongr
    _ = _ := by ring

lemma four_rpow_le {y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    (4 : ℝ) ^ (x * Real.log y) ≤ y ^ (2 * x) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
  have h1 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have h2 := mul_nonneg hx (Real.log_nonneg hy)
  refine Real.exp_le_exp.mpr ?_
  calc _ ≤ 2 * (x * Real.log y) := by gcongr
    _ = _ := by ring

end dim

/-- **Theorem 1, sectorial densities.** Let `Γ` be sectorial and positive on the real axis, and
    `W = 4m(P + 1)(T + β) ≥ 1`, `δ < 1/2`. For `P + 1` folds and Lipschitz drives of the impurity and
    of the couplings the correlator of the continuous bath exists. At most `K log²(W/δ)` quadrature
    nodes in the lower half plane and `N ≥ K (P + 1) ℓ T²/δ` constant steps for each leg give it up to
    `δ`, in an auxiliary model of dimension at most `4^(K (P + 1) m log²(W/δ))`. `K` depends only on
    `Γ`. -/
theorem theorem_one_full {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin m))) : ℝ) ≤
          4 ^ (K * ((P + 1) * m) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧
            auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := sectorial_rules G
  have hb := bΓ_nonneg Γ
  refine ⟨K + 6 + 8 * (1 + bΓ Γ), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hr _ δ hW hδ hδ2
  have hx := log_ge hW hδ hδ2
  refine ⟨q, h2, h1.trans (by gcongr; linarith), (card_le (by nlinarith) h1).trans ?_,
    fun h₀ l ℓ H hh hℓ hl hlT => driven_of_rule (by linarith) (sectorial_int G) hp hβ hT hδ hδ2 hW
      (h3 β T) H hh hℓ hl hlT⟩
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : K + 6 ≤ K + 6 + 8 * (1 + bΓ Γ) := by linarith
  gcongr

/-- **Theorem 1, analytic sectorial densities.** As `theorem_one_full`, with at most
    `K [log(2 + β) + log log(W/δ)] log(W/δ)` nodes and an auxiliary model of dimension at most
    `(W/δ)^(K (P + 1) m [log(2 + β) + log log(W/δ)])`. -/
theorem theorem_one_full_analytic {S : Finset ℝ} {σ h₁ C c₁ : ℝ}
    (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin m))) : ℝ) ≤
          (4 * m * (P + 1) * (T + β) / δ) ^ (K * ((P + 1) * m) *
            (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsDrivenCorrF Γ β T h₀ l c ∧
            auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (ruleFam Γ q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := analytic_rules G
  have hb := bΓ_nonneg Γ
  refine ⟨2 * (K + 6) + 8 * (1 + bΓ Γ), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hr β _ δ hβ hW hδ hδ2
  have hx := log_ge hW hδ hδ2
  have hX := loglog_ge hW hδ hδ2 hβ
  have hy : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨q, h2, h1.trans (by gcongr; linarith), ?_, fun h₀ l ℓ H hh hℓ hl hlT =>
    driven_of_rule (by linarith) (analytic_int G) hp hβ hT hδ hδ2 hW (h3 T) H hh hℓ hl hlT⟩
  set y := 4 * m * (P + 1) * (T + β) / δ
  set X := Real.log (2 + β) + Real.log (Real.log y)
  rw [mul_assoc] at h1
  refine (card_le (by nlinarith) h1).trans ?_
  rw [← mul_assoc]
  refine (four_rpow_le (by positivity) hy).trans
    (Real.rpow_le_rpow_of_exponent_le hy ?_)
  calc 2 * ((K + 6) * ((P + 1) * m) * X) = 2 * (K + 6) * ((P + 1) * m) * X := by ring
    _ ≤ _ := by gcongr; linarith

end ImpurityComplexity.Folds
