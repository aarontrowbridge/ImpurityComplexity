import ImpurityComplexity.DrivenCost
import ImpurityComplexity.ShapesGeneral

/-!
# The number of operations in Proposition 3(b)

The amplitudes `λ_{αr}(s)` of the shapes, sampled on the grid of `N` constant steps of each leg,
are inputs of the program, like the impurity Hamiltonians. The couplings of the auxiliary modes
are computed from them on every step, then `cost_auxCorrG` applies.
`shapesG_cost`: the correlator up to `2δ` in at most `N³ ((J + 1)(P + 1)(1 + B) W_R/δ)^K`
operations, `N = 4^((P + 1) m R (M + 1))`; `shapesG_cost_exp`: the same bound as
`exp(K (P + 1) m R log²(W_R/δ)) ((J + 1)(1 + B))^K`.
-/

namespace ImpurityComplexity.Shapes

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Folds Sectorial MeasureTheory ComplexConjugate Set
open Arith
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m R P : ℕ}

/-! ## The steps of a family of legs -/

/-- The `k`-th of `N` constant steps of the leg `g`. -/
noncomputable def SLeg.stepAt (g : SLeg m R P) (N k : ℕ) : SStep m R P :=
  ⟨g.h (k * (g.t / N)), g.mu (k * (g.t / N)), g.t / N, 1, true, false, g.fold, g.h_even _,
    g.mu_le _, div_nonneg g.t_nonneg N.cast_nonneg, by simp [sg]⟩

lemma steps_eq (g : SLeg m R P) (N : ℕ) : ∀ k : ℕ,
    g.steps (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) k =
      (List.range k).reverse.map (g.stepAt N)
  | 0 => rfl
  | k + 1 => by
    rw [SLeg.steps, steps_eq g N k, List.range_succ, List.reverse_append, List.map_append]
    rfl

variable {Ω : Type*}

/-- The steps of a family of legs: the operator, then `N` constant steps, for every instance. -/
noncomputable def legSteps (N : ℕ) (g : Ω → SLeg m R P) : List (Ω → SStep m R P) :=
  (fun ω => (g ω).last) :: (List.range N).reverse.map fun k ω => (g ω).stepAt N k

/-- The steps of all legs. -/
noncomputable def allSteps (N : ℕ) (l : List (Ω → SLeg m R P)) : List (Ω → SStep m R P) :=
  l.flatMap (legSteps N)

lemma legSteps_map (N : ℕ) (g : Ω → SLeg m R P) (ω : Ω) :
    (legSteps N g).map (· ω) = (g ω).refine N := by
  rw [legSteps, List.map_cons, List.map_map, SLeg.refine, steps_eq]
  rfl

lemma allSteps_map (N : ℕ) (l : List (Ω → SLeg m R P)) (ω : Ω) :
    (allSteps N l).map (· ω) = (l.map (· ω)).flatMap (SLeg.refine N) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [allSteps, List.flatMap_cons, List.map_append, ← allSteps, ih, legSteps_map, List.map_cons,
      List.flatMap_cons]

lemma length_allSteps (N : ℕ) (l : List (Ω → SLeg m R P)) :
    (allSteps N l).length = l.length * (N + 1) := by
  induction l with
  | nil => simp [allSteps]
  | cons g l ih =>
    rw [allSteps, List.flatMap_cons, List.length_append, ← allSteps, ih, legSteps,
      List.length_cons, List.length_map, List.length_reverse, List.length_range, List.length_cons]
    ring

/-! ## Inputs and coefficients -/

/-- The input numbers: `β`, the data of the joint density at the nodes, the entries of `h₀`, the
    amplitudes `λ_{αr}(0)`, and for every step its time, Hamiltonian, operator and amplitudes. -/
def inputsS (Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ) (q : List (ℂ × ℂ)) (β : ℝ)
    (h₀ : Ω → IOp m) (μ₀ : Ω → Fin m → Fin R → ℂ) (st : List (Ω → SStep m R P)) :
    Set (Ω → ℂ) :=
  {fun _ => (β : ℂ)} ∪ (ruleIn Ω Γ q β ∪ (mEnt h₀ ∪ ((Set.range fun (p : Fin m × Fin R) ω =>
    μ₀ ω p.1 p.2) ∪ {f | ∃ s ∈ st, f ∈ stepIn (fun ω => (s ω).toF) ∨
      ∃ α r, f = fun ω => (s ω).mu α r})))

variable {S : Set (Ω → ℂ)} {I : Type*} [Fintype I]

lemma cost_mix_a {G : Fam I (m * R)} (hG : ∀ j i, G.a j i ∈ gauss) {μ : Ω → Fin m → Fin R → ℂ}
    (hμ : ∀ α r, (fun ω => μ ω α r) ∈ S) (α : Fin m) (i : I) :
    Computes S {fun ω => (mix G (μ ω) (μ ω)).a α i} (4 * R + 1) := by
  have := cost_sum (S := S) Finset.univ (f := fun r ω => μ ω α r * G.a (ix α r) i)
    fun r _ => (mem0 (hμ α r)).mul (cost_gauss (hG (ix α r) i))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.le (by omega)

lemma cost_mix_b {G : Fam I (m * R)} (hG : ∀ j i, Computes S {fun _ => G.b j i} 1)
    {μ : Ω → Fin m → Fin R → ℂ} (hμ : ∀ α r, (fun ω => μ ω α r) ∈ S) (α : Fin m) (i : I) :
    Computes S {fun ω => (mix G (μ ω) (μ ω)).b α i} (4 * R + 1) := by
  have := cost_sum (S := S) Finset.univ (f := fun r ω => conj (μ ω α r) * G.b (ix α r) i)
    fun r _ => (mem0 (hμ α r)).star.mul (hG (ix α r) i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.le (by omega)

lemma norm_mix_a {G : Fam I (m * R)} (hG : ∀ j i, ‖G.a j i‖ ≤ 1) {μ : Fin m → Fin R → ℂ}
    (hμ : ∀ α r, ‖μ α r‖ ≤ 1) (α : Fin m) (i : I) : ‖(mix G μ μ).a α i‖ ≤ R := by
  show ‖∑ r, μ α r * G.a (ix α r) i‖ ≤ R
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun r _ => ?_).trans_eq (by simp)
  rw [norm_mul]
  exact (mul_le_mul (hμ α r) (hG _ i) (norm_nonneg _) zero_le_one).trans (one_mul 1).le

lemma norm_mix_b {G : Fam I (m * R)} {b : ℝ} (hG : ∀ j i, ‖G.b j i‖ ≤ b)
    {μ : Fin m → Fin R → ℂ} (hμ : ∀ α r, ‖μ α r‖ ≤ 1) (α : Fin m) (i : I) :
    ‖(mix G μ μ).b α i‖ ≤ R * b := by
  show ‖∑ r, conj (μ α r) * G.b (ix α r) i‖ ≤ R * b
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => b) fun r _ => ?_).trans_eq (by simp)
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hμ α r) (hG _ i) (norm_nonneg _) zero_le_one).trans (one_mul _).le

/-! ## Families of legs -/

/-- What is asked of a family of instances: side, parity and fold of the operators do not depend
    on the instance; Hamiltonians of norm at most `B`, amplitudes `|λ_{αr}| ≤ 1` with Lipschitz
    constant `ℓ`, operators of norm at most one, total time at most `T`. -/
structure AdmissibleS (T B ℓ : ℝ) (h₀ : Ω → IOp m) (μ₀ : Ω → Fin m → Fin R → ℂ)
    (l : List (Ω → SLeg m R P)) : Prop where
  kind : ∀ g ∈ l, ∃ (left o : Bool) (k : Fin (P + 1)), ∀ ω,
    (g ω).left = left ∧ (g ω).o = o ∧ (g ω).fold = k
  prep : ∀ ω, pp m * h₀ ω = h₀ ω * pp m ∧ (h₀ ω).IsHermitian ∧ ‖h₀ ω‖ ≤ B ∧
    ∀ α r, ‖μ₀ ω α r‖ ≤ 1
  leg : ∀ ω, ∀ g ∈ l, (g ω).Good ℓ ∧ ∀ s, ‖(g ω).h s‖ ≤ B
  time : ∀ ω, (l.map fun g => (g ω).t).sum ≤ T

lemma mem_allSteps {N : ℕ} {l : List (Ω → SLeg m R P)} {s : Ω → SStep m R P}
    (hs : s ∈ allSteps N l) : ∃ g ∈ l, (s = fun ω => (g ω).last) ∨
      ∃ k : ℕ, s = fun ω => (g ω).stepAt N k := by
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
  refine ⟨g, hg, ?_⟩
  rcases List.mem_cons.mp hs with h | h
  · exact .inl h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
    exact .inr ⟨k, rfl⟩

lemma kind_allSteps {N : ℕ} {l : List (Ω → SLeg m R P)}
    (hk : ∀ g ∈ l, ∃ (left o : Bool) (k : Fin (P + 1)), ∀ ω,
      (g ω).left = left ∧ (g ω).o = o ∧ (g ω).fold = k) {s : Ω → SStep m R P}
    (hs : s ∈ allSteps N l) : SameKind fun ω => (s ω).toF := by
  obtain ⟨g, hg, h | ⟨k, h⟩⟩ := mem_allSteps hs <;> subst h <;>
    obtain ⟨left, o, k', hk'⟩ := hk g hg
  · exact ⟨left, o, k', hk'⟩
  · exact ⟨true, false, k', fun ω => ⟨rfl, rfl, (hk' ω).2.2⟩⟩

lemma h_allSteps {N : ℕ} {l : List (Ω → SLeg m R P)} {B : ℝ}
    (hB : ∀ ω, ∀ g ∈ l, ∀ x, ‖(g ω).h x‖ ≤ B) {s : Ω → SStep m R P} (hs : s ∈ allSteps N l)
    (ω : Ω) : ‖(s ω).h‖ ≤ B := by
  obtain ⟨g, hg, h | ⟨k, h⟩⟩ := mem_allSteps hs <;> subst h
  · exact hB ω g hg 0
  · exact hB ω g hg _

lemma auxValG_toG {L : ℕ} {J : Type*} [Fintype J] [LinearOrder J] (S : ShapeModel m R L)
    (G : Fam J (m * R)) (β : ℝ) (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ) (l : List (SStep m R P)) :
    auxValG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG S G)) =
      auxValG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG (S0 m R) G)) := by
  have h1 : auxProdG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG S G)) =
      auxProdG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG (S0 m R) G)) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [List.map_cons, auxProdG, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  unfold auxValG
  rw [h1]

variable {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ}

/-- **Sizes of numerator and denominator for shapes.** If `q` reproduces the kernels of the joint
    density up to `ε`, the denominator is at least `e^{-β‖h₀‖}/2` and the numerator at most twice
    the denominator, for any steps with amplitudes `|λ_{αr}| ≤ 1`. -/
theorem shapes_sizes (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {β T ε : ℝ} {q : List (ℂ × ℂ)} (hq : IsQuad Γ β T ε q) (hε : 0 < ε)
    (hsm : R ^ 2 * (ε + ε) * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4)
    {μ₀ : Fin m → Fin R → ℂ} (hμ₀ : ∀ α r, ‖μ₀ α r‖ ≤ 1) (hβ : 0 < β) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (l : List (SStep m R P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map (·.t)).sum ≤ T) :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (mix (ruleFam Γ q) μ₀ μ₀) β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValG (mix (ruleFam Γ q) μ₀ μ₀) β h₀ (l.map (SStep.toG (S0 m R) (ruleFam Γ q)))‖ ≤
        2 * ‖auxValF (mix (ruleFam Γ q) μ₀ μ₀) β h₀ ([] : List (FStep m P))‖ := by
  obtain ⟨L, S, hS⟩ := exists_shape (R := R) hi hp (β := β) (T := T) hε
  have hdur : durG (l.map (SStep.toG S (ruleFam Γ q))) = (l.map (·.t)).sum := by
    simp only [durG, dur, List.map_map]; rfl
  have := auxValG_bounds (S.comb μ₀) (mix (ruleFam Γ q) μ₀ μ₀) H hh hβ
    (l.map (SStep.toG S (ruleFam Γ q)))
    (fun s hs => by obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs; exact hl s' hs')
    (hdur.trans_le hT) (by positivity) (shape_GClose S (hq.close hS) hμ₀ l hT) hsm
  rwa [auxValG_toG] at this

/-! ## Proposition 3(b) as a statement about the number of operations -/

section main

variable {Ω : Type u}

/-- **Proposition 3(b) with the number of operations.** Let the joint density `Γ` of the `m R`
    operators `B_{αr}` be sectorial and positive on the real axis. There is `K`, which depends only
    on `Γ`, such that for all `P`, `β`, `T`, `δ` one rule with `M ≤ K log²(W_R/δ)` nodes serves
    all instances: for every family `Ω` of instances with legs `l` on `P + 1` folds whose
    amplitudes `|λ_{αr}(s)| ≤ 1` have Lipschitz constant `ℓ`, total time at most `T`, impurity
    Hamiltonians of norm at most `B`, and `N ≥ K (P + 1) ℓ T²/δ` steps for each leg, one program
    without branches computes the correlators up to `2δ` from the finitely many `inputsS` (the
    amplitudes enter at the `N` grid points of each leg), in at most
    `N_A³ ((J + 1)(P + 1)(1 + B) W_R/δ)^K` operations, `J = |l| (N + 1)` the number of steps,
    `N_A = 4^((P + 1) m R (M + 1))` and `W_R = 4 m R (P + 1)(T + β)`. -/
theorem shapesG_cost (hR : 0 < R) {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (μ₀ : Ω → Fin m → Fin R → ℂ)
          (l : List (Ω → SLeg m R P)) (N : ℕ), 0 ≤ B → 0 ≤ ℓ → AdmissibleS T B ℓ h₀ μ₀ l →
          N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsS Γ q β h₀ μ₀ (allSteps N l)) {z} k ∧
            (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m * R) * (q.length + 1))) ^ 3 *
              ((l.length * (N + 1) + 1) * (P + 1) * (1 + B) *
                (4 * (m * R) * (P + 1) * (T + β) / δ)) ^ K ∧
            ∀ ω, ∃ c, IsShapeCorrG Γ β T (h₀ ω) (μ₀ ω) (l.map (· ω)) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₁, hK₁, hq⟩ := Sectorial.quadrature G
  have hi := sectorial_int G
  have hb := bΓ_nonneg Γ
  set K₀ : ℝ := 36 * K₁ with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m * R) hK₀0
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 211 + 18 * (2 * (4 * R + 1) + 12) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = max (max ⌈K₀⌉₊ ⌈8 * (1 + bΓ Γ)⌉₊) (k₀ + (c' + 2)) :=
    ⟨_, rfl⟩
  have hKK₀ : K₀ ≤ K := (Nat.le_ceil K₀).trans (by
    rw [hKdef]; exact_mod_cast (le_max_left _ _).trans (le_max_left _ _))
  have hKb : 8 * (1 + bΓ Γ) ≤ K := (Nat.le_ceil _).trans (by
    rw [hKdef]; exact_mod_cast (le_max_right _ _).trans (le_max_left _ _))
  have hKk : k₀ + (c' + 2) ≤ K := by rw [hKdef]; exact le_max_right _ _
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0 : (m : ℝ) ≠ 0 := fun h => by
    have := hW; rw [h] at this; norm_num at this
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  set W' : ℝ := 4 * ((m : ℝ) * R) * (P + 1) * (T + β) with hW'def
  have hWW : W' = R * W := by rw [hW'def, hWdef]; ring
  have hW' : 1 ≤ W' := by
    rw [hWW]; exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hR1 hW zero_le_one (by linarith))
  set Y : ℝ := W' / δ with hY
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hLY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  set ε : ℝ := δ / (16 * W' ^ 2) with hε
  obtain ⟨e1, e2, e3⟩ := eps_ok hW' hδ hδ2
  obtain ⟨l1, l2⟩ := log_eps_le hW' hδ hδ2
  obtain ⟨q, a1, a2, a3, a4⟩ := hq ε e1 e2
  have l3 : Real.log (1 / ε) ≤ 6 * Real.log Y := l2
  have l4 : K₁ * Real.log (1 / ε) ≤ K₀ * Real.log Y := by
    calc K₁ * Real.log (1 / ε) ≤ K₁ * (6 * Real.log Y) := mul_le_mul_of_nonneg_left l3 hK₁.le
      _ ≤ 36 * K₁ * Real.log Y := by
        have : 0 ≤ K₁ * Real.log Y := mul_nonneg hK₁.le hLY
        linarith
  have hIQ : IsQuad Γ β T ε q := fun s u hs _ hu huβ => (a4 _ (adm_kernel hu huβ hs)).2
  have hlen : (q.length : ℝ) ≤ K₀ * Real.log Y ^ 2 := by
    refine a1.trans ?_
    calc K₁ * Real.log (1 / ε) ^ 2 ≤ K₁ * (6 * Real.log Y) ^ 2 := by
          have := l1.le
          gcongr
      _ = _ := by rw [hK₀]; ring
  have hnode : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∧ ‖p.1‖ ≤ Real.exp (K₀ * Real.log Y) := fun p hp =>
    ⟨(dom_sub G.zero_mem G.σ_pos G.σ_le (a2 p hp).1).le, (a2 p hp).2.2.trans
      (Real.exp_le_exp.mpr l4)⟩
  have hmass : mass Γ q ≤ K₀ * Real.log Y := a3.trans l4
  refine ⟨q, hlen.trans (by gcongr), fun Ω B ℓ h₀ μ₀ l N hB hℓ Adm hN hNK => ?_⟩
  obtain ⟨hk, H0, H1, H2⟩ := Adm
  set Gq := ruleFam Γ q with hGq
  set st := allSteps N l with hst
  set lG : List (Ω → GStep m 0 P (Lex (Fin q.length × Fin (m * R)))) :=
    st.map fun s ω => (s ω).toG (S0 m R) Gq with hlG
  set Sin := inputsS Γ q β h₀ μ₀ st with hSin
  have hin : ruleIn Ω Γ q β ⊆ Sin := fun x hx => .inr (.inl hx)
  have Kr := known_rule hin
  have hμ0 : ∀ α r, (fun ω => μ₀ ω α r) ∈ Sin := fun α r => .inr (.inr (.inr (.inl ⟨(α, r), rfl⟩)))
  have hμs : ∀ s ∈ st, ∀ α r, (fun ω => (s ω).mu α r) ∈ Sin := fun s hs α r =>
    .inr (.inr (.inr (.inr ⟨s, hs, .inr ⟨α, r, rfl⟩⟩)))
  have hst_in : ∀ s ∈ st, stepIn (fun ω => (s ω).toF) ⊆ Sin := fun s hs x hx =>
    .inr (.inr (.inr (.inr ⟨s, hs, .inl hx⟩)))
  have KG : KnownG Sin (4 * R + 1) β (fun ω => mix Gq (μ₀ ω) (μ₀ ω)) lG :=
    { w := fun i => (mem0 (Kr.w i)).le (by omega)
      a := cost_mix_a Kr.a hμ0
      b := cost_mix_b Kr.b hμ0
      g0 := fun i => (mem0 (Kr.g0 i)).le (by omega)
      g1 := fun i => (mem0 (Kr.g1 i)).le (by omega)
      sw := fun s hs i => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact (mem0 (Kr.w i)).le (by omega)
      sa := fun s hs α i => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact cost_mix_a Kr.a (hμs s' hs') α i
      sb := fun s hs α i => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact cost_mix_b Kr.b (hμs s' hs') α i }
  have hl : ∀ s ∈ lG, stepIn (fun ω => (s ω).toFStep) ⊆ Sin ∧ SameKind fun ω => (s ω).toFStep := by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact ⟨hst_in s' hs', kind_allSteps hk hs'⟩
  -- the steps of one instance
  have hmap : ∀ ω, st.map (· ω) = (l.map (· ω)).flatMap (SLeg.refine N) := allSteps_map N l
  have hmapG : ∀ ω, lG.map (· ω) = (st.map (· ω)).map (SStep.toG (S0 m R) Gq) := fun ω => by
    rw [hlG, List.map_map, List.map_map]; rfl
  have hgood : ∀ ω, ∀ g ∈ l.map (· ω), g.Good ℓ := fun ω g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact (H1 ω g' hg').1
  have hlT : ∀ ω, ((l.map (· ω)).map fun g => g.t).sum ≤ T := fun ω => by
    rw [List.map_map]; exact H2 ω
  have hok : ∀ ω, (∀ s ∈ st.map (· ω), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((st.map (· ω)).map (·.t)).sum ≤ T := fun ω => by
    obtain ⟨r1, r2⟩ := refine_okS hN (l.map (· ω)) (hgood ω)
    rw [hmap]; exact ⟨r1, r2.trans_le (hlT ω)⟩
  -- the norm of the generators
  set θ : Par (m * R) K₀ := ⟨lG.length, P, q.length, β, T, δ, B, hβ, hT, hδ, hδ2,
    by push_cast; linarith, hB, by push_cast; rw [← hW'def]; exact hlen⟩ with hθ
  have hYθ : θ.Y = Y := by
    show 4 * ((m * R : ℕ) : ℝ) * (P + 1) * (T + β) / δ = Y
    push_cast; rfl
  have hga : ∀ j i, ‖Gq.a j i‖ ≤ 1 := fun _ _ => by
    show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  have hgb : ∀ j i, ‖Gq.b j i‖ ≤ K₀ * Real.log Y := fun j i => norm_b_le hmass j i
  have hgw : ∀ i, ‖Gq.w i‖ ≤ Real.exp (K₀ * Real.log Y) := fun i =>
    (hnode _ (node_mem (ofLex i).1)).2
  have hgu : ∀ i, ‖gu β 0 (Gq.w i)‖ ≤ 2 ∧ ‖gu β β (Gq.w i)‖ ≤ 2 := fun i =>
    ⟨norm_gu_le le_rfl hβ.le (hnode _ (node_mem (ofLex i).1)).1,
      norm_gu_le hβ.le le_rfl (hnode _ (node_mem (ofLex i).1)).1⟩
  have hge : ∀ hn : ℝ, ‖(0 : ℝ)‖ ≤ 0 → 2 * (P + 1) * hn +
      (((P + 1) * (2 * (q.length * (m * R))) : ℕ) * Real.exp (K₀ * Real.log Y) +
        ((P + 1) * (4 * m) : ℕ) * ((P + 1) * (2 * (q.length * (m * R))) : ℕ) *
          (R + 2 * (R * (K₀ * Real.log Y)))) = 2 * (P + 1) * hn + (θ.g - 2 * (P + 1) * B) := by
    intro hn _
    rw [Par.g, hYθ]
    push_cast; ring
  have gen0 : ∀ ω, ‖auxGenF (mix Gq (μ₀ ω) (μ₀ ω)) P β false (h₀ ω) fun _ => 1‖ ≤ θ.g := by
    intro ω
    have := norm_auxGenF_le (mix Gq (μ₀ ω) (μ₀ ω)) β false (h₀ ω) (lam := fun _ => 1)
      (fun _ => by simp) (by positivity : (0 : ℝ) ≤ R) (by positivity : 0 ≤ R * (K₀ * Real.log Y))
      hgw (norm_mix_a hga (H0 ω).2.2.2) (norm_mix_b hgb (H0 ω).2.2.2) hgu
      (card_modeG P q.length (m * R)) rfl
    rw [hge _ (by simp)] at this
    have h2 : 2 * ((P : ℝ) + 1) * ‖h₀ ω‖ ≤ 2 * (P + 1) * B :=
      mul_le_mul_of_nonneg_left (H0 ω).2.2.1 (by positivity)
    linarith
  have gen1 : ∀ ω, ∀ s ∈ lG, ‖auxGenG (mix Gq (μ₀ ω) (μ₀ ω)) β P (s ω).h (s ω).lam (s ω).w
      (s ω).cp.a (s ω).cp.b‖ ≤ θ.g ∧ ‖(s ω).A‖ ≤ 1 := by
    intro ω s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    have hmu := (s' ω).mu_le
    have := norm_auxGenG_le (mix Gq (μ₀ ω) (μ₀ ω)) β (s' ω).h (lam := fun _ => 1)
      (fun _ => by simp) (by positivity : (0 : ℝ) ≤ R) (by positivity : 0 ≤ R * (K₀ * Real.log Y))
      hgw (norm_mix_a hga hmu) (norm_mix_b hgb hmu) hgu
      (card_modeG P q.length (m * R)) rfl
    rw [hge _ (by simp)] at this
    have h1 := h_allSteps (fun ω g hg => (H1 ω g hg).2) hs' ω
    have h2 : 2 * ((P : ℝ) + 1) * ‖(s' ω).h‖ ≤ 2 * (P + 1) * B :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine ⟨le_trans this (by linarith), ?_⟩
    have hmem : s' ω ∈ st.map (· ω) := List.mem_map.mpr ⟨s', hs', rfl⟩
    exact ((hok ω).1 _ hmem).2
  have time : ∀ ω, (lG.map fun s => (s ω).t).sum ≤ T := fun ω => by
    have : lG.map (fun s => (s ω).t) = (st.map (· ω)).map (·.t) := by
      rw [hlG, List.map_map, List.map_map]; rfl
    rw [this]; exact (hok ω).2
  -- the sizes of numerator and denominator
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hβ.le hB; linarith)
    linarith
  have hsm : (R : ℝ) ^ 2 * (ε + ε) * W ^ 2 = δ / 8 := by
    rw [hε, hWW]; field_simp; ring
  have sizes : ∀ ω, z₀ ≤ ‖auxValF (mix Gq (μ₀ ω) (μ₀ ω)) β (h₀ ω) ([] : List (FStep m P))‖ ∧
      ‖auxValG (mix Gq (μ₀ ω) (μ₀ ω)) β (h₀ ω) (lG.map fun s => s ω)‖ ≤
        2 * ‖auxValF (mix Gq (μ₀ ω) (μ₀ ω)) β (h₀ ω) ([] : List (FStep m P))‖ := by
    intro ω
    obtain ⟨b1, b2⟩ := shapes_sizes hi hp hIQ e1 (by rw [hsm]; linarith) (H0 ω).2.2.2 hβ
      (H0 ω).1 (H0 ω).2.1 (st.map (· ω)) (hok ω).1 (hok ω).2
    refine ⟨le_trans ?_ b1, by rw [hmapG]; exact b2⟩
    have := mul_le_mul_of_nonneg_left (H0 ω).2.2.1 hβ.le
    gcongr ?_ / 2
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨zc, k, hc, hkle, hval⟩ := cost_auxCorrG KG hβ.le (.inl rfl)
    (fun x hx => .inr (.inr (.inl hx))) hl (θ.g_nonneg hK₀0) hT hz hz1 hδ hδ2 gen0 gen1 time sizes
  refine ⟨zc, k, hc, ?_, fun ω => ?_⟩
  · -- the count
    have hlen' : lG.length = l.length * (N + 1) := by
      rw [hlG, List.length_map, hst, length_allSteps]
    have hX := θ.X_ge
    have hXe : θ.X = (l.length * (N + 1) + 1) * (P + 1) * (1 + B) *
        (4 * (m * R) * (P + 1) * (T + β) / δ) := by
      rw [Par.X, hYθ, hY]
      show ((lG.length : ℕ) + 1 : ℝ) * _ * _ * _ = _
      rw [hlen']; push_cast; rfl
    have p1 : ((4 : ℝ) ^ ((P + 1) * (m + q.length * (m * R)))) ^ 3 ≤
        ((4 : ℝ) ^ ((P + 1) * (m * R) * (q.length + 1))) ^ 3 := by
      have : m ≤ m * R := Nat.le_mul_of_pos_right m hR
      have he : (P + 1) * (m + q.length * (m * R)) ≤ (P + 1) * (m * R) * (q.length + 1) :=
        calc (P + 1) * (m + q.length * (m * R)) ≤ (P + 1) * (m * R + q.length * (m * R)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right this _)
          _ = _ := by ring
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) he) 3
    set G₁ := θ.g * (T + β) with hG₁
    have hG0 : 0 ≤ G₁ := mul_nonneg (θ.g_nonneg hK₀0) (by linarith)
    have hJ0 : (0 : ℝ) ≤ lG.length := Nat.cast_nonneg _
    have hδl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hβB : 0 ≤ β * B := mul_nonneg hβ.le hB
    have hlz : Real.log (1 / z₀) ≤ 1 + β * B := by
      have e : 1 / z₀ = 2 * Real.exp (β * B) := by
        rw [hz₀, neg_mul, Real.exp_neg]; field_simp
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    set J : ℝ := (lG.length : ℝ) with hJ
    set U : ℝ := J + 2 * G₁ + β * B + Real.log (1 / δ) + 12 with hU
    have hFe : θ.F = 216 * (J + 1) + 32 * (J + 2) * (G₁ + 2) * U := rfl
    have hF : (J + 2 : ℝ) * ((c' : ℝ) + 32 * (G₁ + 2) *
        (J + 2 * G₁ + Real.log (1 / z₀) + Real.log (1 / δ) + 12)) ≤
        ((c' : ℝ) + 2) * θ.F := by
      rw [hFe]
      have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
      have hA : 0 ≤ (J + 2) * (G₁ + 2) := by positivity
      have hU1 : 1 ≤ U := by rw [hU]; linarith
      have t1 : 32 * ((J + 2) * (G₁ + 2)) * Real.log (1 / z₀) ≤
          32 * ((J + 2) * (G₁ + 2)) * (1 + β * B) := by gcongr
      have t2 : 32 * ((J + 2) * (G₁ + 2)) ≤ 32 * ((J + 2) * (G₁ + 2)) * U :=
        le_mul_of_one_le_right (by positivity) hU1
      have t3 : (J + 2) * c' ≤ 216 * (J + 1) * c' := by
        have : J + 2 ≤ 216 * (J + 1) := by linarith
        exact mul_le_mul_of_nonneg_right this hc0
      have t4 : 0 ≤ c' * ((J + 2) * (G₁ + 2) * U) := by positivity
      have t5 : 0 ≤ J + 1 := by linarith
      linear_combination t1 + t2 + t3 + 32 * t4 + 432 * t5
    have hF0 : 0 ≤ θ.F := by
      unfold Par.F; have := θ.g_nonneg hK₀0; have := θ.log_δ.1; have := θ.β_pos
      have := θ.T_nonneg; have := θ.B_nonneg; positivity
    have hc2 : ((c' : ℝ) + 2) ≤ θ.X ^ (c' + 2) := by
      have h2 := Nat.lt_two_pow_self (n := c' + 2)
      have : ((c' + 2 : ℕ) : ℝ) < ((2 ^ (c' + 2) : ℕ) : ℝ) := Nat.cast_lt.mpr h2
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_two] at this
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) hX _)
    have hpow : ((c' : ℝ) + 2) * θ.F ≤ θ.X ^ K := by
      calc ((c' : ℝ) + 2) * θ.F ≤ θ.X ^ (c' + 2) * θ.X ^ k₀ := by
            have h0 : (0 : ℝ) ≤ c' + 2 := by have := Nat.cast_nonneg (α := ℝ) c'; linarith
            exact mul_le_mul hc2 (hk₀ θ) hF0 (h0.trans hc2)
        _ = θ.X ^ (k₀ + (c' + 2)) := by rw [← pow_add, add_comm]
        _ ≤ θ.X ^ K := pow_le_pow_right₀ (by linarith) hKk
    rw [← hXe]
    refine hkle.trans ?_
    rw [← hc']
    have h0 : (0 : ℝ) ≤ c' + 2 := by have := Nat.cast_nonneg (α := ℝ) c'; linarith
    calc _ ≤ ((4 : ℝ) ^ ((P + 1) * (m + q.length * (m * R)))) ^ 3 * (((c' : ℝ) + 2) * θ.F) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ ≤ ((4 : ℝ) ^ ((P + 1) * (m * R) * (q.length + 1))) ^ 3 * (((c' : ℝ) + 2) * θ.F) :=
          mul_le_mul_of_nonneg_right p1 (mul_nonneg h0 hF0)
      _ ≤ _ := by gcongr
  · -- the error
    have hμ := (H0 ω).2.2.2
    obtain ⟨c, hcorr⟩ := exists_corrSG hi hp hμ hβ hT (H0 ω).1 (H0 ω).2.1 hℓ (hgood ω) (hlT ω)
    obtain ⟨-, a5⟩ := shapesG_quad (P := P) hi hp hμ hβ hT hIQ e1.le
      (by rw [show 4 * ((R : ℝ) ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) = δ / 4 by
        rw [hε, hW'def]; field_simp [hm0]; ring]; linarith) (H0 ω).1 (H0 ω).2.1 hℓ (hgood ω)
      (hlT ω) hcorr
    refine ⟨c, hcorr, ?_⟩
    have a6 := a5 N hN
    rw [show 4 * ((R : ℝ) ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) = δ / 4 by
      rw [hε, hW'def]; field_simp [hm0]; ring] at a6
    have hN0 : (0 : ℝ) < N := by positivity
    have a7 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ / 2 := by
      rw [div_le_iff₀ hδ] at hNK
      rw [mul_div_assoc', div_le_iff₀ hN0]
      have h5 : 8 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2) ≤ K * ((P + 1) * ℓ * T ^ 2) := by
        gcongr
      linarith
    have e : auxCorrG (mix Gq (μ₀ ω) (μ₀ ω)) β (h₀ ω) (lG.map fun s => s ω) =
        auxSh Gq β (h₀ ω) (μ₀ ω) ((l.map (· ω)).flatMap (SLeg.refine N)) := by
      rw [auxSh, ← hmap, ← hmapG]
    have a8 := hval ω
    rw [e] at a8
    calc ‖zc ω - c‖ = ‖(zc ω - auxSh Gq β (h₀ ω) (μ₀ ω) ((l.map (· ω)).flatMap (SLeg.refine N))) +
          (auxSh Gq β (h₀ ω) (μ₀ ω) ((l.map (· ω)).flatMap (SLeg.refine N)) - c)‖ := by
          congr 1; ring
      _ ≤ δ + (δ / 4 + δ / 2) := norm_add_le_of_le a8 (a6.trans (by linarith))
      _ ≤ 2 * δ := by linarith

/-- **Proposition 3(b), the number of operations as in the paper.** With `K` depending only on
    `Γ`, one program without branches computes the correlators up to `2δ` in at most
    `exp(K (P + 1) m R log²(W_R/δ)) ((J + 1)(1 + B))^K` operations, `J = |l| (N + 1)` steps and
    `W_R = 4 m R (P + 1)(T + β)`, from `K log²(W_R/δ)` nodes and the amplitudes on the grid. -/
theorem shapesG_cost_exp (hR : 0 < R) {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (μ₀ : Ω → Fin m → Fin R → ℂ)
          (l : List (Ω → SLeg m R P)) (N : ℕ), 0 ≤ B → 0 ≤ ℓ → AdmissibleS T B ℓ h₀ μ₀ l →
          N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsS Γ q β h₀ μ₀ (allSteps N l)) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * ((P + 1) * (m * R)) *
              Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2) *
                ((l.length * (N + 1) + 1) * (1 + B)) ^ K ∧
            ∀ ω, ∃ c, IsShapeCorrG Γ β T (h₀ ω) (μ₀ ω) (l.map (· ω)) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K, h⟩ := shapesG_cost.{u} hR G hp
  set E := 6 * (m * R) * (K + 4) + 6 * K with hE
  refine ⟨E + (12 * K + 24), fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hW; norm_num at hW
    · exact h0
  have hmR : 1 ≤ m * R := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hY : 2 ≤ 4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ := by
    rw [le_div_iff₀ hδ]
    have : (4 : ℝ) * m * (P + 1) * (T + β) ≤ 4 * (m * R) * (P + 1) * (T + β) := by
      have : (0 : ℝ) ≤ 4 * m * (P + 1) * (T + β) := by linarith
      nlinarith
    linarith
  have hL := Real.log_nonneg (show (1 : ℝ) ≤ 4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ by
    linarith)
  refine ⟨q, q1.trans (by gcongr; omega), fun Ω B ℓ h₀ μ₀ l N hB hℓ H hN hNK => ?_⟩
  have hNK' : K * (P + 1) * ℓ * T ^ 2 / δ ≤ N := by
    refine le_trans ?_ hNK
    gcongr
    omega
  obtain ⟨z, k, k1, k2, k3⟩ := q2 Ω B ℓ h₀ μ₀ l N hB hℓ H hN hNK'
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  have hq1 : (q.length : ℝ) ≤ K * Real.log (4 * ((m * R : ℕ) : ℝ) * (P + 1) * (T + β) / δ) ^ 2 :=
    by push_cast; exact q1
  have c1 := cost_exp (m := m * R) (J := l.length * (N + 1)) (P := P) hB
    (by push_cast; exact hY) hq1
  have e1 : ((l.length * (N + 1) : ℕ) : ℝ) + 1 = l.length * (N + 1) + 1 := by push_cast; ring
  have e2 : (4 * ((m * R : ℕ) : ℝ) * (P + 1) * (T + β) / δ) =
      4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ := by push_cast; ring
  rw [e1, e2] at c1
  refine c1.trans ?_
  have hb1 : (1 : ℝ) ≤ (l.length * (N + 1) + 1) * (1 + B) := by
    have : (0 : ℝ) ≤ l.length * (N + 1) := by positivity
    nlinarith
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
    (by positivity)
  have hmR' : (1 : ℝ) ≤ (m : ℝ) * R := by exact_mod_cast hmR
  have hE' : (E : ℝ) ≤ (12 * K + 24) * ((m : ℝ) * R) := by
    rw [hE]; push_cast; nlinarith
  have key : (E : ℝ) ≤ ((E + (12 * K + 24) : ℕ) : ℝ) * ((m : ℝ) * R) := by
    push_cast
    have : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    nlinarith
  have hPL : (0 : ℝ) ≤ (P + 1) * Real.log (4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ) ^ 2 := by
    positivity
  calc (E : ℝ) * (P + 1) * Real.log (4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ) ^ 2 =
        E * ((P + 1) * Real.log (4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ) ^ 2) := by ring
    _ ≤ ((E + (12 * K + 24) : ℕ) : ℝ) * ((m : ℝ) * R) *
        ((P + 1) * Real.log (4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ) ^ 2) :=
        mul_le_mul_of_nonneg_right key hPL
    _ = _ := by ring

end main

end ImpurityComplexity.Shapes
