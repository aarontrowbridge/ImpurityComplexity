import ImpurityComplexity.TheoremOneCost
import ImpurityComplexity.FoldsDrive

/-!
# The number of operations in Theorem 1 for Lipschitz drives

`famRefine N g` replaces a family of driven legs by `N` families of constant steps and the
operator. On step `k` the Hamiltonian and the couplings are the values of the drive at `k t/N`, and
these samples are the input numbers of the program (`inputs_sub`). `stepped_sub_le`: the stepped
correlator differs from the driven one by at most `4 (P + 1) ℓ (1 + b) T²/N`.
`theorem_one_cost_smooth`: one program computes the driven correlators up to `3δ` with the count of
`theorem_one_cost` for `n (N + 1)` steps, `N ≥ K (P + 1) ℓ T²/δ`. `theorem_one_cost_smooth_exp`
bounds it by `exp(K (P + 1) log²(W/δ)) ((n + 1)(1 + B)(1 + ℓ))^K`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Arith Set
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-! ## Constant steps for a family of legs -/

section family

variable {m P : ℕ} {Ω : Type*}

/-- Step `k` of `N` of a family of legs: the drive at `k t/N` for the time `t/N`. -/
noncomputable def famStep (g : Ω → FLeg m P) (N k : ℕ) : Ω → FStep m P := fun ω =>
  ⟨⟨(g ω).h (k * ((g ω).t / N)), (g ω).lam (k * ((g ω).t / N)), (g ω).t / N, 1, true, false,
    (g ω).h_even _, (g ω).lam_le _, div_nonneg (g ω).t_nonneg N.cast_nonneg, by simp [sg]⟩,
    (g ω).fold⟩

/-- The operator at the end of a family of legs. -/
def famLast (g : Ω → FLeg m P) : Ω → FStep m P := fun ω => ⟨(g ω).toLeg.last, (g ω).fold⟩

/-- The first `k` constant steps, latest first. -/
noncomputable def famSteps (g : Ω → FLeg m P) (N : ℕ) : ℕ → List (Ω → FStep m P)
  | 0 => []
  | k + 1 => famStep g N k :: famSteps g N k

/-- `N` constant steps, then the operator. -/
noncomputable def famRefine (N : ℕ) (g : Ω → FLeg m P) : List (Ω → FStep m P) :=
  famLast g :: famSteps g N N

lemma famSteps_map (g : Ω → FLeg m P) (N : ℕ) (ω : Ω) : ∀ k : ℕ,
    (famSteps g N k).map (fun s => s ω) = ((g ω).toLeg.steps ((g ω).t / N)
      (div_nonneg (g ω).t_nonneg N.cast_nonneg) k).map fun s => ⟨s, (g ω).fold⟩
  | 0 => rfl
  | k + 1 => by
    rw [famSteps, List.map_cons, famSteps_map g N ω k, Leg.steps, List.map_cons]
    rfl

/-- The steps of the family are the steps of `FLeg.refine` for each instance. -/
lemma famRefine_map (N : ℕ) (g : Ω → FLeg m P) (ω : Ω) :
    (famRefine N g).map (fun s => s ω) = (g ω).refine N := by
  rw [famRefine, List.map_cons, famSteps_map, FLeg.refine, Leg.refine, List.map_cons]
  rfl

lemma famRefine_flatMap (N : ℕ) (l : List (Ω → FLeg m P)) (ω : Ω) :
    (l.flatMap (famRefine N)).map (fun s => s ω) =
      (l.map fun g => g ω).flatMap (FLeg.refine N) := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.flatMap_cons, List.map_append, ih, famRefine_map]; rfl

lemma length_famSteps (g : Ω → FLeg m P) (N : ℕ) : ∀ k, (famSteps g N k).length = k
  | 0 => rfl
  | k + 1 => by rw [famSteps, List.length_cons, length_famSteps g N k]

lemma length_famRefine_flatMap (N : ℕ) (l : List (Ω → FLeg m P)) :
    (l.flatMap (famRefine N)).length = l.length * (N + 1) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.flatMap_cons, List.length_append, ih, famRefine, List.length_cons, length_famSteps,
      List.length_cons]
    ring

lemma mem_famSteps {g : Ω → FLeg m P} {N : ℕ} {s : Ω → FStep m P} : ∀ {k : ℕ},
    s ∈ famSteps g N k → ∃ j < k, s = famStep g N j
  | 0, h => absurd h List.not_mem_nil
  | k + 1, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, k.lt_succ_self, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_famSteps h
      exact ⟨j, hj.trans k.lt_succ_self, rfl⟩

end family

/-! ## The input numbers -/

section inputs

variable {m P : ℕ} {Ω : Type*}

/-- The samples of the drives for `N` steps: the step `t/N`, the entries of the operators, the
    entries of `h` and the couplings at the points `k t/N`, `k < N`, and the constants `0`, `1`. -/
def driveSamples (l : List (Ω → FLeg m P)) (N : ℕ) : Set (Ω → ℂ) :=
  {fun _ => 0, fun _ => 1} ∪ {f | ∃ g ∈ l, f = (fun ω => (((g ω).t / N : ℝ) : ℂ)) ∨
    f ∈ mEnt (fun ω => (g ω).A) ∨ ∃ k < N, f ∈ mEnt (fun ω => (g ω).h (k * ((g ω).t / N))) ∨
      ∃ α, f = fun ω => (g ω).lam (k * ((g ω).t / N)) α}

/-- The input numbers for driven legs: `β`, the data of the bath at the nodes, the entries of `h₀`
    and the samples of the drives. -/
def smoothInputs (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) (h₀ : Ω → IOp m)
    (l : List (Ω → FLeg m P)) (N : ℕ) : Set (Ω → ℂ) :=
  {fun _ => (β : ℂ)} ∪ (ruleIn Ω Γ q β ∪ (mEnt h₀ ∪ driveSamples l N))

/-- **The program for the constant steps reads only the samples of the drives.** -/
lemma inputs_sub (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) (h₀ : Ω → IOp m)
    (l : List (Ω → FLeg m P)) {N : ℕ} (hN : N ≠ 0) :
    inputs Γ q β h₀ (l.flatMap (famRefine N)) ⊆ smoothInputs Γ q β h₀ l N := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  rintro f (h | h | h | ⟨s, hs, hf⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  refine .inr (.inr (.inr ?_))
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
  rcases List.mem_cons.mp hs with rfl | hs
  · rcases hf with hf | ⟨⟨i, j⟩, rfl⟩ | hf | ⟨α, rfl⟩
    · refine .inl (.inl ?_)
      rw [Set.mem_singleton_iff.mp hf]
      funext ω
      simp [famLast, Leg.last]
    · refine .inr ⟨g, hg, .inr (.inr ⟨0, hN0, .inl ⟨(i, j), ?_⟩⟩)⟩
      funext ω
      simp [famLast, Leg.last]
    · exact .inr ⟨g, hg, .inr (.inl hf)⟩
    · refine .inr ⟨g, hg, .inr (.inr ⟨0, hN0, .inr ⟨α, ?_⟩⟩)⟩
      funext ω
      simp [famLast, Leg.last]
  · obtain ⟨k, hk, rfl⟩ := mem_famSteps hs
    rcases hf with hf | hf | ⟨⟨i, j⟩, rfl⟩ | ⟨α, rfl⟩
    · exact .inr ⟨g, hg, .inl (Set.mem_singleton_iff.mp hf)⟩
    · exact .inr ⟨g, hg, .inr (.inr ⟨k, hk, .inl hf⟩)⟩
    · refine .inl ?_
      show (fun _ => (1 : IOp m) i j) ∈ _
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    · exact .inr ⟨g, hg, .inr (.inr ⟨k, hk, .inr ⟨α, rfl⟩⟩)⟩

end inputs

/-! ## The hypotheses of `theorem_one_cost` -/

section admissible

variable {m P : ℕ} {Ω : Type*}

/-- What is asked of a family of driven legs: side, parity and fold of the operators do not depend
    on the instance, `h₀` and the drives `h(s)` have norm at most `B`, the drives are Lipschitz with
    constant `ℓ` and the operators have norm at most one (`Leg.Good`), and the total time is at most
    `T`. -/
structure DriveAdmissible (T B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) : Prop where
  kind : ∀ g ∈ l, ∃ (left o : Bool) (k : Fin (P + 1)), ∀ ω,
    (g ω).left = left ∧ (g ω).o = o ∧ (g ω).fold = k
  prep : ∀ ω, pp m * h₀ ω = h₀ ω * pp m ∧ (h₀ ω).IsHermitian ∧ ‖h₀ ω‖ ≤ B
  leg : ∀ ω, ∀ g ∈ l, (g ω).toLeg.Good ℓ ∧ ∀ s ∈ Icc 0 (g ω).t, ‖(g ω).h s‖ ≤ B
  time : ∀ ω, (l.map fun g => (g ω).t).sum ≤ T

lemma grid_mem_Icc {t : ℝ} (ht : 0 ≤ t) {N k : ℕ} (hk : k < N) : (k : ℝ) * (t / N) ∈ Icc 0 t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.le
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hN]
  nlinarith

variable {T B ℓ : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)}

lemma DriveAdmissible.good (H : DriveAdmissible T B ℓ h₀ l) (ω : Ω) :
    ∀ g ∈ l.map (fun g => g ω), g.toLeg.Good ℓ := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact (H.leg ω g' hg').1

lemma DriveAdmissible.time' (H : DriveAdmissible T B ℓ h₀ l) (ω : Ω) :
    ((l.map fun g => g ω).map fun g => g.t).sum ≤ T := by
  rw [List.map_map]; exact H.time ω

/-- **The constant steps satisfy the hypotheses of `theorem_one_cost`.** -/
lemma DriveAdmissible.refine (H : DriveAdmissible T B ℓ h₀ l) {N : ℕ} (hN : N ≠ 0) :
    Admissible T B h₀ (l.flatMap (famRefine N)) where
  kind := by
    intro s hs
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨left, o, k, hk⟩ := H.kind g hg
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨left, o, k, hk⟩
    · obtain ⟨j, -, rfl⟩ := mem_famSteps hs
      exact ⟨true, false, k, fun ω => ⟨rfl, rfl, (hk ω).2.2⟩⟩
  prep := H.prep
  step := by
    intro ω s hs
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨h1, h2, -⟩, h4⟩ := H.leg ω g hg
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨h1 0, h4 0 ⟨le_rfl, (g ω).t_nonneg⟩, h2⟩
    · obtain ⟨j, hj, rfl⟩ := mem_famSteps hs
      exact ⟨h1 _, h4 _ (grid_mem_Icc (g ω).t_nonneg hj), norm_one_matrix_le⟩
  time := by
    intro ω
    have e : (l.flatMap (famRefine N)).map (fun s => (s ω).t) =
        ((l.map fun g => g ω).flatMap (FLeg.refine N)).map fun s => s.t := by
      rw [← famRefine_flatMap, List.map_map]; rfl
    rw [e, (refine_okF hN _ (H.good ω)).2]
    exact H.time' ω

end admissible

/-! ## Error of the constant steps -/

section error

variable {m P : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {β T ℓ : ℝ}

/-- **The stepped correlator is close to the driven one**, both for the continuous bath. -/
lemma stepped_sub_le (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 ≤ β) (hT : 0 ≤ T) {h₀ : IOp m} (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ)
    {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : (l.map fun g => g.t).sum ≤ T)
    {N : ℕ} (hN : N ≠ 0) {c c' : ℂ} (hc : IsCorrF Γ β T h₀ (l.flatMap (FLeg.refine N)) c)
    (hc' : IsDrivenCorrF Γ β T h₀ l c') :
    ‖c - c'‖ ≤ 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  obtain ⟨e, he, h⟩ := hc (κ / 2) (by positivity)
  obtain ⟨e', he', h'⟩ := hc' (κ / 2) (by positivity)
  obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min he (lt_min he' one_pos))
  obtain ⟨U, hU⟩ := exists_props D hℓ hl
  have a1 := h L D (hD.mono (min_le_left _ _))
  have a2 := h' L D (hD.mono ((min_le_right _ _).trans (min_le_left _ _))) U hU
  have a3 := corrD_sub_le D hβ hℓ (v_le_bΓ hi hβ hT hD ((min_le_right _ _).trans
    (min_le_right _ _))) hN hh hl hlT hU
  rw [norm_sub_rev] at a1 a3
  have t1 := norm_sub_le_norm_sub_add_norm_sub c (corrF D β h₀ (l.flatMap (FLeg.refine N))) c'
  have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF D β h₀ (l.flatMap (FLeg.refine N)))
    (corrD D β h₀ l U) c'
  linarith

end error

/-! ## Theorem 1 with the number of operations, Lipschitz drives -/

section main

variable {m : ℕ}

/-- From a count for constant steps to a count for Lipschitz drives with `N` steps for each leg. -/
lemma smooth_of_steps {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {P : ℕ} {β T δ : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ)
    {q : List (ℂ × ℂ)} {Φ : ℕ → ℝ → ℝ}
    (h : ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
      Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
        (k : ℝ) ≤ Φ l.length B ∧
        ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ)
    {Ω : Type u} {B ℓ : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)} {N : ℕ} (hB : 0 ≤ B)
    (hℓ : 0 ≤ ℓ) (H : DriveAdmissible T B ℓ h₀ l) (hN : N ≠ 0)
    (hNK : 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ ≤ N) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (smoothInputs Γ q β h₀ l N) {z} k ∧
      (k : ℝ) ≤ Φ (l.length * (N + 1)) B ∧
      ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨z, k, k1, k2, k3⟩ := h Ω B h₀ (l.flatMap (famRefine N)) hB (H.refine hN)
  rw [length_famRefine_flatMap] at k2
  refine ⟨z, k, k1.mono (inputs_sub Γ q β h₀ l hN) subset_rfl le_rfl, k2, fun ω => ?_⟩
  obtain ⟨c, hc, hz⟩ := k3 ω
  rw [famRefine_flatMap] at hc
  obtain ⟨c', hc'⟩ := exists_corrD hi hp hβ hT (H.prep ω).1 (H.prep ω).2.1 hℓ (H.good ω)
    (H.time' ω)
  have e := stepped_sub_le hi hp hβ.le hT (H.prep ω).2.1 hℓ (H.good ω) (H.time' ω) hN hc hc'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have e2 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    linarith
  refine ⟨c', hc', ?_⟩
  calc ‖z ω - c'‖ ≤ ‖z ω - c‖ + ‖c - c'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * δ + δ := add_le_add hz (e.trans e2)
    _ = 3 * δ := by ring

/-- **Theorem 1 as a statement about cost, Lipschitz drives.** Let the spectral density `Γ` be
    sectorial and positive on the real axis. There is a constant `K`, which depends only on `Γ`,
    such that for all `P`, `β`, `T` and `δ` one rule with `M ≤ K log²(W/δ)` nodes serves all
    drives, `W = 4m(P + 1)(T + β) ≥ 1`: for every family `Ω` of instances with `n` driven legs on
    `P + 1` folds that satisfy `DriveAdmissible` (Lipschitz constant `ℓ`, norms at most `B`, total
    time at most `T`) and every `N ≥ K (P + 1) ℓ T²/δ`, one program without branches computes the
    driven correlators of the continuous bath up to `3δ` from the `smoothInputs`, which contain the
    drives only through their values at `k t/N`, `k < N`, in at most
    `d³ ((n (N + 1) + 1)(P + 1)(1 + B) W/δ)^K` operations, `d = 4^((P + 1) m (M + 1))`. -/
theorem theorem_one_cost_smooth {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ), 0 ≤ B →
          0 ≤ ℓ → DriveAdmissible T B ℓ h₀ l → N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (smoothInputs Γ q β h₀ l N) {z} k ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length * (N + 1) + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost.{u} G hp
  have hb := bΓ_nonneg Γ
  set K := max K₁ ⌈4 * (1 + bΓ Γ)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKb : 4 * (1 + bΓ Γ) ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  refine ⟨q, q1.trans (by gcongr), fun Ω B ℓ h₀ l N hB hℓ H hN hNK => ?_⟩
  have hNK' : 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ ≤ N := by
    refine le_trans ?_ hNK
    have : 0 ≤ (P + 1) * ℓ * T ^ 2 / δ := div_nonneg (by positivity) hδ.le
    calc 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ = 4 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2 / δ) := by
          ring
      _ ≤ K * ((P + 1) * ℓ * T ^ 2 / δ) := mul_le_mul_of_nonneg_right hKb this
      _ = _ := by ring
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_of_steps (sectorial_int G) hp hβ hT hδ
    (Φ := fun J B => (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
      ((J + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K₁) q2 hB hℓ H hN hNK'
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  push_cast
  have hY : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h1 : (1 : ℝ) ≤ (l.length * (N + 1) + 1) * (P + 1) * (1 + B) *
      (4 * m * (P + 1) * (T + β) / δ) := by
    have a : (1 : ℝ) ≤ l.length * (N + 1) + 1 := by
      have : (0 : ℝ) ≤ l.length * (N + 1) := by positivity
      linarith
    have b : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
    have c : (1 : ℝ) ≤ 1 + B := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) (by positivity)

/-- With `N = ⌈c (P + 1) ℓ T²/δ⌉₊ + 1` steps for each of `n` legs, `n (N + 1) + 1` is at most
    `(c + 3) (W/δ)² (n + 1)(1 + ℓ)`. -/
lemma smooth_steps_le {P n : ℕ} {β T δ ℓ c : ℝ} (hW : 1 ≤ 4 * m * (P + 1) * (T + β))
    (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) :
    ((n * (⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 + 1) : ℕ) : ℝ) + 1 ≤
      (c + 3) * (4 * m * (P + 1) * (T + β) / δ) ^ 2 * ((n + 1) * (1 + ℓ)) := by
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set x := c * (P + 1) * ℓ * T ^ 2 / δ with hx
  have hm : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hW; norm_num at hW
    · exact_mod_cast h
  have hP : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have hY1 : 1 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have h1 : (P + 1) * T / δ ≤ Y := by
    rw [hY]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    have : 0 ≤ (P + 1) * (T + β) := by positivity
    calc (P + 1) * T ≤ 1 * ((P + 1) * (T + β)) := by nlinarith
      _ ≤ (4 * m) * ((P + 1) * (T + β)) := by gcongr; linarith
      _ = _ := by ring
  have h2 : (P + 1) * T ^ 2 / δ ≤ Y ^ 2 := by
    have hPδ : 1 ≤ (P + 1) / δ := by rw [le_div_iff₀ hδ]; linarith
    calc (P + 1) * T ^ 2 / δ = (P + 1) * T ^ 2 / δ * 1 := by ring
      _ ≤ (P + 1) * T ^ 2 / δ * ((P + 1) / δ) := by gcongr
      _ = ((P + 1) * T / δ) ^ 2 := by ring
      _ ≤ Y ^ 2 := by gcongr
  have hx0 : 0 ≤ x := by positivity
  have h3 : x ≤ c * ℓ * Y ^ 2 := by
    calc x = c * ℓ * ((P + 1) * T ^ 2 / δ) := by ring
      _ ≤ _ := by gcongr
  have hN : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith
  have h4 : (⌈x⌉₊ : ℝ) + 1 + 1 ≤ (c + 3) * Y ^ 2 * (1 + ℓ) := by nlinarith
  push_cast
  have h5 : (0 : ℝ) ≤ ⌈x⌉₊ := Nat.cast_nonneg _
  calc (n : ℝ) * (⌈x⌉₊ + 1 + 1) + 1 ≤ (n + 1) * (⌈x⌉₊ + 1 + 1) := by nlinarith
    _ ≤ (n + 1) * ((c + 3) * Y ^ 2 * (1 + ℓ)) := by gcongr
    _ = _ := by ring

/-- `(c + 3) Y²` as an exponential of `log² Y`. -/
lemma smooth_sq_le_exp {c Y : ℝ} (hc : 0 ≤ c) (hY : 2 ≤ Y) :
    (c + 3) * Y ^ 2 ≤ Real.exp ((4 * c + 12) * Real.log Y ^ 2) := by
  set L := Real.log Y with hL
  have hL2 : 1 / 2 ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
    have := Real.log_le_log two_pos hY
    norm_num at *; linarith
  have a1 : Real.log (c + 3) ≤ c + 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < c + 3 by linarith); linarith
  have a2 : 1 ≤ 4 * L ^ 2 := by nlinarith
  have e : (c + 3) * Y ^ 2 = Real.exp (Real.log (c + 3) + 2 * L) := by
    rw [Real.exp_add, Real.exp_log (by linarith), hL, ← Real.log_rpow (by linarith),
      Real.exp_log (by positivity)]
    norm_cast
  rw [e]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- **Theorem 1 as a statement about cost, Lipschitz drives, exponential form.** As
    `theorem_one_cost_smooth`, with `N = ⌈4 (1 + b) (P + 1) ℓ T²/δ⌉₊ + 1` constant steps for each of
    the `n` legs, where `b = bΓ Γ` depends only on `Γ`. One program without branches computes the
    driven correlators up to `3δ` from the values of the drives at the points `k t/N` in at most
    `exp(K (P + 1) log²(W/δ)) ((n + 1)(1 + B)(1 + ℓ))^K` operations, `W = 4m(P + 1)(T + β) ≥ 1`. -/
theorem theorem_one_cost_smooth_exp {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs Γ q β h₀ l
              (⌈4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K₁, h⟩ := theorem_one_cost_exp.{u} G hp
  have hb := bΓ_nonneg Γ
  set c := 4 * (1 + bΓ Γ) with hc
  have hc0 : 0 ≤ c := by positivity
  set K := max K₁ ⌈K₁ * (4 * c + 13)⌉₊ with hK
  have hK₁ : (K₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
  have hKc : K₁ * (4 * c + 13) ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  refine ⟨q, q1.trans (by gcongr), fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  set N := ⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 with hN
  obtain ⟨z, k, k1, k2, k3⟩ := smooth_of_steps (sectorial_int G) hp hβ hT hδ
    (Φ := fun J B => Real.exp (K₁ * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
      ((J + 1) * (1 + B)) ^ K₁) q2 hB hℓ H (N := N) (by rw [hN]; omega)
    ((Nat.le_ceil _).trans (by rw [hN]; push_cast; linarith))
  refine ⟨z, k, k1, k2.trans ?_, k3⟩
  set Y := 4 * m * (P + 1) * (T + β) / δ with hY
  set L := Real.log Y with hL
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ P := P.cast_nonneg
  set X := ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) with hX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have a : (1 : ℝ) ≤ l.length + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ X := by rw [hX]; gcongr <;> linarith
  have s1 := smooth_steps_le (n := l.length) hW hβ hT hδ hδ1 hℓ hc0
  have s2 : (((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B) ≤ ((c + 3) * Y ^ 2) * X := by
    calc _ ≤ (c + 3) * Y ^ 2 * ((l.length + 1) * (1 + ℓ)) * (1 + B) := by
          gcongr
      _ = _ := by rw [hX]; ring
  have s3 := smooth_sq_le_exp hc0 hY2
  have s4 : ((((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B)) ^ K₁ ≤
      Real.exp (K₁ * (4 * c + 12) * (P + 1) * L ^ 2) * X ^ K := by
    calc _ ≤ (((c + 3) * Y ^ 2) * X) ^ K₁ := by gcongr
      _ = ((c + 3) * Y ^ 2) ^ K₁ * X ^ K₁ := mul_pow _ _ _
      _ ≤ Real.exp ((4 * c + 12) * L ^ 2) ^ K₁ * X ^ K := by
          gcongr
          exact le_max_left _ _
      _ = Real.exp (K₁ * ((4 * c + 12) * L ^ 2)) * X ^ K := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
          have : 0 ≤ K₁ * ((4 * c + 12) * L ^ 2) * P := by positivity
          nlinarith
  calc Real.exp (K₁ * (P + 1) * L ^ 2) * ((((l.length * (N + 1) : ℕ) : ℝ) + 1) * (1 + B)) ^ K₁
      ≤ Real.exp (K₁ * (P + 1) * L ^ 2) * (Real.exp (K₁ * (4 * c + 12) * (P + 1) * L ^ 2) *
          X ^ K) := by gcongr
    _ = Real.exp (K₁ * (4 * c + 13) * (P + 1) * L ^ 2) * X ^ K := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (K * (P + 1) * L ^ 2) * X ^ K := by gcongr

end main

end ImpurityComplexity.Folds
