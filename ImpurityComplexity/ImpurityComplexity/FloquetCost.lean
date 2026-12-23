import ImpurityComplexity.DrivenCost
import ImpurityComplexity.FloquetRule

/-!
# The number of operations in Proposition 3(c)

The auxiliary modes sit at the complex momenta `k_i` of `Floquet.quadrature`, with frequency
`ε_{k_i}(0)` and coupling `w_i Γ(k_i)`; on each step their frequencies are the numbers
`ε_{k_i}(s)` at the left end `s` of the step, which are inputs of the program. The bath couplings
stay those of `s = 0`. `floq_cost`: one program computes, up to `δ + 4 η W²`, the correlator of
every discrete bath whose driven kernels on the steps agree with those of the modes up to `η`, in
`N³` times a polynomial operations, `N = 4^{(P + 1)(m + |q| m)}`; `floquet_cost` takes the
nodes from `Floquet.quadrature`, so `|q| ≤ K (1 + D) log² (1/ε)`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m P : ℕ}

/-! ## Modes at complex momenta -/

/-- The auxiliary modes of a rule for a band: `m` modes at each momentum `k_i`, frequency
    `ε₀(k_i)`, couplings `w_i Γ(k_i)`. -/
noncomputable def floqFam (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε₀ : ℂ → ℂ) (q : List (ℂ × ℂ)) :
    Fam (Lex (Fin q.length × Fin m)) m where
  w k := ε₀ (q.get (ofLex k).1).1
  a α k := if α = (ofLex k).2 then 1 else 0
  b α k := (q.get (ofLex k).1).2 * Γ (q.get (ofLex k).1).1 (ofLex k).2 α

/-- The driven kernels of the modes are the rule applied to the driven integrand: at the phases
    `φ(k_i)` the kernel is `∑_i w_i g_u(ε₀(k_i)) e^{-i φ(k_i)} Γ(k_i)`. -/
lemma floqFam_KD (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε₀ : ℂ → ℂ) (q : List (ℂ × ℂ)) (β u : ℝ)
    (φ : ℂ → ℂ) (α α' : Fin m) :
    (floqFam Γ ε₀ q).KD β α α' (fun k => φ (q.get (ofLex k).1).1) u =
      ruleSum q (fun z => (gu β u (ε₀ z) * Complex.exp (-Complex.I * φ z)) • Γ z) α α' := by
  have h1 : (floqFam Γ ε₀ q).KD β α α' (fun k => φ (q.get (ofLex k).1).1) u =
      ∑ p : Fin q.length × Fin m, (if α = p.2 then 1 else 0) * ((q.get p.1).2 *
        Γ (q.get p.1).1 p.2 α') * (gu β u (ε₀ (q.get p.1).1) *
          Complex.exp (-Complex.I * φ (q.get p.1).1)) := rfl
  have h2 : q = List.ofFn q.get := (List.ofFn_get q).symm
  have h3 : ruleSum q (fun z => (gu β u (ε₀ z) * Complex.exp (-Complex.I * φ z)) • Γ z) =
      ∑ i, (q.get i).2 • ((gu β u (ε₀ (q.get i).1) * Complex.exp (-Complex.I * φ (q.get i).1)) •
        Γ (q.get i).1) := by
    conv_lhs => rw [h2]
    exact ruleSum_ofFn _ _
  rw [h1, Fintype.sum_prod_type, h3, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ.symm]) (by simp)]
  simp only [ite_true, one_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Frequencies frozen at the left end of each step -/

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Duration of the steps `l`, the left end of the step before them. -/
def tdur (l : List (FStep m P)) : ℝ := (l.map (·.t)).sum

/-- The steps with the auxiliary frequencies `wf s` at the left end `s` of each step and the
    couplings of `G'`, without bath. -/
def frz (G' : Fam J m) (wf : ℝ → J → ℂ) : List (FStep m P) → List (GStep m 0 P J)
  | [] => []
  | s :: r => ⟨s, fun _ => 0, wf (tdur r), ⟨fun _ p => p.elim0, G'.a, G'.b⟩⟩ :: frz G' wf r

/-- The same steps for the discrete bath `D` whose levels at time `s` are `E s`. -/
def frzD {L : ℕ} (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ) (E : ℝ → Fin L → ℝ) :
    List (FStep m P) → List (GStep m L P J)
  | [] => []
  | s :: r => ⟨s, E (tdur r), wf (tdur r), base D G'⟩ :: frzD D G' wf E r

lemma auxCorrG_frzD {L : ℕ} (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ)
    (E : ℝ → Fin L → ℝ) (β : ℝ) (h₀ : IOp m) (l : List (FStep m P)) :
    auxCorrG G' β h₀ (frzD D G' wf E l) = auxCorrG G' β h₀ (frz G' wf l) ∧
      auxValG G' β h₀ (frzD D G' wf E l) = auxValG G' β h₀ (frz G' wf l) := by
  have h1 : auxProdG G' β h₀ (frzD D G' wf E l) = auxProdG G' β h₀ (frz G' wf l) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [frzD, frz, auxProdG, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  have h2 : (frzD D G' wf E l).map (·.toFStep) = (frz G' wf l).map (·.toFStep) := by
    clear h1
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [frzD, frz, List.map_cons] at ih ⊢
      rw [ih]
  have h3 : auxValG G' β h₀ (frzD D G' wf E l) = auxValG G' β h₀ (frz G' wf l) := by
    unfold auxValG; rw [h1]
  refine ⟨?_, h3⟩
  unfold auxCorrG sgnG
  rw [h2, h3]

lemma durG_frzD {L : ℕ} (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ)
    (E : ℝ → Fin L → ℝ) : ∀ l : List (FStep m P), durG (frzD D G' wf E l) = tdur l
  | [] => by simp [durG, dur, tdur, frzD]
  | s :: r => by
    rw [frzD, durG_cons, durG_frzD D G' wf E r]
    simp [tdur]

variable {Ω : Type*}

/-- The frozen steps of a family. -/
def frzΩ (G' : Fam J m) (wf : Ω → ℝ → J → ℂ) :
    List (Ω → FStep m P) → List (Ω → GStep m 0 P J)
  | [] => []
  | s :: r => (fun ω => ⟨s ω, fun _ => 0, wf ω ((r.map fun s => (s ω).t).sum),
      ⟨fun _ p => p.elim0, G'.a, G'.b⟩⟩) :: frzΩ G' wf r

lemma frzΩ_map (G' : Fam J m) (wf : Ω → ℝ → J → ℂ) (ω : Ω) :
    ∀ l : List (Ω → FStep m P), (frzΩ G' wf l).map (· ω) = frz G' (wf ω) (l.map (· ω))
  | [] => rfl
  | s :: r => by
    rw [frzΩ, List.map_cons, frzΩ_map G' wf ω r, List.map_cons, frz]
    congr 2
    simp only [tdur, List.map_map]; rfl

lemma mem_frzΩ {G' : Fam J m} {wf : Ω → ℝ → J → ℂ} : ∀ {l : List (Ω → FStep m P)}
    {s : Ω → GStep m 0 P J}, s ∈ frzΩ G' wf l → ∃ s' ∈ l, (fun ω => (s ω).toFStep) = s' ∧
      (fun ω => (s ω).cp.a) = (fun _ => G'.a) ∧ (fun ω => (s ω).cp.b) = (fun _ => G'.b) ∧
      ∀ ω, ∃ τ, (s ω).w = wf ω τ
  | [], _, h => by simp [frzΩ] at h
  | s' :: r, s, h => by
    rw [frzΩ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨s', List.mem_cons_self, rfl, rfl, rfl, fun ω => ⟨_, rfl⟩⟩
    · obtain ⟨s'', h1, h2⟩ := mem_frzΩ h
      exact ⟨s'', List.mem_cons_of_mem _ h1, h2⟩

lemma map_frz (G' : Fam J m) (wf : ℝ → J → ℂ) :
    ∀ l : List (FStep m P), (frz G' wf l).map (·.toFStep) = l
  | [] => rfl
  | s :: r => by rw [frz, List.map_cons, map_frz G' wf r]

lemma map_frzD {L : ℕ} (D : DiscreteModel m L) (G' : Fam J m) (wf : ℝ → J → ℂ)
    (E : ℝ → Fin L → ℝ) : ∀ l : List (FStep m P), (frzD D G' wf E l).map (·.toFStep) = l
  | [] => rfl
  | s :: r => by rw [frzD, List.map_cons, map_frzD D G' wf E r]

lemma length_frzΩ (G' : Fam J m) (wf : Ω → ℝ → J → ℂ) :
    ∀ l : List (Ω → FStep m P), (frzΩ G' wf l).length = l.length
  | [] => rfl
  | s :: r => by rw [frzΩ, List.length_cons, length_frzΩ G' wf r, List.length_cons]

lemma time_frzΩ (G' : Fam J m) (wf : Ω → ℝ → J → ℂ) (ω : Ω) (l : List (Ω → FStep m P)) :
    (frzΩ G' wf l).map (fun s => (s ω).t) = l.map fun s => (s ω).t := by
  have h1 : (frzΩ G' wf l).map (fun s => (s ω).t) =
      ((frz G' (wf ω) (l.map (· ω))).map (·.toFStep)).map (·.t) := by
    rw [← frzΩ_map, List.map_map, List.map_map]; rfl
  rw [h1, map_frz, List.map_map]; rfl

/-! ## The program -/

variable (Ω) in
/-- The numbers that define the modes: `ε₀(k_i)`, `w_i`, `g_0(ε₀(k_i))`, `g_β(ε₀(k_i))` and the
    entries of `Γ(k_i)`. -/
def floqIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε₀ : ℂ → ℂ) (q : List (ℂ × ℂ)) (β : ℝ) :
    Set (Ω → ℂ) :=
  {f | ∃ p ∈ q, (f = fun _ => ε₀ p.1) ∨ (f = fun _ => p.2) ∨ (f = fun _ => gu β 0 (ε₀ p.1)) ∨
    (f = fun _ => gu β β (ε₀ p.1)) ∨ ∃ α α', f = fun _ => Γ p.1 α α'}

/-- The inputs of the program: `β`, the modes, the entries of `h₀`, the numbers of the steps and
    the frozen frequencies `wf(s_j)` at the left ends `s_j` of the steps. -/
def inputsQ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε₀ : ℂ → ℂ) (q : List (ℂ × ℂ)) (β : ℝ)
    (h₀ : Ω → IOp m) (wf : Ω → ℝ → Lex (Fin q.length × Fin m) → ℂ)
    (l : List (Ω → FStep m P)) : Set (Ω → ℂ) :=
  {fun _ => (β : ℂ)} ∪ (floqIn Ω Γ ε₀ q β ∪ (mEnt h₀ ∪ ({f | ∃ s ∈ l, f ∈ stepIn s} ∪
    {f | ∃ s ∈ frzΩ (floqFam Γ ε₀ q) wf l, ∃ i, f = fun ω => (s ω).w i})))

/-- Bound on the norm of the generators. -/
noncomputable def gQ (m P M : ℕ) (B E μ : ℝ) : ℝ :=
  2 * (P + 1) * B + ((((P + 1) * (2 * (M * m)) : ℕ) : ℝ) * E +
    (((P + 1) * (4 * m) : ℕ) : ℝ) * (((P + 1) * (2 * (M * m)) : ℕ) : ℝ) * (1 + 2 * μ))

lemma gQ_nonneg {m P M : ℕ} {B E μ : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hμ : 0 ≤ μ) :
    0 ≤ gQ m P M B E μ := by
  unfold gQ; positivity

section main

variable {Ω : Type u}

/-- **The number of operations with frozen frequencies.** Modes at the nodes `q` of a rule, with
    frequencies `ε₀(k_i)` in the sectors and of size at most `E`, weights of mass at most `μ`;
    on each step the frequencies are the inputs `wf(s_j)`, `|wf| ≤ E`. One program computes, up to
    `δ + 4 η W²`, the correlator of every discrete bath, with levels `E_v(s_j)` on the steps, whose
    driven kernels agree with those of the modes up to `η`; it needs `N³ (J + 2)(463 + ...)`
    operations, `N = 4^{(P + 1)(m + |q| m)}`, polynomial in `J`, `P`, `B`, `E`, `μ`, `|q| m`,
    `T + β` and `log (1/δ)`. -/
theorem floq_cost {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε₀ : ℂ → ℂ} {q : List (ℂ × ℂ)}
    {β T δ B E μ η : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hμ0 : 0 ≤ μ) (hq : ∀ p ∈ q, |(ε₀ p.1).im| ≤ |(ε₀ p.1).re| ∧ ‖ε₀ p.1‖ ≤ E)
    (hμ : mass Γ q ≤ μ) {h₀ : Ω → IOp m} {l : List (Ω → FStep m P)} (H : Admissible T B h₀ l)
    {wf : Ω → ℝ → Lex (Fin q.length × Fin m) → ℂ} (hw : ∀ ω s i, ‖wf ω s i‖ ≤ E)
    (hη : 0 ≤ η) (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4)
    (hex : ∀ ω, ∃ (L : ℕ) (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
      GClose D β (floqFam Γ ε₀ q) η (frzD D (floqFam Γ ε₀ q) (wf ω) Ev (l.map (· ω)))) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsQ Γ ε₀ q β h₀ wf l) {z} k ∧
      (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + q.length * m))) ^ 3 * ((l.length + 2) *
        (463 + 32 * (gQ m P q.length B E μ * (T + β) + 2) * (l.length +
          2 * (gQ m P q.length B E μ * (T + β)) + (1 + β * B) + Real.log (1 / δ) + 12))) ∧
      ∀ ω {L : ℕ} (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
        GClose D β (floqFam Γ ε₀ q) η (frzD D (floqFam Γ ε₀ q) (wf ω) Ev (l.map (· ω))) →
        ‖z ω - corrG D β (h₀ ω) (frzD D (floqFam Γ ε₀ q) (wf ω) Ev (l.map (· ω)))‖ ≤
          δ + 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  classical
  set G' := floqFam Γ ε₀ q with hG'
  set lG := frzΩ G' wf l with hlG
  set Sin := inputsQ Γ ε₀ q β h₀ wf l with hSin
  have ca : ∀ α i, Computes Sin {fun _ : Ω => G'.a α i} 1 := fun α i =>
    cost_gauss (g_ite gauss.one_mem gauss.zero_mem)
  have cb : ∀ α i, Computes Sin {fun _ : Ω => G'.b α i} 1 := fun α i =>
    (mem0 (show (fun _ : Ω => (q.get (ofLex i).1).2) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩))).mul
    (mem0 (show (fun _ : Ω => Γ (q.get (ofLex i).1).1 (ofLex i).2 α) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))⟩)))
  have KG : KnownG Sin 1 β (fun _ => G') lG :=
    { w := fun i => (mem0 (show (fun _ : Ω => G'.w i) ∈ Sin from
          .inr (.inl ⟨_, node_mem (ofLex i).1, .inl rfl⟩))).le (by omega)
      a := ca
      b := cb
      g0 := fun i => (mem0 (show (fun _ : Ω => gu β 0 (G'.w i)) ∈ Sin from
          .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩))).le (by omega)
      g1 := fun i => (mem0 (show (fun _ : Ω => gu β β (G'.w i)) ∈ Sin from
          .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩))).le (by omega)
      sw := fun s hs i => (mem0 (show (fun ω => (s ω).w i) ∈ Sin from
          .inr (.inr (.inr (.inr ⟨s, hs, i, rfl⟩))))).le (by omega)
      sa := fun s hs α i => by
        obtain ⟨-, -, -, ha, -⟩ := mem_frzΩ hs
        have : (fun ω => (s ω).cp.a α i) = fun _ => G'.a α i :=
          funext fun ω => congrFun (congrFun (congrFun ha ω) α) i
        rw [this]; exact ca α i
      sb := fun s hs α i => by
        obtain ⟨-, -, -, -, hb, -⟩ := mem_frzΩ hs
        have : (fun ω => (s ω).cp.b α i) = fun _ => G'.b α i :=
          funext fun ω => congrFun (congrFun (congrFun hb ω) α) i
        rw [this]; exact cb α i }
  have hl : ∀ s ∈ lG, stepIn (fun ω => (s ω).toFStep) ⊆ Sin ∧ SameKind fun ω => (s ω).toFStep := by
    intro s hs
    obtain ⟨s', hs', e, -⟩ := mem_frzΩ hs
    rw [e]
    exact ⟨fun x hx => .inr (.inr (.inr (.inl ⟨s', hs', hx⟩))), H.kind s' hs'⟩
  -- norms
  have hga : ∀ α i, ‖G'.a α i‖ ≤ 1 := fun _ _ => by
    show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  have hgb : ∀ α i, ‖G'.b α i‖ ≤ μ := fun α i => by
    refine le_trans ?_ ((le_mass (node_mem (ofLex i).1)).trans hμ)
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)
  have hgw : ∀ i, ‖G'.w i‖ ≤ E := fun i => (hq _ (node_mem (ofLex i).1)).2
  have hgu : ∀ i, ‖gu β 0 (G'.w i)‖ ≤ 2 ∧ ‖gu β β (G'.w i)‖ ≤ 2 := fun i =>
    ⟨norm_gu_le le_rfl hβ.le (hq _ (node_mem (ofLex i).1)).1,
      norm_gu_le hβ.le le_rfl (hq _ (node_mem (ofLex i).1)).1⟩
  set g := gQ m P q.length B E μ with hg
  have hg0 : 0 ≤ g := gQ_nonneg hB hE hμ0
  have gen0 : ∀ ω, ‖auxGenF ((fun _ => G') ω) P β false (h₀ ω) fun _ => 1‖ ≤ g := by
    intro ω
    have := norm_auxGenF_le G' β false (h₀ ω) (lam := fun _ => 1) (fun _ => by simp) zero_le_one
      hμ0 hgw hga hgb hgu (card_modeG P q.length m) rfl
    have h2 : 2 * ((P : ℝ) + 1) * ‖h₀ ω‖ ≤ 2 * (P + 1) * B :=
      mul_le_mul_of_nonneg_left (H.prep ω).2.2 (by positivity)
    rw [hg, gQ]; linarith
  have gen1 : ∀ ω, ∀ s ∈ lG, ‖auxGenG ((fun _ => G') ω) β P (s ω).h (s ω).lam (s ω).w
      (s ω).cp.a (s ω).cp.b‖ ≤ g ∧ ‖(s ω).A‖ ≤ 1 := by
    intro ω s hs
    obtain ⟨s', hs', e, ha, hb, hτ⟩ := mem_frzΩ hs
    obtain ⟨τ, hτ⟩ := hτ ω
    have hst := H.step ω s' hs'
    have es : (s ω).toFStep = s' ω := congrFun e ω
    have hh : ‖(s ω).h‖ ≤ B := by
      have : (s ω).toFStep.h = (s' ω).h := by rw [es]
      exact this ▸ hst.2.1
    have hA : ‖(s ω).A‖ ≤ 1 := by
      have : (s ω).toFStep.A = (s' ω).A := by rw [es]
      exact this ▸ hst.2.2
    have hw' : ∀ i, ‖(s ω).w i‖ ≤ E := fun i => by rw [hτ]; exact hw ω τ i
    have ha' : ∀ α i, ‖(s ω).cp.a α i‖ ≤ 1 := fun α i => by
      rw [show (s ω).cp.a = G'.a from congrFun ha ω]; exact hga α i
    have hb' : ∀ α i, ‖(s ω).cp.b α i‖ ≤ μ := fun α i => by
      rw [show (s ω).cp.b = G'.b from congrFun hb ω]; exact hgb α i
    have := norm_auxGenG_le G' β (s ω).h (s ω).lam_le zero_le_one hμ0 hw' ha' hb' hgu
      (card_modeG P q.length m) rfl
    have h2 : 2 * ((P : ℝ) + 1) * ‖(s ω).h‖ ≤ 2 * (P + 1) * B :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    refine ⟨?_, hA⟩
    rw [hg, gQ]; linarith
  have time : ∀ ω, (lG.map fun s => (s ω).t).sum ≤ T := fun ω => by
    rw [hlG, time_frzΩ]; exact H.time ω
  -- the steps of one instance
  have hok : ∀ ω {L : ℕ} (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
      (∀ s ∈ frzD D G' (wf ω) Ev (l.map (· ω)), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
        durG (frzD D G' (wf ω) Ev (l.map (· ω))) ≤ T := by
    intro ω L D Ev
    refine ⟨fun s hs => ?_, ?_⟩
    · have hm : s.toFStep ∈ l.map (· ω) := by
        rw [← map_frzD D G' (wf ω) Ev (l.map (· ω))]; exact List.mem_map_of_mem hs
      obtain ⟨s', hs', e⟩ := List.mem_map.mp hm
      have hst := H.step ω s' hs'
      rw [show s' ω = s.toFStep from e] at hst
      exact ⟨hst.1, hst.2.2⟩
    · rw [durG_frzD]
      show ((l.map (· ω)).map (·.t)).sum ≤ T
      rw [List.map_map]; exact H.time ω
  -- sizes
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hβ.le hB; linarith)
    linarith
  have sizes : ∀ ω, z₀ ≤ ‖auxValF ((fun _ => G') ω) β (h₀ ω) ([] : List (FStep m P))‖ ∧
      ‖auxValG ((fun _ => G') ω) β (h₀ ω) (lG.map fun s => s ω)‖ ≤
        2 * ‖auxValF ((fun _ => G') ω) β (h₀ ω) ([] : List (FStep m P))‖ := by
    intro ω
    obtain ⟨L, D, Ev, hc⟩ := hex ω
    obtain ⟨o1, o2⟩ := hok ω D Ev
    obtain ⟨b1, b2⟩ := auxValG_bounds D G' (H.prep ω).1 (H.prep ω).2.1 hβ _ o1 o2 hη hc hsmall
    rw [(auxCorrG_frzD D G' (wf ω) Ev β (h₀ ω) _).2, ← frzΩ_map] at b2
    refine ⟨le_trans ?_ b1, b2⟩
    have := mul_le_mul_of_nonneg_left (H.prep ω).2.2 hβ.le
    gcongr ?_ / 2
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨zc, k, hc, hkle, hval⟩ := cost_auxCorrG KG hβ.le (.inl rfl)
    (fun x hx => .inr (.inr (.inl hx))) hl hg0 hT hz hz1 hδ hδ2 gen0 gen1 time sizes
  refine ⟨zc, k, hc, ?_, fun ω L D Ev hcl => ?_⟩
  · have hlz : Real.log (1 / z₀) ≤ 1 + β * B := by
      have e : 1 / z₀ = 2 * Real.exp (β * B) := by
        rw [hz₀, neg_mul, Real.exp_neg]; field_simp
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    have e463 : ((211 + 18 * (2 * 1 + 12) : ℕ) : ℝ) = 463 := by norm_num
    rw [length_frzΩ, e463] at hkle
    refine hkle.trans ?_
    have hG2 : 0 ≤ 32 * (g * (T + β) + 2) := by
      have := mul_nonneg hg0 (by linarith : 0 ≤ T + β); linarith
    have h1 : (463 : ℝ) + 32 * (g * (T + β) + 2) * (l.length + 2 * (g * (T + β)) +
        Real.log (1 / z₀) + Real.log (1 / δ) + 12) ≤ 463 + 32 * (g * (T + β) + 2) *
        (l.length + 2 * (g * (T + β)) + (1 + β * B) + Real.log (1 / δ) + 12) := by
      have := mul_le_mul_of_nonneg_left hlz hG2
      nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)
  · obtain ⟨o1, o2⟩ := hok ω D Ev
    have a1 := hval ω
    rw [frzΩ_map, ← (auxCorrG_frzD D G' (wf ω) Ev β (h₀ ω) _).1] at a1
    have a2 := (foldsG D G' (H.prep ω).1 (H.prep ω).2.1 hβ _ o1 o2 hη hcl hsmall).2
    calc _ = ‖(zc ω - auxCorrG G' β (h₀ ω) (frzD D G' (wf ω) Ev (l.map (· ω)))) +
          (auxCorrG G' β (h₀ ω) (frzD D G' (wf ω) Ev (l.map (· ω))) -
            corrG D β (h₀ ω) (frzD D G' (wf ω) Ev (l.map (· ω))))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le_of_le a1 a2

/-- The momentum of an auxiliary mode. -/
def knode (q : List (ℂ × ℂ)) (i : Lex (Fin q.length × Fin m)) : ℂ := (q.get (ofLex i).1).1

/-- **Proposition 3(c), the number of operations.** For a periodically driven band one rule with
    `K (1 + D) log² (1/ε)` complex momenta reproduces the driven family `J(s, s', u)` with exact
    phases to `ε`. With the frequencies `ε_{k_i}(s_j)` frozen at the left ends of the steps, one
    program then computes, up to `δ + 4 η W²`, the correlator of every discrete bath whose
    driven kernels on these steps agree with those of the modes up to `η`, in
    `4^{3 (P + 1)(m + |q| m)}` times a polynomial in `J`, `P`, `B`, `E`, `|q| m`, `log (1/ε)`,
    `T + β`, `log (1/δ)` operations. -/
theorem floquet_cost {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε0 εbar : ℂ → ℂ) (ψ : ℝ → ℂ → ℂ)
      (t D E : ℝ), 0 ≤ D → 0 ≤ E → Floquet.Band S σ C r a Γ ε0 εbar ψ t D →
      (∀ z ∈ Floquet.band S σ, ‖ε0 z‖ ≤ E) → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        (∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
          ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ ε0 εbar ψ β u s s' k) -
            Matrix.of fun α α' => (floqFam Γ ε0 q).KD β α α' (fun i =>
              Floquet.phase εbar ψ s (knode q i) - Floquet.phase εbar ψ s' (knode q i)) u‖ ≤
            ε) ∧
        ∀ (Ω : Type u) (P : ℕ) (β T δ B η : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P))
          (εs : Ω → ℝ → ℂ → ℂ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 0 ≤ B → 0 ≤ η →
          Admissible T B h₀ l → (∀ ω v, ∀ z ∈ Floquet.band S σ, ‖εs ω v z‖ ≤ E) →
          η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4 →
          (∀ ω, ∃ (L : ℕ) (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
            GClose D β (floqFam Γ ε0 q) η (frzD D (floqFam Γ ε0 q)
              (fun v i => εs ω v (knode q i)) Ev (l.map (· ω)))) →
          ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (inputsQ Γ ε0 q β h₀ (fun ω v i => εs ω v (knode q i)) l) {z} k ∧
            (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + q.length * m))) ^ 3 * ((l.length + 2) *
              (463 + 32 * (gQ m P q.length B E (K * Real.log (1 / ε)) * (T + β) + 2) *
                (l.length + 2 * (gQ m P q.length B E (K * Real.log (1 / ε)) * (T + β)) +
                  (1 + β * B) + Real.log (1 / δ) + 12))) ∧
            ∀ ω {L : ℕ} (D : DiscreteModel m L) (Ev : ℝ → Fin L → ℝ),
              GClose D β (floqFam Γ ε0 q) η (frzD D (floqFam Γ ε0 q)
                (fun v i => εs ω v (knode q i)) Ev (l.map (· ω))) →
              ‖z ω - corrG D β (h₀ ω) (frzD D (floqFam Γ ε0 q)
                (fun v i => εs ω v (knode q i)) Ev (l.map (· ω)))‖ ≤
                δ + 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  obtain ⟨K, hK, hq⟩ := Floquet.quadrature (E := Matrix (Fin m) (Fin m) ℂ) hπ hπ' hS hσ hσ1 hC
    hr ha
  refine ⟨K, hK, fun Γ ε0 εbar ψ t D E hD hE Bd hE0 ε hε hε2 => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hq Γ ε0 εbar ψ t D hD Bd ε hε hε2
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  refine ⟨q, q1, fun β u s s' h1 h2 h3 h4 h5 => ?_, fun Ω P β T δ B η h₀ l εs hβ hT hδ hδ2 hB hη H
    hw hsm hex => ?_⟩
  · have e : ruleSum q (Floquet.kern Γ ε0 εbar ψ β u s s') = Matrix.of fun α α' =>
        (floqFam Γ ε0 q).KD β α α' (fun i =>
          Floquet.phase εbar ψ s (knode q i) - Floquet.phase εbar ψ s' (knode q i)) u := by
      ext α α'
      rw [Matrix.of_apply]
      exact (floqFam_KD Γ ε0 q β u
        (fun z => Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) α α').symm
    rw [← e]; exact (q4 β u s s' h1 h2 h3 h4 h5).2
  · have hnode : ∀ p ∈ q, |(ε0 p.1).im| ≤ |(ε0 p.1).re| ∧ ‖ε0 p.1‖ ≤ E := fun p hp =>
      ⟨Bd.sect _ (q2 p hp), hE0 _ (q2 p hp)⟩
    exact floq_cost hβ hT hδ hδ2 hB hE (mul_nonneg hK.le hlog) hnode q3 H
      (fun ω v i => hw ω v _ (q2 _ (node_mem (ofLex i).1))) hη hsm hex

end main

end ImpurityComplexity.Folds
