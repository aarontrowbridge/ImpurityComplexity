import ImpurityComplexity.DrivenFolds
import ImpurityComplexity.CouplingShapes

/-! # Proposition 3(b) with amplitudes that change in time

Each coupling is `V_α(s) = Σ_r λ_{αr}(s) V_{αr}` with shapes `V_{αr}` and amplitudes
`|λ_{αr}(s)| ≤ 1` that may differ between legs and change in time. The auxiliary modes of the
`m R` channels then reproduce the correlator, through the multi-fold exchange of `DrivenFolds`.
-/

namespace ImpurityComplexity.Shapes

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Folds Sectorial MeasureTheory ComplexConjugate Set
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m R L P : ℕ}

/-! ## Steps with shape amplitudes -/

/-- A real-time step on all folds with impurity Hamiltonian `h` and shape amplitudes `μ_{αr}`,
    then the operator `A` on fold `fold`. -/
structure SStep (m R P : ℕ) where
  h : IOp m
  mu : Fin m → Fin R → ℂ
  t : ℝ
  A : IOp m
  left : Bool
  o : Bool
  fold : Fin (P + 1)
  h_even : pp m * h = h * pp m
  mu_le : ∀ α r, ‖mu α r‖ ≤ 1
  t_nonneg : 0 ≤ t
  A_par : pp m * A = sg o • (A * pp m)

/-- The step without amplitudes. -/
def SStep.toF (s : SStep m R P) : FStep m P :=
  ⟨⟨s.h, fun _ => 1, s.t, s.A, s.left, s.o, s.h_even, fun _ => by simp, s.t_nonneg, s.A_par⟩,
    s.fold⟩

/-- The couplings of the bath `S` and of the auxiliary modes `G` of the `m R` channels through
    the amplitudes `μ`. -/
def scp {I : Type*} (S : ShapeModel m R L) (G : Fam I (m * R)) (μ : Fin m → Fin R → ℂ) :
    Cpl m L I :=
  ⟨(S.comb μ).V, (mix G μ μ).a, (mix G μ μ).b⟩

/-- The step for the bath `S` and the auxiliary modes `G`: fixed levels and frequencies,
    couplings through the amplitudes of the step. -/
def SStep.toG {I : Type*} (S : ShapeModel m R L) (G : Fam I (m * R)) (s : SStep m R P) :
    GStep m L P I :=
  ⟨s.toF, S.ε, G.w, scp S G s.mu⟩

/-- The empty bath. -/
def S0 (m R : ℕ) : ShapeModel m R 0 := ⟨0, fun _ => 0, fun _ _ _ => 0⟩

/-- The empty family. -/
def G0 (n : ℕ) : Fam (Fin 0) n := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- **The correlator of the shape bath `S` for the steps `l`**, in the thermal state of
    `H_S(h₀, μ₀)`. -/
noncomputable def corrSh (S : ShapeModel m R L) (β : ℝ) (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ)
    (l : List (SStep m R P)) : ℂ :=
  corrG (S.comb μ₀) β h₀ (l.map (SStep.toG S (G0 (m * R))))

/-- **The auxiliary correlator** of the modes `G` of the `m R` channels for the steps `l`. -/
noncomputable def auxSh {I : Type*} [Fintype I] [LinearOrder I] (G : Fam I (m * R)) (β : ℝ)
    (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ) (l : List (SStep m R P)) : ℂ :=
  auxCorrG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG (S0 m R) G))

lemma HG_toG {I : Type*} (S : ShapeModel m R L) (G : Fam I (m * R)) (μ₀ : Fin m → Fin R → ℂ)
    (s : SStep m R P) : HG (S.comb μ₀) (s.toG S G) = S.HS s.h s.mu := by
  rw [S.HS_eq]; rfl

lemma corrG_toG {I : Type*} (S : ShapeModel m R L) (G : Fam I (m * R)) (β : ℝ) (h₀ : IOp m)
    (μ₀ : Fin m → Fin R → ℂ) (l : List (SStep m R P)) :
    corrG (S.comb μ₀) β h₀ (l.map (SStep.toG S G)) = corrSh S β h₀ μ₀ l := by
  have h : ∀ k, fwdG (S.comb μ₀) (l.map (SStep.toG S G)) k =
      fwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) k ∧
      bwdG (S.comb μ₀) (l.map (SStep.toG S G)) k =
      bwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) k := by
    intro k
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons s l ih =>
      simp only [List.map_cons, fwdG, bwdG, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  unfold corrSh corrG CwG
  simp only [h]

lemma auxCorrG_toG {I : Type*} [Fintype I] [LinearOrder I] (S : ShapeModel m R L)
    (G : Fam I (m * R)) (β : ℝ) (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ) (l : List (SStep m R P)) :
    auxCorrG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG S G)) = auxSh G β h₀ μ₀ l := by
  have h1 : auxProdG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG S G)) =
      auxProdG (mix G μ₀ μ₀) β h₀ (l.map (SStep.toG (S0 m R) G)) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [List.map_cons, auxProdG, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  have h2 : sgnG (l.map (SStep.toG S G)) = sgnG (l.map (SStep.toG (S0 m R) G)) := by
    simp only [sgnG, List.map_map]; rfl
  unfold auxSh auxCorrG auxValG
  rw [h1, h2]

/-! ## The kernels through amplitudes -/

lemma phys_mix (S : ShapeModel m R L) (μ₀ μ μ' : Fin m → Fin R → ℂ) :
    (physFam (S.comb μ₀)).cpl (S.comb μ).V (fun α p => conj ((S.comb μ').V α p)) =
      mix (physFam S.flat) μ μ' := by
  simp only [Fam.cpl, physFam, mix, ShapeModel.comb, ShapeModel.flat, ix,
    Equiv.symm_apply_apply, map_sum, map_mul]

/-- **Kernels through amplitudes, any two times.** If the auxiliary modes `G` reproduce the
    kernels of the shape bath up to `η`, the condition `GClose` holds with `R² η` for any
    amplitudes `|μ_{αr}| ≤ 1` on the steps. -/
theorem shape_GClose {I : Type*} [Fintype I] [LinearOrder I] (S : ShapeModel m R L)
    {G : Fam I (m * R)} {β T η : ℝ} (hG : Fam.Close (physFam S.flat) G β T η)
    {μ₀ : Fin m → Fin R → ℂ} (hμ₀ : ∀ α r, ‖μ₀ α r‖ ≤ 1) (l : List (SStep m R P))
    (hT : (l.map (·.t)).sum ≤ T) :
    GClose (S.comb μ₀) β (mix G μ₀ μ₀) (R ^ 2 * η) (l.map (SStep.toG S G)) := by
  refine GClose.of_couplings _ _ (fun d hd => ?_) fun c c' hc hc' s hs hsT => ?_
  · obtain ⟨d', _, rfl⟩ := List.mem_map.mp hd
    exact ⟨rfl, rfl⟩
  have hscp : ∀ c : Cpl m L I, (c = base (S.comb μ₀) (mix G μ₀ μ₀) ∨
      ∃ d ∈ l.map (SStep.toG S G), c = d.cp) →
      ∃ μ : Fin m → Fin R → ℂ, (∀ α r, ‖μ α r‖ ≤ 1) ∧ c = scp S G μ := by
    intro c hc
    rcases hc with rfl | ⟨d, hd, rfl⟩
    · exact ⟨μ₀, hμ₀, rfl⟩
    · obtain ⟨d', _, rfl⟩ := List.mem_map.mp hd
      exact ⟨d'.mu, d'.mu_le, rfl⟩
  obtain ⟨μ, hμ, rfl⟩ := hscp c hc
  obtain ⟨μ', hμ', rfl⟩ := hscp c' hc'
  have hdur : durG (l.map (SStep.toG S G)) = (l.map (·.t)).sum := by
    simp only [durG, dur, List.map_map]; rfl
  have hcl := mix_close hG hμ hμ'
  intro α α' u hu huβ
  have e1 : ((mix G μ₀ μ₀).cpl (scp S G μ).a (scp S G μ').b) = mix G μ μ' := rfl
  have e2 := phys_mix S μ₀ μ μ'
  have e3 : ((s : ℂ) • G.w) = fun i => (mix G μ μ').w i * s := by
    funext i; simp [mix, mul_comm]
  have e4 : ((s : ℂ) • fun p => ((S.comb μ₀).ε p : ℂ)) =
      fun i => (mix (physFam S.flat) μ μ').w i * s := by
    funext i; simp [mix, physFam, ShapeModel.flat, ShapeModel.comb, mul_comm]
  show ‖((mix G μ₀ μ₀).cpl (scp S G μ).a (scp S G μ').b).KD β α α' ((s : ℂ) • (mix G μ₀ μ₀).w) u -
    ((physFam (S.comb μ₀)).cpl (scp S G μ).V fun α p => conj ((scp S G μ').V α p)).KD β α α'
      ((s : ℂ) • fun p => ((S.comb μ₀).ε p : ℂ)) u‖ ≤ R ^ 2 * η
  have e5 : (mix G μ₀ μ₀).w = G.w := rfl
  rw [e1, e5, e3, e4]
  have e6 : (scp S G μ).V = (S.comb μ).V := rfl
  have e7 : (fun α p => conj ((scp S G μ').V α p)) = fun α p => conj ((S.comb μ').V α p) := rfl
  rw [e6, e7, e2, Fam.KD_const, Fam.KD_const]
  exact hcl α α' s u hs (hsT.trans (hdur ▸ hT)) hu huβ

/-- **Proposition 3(b) for a discrete shape bath and steps.** If the auxiliary modes `G` of the
    `m R` channels reproduce the kernels of the shape bath up to `η`, the auxiliary model in which
    the couplings follow the amplitudes `μ_{αr}` of the steps gives the correlator of the shape
    bath up to `4 R² η W²`, `W = 4 m (P + 1) (T + β)`, for any amplitudes `|μ_{αr}| ≤ 1`. -/
theorem shapes_steps {I : Type*} [Fintype I] [LinearOrder I] (S : ShapeModel m R L)
    {G : Fam I (m * R)} {β T η : ℝ} (hG : Fam.Close (physFam S.flat) G β T η) (hη : 0 ≤ η)
    {μ₀ : Fin m → Fin R → ℂ} (hμ₀ : ∀ α r, ‖μ₀ α r‖ ≤ 1) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β) (l : List (SStep m R P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hT : (l.map (·.t)).sum ≤ T)
    (hsmall : R ^ 2 * η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    auxValF (mix G μ₀ μ₀) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxSh G β h₀ μ₀ l - corrSh S β h₀ μ₀ l‖ ≤
        4 * (R ^ 2 * η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  have hdur : durG (l.map (SStep.toG S G)) = (l.map (·.t)).sum := by
    simp only [durG, dur, List.map_map]; rfl
  have h := foldsG (S.comb μ₀) (mix G μ₀ μ₀) H hh hβ (l.map (SStep.toG S G))
    (fun s hs => by obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs; exact hl s' hs')
    (hdur.trans_le hT) (by positivity) (shape_GClose S hG hμ₀ l hT) (by linarith)
  rw [corrG_toG, auxCorrG_toG] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-! ## Amplitudes that change continuously -/

/-- A driven stretch of physical time on all folds: `h(s)`, shape amplitudes `μ(s)` for
    `0 ≤ s ≤ t`, then the operator `A` on fold `fold`. -/
structure SLeg (m R P : ℕ) where
  h : ℝ → IOp m
  mu : ℝ → Fin m → Fin R → ℂ
  t : ℝ
  A : IOp m
  left : Bool
  o : Bool
  fold : Fin (P + 1)
  h_even : ∀ s, pp m * h s = h s * pp m
  mu_le : ∀ s α r, ‖mu s α r‖ ≤ 1
  t_nonneg : 0 ≤ t
  A_par : pp m * A = sg o • (A * pp m)

namespace SLeg

/-- The operator at the end of a leg, as a step of no duration. -/
def last (g : SLeg m R P) : SStep m R P :=
  ⟨g.h 0, g.mu 0, 0, g.A, g.left, g.o, g.fold, g.h_even 0, g.mu_le 0, le_rfl, g.A_par⟩

/-- `k` constant steps of length `τ`, latest first. -/
def steps (g : SLeg m R P) (τ : ℝ) (hτ : 0 ≤ τ) : ℕ → List (SStep m R P)
  | 0 => []
  | k + 1 => ⟨g.h (k * τ), g.mu (k * τ), τ, 1, true, false, g.fold, g.h_even _, g.mu_le _, hτ,
      by simp [sg]⟩ :: steps g τ hτ k

/-- `N` constant steps, then the operator. -/
noncomputable def refine (N : ℕ) (g : SLeg m R P) : List (SStep m R P) :=
  g.last :: g.steps (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) N

/-- Hermitian, bounded operator, impurity Hamiltonian and amplitudes with Lipschitz constant
    `ℓ`. -/
def Good (ℓ : ℝ) (g : SLeg m R P) : Prop :=
  (∀ s, (g.h s).IsHermitian) ∧ ‖g.A‖ ≤ 1 ∧ ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t,
    ‖g.h s - g.h s'‖ ≤ ℓ * |s - s'| ∧ ∀ α r, ‖g.mu s α r - g.mu s' α r‖ ≤ ℓ * |s - s'|

end SLeg

/-- The Hamiltonian of a leg. -/
noncomputable def legHS (S : ShapeModel m R L) (g : SLeg m R P) (s : ℝ) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  S.HS (g.h s) (g.mu s)

/-- The bath of the shapes `r`. -/
def ShapeModel.chan (S : ShapeModel m R L) (r : Fin R) : DiscreteModel m L :=
  ⟨0, S.ε, fun α p => S.V α r p⟩

lemma HS_chan (S : ShapeModel m R L) (h : IOp m) (μ : Fin m → Fin R → ℂ) :
    S.HS h μ = imp h + ∑ r, HD (S.chan r) (fun α => μ α r) + (S.comb 0).Hbath := by
  rw [ShapeModel.HS]
  congr 2
  rw [Finset.sum_comm]
  rfl

lemma herm_HS (S : ShapeModel m R L) {h : IOp m} (hh : h.IsHermitian) (μ : Fin m → Fin R → ℂ) :
    (S.HS h μ).IsHermitian := by
  rw [S.HS_eq]; exact herm_HW _ hh _

lemma vsq_chan (S : ShapeModel m R L) (α : Fin m) (r : Fin R) :
    (S.chan r).vsq α = S.flat.vsq (ix α r) := by
  simp only [vsq, ShapeModel.chan, ShapeModel.flat, ix, Equiv.symm_apply_apply]

lemma v_flat (S : ShapeModel m R L) : S.flat.v = ∑ r, (S.chan r).v := by
  rw [DiscreteModel.v, sum_ix, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [DiscreteModel.v]
  exact Finset.sum_congr rfl fun α _ => by rw [vsq_chan]

/-- The shape Hamiltonian is Lipschitz in the amplitudes. -/
lemma HS_sub_le (S : ShapeModel m R L) (h h' : IOp m) (μ μ' : Fin m → Fin R → ℂ) {x : ℝ}
    (hx : ∀ α r, ‖μ α r - μ' α r‖ ≤ x) :
    ‖S.HS h μ - S.HS h' μ'‖ ≤ ‖h - h'‖ + x * S.flat.v := by
  have e : S.HS h μ - S.HS h' μ' = imp (h - h') + ∑ r, HD (S.chan r) (fun α => μ α r - μ' α r) := by
    rw [HS_chan, HS_chan, ← imp_sub']
    have : ∀ r, HD (S.chan r) (fun α => μ α r - μ' α r) =
        HD (S.chan r) (fun α => μ α r) - HD (S.chan r) (fun α => μ' α r) := fun r => by
      rw [HD_sub]; rfl
    simp only [this, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine norm_add_le_of_le (norm_imp_le _) ?_
  refine (norm_sum_le _ _).trans ?_
  rw [v_flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => (norm_HD_le _ _).trans ?_
  rw [DiscreteModel.v, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (hx α r) (Real.sqrt_nonneg _)

lemma legHS_lip (S : ShapeModel m R L) {g : SLeg m R P} {ℓ b : ℝ} (hg : g.Good ℓ) (hℓ : 0 ≤ ℓ)
    (hb : S.flat.v ≤ b) : ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t,
      ‖legHS S g s - legHS S g s'‖ ≤ ℓ * (1 + b) * |s - s'| := by
  intro s hs s' hs'
  obtain ⟨h1, h2⟩ := hg.2.2 s hs s' hs'
  refine (HS_sub_le S _ _ _ _ h2).trans ?_
  have := mul_nonneg hℓ (abs_nonneg (s - s'))
  have := mul_le_mul_of_nonneg_left hb this
  nlinarith

/-! ### The driven contour word -/

/-- The forward branch of fold `k`; `U g` is the propagator of the leg `g`. -/
noncomputable def fwdS (U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (SLeg m R P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (if g.fold = k ∧ g.left = true then imp g.A else 1) * (U g * fwdS U l k)
/-- The backward branch of fold `k`. -/
noncomputable def bwdS (U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (SLeg m R P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (bwdS U l k * (U g)ᴴ) * (if g.fold = k ∧ g.left = false then imp g.A else 1)

/-- The driven contour word. -/
noncomputable def CwS (U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ) (l : List (SLeg m R P)) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  oP (P + 1) fun k => bwdS U l k * fwdS U l k

/-- `U` gives the propagators of the legs `l`, by Schrödinger's equation. -/
def PropsS (S : ShapeModel m R L) (l : List (SLeg m R P))
    (U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∀ g ∈ l, IsProp (legHS S g) g.t (U g)

/-- **The correlator of the shape bath with amplitudes `μ_{αr}(s)`** for the propagators `U`, in
    the thermal state of `H_S(h₀, μ₀)`. -/
noncomputable def corrS (S : ShapeModel m R L) (β : ℝ) (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ)
    (l : List (SLeg m R P)) (U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ) : ℂ :=
  (CwS U l * heat (S.HS h₀ μ₀) β).trace / (heat (S.HS h₀ μ₀) β).trace

/-- The propagators exist. -/
lemma exists_propsS (S : ShapeModel m R L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {l : List (SLeg m R P)}
    (hl : ∀ g ∈ l, g.Good ℓ) : ∃ U, PropsS S l U := by
  classical
  have h : ∀ g : SLeg m R P, ∃ V, g ∈ l → IsProp (legHS S g) g.t V := by
    intro g
    by_cases hg : g ∈ l
    · have hv : 0 ≤ S.flat.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hc : ContinuousOn (legHS S g) (Icc 0 g.t) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := (ℓ * (1 + S.flat.v)).toNNReal)
          fun s hs s' hs' => ?_).continuousOn
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact legHS_lip S (hl g hg) hℓ le_rfl s hs s' hs'
      obtain ⟨V, hV⟩ := exists_isProp g.t_nonneg hc
      exact ⟨V, fun _ => hV⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose U hU using h
  exact ⟨U, hU⟩

/-! ### Constant steps -/

lemma words_stepsS (S : ShapeModel m R L) (μ₀ : Fin m → Fin R → ℂ) {g : SLeg m R P}
    (hg : ∀ s, (legHS S g s).IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ) (l : List (SStep m R P))
    (i : Fin (P + 1)) : ∀ k : ℕ,
    fwdG (S.comb μ₀) ((g.steps τ hτ k ++ l).map (SStep.toG S (G0 (m * R)))) i =
        prodE (legHS S g) τ k * fwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) i ∧
      bwdG (S.comb μ₀) ((g.steps τ hτ k ++ l).map (SStep.toG S (G0 (m * R)))) i =
        bwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) i * (prodE (legHS S g) τ k)ᴴ
  | 0 => by simp [SLeg.steps, prodE]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := words_stepsS S μ₀ hg τ hτ l i k
    rw [SLeg.steps, List.cons_append, List.map_cons, fwdG, bwdG, h1, h2, prodE_conj hg, prodE]
    have e1 : ufG (S.comb μ₀) (SStep.toG S (G0 (m * R)) ⟨g.h (k * τ), g.mu (k * τ), τ, 1, true,
        false, g.fold, g.h_even _, g.mu_le _, hτ, by simp [sg]⟩) = stepE (legHS S g (k * τ)) τ := by
      rw [ufG, HG_toG]; rfl
    have e2 : ubG (S.comb μ₀) (SStep.toG S (G0 (m * R)) ⟨g.h (k * τ), g.mu (k * τ), τ, 1, true,
        false, g.fold, g.h_even _, g.mu_le _, hτ, by simp [sg]⟩) =
        exp ((Complex.I * τ) • legHS S g (k * τ)) := by
      rw [ubG, HG_toG]; rfl
    rw [e1, e2]
    simp only [SStep.toG, SStep.toF, imp_one, ite_self, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    exact ⟨trivial, trivial⟩

lemma words_refineS (S : ShapeModel m R L) (μ₀ : Fin m → Fin R → ℂ) {g : SLeg m R P}
    (hg : ∀ s, (legHS S g s).IsHermitian) (N : ℕ) (l : List (SStep m R P)) (i : Fin (P + 1)) :
    fwdG (S.comb μ₀) ((g.refine N ++ l).map (SStep.toG S (G0 (m * R)))) i =
        (if g.fold = i ∧ g.left = true then imp g.A else 1) *
          (prodE (legHS S g) (g.t / N) N * fwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) i) ∧
      bwdG (S.comb μ₀) ((g.refine N ++ l).map (SStep.toG S (G0 (m * R)))) i =
        (bwdG (S.comb μ₀) (l.map (SStep.toG S (G0 (m * R)))) i *
          (prodE (legHS S g) (g.t / N) N)ᴴ) *
          (if g.fold = i ∧ g.left = false then imp g.A else 1) := by
  obtain ⟨h1, h2⟩ := words_stepsS S μ₀ hg (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) l i N
  rw [SLeg.refine, List.cons_append, List.map_cons, fwdG, bwdG, h1, h2]
  have e1 : ufG (S.comb μ₀) (SStep.toG S (G0 (m * R)) g.last) = 1 := by
    show exp ((-(Complex.I * (0 : ℝ))) • _) = _; simp
  have e2 : ubG (S.comb μ₀) (SStep.toG S (G0 (m * R)) g.last) = 1 := by
    show exp ((Complex.I * (0 : ℝ)) • _) = _; simp
  rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

/-- **Constant steps approximate every branch of the driven word.** -/
lemma words_nearS (S : ShapeModel m R L) (μ₀ : Fin m → Fin R → ℂ) {ℓ b : ℝ} (hℓ : 0 ≤ ℓ)
    (hb : S.flat.v ≤ b) {N : ℕ} (hN : N ≠ 0) {U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ}
    (i : Fin (P + 1)) : ∀ l : List (SLeg m R P), (∀ g ∈ l, g.Good ℓ) → PropsS S l U →
      (‖fwdS U l i‖ ≤ 1 ∧ ‖bwdS U l i‖ ≤ 1) ∧
      (‖fwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map (SStep.toG S (G0 (m * R)))) i‖ ≤ 1 ∧
        ‖bwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map (SStep.toG S (G0 (m * R)))) i‖ ≤ 1) ∧
      ‖fwdS U l i - fwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map
          (SStep.toG S (G0 (m * R)))) i‖ ≤ ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N ∧
        ‖bwdS U l i - bwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map
          (SStep.toG S (G0 (m * R)))) i‖ ≤ ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨⟨h0, h0⟩, ⟨h0, h0⟩, by simp [fwdS, fwdG], by simp [bwdS, bwdG]⟩
  | cons g l ih =>
    intro hl hU
    have hg := hl g List.mem_cons_self
    have hUg := hU g List.mem_cons_self
    have hH : ∀ s, (legHS S g s).IsHermitian := fun s => herm_HS S (hg.1 s) _
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      fun g hg => hU g (List.mem_cons_of_mem _ hg)
    have h2 := hUg.sub_prodE_le g.t_nonneg (fun s _ => hH s) (legHS_lip S hg hℓ hb)
      (by positivity) hN
    have h3 := hUg.norm_le g.t_nonneg fun s _ => hH s
    have h4 : ‖prodE (legHS S g) (g.t / N) N‖ ≤ 1 := norm_prodE N fun j _ => hH _
    have h3' := (l2_opNorm_conjTranspose (U g)).trans_le h3
    have h4' := (l2_opNorm_conjTranspose (prodE (legHS S g) (g.t / N) N)).trans_le h4
    have h2' : ‖(U g)ᴴ - (prodE (legHS S g) (g.t / N) N)ᴴ‖ ≤ ℓ * (1 + b) * g.t ^ 2 / N := by
      rw [← conjTranspose_sub]; exact (l2_opNorm_conjTranspose _).trans_le h2
    have ht : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    have hs := steps_arith hℓ hb0 ht g.t_nonneg (N.cast_nonneg (α := ℝ))
    have o1 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = true)
    have o2 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = false)
    have hz : ∀ X : Matrix (Occ m L) (Occ m L) ℂ, ‖X - X‖ ≤ 0 := fun X => by simp
    obtain ⟨w1, w2⟩ := words_refineS S μ₀ hH N (l.flatMap (SLeg.refine N)) i
    rw [List.flatMap_cons, w1, w2, List.map_cons, List.sum_cons, fwdS, bwdS]
    refine ⟨⟨mul_contr o1 (mul_contr h3 a1), mul_contr (mul_contr a2 h3') o2⟩,
      ⟨mul_contr o1 (mul_contr h4 a3), mul_contr (mul_contr a4 h4') o2⟩, ?_, ?_⟩
    · have := sub_mul_le (mul_contr h3 a1) o1 (hz _) (sub_mul_le a1 h4 h2 a5)
      linarith
    · have := sub_mul_le o2 (mul_contr a4 h4') (sub_mul_le h3' a4 a6 h2') (hz _)
      linarith

/-- **Constant steps approximate the correlator with continuous amplitudes.** -/
lemma corrS_sub_le (S : ShapeModel m R L) {μ₀ : Fin m → Fin R → ℂ} {β ℓ b T : ℝ} (hβ : 0 ≤ β)
    (hℓ : 0 ≤ ℓ) (hb : S.flat.v ≤ b) {N : ℕ} (hN : N ≠ 0) {h₀ : IOp m} (hh : h₀.IsHermitian)
    {l : List (SLeg m R P)} (hl : ∀ g ∈ l, g.Good ℓ) (hT : (l.map fun g => g.t).sum ≤ T)
    {U : SLeg m R P → Matrix (Occ m L) (Occ m L) ℂ} (hU : PropsS S l U) :
    ‖corrS S β h₀ μ₀ l U - corrSh S β h₀ μ₀ (l.flatMap (SLeg.refine N))‖ ≤
      4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h1 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  have hH := herm_HS S hh μ₀
  obtain ⟨hpos, him⟩ := partition_pos hH hβ
  have h0 : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have h := fun i => words_nearS S μ₀ hℓ hb hN i l hl hU
  obtain ⟨a1, a2, a3⟩ := oP_near (P + 1) (fun k => bwdS U l k * fwdS U l k)
    (fun k => bwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map (SStep.toG S (G0 (m * R)))) k *
      fwdG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map (SStep.toG S (G0 (m * R)))) k)
    (fun k => mul_contr (h k).1.2 (h k).1.1) (fun k => mul_contr (h k).2.1.2 (h k).2.1.1)
    fun k => sub_mul_le (h k).1.1 (h k).2.1.2 (h k).2.2.2 (h k).2.2.1
  have hn : Near (heat (S.HS h₀ μ₀) β) _ (CwS U l * heat (S.HS h₀ μ₀) β)
      (CwG (S.comb μ₀) ((l.flatMap (SLeg.refine N)).map (SStep.toG S (G0 (m * R)))) *
        heat (S.HS h₀ μ₀) β) :=
    ⟨_, 1, _, 1, by simp [CwS], by simp [CwG], a1, h1, a2, h1, a3, by simp; positivity⟩
  have h2 : ‖(heat (S.HS h₀ μ₀) β).trace‖ = (heat (S.HS h₀ μ₀) β).trace.re := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  have e : HW (S.comb μ₀) h₀ (fun _ => 1) = S.HS h₀ μ₀ := (S.HS_eq h₀ μ₀).symm
  rw [corrS, corrSh, corrG, e, ← sub_div, norm_div, h2, div_le_iff₀ hpos]
  refine (hn.trace_le hH hβ).trans ?_
  have := N.cast_nonneg (α := ℝ)
  calc _ = 4 * (P + 1) * (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N) *
        (heat (S.HS h₀ μ₀) β).trace.re := by push_cast; ring
    _ ≤ _ := by gcongr

lemma steps_okS {g : SLeg m R P} {ℓ : ℝ} (hg : g.Good ℓ) (τ : ℝ) (hτ : 0 ≤ τ) : ∀ k : ℕ,
    (∀ s ∈ g.steps τ hτ k, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((g.steps τ hτ k).map (·.t)).sum = k * τ
  | 0 => by simp [SLeg.steps]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := steps_okS hg τ hτ k
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hg.1 _, norm_one_matrix_le⟩
      · exact h1 s hs
    · rw [SLeg.steps, List.map_cons, List.sum_cons, h2]; push_cast; ring

lemma refine_okS {ℓ : ℝ} {N : ℕ} (hN : N ≠ 0) : ∀ l : List (SLeg m R P), (∀ g ∈ l, g.Good ℓ) →
    (∀ s ∈ l.flatMap (SLeg.refine N), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((l.flatMap (SLeg.refine N)).map (·.t)).sum = (l.map (·.t)).sum
  | [], _ => by simp
  | g :: l, h => by
    have hg := h g List.mem_cons_self
    obtain ⟨h1, h2⟩ := refine_okS hN l fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨h3, h4⟩ := steps_okS hg (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) N
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.flatMap_cons] at hs
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨hg.1 _, hg.2.1⟩
        · exact h3 s hs
      · exact h1 s hs
    · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      rw [List.flatMap_cons, List.map_append, List.sum_append, h2, SLeg.refine, List.map_cons,
        List.sum_cons, h4, List.map_cons, List.sum_cons]
      show 0 + _ + _ = _
      field_simp; ring

/-! ### The continuous bath -/

variable {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ} {β T : ℝ}

/-- `c` is the correlator of the continuous shape bath with joint density `Γ` for the legs `l`
    with amplitudes `μ_{αr}(s)`, in the thermal state of `H_S(h₀, μ₀)`: the limit over discrete
    shape baths that approximate `Γ` of the correlators given by Schrödinger's equation. -/
def IsShapeCorrG (Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ) (β T : ℝ) (h₀ : IOp m)
    (μ₀ : Fin m → Fin R → ℂ) (l : List (SLeg m R P)) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (S : ShapeModel m R L), Approximates S.flat Γ β T ε →
    ∀ U, PropsS S l U → ‖corrS S β h₀ μ₀ l U - c‖ ≤ κ

/-- A quantity attached to shape baths that is determined to any precision by closeness to `Γ`
    has a limit. -/
lemma exists_limitS (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (Q : ∀ L, ShapeModel m R L → ℂ → Prop) (hQ : ∀ L S, ∃ x, Q L S x)
    (h : ∀ κ > 0, ∃ z : ℂ, ∃ ε > 0, ∀ L S, Approximates (ShapeModel.flat S) Γ β T ε →
      ∀ x, Q L S x → ‖x - z‖ ≤ κ) :
    ∃ c : ℂ, ∀ κ > 0, ∃ ε > 0, ∀ L S, Approximates (ShapeModel.flat S) Γ β T ε →
      ∀ x, Q L S x → ‖x - c‖ ≤ κ := by
  choose! z ε hε hz using h
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hcauchy : CauchySeq fun n : ℕ => z (1 / (n + 1)) := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n k N hn' hk'
      obtain ⟨L, S, hS⟩ := exists_shape (R := R) hi hp (β := β) (T := T)
        (lt_min (hε _ (hn n)) (hε _ (hn k)))
      obtain ⟨x, hx⟩ := hQ L S
      have a1 := hz _ (hn n) L S (hS.mono (min_le_left _ _)) x hx
      have a2 := hz _ (hn k) L S (hS.mono (min_le_right _ _)) x hx
      have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 1) ≤ 1 / (N + 1) := fun j hj => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [dist_eq_norm]
      calc _ = ‖(x - z (1 / (k + 1))) - (x - z (1 / (n + 1)))‖ := by congr 1; ring
        _ ≤ 1 / (N + 1) + 1 / (N + 1) :=
          norm_sub_le_of_le (a2.trans (b k hk')) (a1.trans (b n hn'))
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun κ hκ => ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
  set n := max N N' with hndef
  refine ⟨_, hε _ (hn n), fun L S hS x hx => ?_⟩
  have a1 := hz _ (hn n) L S hS x hx
  have a2 := (hN n (le_max_left _ _)).le
  rw [dist_eq_norm] at a2
  have a3 : (1 : ℝ) / (n + 1) ≤ κ / 2 := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
    have : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right N N'
    linarith
  calc ‖x - c‖ = ‖(x - z (1 / (n + 1))) + (z (1 / (n + 1)) - c)‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_add_le_of_le (a1.trans a3) a2
    _ = κ := by ring

variable {h₀ : IOp m} {μ₀ : Fin m → Fin R → ℂ} {l : List (SLeg m R P)} {ℓ : ℝ}

/-- Two shape baths close to `Γ` have close kernels. -/
lemma close_of_approx {L L' : ℕ} {S : ShapeModel m R L} {S' : ShapeModel m R L'} {e : ℝ}
    (hS : Approximates S.flat Γ β T e) (hS' : Approximates S'.flat Γ β T e) :
    Fam.Close (physFam S.flat) (physFam S'.flat) β T (2 * e) := by
  intro α α' s u hs hsT hu huβ
  have a1 := hS α α' s u hs hsT hu huβ
  have a2 := hS' α α' s u hs hsT hu huβ
  calc _ = ‖((physFam S'.flat).K β α α' s u - KΓ Γ β s u α α') -
        ((physFam S.flat).K β α α' s u - KΓ Γ β s u α α')‖ := by congr 1; ring
    _ ≤ e + e := norm_sub_le_of_le a2 a1
    _ = _ := by ring

/-- **The correlator with continuous amplitudes exists** for every positive integrable joint
    density. -/
theorem exists_corrSG (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hμ₀ : ∀ α r, ‖μ₀ α r‖ ≤ 1) (hβ : 0 < β) (hT : 0 ≤ T) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) : ∃ c, IsShapeCorrG Γ β T h₀ μ₀ l c := by
  set W : ℝ := 4 * m * (P + 1) * (T + β)
  obtain ⟨c, hc⟩ := exists_limitS hi hp (β := β) (T := T)
    (fun L S x => ∃ U, PropsS S l U ∧ x = corrS S β h₀ μ₀ l U)
    (fun L S => by obtain ⟨U, hU⟩ := exists_propsS S hℓ hl; exact ⟨_, U, hU, rfl⟩) (fun κ hκ => by
      have hb := bΓ_nonneg Γ
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2) / (κ / 2))
      have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      have hNne : N ≠ 0 := by rintro rfl; simp at hN0
      obtain ⟨r1, r2⟩ := refine_okS hNne l hl
      obtain ⟨e, he, h⟩ := exists_err (R * W) (show 0 < min (κ / 2) (1 / 4) / 2 by positivity)
      set e₁ := min 1 e with he₁
      have he₁0 : 0 < e₁ := lt_min one_pos he
      obtain ⟨L₀, S₀, hS₀⟩ := exists_shape (R := R) hi hp (β := β) (T := T) he₁0
      refine ⟨auxSh (physFam S₀.flat) β h₀ μ₀ (l.flatMap (SLeg.refine N)), e₁, he₁0, ?_⟩
      rintro L S hS _ ⟨U, hU, rfl⟩
      have hRW : R ^ 2 * (2 * e₁) * W ^ 2 = 2 * (e₁ * (R * W) ^ 2) := by ring
      have hRW0 : 0 ≤ e₁ * (R * W) ^ 2 := by positivity
      have hee : e₁ * (R * W) ^ 2 ≤ e * (R * W) ^ 2 := by gcongr; exact min_le_right _ _
      have hm1 := min_le_left (κ / 2) (1 / 4)
      have hm2 := min_le_right (κ / 2) (1 / 4)
      have a1 := (shapes_steps S (close_of_approx hS hS₀) (by positivity) hμ₀ H hh hβ
        (l.flatMap (SLeg.refine N)) r1 (r2.trans_le hlT) (by rw [hRW]; linarith)).2
      have a2 := corrS_sub_le S (μ₀ := μ₀) hβ.le hℓ (v_le_bΓ hi hβ.le hT hS (min_le_left _ _)) hNne
        hh hl
        hlT hU
      have a3 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ κ / 2 := by
        rw [div_lt_iff₀ (by positivity)] at hN
        rw [mul_div_assoc', div_le_iff₀ hN0]; linarith
      rw [hRW] at a1
      rw [norm_sub_rev] at a1
      linarith [norm_sub_le_norm_sub_add_norm_sub (corrS S β h₀ μ₀ l U)
        (corrSh S β h₀ μ₀ (l.flatMap (SLeg.refine N)))
        (auxSh (physFam S₀.flat) β h₀ μ₀ (l.flatMap (SLeg.refine N)))])
  exact ⟨c, fun κ hκ => by
    obtain ⟨e, he, h⟩ := hc κ hκ
    exact ⟨e, he, fun L S hS U hU => h L S hS _ ⟨U, hU, rfl⟩⟩⟩

/-- **Error bound for a rule of the joint density, amplitudes `λ_{αr}(s)`.** If `q` reproduces the
    kernels of the joint density `Γ` of the `m R` operators `B_{αr}` up to `ε`, the auxiliary
    model whose couplings follow the amplitudes of `N` constant steps for each leg gives the
    correlator up to `4 R² ε W² + 4 (P + 1) ℓ (1 + b) T²/N`, `W = 4 m (P + 1)(T + β)`, where `b`
    depends only on `Γ`. -/
theorem shapesG_quad (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hμ₀ : ∀ α r, ‖μ₀ α r‖ ≤ 1) (hβ : 0 < β) (hT : 0 ≤ T) {ε : ℝ} {q : List (ℂ × ℂ)}
    (hq : IsQuad Γ β T ε q) (hε : 0 ≤ ε)
    (h1 : 4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsShapeCorrG Γ β T h₀ μ₀ l c) :
    auxValF (mix (ruleFam Γ q) μ₀ μ₀) β h₀ ([] : List (FStep m P)) ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 →
      ‖auxSh (ruleFam Γ q) β h₀ μ₀ (l.flatMap (SLeg.refine N)) - c‖ ≤
        4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have key : ∀ N : ℕ, N ≠ 0 → ∀ κ > 0,
      auxValF (mix (ruleFam Γ q) μ₀ μ₀) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxSh (ruleFam Γ q) β h₀ μ₀ (l.flatMap (SLeg.refine N)) - c‖ ≤
        4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
    intro N hN κ hκ
    set W : ℝ := 4 * m * (P + 1) * (T + β)
    obtain ⟨r1, r2⟩ := refine_okS hN l hl
    obtain ⟨e, he, h⟩ := exists_err W (show 0 < min (κ / 2) (1 - 4 * (R ^ 2 * ε * W ^ 2)) from
      lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    have hR : (0 : ℝ) < R ^ 2 + 1 := by positivity
    set a := min (e / (R ^ 2 + 1)) (min e' (1 / (R ^ 2 + 1))) with ha
    have ha0 : 0 < a := lt_min (by positivity) (lt_min he' (by positivity))
    have hRa : ∀ y : ℝ, 0 ≤ y → a ≤ y / (R ^ 2 + 1) → (R : ℝ) ^ 2 * a ≤ y := fun y hy hay => by
      rw [le_div_iff₀ hR] at hay; nlinarith
    have ha1 : (R : ℝ) ^ 2 * a ≤ e := hRa e he.le (min_le_left _ _)
    have ha2 : a ≤ 1 := by
      have : a ≤ 1 / (R ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
      refine this.trans ?_
      rw [div_le_one hR]; nlinarith
    obtain ⟨L, S, hS⟩ := exists_shape (R := R) hi hp (β := β) (T := T) ha0
    obtain ⟨U, hU⟩ := exists_propsS S hℓ hl
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hW : 0 ≤ W ^ 2 := sq_nonneg _
    have c1 : R ^ 2 * (ε + a) * W ^ 2 ≤ R ^ 2 * ε * W ^ 2 + e * W ^ 2 := by nlinarith
    obtain ⟨a1, a2⟩ := shapes_steps S (hq.close hS) (by positivity) hμ₀ H hh hβ
      (l.flatMap (SLeg.refine N)) r1 (r2.trans_le hlT) (by linarith)
    have a3 := h' L S (hS.mono ((min_le_right _ _).trans (min_le_left _ _))) U hU
    have a4 := corrS_sub_le S (μ₀ := μ₀) hβ.le hℓ (v_le_bΓ hi hβ.le hT hS ha2) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxSh (ruleFam Γ q) β h₀ μ₀ (l.flatMap (SLeg.refine N)))
      (corrSh S β h₀ μ₀ (l.flatMap (SLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrSh S β h₀ μ₀ (l.flatMap (SLeg.refine N)))
      (corrS S β h₀ μ₀ l U) c
    linarith
  exact ⟨(key 1 one_ne_zero 1 one_pos).1, fun N hN =>
    le_of_forall_pos_le_add fun κ hκ => (key N hN κ hκ).2⟩

/-- **Proposition 3(b), sectorial joint density, amplitudes `λ_{αr}(s)`.** Let the joint density
    `Γ` of the `m R` operators `B_{αr}` be sectorial and positive on the real axis,
    `W = 4m(P + 1)(T + β) ≥ 1` and `W_R = R W`. For Lipschitz amplitudes `|λ_{αr}(s)| ≤ 1` and
    impurity Hamiltonians on `P + 1` folds the correlator exists, and at most `K log²(W_R/δ)`
    nodes of a rule for `Γ` and `N ≥ K (P + 1) ℓ T²/δ` constant steps for each leg give it up to
    `δ` in the auxiliary model whose couplings follow the amplitudes of the steps, of dimension
    at most `4^(K (P + 1) m R log²(W_R/δ))`. `K` depends only on `Γ`. -/
theorem shapesG_full (hR : 0 < R) {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2 ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin (m * R)))) : ℝ) ≤
          4 ^ (K * ((P + 1) * (m * R)) * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2) ∧
        ∀ (h₀ : IOp m) (μ₀ : Fin m → Fin R → ℂ) (l : List (SLeg m R P)) (ℓ : ℝ),
          pp m * h₀ = h₀ * pp m → h₀.IsHermitian → (∀ α r, ‖μ₀ α r‖ ≤ 1) → 0 ≤ ℓ →
          (∀ g ∈ l, g.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsShapeCorrG Γ β T h₀ μ₀ l c ∧
            auxValF (mix (ruleFam Γ q) μ₀ μ₀) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxSh (ruleFam Γ q) β h₀ μ₀ (l.flatMap (SLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := sectorial_rules G
  have hi := sectorial_int G
  have hb := bΓ_nonneg Γ
  refine ⟨K + 6 + 8 * (1 + bΓ Γ), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hWW : 4 * ((m : ℝ) * R) * (P + 1) * (T + β) = R * W := by rw [hWdef]; ring
  have hW' : 1 ≤ 4 * ((m : ℝ) * R) * (P + 1) * (T + β) := by rw [hWW]; nlinarith
  obtain ⟨q, h1, h2, h3⟩ := hr _ δ hW' hδ hδ2
  have hx := log_ge hW' hδ hδ2
  refine ⟨q, h2, h1.trans (by gcongr; linarith), (card_shapes_le hR (by nlinarith) h1).trans ?_,
    fun h₀ μ₀ l ℓ H hh hμ₀ hℓ hl hlT => ?_⟩
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : K + 6 ≤ K + 6 + 8 * (1 + bΓ Γ) := by linarith
    gcongr
  obtain ⟨c, hc⟩ := exists_corrSG hi hp hμ₀ hβ hT H hh hℓ hl hlT
  have hW0 : 0 < W := by linarith
  have e1 : 4 * (R ^ 2 * (δ / (16 * (4 * ((m : ℝ) * R) * (P + 1) * (T + β)) ^ 2)) * W ^ 2) =
      δ / 4 := by
    rw [hWW]; field_simp; ring
  obtain ⟨a1, a2⟩ := shapesG_quad hi hp hμ₀ hβ hT (h3 β T) (by positivity) (by rw [e1]; linarith)
    H hh hℓ hl hlT hc
  refine ⟨c, hc, a1, fun N hN hNK => (a2 N hN).trans ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have h4 : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have h5 : 8 * (1 + bΓ Γ) * ((P + 1) * ℓ * T ^ 2) ≤
        (K + 6 + 8 * (1 + bΓ Γ)) * ((P + 1) * ℓ * T ^ 2) := by gcongr; linarith
    linarith
  rw [e1]; linarith

end ImpurityComplexity.Shapes
