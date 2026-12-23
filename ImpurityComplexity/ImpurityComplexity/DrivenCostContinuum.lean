import ImpurityComplexity.DrivenContinuumFolds
import ImpurityComplexity.FloquetCostExp
import ImpurityComplexity.SmoothCost

/-! # The number of operations of Proposition 3 against the continuum correlator

`frz_cost`: one program computes the auxiliary correlator with frequencies frozen on the steps up
to `δ`, given the sizes of numerator and denominator; `sizes_continuum` gives these sizes for the
refined legs of a continuous bath with moving levels. `floquet_cost_continuum` is
`floquet_cost_moving_exp` with the error bounded against every correlator of the continuous bath
(`IsDrivenCorrCF`). `band_core` is the same for rescaled bands `α(v) x + μ(v)`, and
`band_cost_continuum`, `band_cost_exp` put the count of Proposition 3(a) in the form of Theorem 1:
`exp (K (P + 1) m log² Y)` times a polynomial in the number of steps, `B` and `ℓ_b`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate Arith
open MeasureTheory
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## Sizes of numerator and denominator in the continuum -/

/-- **Sizes for a bath with moving levels.** If the auxiliary modes with frequencies frozen on the
    `N` steps per leg reproduce the driven kernel of a discrete bath with Lipschitz levels up to
    `η`, `η W² < 1/4`, the denominator is at least `e^{-β‖h₀‖}/2` and the numerator at most twice
    the denominator. -/
lemma sizes_folds (G' : Fam J m) (D : DiscreteModel m L) {E : ℝ → Fin L → ℝ} {ℓE : ℝ}
    (hℓE : 0 ≤ ℓE) (hE : LevLip E ℓE) {β ℓ b T η : ℝ} (hβ : 0 < β) (hb : D.v ≤ b)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FLeg m P)}
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hT : durF l ≤ T) (W : ℝ → J → ℂ) {N : ℕ} (hN : N ≠ 0)
    (hη : 0 ≤ η) (hs : η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (fzA W (l.flatMap (FLeg.refine N))) s -
        phA (fzA W (l.flatMap (FLeg.refine N))) s') u - kerB D E β α α' s s' u‖ ≤ η) :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValG G' β h₀ (frz G' W (l.flatMap (FLeg.refine N)))‖ ≤
        2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
  set r := l.flatMap (FLeg.refine N)
  set l' := l.map (·.toLeg)
  have hl' : ∀ g ∈ l', g.Good ℓ := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact hl g' hg'
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hT
  have hlT : durL l' ≤ T := hT
  have hgT : ∀ g ∈ l', g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hlT
  set C0 : ℝ := 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 with hC0d
  have hC0 : 0 ≤ C0 := by positivity
  have hgap : 0 < 1 / 4 - η * Wd ^ 2 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (C0 / (1 / 4 - η * Wd ^ 2))
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hMne : M ≠ 0 := by rintro rfl; simp at hM0
  have hNM : N * M ≠ 0 := Nat.mul_ne_zero hN hMne
  have hK0 : (0 : ℝ) < (N * M : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hNM
  have hMK : (M : ℝ) ≤ (N * M : ℕ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    push_cast; nlinarith
  have hC : C0 / (N * M : ℕ) ≤ 1 / 4 - η * Wd ^ 2 := by
    rw [div_lt_iff₀ hgap] at hM
    rw [div_le_iff₀ hK0]
    nlinarith
  set δ : ℝ := ℓE * T / (N * M : ℕ) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set η' : ℝ := η + b ^ 2 * (2 * δ * T) with hη'
  have hη'0 : 0 ≤ η' := by positivity
  have e1 : C0 / (N * M : ℕ) = 4 * (b ^ 2 * (2 * δ * T)) * Wd ^ 2 := by
    rw [hδ, hC0d]; field_simp; ring
  have hsm : η' * Wd ^ 2 ≤ 1 / 4 := by
    rw [e1] at hC
    nlinarith
  set d := dfineF (base D G') N M E W l
  set dD := dfine N M E W l'
  have hdD : d.map (·.toD) = dD := dfineF_toD _ N M E W l
  have hd : ∀ s ∈ d, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := fun s hs =>
    dfine_ok (N := N) (M := M) E W l' hl' s.toD (by
      show s.toD ∈ dD; rw [← hdD]; exact List.mem_map_of_mem hs)
  have hdur : durG d ≤ T := by
    show dur (d.map (·.toD)) ≤ T
    rw [hdD, dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne]; exact hlT
  have hsp := gsplit_dfineF G' (c := base D G') rfl rfl hN hMne E W l
  have hph := (phA_gsplit hsp).2
  have hc0 : DClose D β G' η' dD := by
    intro s s' hs' hss hsd α α' u hu huβ
    have hsT : s ≤ durL l' := by
      rw [dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne] at hsd; exact hsd
    have w1 : phW dD s - phW dD s' = phA (fzA W r) s - phA (fzA W r) s' := by
      have e : ∀ x, phW dD x = phA (fzA W r) x := fun x => by
        have : phW dD x = phA (wA d) x := by
          rw [← hdD, phW, phase_eq_phA, List.map_map]; rfl
        rw [this, hph x, wA_frz]
      rw [e, e]
    have k1 := hK α α' s s' u hs' hss hsT hu huβ
    rw [← w1] at k1
    set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => E v p) s -
      Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)
    have hθ : ∀ p, ‖(phE dD s - phE dD s') p - θ p‖ ≤ 2 * δ * T := by
      intro p
      have hcont : Continuous fun v => (E v p : ℂ) := by
        refine Complex.continuous_ofReal.comp ?_
        refine (LipschitzWith.of_dist_le_mul (K := ℓE.toNNReal) fun v v' => ?_).continuous
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hℓE]; exact hE p v v'
      have tr := dfine_track hN hMne E W p hℓE (hE p) l' hgT
      have hsd2 : s ≤ durA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) := by
        rw [← dur_eq_durA]; exact hsd
      have a1 := phA_track hcont hδ0 _ tr s (hs'.trans hss) hsd2
      have a2 := phA_track hcont hδ0 _ tr s' hs' (hss.trans hsd2)
      rw [prim_eq] at a1 a2
      have e : (phE dD s - phE dD s') p - θ p =
          (phA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s p -
            ((Rescaled.prim (fun v => E v p) s : ℝ) : ℂ)) -
          (phA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s' p -
            ((Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) := by
        simp only [phE, θ, Pi.sub_apply]
        rw [phase_eq_phA, phase_eq_phA]; push_cast; ring
      rw [e]
      refine (norm_sub_le_of_le a1 a2).trans ?_
      have : s ≤ T := hsT.trans hlT
      nlinarith
    have hr1 : ∀ p, ((phE dD s - phE dD s') p).im = 0 := fun p => by
      have a1 := phase_im (fun x p => (x.e p : ℂ)) p dD (fun x _ => by simp) s
      have a2 := phase_im (fun x p => (x.e p : ℂ)) p dD (fun x _ => by simp) s'
      simp only [Pi.sub_apply, Complex.sub_im, phE, a1, a2, sub_zero]
    have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
    have k2 := KD_phys_sub D hu huβ α α' (by positivity) hr1 hr2 hθ
    have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have k3 : D.v ^ 2 * (2 * δ * T) ≤ b ^ 2 * (2 * δ * T) := by gcongr
    calc _ = ‖(G'.KD β α α' (phW dD s - phW dD s') u - kerB D E β α α' s s' u) +
          ((physFam D).KD β α α' θ u - (physFam D).KD β α α' (phE dD s - phE dD s') u)‖ := by
          congr 1; simp only [kerB, θ]; abel
      _ ≤ η + b ^ 2 * (2 * δ * T) := norm_add_le_of_le k1 (k2.trans k3)
  have hc : DClose D β G' η' (d.map (·.toD)) := by rw [hdD]; exact hc0
  obtain ⟨b1, b2⟩ := auxValG_bounds D G' H hh hβ d hd hdur hη'0
    (GClose.of_levels D G' (dfineF_cp _ N M E W l) hc) hsm
  have e2 : auxValG G' β h₀ d = auxValG G' β h₀ (frz G' W r) := by
    unfold auxValG; rw [auxProdG_gsplit G' hsp]
  rw [e2] at b2
  exact ⟨b1, b2⟩

/-- **Sizes for the continuous bath with moving levels.** If the auxiliary modes with frequencies
    frozen on the `N` steps per leg reproduce the driven kernel `J(s, s', u)` up to `η`,
    `η W² < 1/4`, the denominator is at least `e^{-β‖h₀‖}/2` and the numerator at most twice the
    denominator. -/
lemma sizes_continuum (G' : Fam J m) {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ → ℝ → ℝ}
    {β T ℓ η : ℝ} (hi : Integrable fun x : ℝ => Γ x) (hA : Approximable Γ ε β T) (hβ : 0 < β)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ)
    {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : durF l ≤ T) (W : ℝ → J → ℂ)
    {N : ℕ} (hN : N ≠ 0) (hη : 0 ≤ η) (hs : η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (fzA W (l.flatMap (FLeg.refine N))) s -
        phA (fzA W (l.flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u ε s s' α α'‖ ≤ η) :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValG G' β h₀ (frz G' W (l.flatMap (FLeg.refine N)))‖ ≤
        2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hgap : 0 < 1 / 4 - η * Wd ^ 2 := by linarith
  set ηB : ℝ := min 1 ((1 / 4 - η * Wd ^ 2) / (2 * (Wd ^ 2 + 1)))
  have hB0 : 0 < ηB := lt_min one_pos (by positivity)
  have hB1 : ηB ≤ 1 := min_le_left _ _
  have hB2 : ηB * Wd ^ 2 < 1 / 4 - η * Wd ^ 2 := by
    have h : ηB ≤ (1 / 4 - η * Wd ^ 2) / (2 * (Wd ^ 2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨L, D, E, ℓE, U, h1, h2, h3, -⟩ := exists_drivenCF hA hℓ hl hB0
  have hb := v_leC hi hβ.le hT0 h3 hB1
  refine sizes_folds G' D h1 h2 hβ hb H hh hl hlT W hN (η := η + ηB) (by positivity)
    (by nlinarith) ?_
  intro α α' s s' u k1 k2 k3 k4 k5
  have a1 := hK α α' s s' u k1 k2 k3 k4 k5
  have a2 := h3 α α' s s' u k1 k2 (k3.trans hlT) k4 k5
  rw [norm_sub_rev] at a2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)

/-! ## The program with frozen frequencies -/

section program

variable {Ω : Type u}

/-- The left ends of the steps `l`, as functions of the instance. -/
def lefts : List (Ω → FStep m P) → List (Ω → ℝ)
  | [] => []
  | _ :: r => (fun ω => (r.map fun s => (s ω).t).sum) :: lefts r

lemma mem_frzΩ_lefts {G' : Fam J m} {wf : Ω → ℝ → J → ℂ} :
    ∀ {l : List (Ω → FStep m P)} {s : Ω → GStep m 0 P J}, s ∈ frzΩ G' wf l →
      ∃ τ ∈ lefts l, ∀ ω, (s ω).w = wf ω (τ ω)
  | [], _, h => by simp [frzΩ] at h
  | _ :: r, _, h => by
    rw [frzΩ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, fun ω => rfl⟩
    · obtain ⟨τ, h1, h2⟩ := mem_frzΩ_lefts h
      exact ⟨τ, List.mem_cons_of_mem _ h1, h2⟩

/-- **The number of operations with frozen frequencies.** Let the frequencies, couplings and
    thermal factors of the modes `G'` and the frozen frequencies `wf(s_j)` of the steps be computed
    in at most `c` operations each, with frequencies in the sectors and of size at most `E`,
    couplings `b` at most `μ`, and let the denominator be at least `e^{-β‖h₀‖}/2` and the numerator
    at most twice the denominator. One program computes the auxiliary correlators up to `δ` in
    `N³ (J + 2)(c' + 32 (g (T + β) + 2) U)` operations, `c' = 211 + 18 (2c + 12)`,
    `N = 4^{(P + 1)(m + M m)}`, `g = gQ`. -/
theorem frz_cost {M : ℕ} {G' : Fam (Lex (Fin M × Fin m)) m} {S : Set (Ω → ℂ)} {c : ℕ}
    {β T δ B E μ : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FStep m P)}
    {wf : Ω → ℝ → Lex (Fin M × Fin m) → ℂ} (hβ : 0 < β) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (hB : 0 ≤ B) (hE : 0 ≤ E) (hμ0 : 0 ≤ μ)
    (KG : KnownG S c β (fun _ => G') (frzΩ G' wf l)) (hSβ : (fun _ => (β : ℂ)) ∈ S)
    (hSh : mEnt h₀ ⊆ S) (hSl : ∀ s ∈ l, stepIn s ⊆ S) (hgw : ∀ i, ‖G'.w i‖ ≤ E)
    (hgs : ∀ i, |(G'.w i).im| ≤ |(G'.w i).re|) (hga : ∀ α i, ‖G'.a α i‖ ≤ 1)
    (hgb : ∀ α i, ‖G'.b α i‖ ≤ μ) (hw : ∀ ω s i, ‖wf ω s i‖ ≤ E) (H : Admissible T B h₀ l)
    (hsz : ∀ ω, Real.exp (-β * ‖h₀ ω‖) / 2 ≤ ‖auxValF G' β (h₀ ω) ([] : List (FStep m P))‖ ∧
      ‖auxValG G' β (h₀ ω) (frz G' (wf ω) (l.map (· ω)))‖ ≤
        2 * ‖auxValF G' β (h₀ ω) ([] : List (FStep m P))‖) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + M * m))) ^ 3 * ((l.length + 2) *
        ((211 + 18 * (2 * c + 12) : ℕ) + 32 * (gQ m P M B E μ * (T + β) + 2) *
          (l.length + 2 * (gQ m P M B E μ * (T + β)) + (1 + β * B) + Real.log (1 / δ) + 12))) ∧
      ∀ ω, ‖z ω - auxCorrG G' β (h₀ ω) (frz G' (wf ω) (l.map (· ω)))‖ ≤ δ := by
  classical
  set lG := frzΩ G' wf l with hlG
  have hl : ∀ s ∈ lG, stepIn (fun ω => (s ω).toFStep) ⊆ S ∧ SameKind fun ω => (s ω).toFStep := by
    intro s hs
    obtain ⟨s', hs', e, -⟩ := mem_frzΩ hs
    rw [e]
    exact ⟨hSl s' hs', H.kind s' hs'⟩
  have hgu : ∀ i, ‖gu β 0 (G'.w i)‖ ≤ 2 ∧ ‖gu β β (G'.w i)‖ ≤ 2 := fun i =>
    ⟨norm_gu_le le_rfl hβ.le (hgs i), norm_gu_le hβ.le le_rfl (hgs i)⟩
  set g := gQ m P M B E μ with hg
  have hg0 : 0 ≤ g := gQ_nonneg hB hE hμ0
  have gen0 : ∀ ω, ‖auxGenF ((fun _ => G') ω) P β false (h₀ ω) fun _ => 1‖ ≤ g := by
    intro ω
    have := norm_auxGenF_le G' β false (h₀ ω) (lam := fun _ => 1) (fun _ => by simp) zero_le_one
      hμ0 hgw hga hgb hgu (card_modeG P M m) rfl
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
      (card_modeG P M m) rfl
    have h2 : 2 * ((P : ℝ) + 1) * ‖(s ω).h‖ ≤ 2 * (P + 1) * B :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    refine ⟨?_, hA⟩
    rw [hg, gQ]; linarith
  have time : ∀ ω, (lG.map fun s => (s ω).t).sum ≤ T := fun ω => by
    rw [hlG, time_frzΩ]; exact H.time ω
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
    obtain ⟨b1, b2⟩ := hsz ω
    rw [← frzΩ_map] at b2
    refine ⟨le_trans ?_ b1, b2⟩
    have := mul_le_mul_of_nonneg_left (H.prep ω).2.2 hβ.le
    gcongr ?_ / 2
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨zc, k, hc, hkle, hval⟩ := cost_auxCorrG KG hβ.le hSβ hSh hl hg0 hT hz hz1 hδ hδ2 gen0
    gen1 time sizes
  refine ⟨zc, k, hc, ?_, fun ω => ?_⟩
  · have hlz : Real.log (1 / z₀) ≤ 1 + β * B := by
      have e : 1 / z₀ = 2 * Real.exp (β * B) := by
        rw [hz₀, neg_mul, Real.exp_neg]; field_simp
      rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      linarith
    rw [length_frzΩ] at hkle
    refine hkle.trans ?_
    have hG2 : 0 ≤ 32 * (g * (T + β) + 2) := by
      have := mul_nonneg hg0 (by linarith : 0 ≤ T + β); linarith
    have h1 : ((211 + 18 * (2 * c + 12) : ℕ) : ℝ) + 32 * (g * (T + β) + 2) * (l.length +
        2 * (g * (T + β)) + Real.log (1 / z₀) + Real.log (1 / δ) + 12) ≤
        ((211 + 18 * (2 * c + 12) : ℕ) : ℝ) + 32 * (g * (T + β) + 2) *
        (l.length + 2 * (g * (T + β)) + (1 + β * B) + Real.log (1 / δ) + 12) := by
      have := mul_le_mul_of_nonneg_left hlz hG2
      nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)
  · have a1 := hval ω
    rwa [frzΩ_map] at a1

end program

/-! ## Proposition 3(c) against the continuum correlator -/

section floquet

/-- The duration of the legs of one instance. -/
lemma durF_map {Ω : Type*} {T B ℓ : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)}
    (H : DriveAdmissible T B ℓ h₀ l) (ω : Ω) : durF (l.map (· ω)) ≤ T := by
  rw [durF_eq]; exact H.time' ω

/-- **Proposition 3(c), the number of operations against the continuous bath.** Under the
    hypotheses of `floquet_cost_moving`, one rule `q` with `K (1 + D) log² (1/ε)` complex momenta
    serves all driven legs: for a family of Lipschitz legs (`DriveAdmissible`) cut into `N` steps
    each, one program computes the correlator of the continuous bath with moving levels on
    `P + 1` folds, up to `δ + 4 η W² + 4 (P + 1) ℓ (1 + b) T² / N` for every `c` with
    `IsDrivenCorrCF`, `η ≥ ε + 24 K log (1/ε) ℓ_v T² / N`, `W = 4 m (P + 1) (T + β)`, in at most
    `exp ((50 + 13 K) (P + 1) m (1 + D) log² (1/ε))` times
    `(J + 2) (X + 2) (J + 2 X + β B + log (1/δ) + 13)` operations, `X = (1 + B + E)(T + β)`,
    `J = n (N + 1)` steps for `n` legs. The correlator exists. -/
theorem floquet_cost_continuum {m : ℕ} (hm : 0 < m) {S : Finset ℝ} (hπ : Real.pi ∈ S)
    (hπ' : -Real.pi ∈ S) (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC : 0 ≤ C) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (εc : ℝ → ℂ → ℂ) (εbar : ℂ → ℂ)
      (ψ : ℝ → ℂ → ℂ) (t D E ℓx ℓv : ℝ), 0 ≤ D → 0 ≤ E → 0 ≤ ℓv →
      Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      (∀ (z : ℂ) (s s' : ℝ),
        ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) →
      (∀ v x : ℝ, (εc v x).im = 0) →
      (∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|) →
      (∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
        ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|) →
      (∀ v, ∀ z ∈ Floquet.band S σ, ‖εc v z‖ ≤ E) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        ∀ (Ω : Type u) (P : ℕ) (β T δ B ℓ η : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P))
          (N : ℕ), 0 < β → 0 ≤ T → T ≤ t → 0 < δ → δ < 1 / 2 → 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → N ≠ 0 → 2 * (ℓv * T ^ 2 / N) ≤ 1 →
          ε + 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) ≤ η →
          η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4 →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputsQ Γ (εc 0) q β h₀
              (fun _ v i => εc v (knode q i)) (l.flatMap (famRefine N))) {z} k ∧
            (k : ℝ) ≤ Real.exp ((50 + 13 * K) * (P + 1) * m * (1 + D) * Real.log (1 / ε) ^ 2) *
              ((l.length * (N + 1) + 2) * ((1 + B + E) * (T + β) + 2) *
                (l.length * (N + 1) + 2 * ((1 + B + E) * (T + β)) + β * B +
                  Real.log (1 / δ) + 13)) ∧
            ∀ ω, (∃ c, IsDrivenCorrCF Γ (lev εc) β T (h₀ ω) (l.map (· ω)) c) ∧
              ∀ c, IsDrivenCorrCF Γ (lev εc) β T (h₀ ω) (l.map (· ω)) c →
                ‖z ω - c‖ ≤ δ + 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
                  4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  obtain ⟨K, hK, hQ⟩ := Floquet.quadrature_nodes
    (E := Matrix (Fin m) (Fin m) ℂ) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ εc εbar ψ t D E ℓx ℓv hD hE hℓv Bd hi hp hsupp hint hreal hx hlip hEb ε hε
    hε2 => ?_⟩
  obtain ⟨q, hlen, hnodes, hmass, hqε⟩ := hQ Γ (εc 0) εbar ψ t D hD Bd ε hε hε2
  refine ⟨q, hlen, fun Ω P β T δ B ℓ η h₀ l N hβ hT hTt hδ hδ2 hB hℓ H hN hδN hη hs => ?_⟩
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'| := fun x v v' => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hlip x (Or.inr (Complex.ofReal_im x)) v v')
  have hA : Approximable Γ (lev εc) β T := approximable hi hp hT hℓv
    (fun x y v hv => hx x y v ⟨hv.1, hv.2.trans hTt⟩) (fun x v v' => by
      refine (hlipR x v v').trans ?_
      have := mul_nonneg (mul_nonneg hℓv (abs_nonneg x)) (abs_nonneg (v - v'))
      linarith [show ℓv * (1 + |x|) * |v - v'| = ℓv * |v - v'| + ℓv * |x| * |v - v'| by ring])
  have hη0 : 0 ≤ η := by
    have : 0 ≤ 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) := by positivity
    linarith
  set G' := floqFam Γ (εc 0) q with hG'
  have hKer : ∀ ω, ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF (l.map (· ω)) → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (fzA (floqW q εc) ((l.map (· ω)).flatMap (FLeg.refine N))) s -
        phA (fzA (floqW q εc) ((l.map (· ω)).flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u (lev εc) s s' α α'‖ ≤ η := by
    intro ω α α' s s' u h1 h2 h3 h4 h5
    refine (floq_kernelF Bd hnodes (fun β u s s' a1 a2 a3 a4 a5 =>
      (hqε β u s s' a1 a2 a3 a4 a5).2) hsupp hreal hℓv hlipR (fun z hz => hlip z (Or.inl hz))
      hint hN (durF_map H ω) hTt hδN h1 h2 h3 h4 h5 α α').trans (le_trans ?_ hη)
    have : 0 ≤ ℓv * T ^ 2 / N := by positivity
    have := mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ) ≤ 24 * (ℓv * T ^ 2 / N))
    nlinarith
  set lS := l.flatMap (famRefine N) with hlS
  set wf : Ω → ℝ → Lex (Fin q.length × Fin m) → ℂ := fun _ v i => εc v (knode q i)
  set Sin := inputsQ Γ (εc 0) q β h₀ wf lS with hSin
  have ca : ∀ α i, Computes Sin {fun _ : Ω => G'.a α i} 1 := fun α i =>
    cost_gauss (g_ite gauss.one_mem gauss.zero_mem)
  have cb : ∀ α i, Computes Sin {fun _ : Ω => G'.b α i} 1 := fun α i =>
    (mem0 (show (fun _ : Ω => (q.get (ofLex i).1).2) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩))).mul
    (mem0 (show (fun _ : Ω => Γ (q.get (ofLex i).1).1 (ofLex i).2 α) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))⟩)))
  have KG : KnownG Sin 1 β (fun _ => G') (frzΩ G' wf lS) :=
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
  have hga : ∀ α i, ‖G'.a α i‖ ≤ 1 := fun _ _ => by
    show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  have hgb : ∀ α i, ‖G'.b α i‖ ≤ K * Real.log (1 / ε) := fun α i => by
    refine le_trans ?_ ((le_mass (node_mem (ofLex i).1)).trans hmass)
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)
  have HA := H.refine hN
  have hmap : ∀ ω, lS.map (· ω) = (l.map (· ω)).flatMap (FLeg.refine N) :=
    famRefine_flatMap N l
  obtain ⟨z, k, c1, c2, c3⟩ := frz_cost (G' := G') (wf := wf) hβ hT hδ hδ2 hB hE
    (mul_nonneg hK.le hL) KG (.inl rfl) (fun x hx => .inr (.inr (.inl hx)))
    (fun s hs x hx => .inr (.inr (.inr (.inl ⟨s, hs, hx⟩))))
    (fun i => hEb 0 _ (hnodes _ (node_mem (ofLex i).1)).1)
    (fun i => Bd.sect _ (hnodes _ (node_mem (ofLex i).1)).1) hga hgb
    (fun ω v i => hEb v _ (hnodes _ (node_mem (ofLex i).1)).1) HA (fun ω => by
      rw [hmap ω]
      exact sizes_continuum G' hi hA hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ (H.good ω)
        (durF_map H ω) (floqW q εc) hN hη0 hs (hKer ω))
  refine ⟨z, k, c1, ?_, fun ω => ⟨exists_corrCF hi hA hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ
    (H.good ω) (durF_map H ω), fun c hc => ?_⟩⟩
  · have e463 : ((211 + 18 * (2 * 1 + 12) : ℕ) : ℝ) = 463 := by norm_num
    rw [e463, hlS, length_famRefine_flatMap] at c2
    refine c2.trans ?_
    have := cost_exp_le (P := P) hm hK.le hD (log_two_le hε hε2) hlen rfl hB hE (T' := T + β)
      (by linarith) (mul_nonneg hβ.le hB) (log_inv_nonneg hδ hδ2)
      (Nat.cast_nonneg (l.length * (N + 1)))
    push_cast at this ⊢
    exact this
  · obtain ⟨-, e⟩ := continuum_folds G' hi hA hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ (H.good ω)
      (durF_map H ω) hc (floqW q εc) hN hη0 hs (hKer ω)
    have a1 := c3 ω
    rw [hmap ω] at a1
    calc ‖z ω - c‖ ≤ ‖z ω - auxCorrG G' β (h₀ ω)
          (frz G' (floqW q εc) ((l.map (· ω)).flatMap (FLeg.refine N)))‖ +
        ‖auxCorrG G' β (h₀ ω) (frz G' (floqW q εc) ((l.map (· ω)).flatMap (FLeg.refine N))) -
          c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + (4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N)) := add_le_add a1 e
      _ = _ := by ring

end floquet

/-! ## Proposition 3(a), the number of operations -/

section band

/-- A rescaled band `α(v) x + μ(v)`: `α(0) = 1`, `μ(0) = 0`, `0 ≤ α ≤ ℓ_b`, `|μ| ≤ ℓ_b`, and both
    drives are `ℓ_b`-Lipschitz. -/
structure BandDrive (ℓb : ℝ) (α μ : ℝ → ℝ) : Prop where
  α_zero : α 0 = 1
  μ_zero : μ 0 = 0
  α_nonneg : ∀ v, 0 ≤ α v
  α_le : ∀ v, α v ≤ ℓb
  μ_le : ∀ v, |μ v| ≤ ℓb
  α_lip : ∀ v v', |α v - α v'| ≤ ℓb * |v - v'|
  μ_lip : ∀ v v', |μ v - μ v'| ≤ ℓb * |v - v'|

variable {Ω : Type u}

/-- The input numbers for rescaled bands: `β`, the data of the bath at the nodes, the entries of
    `h₀`, the numbers of the steps, and `α(s_j)`, `μ(s_j)` at the left ends `s_j` of the steps. -/
def bandIn (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) (h₀ : Ω → IOp m)
    (α μ : Ω → ℝ → ℝ) (l : List (Ω → FStep m P)) : Set (Ω → ℂ) :=
  {fun _ => (β : ℂ)} ∪ (ruleIn Ω Γ q β ∪ (mEnt h₀ ∪ ({f | ∃ s ∈ l, f ∈ stepIn s} ∪
    {f | ∃ τ ∈ lefts l, (f = fun ω => ((α ω (τ ω) : ℝ) : ℂ)) ∨
      f = fun ω => ((μ ω (τ ω) : ℝ) : ℂ)})))

lemma bandFam_one (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) :
    bandFam Γ q 1 = ruleFam Γ q := by
  simp only [bandFam, Complex.ofReal_one, one_mul]; rfl

/-- **Proposition 3(a), the number of operations against the continuous bath.** For a sectorial
    `Γ`, one rule `q` with `K log² (1/ε)` nodes serves all rescaled bands: for a family of
    Lipschitz legs cut into `N` steps each and bands `α(v) x + μ(v)` (`BandDrive`), one program
    computes the correlator of the continuous bath with moving levels on `P + 1` folds up to
    `δ + 4 η W² + 4 (P + 1) ℓ (1 + b) T² / N` for every `c` with `IsDrivenCorrCF`, where
    `η ≥ ε + C' (2 ℓ_b T² / N + R · 2 ℓ_b T² / N + R^{-a})`, `R ≥ 1`, in at most
    `exp ((50 + 13 K) (P + 1) m log² (1/ε))` times
    `(J + 2) (X + 2) (J + 2 X + β B + log (1/δ) + 15)` operations, `X = (1 + B + E)(T + β)`,
    `E = (1 + ℓ_b)(e^{K log (1/ε)} + 1)`, `J = n (N + 1)`. The inputs are the data of the bath
    at the nodes, the samples of the drives and `α(s_j)`, `μ(s_j)` at the left ends of the steps. -/
theorem band_core (hm : 0 < m) {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K C' : ℝ, 0 < K ∧ 0 ≤ C' ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      ∀ (Ω : Type u) (P : ℕ) (β T δ B ℓ ℓb R η : ℝ) (h₀ : Ω → IOp m) (α μ : Ω → ℝ → ℝ)
        (l : List (Ω → FLeg m P)) (N : ℕ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 0 ≤ B → 0 ≤ ℓ →
        0 ≤ ℓb → DriveAdmissible T B ℓ h₀ l → (∀ ω, BandDrive ℓb (α ω) (μ ω)) → N ≠ 0 →
        1 ≤ R → ε + C' * (2 * (ℓb * T ^ 2 / N) + R * (2 * (ℓb * T ^ 2 / N)) + R ^ (-a)) ≤ η →
        η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4 →
        ∃ (z : Ω → ℂ) (k : ℕ), Computes (bandIn Γ q β h₀ α μ (l.flatMap (famRefine N))) {z} k ∧
          (k : ℝ) ≤ Real.exp ((50 + 13 * K) * (P + 1) * m * Real.log (1 / ε) ^ 2) *
            ((l.length * (N + 1) + 2) *
              ((1 + B + (1 + ℓb) * (Real.exp (K * Real.log (1 / ε)) + 1)) * (T + β) + 2) *
              (l.length * (N + 1) +
                2 * ((1 + B + (1 + ℓb) * (Real.exp (K * Real.log (1 / ε)) + 1)) * (T + β)) +
                β * B + Real.log (1 / δ) + 15)) ∧
          ∀ ω, (∃ c, IsDrivenCorrCF Γ (Rescaled.band (α ω) (μ ω)) β T (h₀ ω) (l.map (· ω)) c) ∧
            ∀ c, IsDrivenCorrCF Γ (Rescaled.band (α ω) (μ ω)) β T (h₀ ω) (l.map (· ω)) c →
              ‖z ω - c‖ ≤ δ + 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
                4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have hi := Rescaled.integrable_sectorial G
  obtain ⟨K, hK, hQ⟩ := Sectorial.quadrature G
  obtain ⟨C₁, hC₁, hC⟩ := Rescaled.fam_sub_le_sectorial G
  have hI0 : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K, C₁ + ∫ x : ℝ, ‖Γ x‖, hK, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨q, hq1, hgood, hmass, hq⟩ := hQ ε hε hε2
  refine ⟨q, hq1, fun Ω P β T δ B ℓ ℓb R η h₀ α μ l N hβ hT hδ hδ2 hB hℓ hℓb H hbd hN hR hη hs =>
    ?_⟩
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hη0 : 0 ≤ η := by
    have : 0 ≤ (C₁ + ∫ x : ℝ, ‖Γ x‖) * (2 * (ℓb * T ^ 2 / N) + R * (2 * (ℓb * T ^ 2 / N)) +
      R ^ (-a)) := by positivity
    linarith
  set G' := ruleFam Γ q with hG'
  set wf : Ω → ℝ → Lex (Fin q.length × Fin m) → ℂ := fun ω => bandW q (α ω) (μ ω) with hwf
  have hA : ∀ ω, Approximable Γ (Rescaled.band (α ω) (μ ω)) β T := fun ω =>
    band_approximable hi hp (hbd ω).α_nonneg hℓb hℓb (hbd ω).α_lip (hbd ω).μ_lip hT
  have hKer : ∀ ω, ∀ i j s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF (l.map (· ω)) → 0 ≤ u → u ≤ β →
      ‖G'.KD β i j (phA (fzA (wf ω) ((l.map (· ω)).flatMap (FLeg.refine N))) s -
        phA (fzA (wf ω) ((l.map (· ω)).flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u (Rescaled.band (α ω) (μ ω)) s s' i j‖ ≤ η := by
    intro ω i j s s' u h1 h2 h3 h4 h5
    have e := band_kernelF (fun F hF => (hq F hF).2) hC₁ hC hi (hbd ω).α_nonneg (hbd ω).μ_zero
      hℓb hℓb (hbd ω).α_lip (hbd ω).μ_lip hN (durF_map H ω) hR h1 h2 h3 h4 h5 i j
    rw [(hbd ω).α_zero, bandFam_one] at e
    refine e.trans (le_trans ?_ hη)
    have e1 : 0 ≤ 2 * (ℓb * T ^ 2 / N) := by positivity
    have e2 : 0 ≤ R * (2 * (ℓb * T ^ 2 / N)) + R ^ (-a) := by positivity
    nlinarith
  set lS := l.flatMap (famRefine N) with hlS
  set Sin := bandIn Γ q β h₀ α μ lS with hSin
  set E : ℝ := (1 + ℓb) * (Real.exp (K * Real.log (1 / ε)) + 1) with hEd
  have hE : 0 ≤ E := by positivity
  have hnode : ∀ i : Lex (Fin q.length × Fin m), (fun _ : Ω => node q i) ∈ Sin := fun i =>
    .inr (.inl ⟨_, node_mem (ofLex i).1, .inl rfl⟩)
  have ca : ∀ α i, Computes Sin {fun _ : Ω => G'.a α i} 2 := fun α i =>
    (cost_gauss (g_ite gauss.one_mem gauss.zero_mem)).le (by omega)
  have cb : ∀ α i, Computes Sin {fun _ : Ω => G'.b α i} 2 := fun α i =>
    (cost_mul (show (fun _ : Ω => (q.get (ofLex i).1).2) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩))
    (show (fun _ : Ω => Γ (q.get (ofLex i).1).1 (ofLex i).2 α) ∈ Sin from
      .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))⟩))).le
      (by omega)
  have KG : KnownG Sin 2 β (fun _ => G') (frzΩ G' wf lS) :=
    { w := fun i => (mem0 (hnode i)).le (by omega)
      a := ca
      b := cb
      g0 := fun i => (mem0 (show (fun _ : Ω => gu β 0 (G'.w i)) ∈ Sin from
          .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩))).le (by omega)
      g1 := fun i => (mem0 (show (fun _ : Ω => gu β β (G'.w i)) ∈ Sin from
          .inr (.inl ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩))).le (by omega)
      sw := fun s hs i => by
        obtain ⟨τ, hτ, hw⟩ := mem_frzΩ_lefts hs
        have e : (fun ω => (s ω).w i) =
            fun ω => node q i * ((α ω (τ ω) : ℝ) : ℂ) + ((μ ω (τ ω) : ℝ) : ℂ) :=
          funext fun ω => by rw [hw ω]; rfl
        have h1 : (fun ω => ((α ω (τ ω) : ℝ) : ℂ)) ∈ Sin :=
          .inr (.inr (.inr (.inr ⟨τ, hτ, .inl rfl⟩)))
        have h2 : (fun ω => ((μ ω (τ ω) : ℝ) : ℂ)) ∈ Sin :=
          .inr (.inr (.inr (.inr ⟨τ, hτ, .inr rfl⟩)))
        rw [e]
        exact (cost_mul (hnode i) h1).bind fun S' k1 k2 => cost_add (sub_single.mp k2) (k1 h2)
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
  have hga : ∀ α i, ‖G'.a α i‖ ≤ 1 := fun _ _ => by
    show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  have hgb : ∀ α i, ‖G'.b α i‖ ≤ K * Real.log (1 / ε) := fun α i => by
    refine le_trans ?_ ((le_mass (node_mem (ofLex i).1)).trans hmass)
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)
  have hnb : ∀ i : Lex (Fin q.length × Fin m), ‖node q i‖ ≤ Real.exp (K * Real.log (1 / ε)) :=
    fun i => (hgood _ (node_mem (ofLex i).1)).2.2
  have hex0 : 0 ≤ Real.exp (K * Real.log (1 / ε)) := (Real.exp_pos _).le
  have hgw : ∀ i, ‖G'.w i‖ ≤ E := fun i => by
    have := hnb i
    show ‖node q i‖ ≤ E
    rw [hEd]; nlinarith
  have hgs : ∀ i, |(G'.w i).im| ≤ |(G'.w i).re| := fun i =>
    (dom_sub G.zero_mem G.σ_pos G.σ_le (hgood _ (node_mem (ofLex i).1)).1).le
  have hw : ∀ ω v i, ‖wf ω v i‖ ≤ E := fun ω v i => by
    show ‖node q i * ((α ω v : ℝ) : ℂ) + ((μ ω v : ℝ) : ℂ)‖ ≤ E
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((hbd ω).α_nonneg v)]
    have h1 := (hbd ω).α_le v
    have h2 := (hbd ω).μ_le v
    have h3 := hnb i
    have h4 : ‖node q i‖ * α ω v ≤ Real.exp (K * Real.log (1 / ε)) * ℓb :=
      mul_le_mul h3 h1 ((hbd ω).α_nonneg v) hex0
    rw [hEd]; nlinarith
  have HA := H.refine hN
  have hmap : ∀ ω, lS.map (· ω) = (l.map (· ω)).flatMap (FLeg.refine N) :=
    famRefine_flatMap N l
  obtain ⟨z, k, c1, c2, c3⟩ := frz_cost (G' := G') (wf := wf) hβ hT hδ hδ2 hB hE
    (mul_nonneg hK.le hL) KG (.inl rfl) (fun x hx => .inr (.inr (.inl hx)))
    (fun s hs x hx => .inr (.inr (.inr (.inl ⟨s, hs, hx⟩)))) hgw hgs hga hgb hw HA (fun ω => by
      rw [hmap ω]
      exact sizes_continuum G' hi (hA ω) hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ (H.good ω)
        (durF_map H ω) (wf ω) hN hη0 hs (hKer ω))
  refine ⟨z, k, c1, ?_, fun ω => ⟨exists_corrCF hi (hA ω) hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ
    (H.good ω) (durF_map H ω), fun c hc => ?_⟩⟩
  · have e499 : ((211 + 18 * (2 * 2 + 12) : ℕ) : ℝ) = 499 := by norm_num
    rw [e499, hlS, length_famRefine_flatMap] at c2
    refine c2.trans ?_
    set g := gQ m P q.length B E (K * Real.log (1 / ε))
    have hg0 : 0 ≤ g := gQ_nonneg hB hE (mul_nonneg hK.le hL)
    have hlδ := log_inv_nonneg hδ hδ2
    have hM : (q.length : ℝ) ≤ K * (1 + 0) * Real.log (1 / ε) ^ 2 := by simpa using hq1
    have := cost_exp_le (P := P) hm hK.le le_rfl (log_two_le hε hε2) hM rfl hB hE (T' := T + β)
      (by linarith) (mul_nonneg hβ.le hB) (lδ := Real.log (1 / δ) + 2) (by linarith)
      (Nat.cast_nonneg (l.length * (N + 1)))
    have hG2 : 0 ≤ g * (T + β) := mul_nonneg hg0 (by linarith)
    have hJ0 : (0 : ℝ) ≤ ((l.length * (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpre : ((l.length * (N + 1) : ℕ) + 2 : ℝ) * (499 + 32 * (g * (T + β) + 2) *
        ((l.length * (N + 1) : ℕ) + 2 * (g * (T + β)) + (1 + β * B) + Real.log (1 / δ) + 12)) ≤
        ((l.length * (N + 1) : ℕ) + 2 : ℝ) * (463 + 32 * (g * (T + β) + 2) *
        ((l.length * (N + 1) : ℕ) + 2 * (g * (T + β)) + (1 + β * B) + (Real.log (1 / δ) + 2) +
          12)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set U := ((l.length * (N + 1) : ℕ) : ℝ) + 2 * (g * (T + β)) + (1 + β * B) +
        Real.log (1 / δ) + 12
      have e : ((l.length * (N + 1) : ℕ) : ℝ) + 2 * (g * (T + β)) + (1 + β * B) +
          (Real.log (1 / δ) + 2) + 12 = U + 2 := by simp only [U]; ring
      rw [e]
      nlinarith
    have h4 : (0 : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + q.length * m))) ^ 3 := by positivity
    refine (mul_le_mul_of_nonneg_left hpre h4).trans ?_
    refine this.trans (le_of_eq ?_)
    push_cast; ring_nf
  · obtain ⟨-, e⟩ := continuum_folds G' hi (hA ω) hβ (HA.prep ω).1 (HA.prep ω).2.1 hℓ (H.good ω)
      (durF_map H ω) hc (wf ω) hN hη0 hs (hKer ω)
    have a1 := c3 ω
    rw [hmap ω] at a1
    calc ‖z ω - c‖ ≤ ‖z ω - auxCorrG G' β (h₀ ω)
          (frz G' (wf ω) ((l.map (· ω)).flatMap (FLeg.refine N)))‖ +
        ‖auxCorrG G' β (h₀ ω) (frz G' (wf ω) ((l.map (· ω)).flatMap (FLeg.refine N))) -
          c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + (4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N)) := add_le_add a1 e
      _ = _ := by ring


/-- The polynomial factor of `band_core` in terms of a bound `Z` on its parameters. -/
lemma poly_band {J B ℓb E T' βB lδ Z : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B) (hℓb : 0 ≤ ℓb)
    (hT' : 0 ≤ T') (hZ : 1 ≤ Z) (hE : 0 ≤ E) (hEZ : 1 + E ≤ (1 + ℓb) * Z) (hTZ : T' ≤ Z)
    (hβB0 : 0 ≤ βB) (hβB : βB ≤ Z * B) (hlδ0 : 0 ≤ lδ) (hlδ : lδ ≤ Z) :
    (J + 2) * ((1 + B + E) * T' + 2) * (J + 2 * ((1 + B + E) * T') + βB + lδ + 15) ≤
      120 * Z ^ 4 * ((J + 1) * (1 + B) * (1 + ℓb)) ^ 3 := by
  set A := (J + 1) * (1 + B) * (1 + ℓb) with hA
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ J + 1 := by linarith
    have h2 : (1 : ℝ) ≤ 1 + B := by linarith
    have h3 : (1 : ℝ) ≤ 1 + ℓb := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ A := by rw [hA]; gcongr
  have hA' : (1 + B) * (1 + ℓb) ≤ A := by
    rw [hA, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hBA : B ≤ A := by
    have : B ≤ (1 + B) * (1 + ℓb) := by nlinarith
    linarith
  have hJA : J + 1 ≤ A := by
    rw [hA, mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith))
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hAZ : 1 ≤ A * Z ^ 2 := one_le_mul_of_one_le_of_one_le hA1 (by nlinarith)
  set X := (1 + B + E) * T' with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ A * Z ^ 2 := by
    have h1 : 1 + B + E ≤ (1 + B) * (1 + E) := by nlinarith
    have h2 : (1 + B) * (1 + E) ≤ (1 + B) * ((1 + ℓb) * Z) := by gcongr
    calc X ≤ (1 + B) * ((1 + ℓb) * Z) * Z := by
          rw [hX]; exact mul_le_mul (h1.trans h2) hTZ hT' (by positivity)
      _ = (1 + B) * (1 + ℓb) * Z ^ 2 := by ring
      _ ≤ A * Z ^ 2 := by gcongr
  have f1 : J + 2 ≤ 2 * A := by linarith
  have f2 : X + 2 ≤ 3 * (A * Z ^ 2) := by linarith
  have f3 : J + 2 * X + βB + lδ + 15 ≤ 20 * (A * Z ^ 2) := by
    have g1 : J ≤ A * Z ^ 2 := by nlinarith
    have g2 : βB ≤ A * Z ^ 2 := by
      calc βB ≤ Z * B := hβB
        _ ≤ Z ^ 2 * A := mul_le_mul hZ2 hBA hB (by positivity)
        _ = A * Z ^ 2 := by ring
    have g3 : lδ ≤ A * Z ^ 2 := by
      calc lδ ≤ Z := hlδ
        _ ≤ 1 * Z ^ 2 := by linarith
        _ ≤ A * Z ^ 2 := by gcongr
    linarith
  calc _ ≤ (2 * A) * (3 * (A * Z ^ 2)) * (20 * (A * Z ^ 2)) :=
        mul_le_mul (mul_le_mul f1 f2 (by linarith) (by linarith)) f3 (by linarith)
          (by nlinarith)
    _ = 120 * Z ^ 4 * A ^ 3 := by ring

lemma exp_120 {Y : ℝ} (hY : 2 ≤ Y) (k : ℕ) :
    120 * (Y ^ k) ^ 4 ≤ Real.exp ((12 + 8 * k) * Real.log Y ^ 2) := by
  set L := Real.log Y with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hY
  have l2 := Real.log_two_gt_d9
  have hL0 : 0 ≤ L := by linarith
  have e5 : (120 : ℝ) ≤ Real.exp 5 := by
    have := Real.exp_one_gt_d9
    have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h]
    calc (120 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
      _ ≤ _ := by gcongr
  have eY : (Y ^ k) ^ 4 = Real.exp (4 * k * L) := by
    rw [← pow_mul, hL, show 4 * (k : ℝ) * Real.log Y = ((k * 4 : ℕ) : ℝ) * Real.log Y by
      push_cast; ring, Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rw [eY]
  calc 120 * Real.exp (4 * k * L) ≤ Real.exp 5 * Real.exp (4 * k * L) := by gcongr
    _ = Real.exp (5 + 4 * k * L) := by rw [Real.exp_add]
    _ ≤ _ := by
      gcongr
      have h1 : 5 ≤ 12 * L ^ 2 := by nlinarith
      have h2 : L ≤ 2 * L ^ 2 := by nlinarith
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

lemma rpow_R {a A Y : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (hY : 1 ≤ Y) :
    1 ≤ (A * Y ^ 2) ^ ⌈1 / a⌉₊ ∧ A * Y ^ 2 ≤ ((A * Y ^ 2) ^ ⌈1 / a⌉₊ : ℝ) ^ a := by
  have h1 : 1 ≤ A * Y ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hY)
  refine ⟨one_le_pow₀ h1, ?_⟩
  rw [← Real.rpow_natCast_mul (by linarith)]
  have hk : 1 ≤ (⌈1 / a⌉₊ : ℝ) * a := by
    have := Nat.le_ceil (1 / a)
    rw [div_le_iff₀ ha] at this
    linarith
  calc A * Y ^ 2 = (A * Y ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hk

lemma exp_le_pow {K₀ L Y : ℝ} (hK₀ : 0 ≤ K₀) (hL : L ≤ 6 * Real.log Y) (hY : 2 ≤ Y) :
    Real.exp (K₀ * L) + 2 ≤ Y ^ (⌈6 * K₀⌉₊ + 3) := by
  have hY1 : 1 ≤ Y := by linarith
  have hl0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have he : Real.exp (K₀ * L) ≤ Y ^ ⌈6 * K₀⌉₊ := by
    calc Real.exp (K₀ * L) ≤ Real.exp (⌈6 * K₀⌉₊ * Real.log Y) := by
          refine Real.exp_le_exp.mpr ?_
          calc K₀ * L ≤ K₀ * (6 * Real.log Y) := mul_le_mul_of_nonneg_left hL hK₀
            _ = 6 * K₀ * Real.log Y := by ring
            _ ≤ ⌈6 * K₀⌉₊ * Real.log Y := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hl0
      _ = Y ^ ⌈6 * K₀⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have hy1 : 1 ≤ Y ^ ⌈6 * K₀⌉₊ := one_le_pow₀ hY1
  have h3 : (3 : ℝ) ≤ Y ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
    norm_num at this; linarith
  calc Real.exp (K₀ * L) + 2 ≤ 3 * Y ^ ⌈6 * K₀⌉₊ := by linarith
    _ ≤ Y ^ 3 * Y ^ ⌈6 * K₀⌉₊ := by gcongr
    _ = Y ^ (⌈6 * K₀⌉₊ + 3) := by rw [pow_add]; ring

lemma log_le_pow {δ Y : ℝ} {k : ℕ} (hδ : 0 < δ) (hδY : 1 / δ ≤ Y) (hY : 2 ≤ Y) (hk : 3 ≤ k) :
    Real.log (1 / (δ / 4)) ≤ Y ^ k := by
  have h1 : 1 / (δ / 4) ≤ 4 * Y := by
    rw [show 1 / (δ / 4) = 4 * (1 / δ) by field_simp]; linarith
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (δ / 4) by positivity)
  have h3 : Y ^ 3 ≤ Y ^ k := pow_le_pow_right₀ (by linarith) hk
  have h4 : 4 * Y ≤ Y ^ 3 := by
    have : (4 : ℝ) ≤ Y ^ 2 := by nlinarith
    calc 4 * Y ≤ Y ^ 2 * Y := by gcongr
      _ = Y ^ 3 := by ring
  linarith


/-- The number of operations of `band_core` in the form of Theorem 1. -/
lemma count_le {J B ℓb e T' βB lδ Z x y z : ℝ} {K : ℕ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hℓb : 0 ≤ ℓb) (hT' : 0 ≤ T') (he0 : 0 ≤ e) (he : e + 2 ≤ Z) (hTZ : T' ≤ Z)
    (hβB0 : 0 ≤ βB) (hβB : βB ≤ Z * B) (hlδ0 : 0 ≤ lδ) (hlδ : lδ ≤ Z)
    (hZ : 120 * Z ^ 4 ≤ Real.exp y) (hxy : x + y ≤ z) (hK : 3 ≤ K) :
    Real.exp x * ((J + 2) * ((1 + B + (1 + ℓb) * (e + 1)) * T' + 2) *
      (J + 2 * ((1 + B + (1 + ℓb) * (e + 1)) * T') + βB + lδ + 15)) ≤
      Real.exp z * ((J + 1) * (1 + B) * (1 + ℓb)) ^ K := by
  have hZ1 : 1 ≤ Z := by linarith
  have hEZ : 1 + (1 + ℓb) * (e + 1) ≤ (1 + ℓb) * Z := by nlinarith
  have hp := poly_band hJ hB hℓb hT' hZ1 (by positivity) hEZ hTZ hβB0 hβB hlδ0 hlδ
  set A := (J + 1) * (1 + B) * (1 + ℓb) with hAd
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ J + 1 := by linarith
    have h2 : (1 : ℝ) ≤ 1 + B := by linarith
    have h3 : (1 : ℝ) ≤ 1 + ℓb := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ A := by rw [hAd]; gcongr
  have hAK : A ^ 3 ≤ A ^ K := pow_le_pow_right₀ hA1 hK
  calc _ ≤ Real.exp x * (120 * Z ^ 4 * A ^ 3) := by gcongr
    _ = Real.exp x * (120 * Z ^ 4) * A ^ 3 := by ring
    _ ≤ Real.exp x * Real.exp y * A ^ K := by gcongr
    _ = Real.exp (x + y) * A ^ K := by rw [Real.exp_add]
    _ ≤ Real.exp z * A ^ K := by gcongr

lemma expo_band_le {K₀ L lY p₁ p₂ c K : ℝ} (hK₀ : 0 ≤ K₀) (hL0 : 0 ≤ L) (hL : L ≤ 6 * lY)
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hc : 0 ≤ c) (hK : 36 * (50 + 13 * K₀) + c ≤ K) :
    (50 + 13 * K₀) * p₁ * p₂ * L ^ 2 + c * lY ^ 2 ≤ K * p₁ * p₂ * lY ^ 2 := by
  have hp : 1 ≤ p₁ * p₂ := one_le_mul_of_one_le_of_one_le hp₁ hp₂
  have hL2 : L ^ 2 ≤ 36 * lY ^ 2 := by nlinarith
  have hl2 : 0 ≤ lY ^ 2 := sq_nonneg _
  have h1 : (50 + 13 * K₀) * p₁ * p₂ * L ^ 2 ≤ 36 * (50 + 13 * K₀) * (p₁ * p₂) * lY ^ 2 := by
    calc (50 + 13 * K₀) * p₁ * p₂ * L ^ 2 = (50 + 13 * K₀) * (p₁ * p₂) * L ^ 2 := by ring
      _ ≤ (50 + 13 * K₀) * (p₁ * p₂) * (36 * lY ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : c * lY ^ 2 ≤ c * (p₁ * p₂) * lY ^ 2 := by
    have : 0 ≤ c * lY ^ 2 := mul_nonneg hc hl2
    nlinarith
  have h3 : (36 * (50 + 13 * K₀) + c) * (p₁ * p₂) * lY ^ 2 ≤ K * (p₁ * p₂) * lY ^ 2 := by
    gcongr
  calc _ ≤ (36 * (50 + 13 * K₀) + c) * (p₁ * p₂) * lY ^ 2 := by nlinarith
    _ ≤ K * (p₁ * p₂) * lY ^ 2 := h3
    _ = _ := by ring

/-- The error budget of `band_cost_continuum`. -/
lemma budget_le {C' a A₀ δ W Y T ℓb N R : ℝ} {k₁ : ℕ} (hC' : 0 ≤ C') (hA₀ : 32 * C' ≤ A₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hW : 0 < W) (hY : 1 ≤ Y) (hW2 : W ^ 2 ≤ Y ^ 2 * δ)
    (hT : 0 ≤ T) (hTW : T ≤ W) (hℓb : 0 ≤ ℓb) (hN : 0 < N) (hR1 : 1 ≤ R)
    (hRY : R = A₀ ^ k₁ * Y ^ (2 * k₁)) (hRa : A₀ * Y ^ 2 ≤ R ^ a)
    (hN1 : 128 * C' * A₀ ^ k₁ * ℓb * Y ^ (2 * k₁ + 4) ≤ N) :
    δ / (16 * W ^ 2) + C' * (2 * (ℓb * T ^ 2 / N) + R * (2 * (ℓb * T ^ 2 / N)) + R ^ (-a)) ≤
      δ / (8 * W ^ 2) := by
  have hTW2 : T ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hT hTW 2
  have t1 : C' * (2 * (ℓb * T ^ 2 / N) + R * (2 * (ℓb * T ^ 2 / N))) ≤ δ / (32 * W ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have e : C' * (2 * (ℓb * T ^ 2 / N) + R * (2 * (ℓb * T ^ 2 / N))) * (32 * W ^ 2) =
        64 * C' * (1 + R) * ℓb * (T ^ 2 * W ^ 2) / N := by field_simp; ring
    rw [e, div_le_iff₀ hN]
    have h2 : T ^ 2 * W ^ 2 ≤ Y ^ 4 * δ := by
      have h4 : W ^ 2 * W ^ 2 ≤ (Y ^ 2 * δ) * (Y ^ 2 * δ) :=
        mul_le_mul hW2 hW2 (by positivity) (by positivity)
      have h3 : (Y ^ 2 * δ) * (Y ^ 2 * δ) ≤ Y ^ 4 * δ := by
        have : Y ^ 4 * δ ^ 2 ≤ Y ^ 4 * δ := by gcongr; nlinarith
        nlinarith
      calc T ^ 2 * W ^ 2 ≤ W ^ 2 * W ^ 2 := by gcongr
        _ ≤ _ := h4.trans h3
    calc 64 * C' * (1 + R) * ℓb * (T ^ 2 * W ^ 2) ≤ 64 * C' * (2 * R) * ℓb * (Y ^ 4 * δ) := by
          gcongr; linarith
      _ = δ * (128 * C' * A₀ ^ k₁ * ℓb * Y ^ (2 * k₁ + 4)) := by rw [hRY]; ring
      _ ≤ δ * N := by gcongr
  have t2 : C' * R ^ (-a) ≤ δ / (32 * W ^ 2) := by
    have hRa0 : 0 < R ^ a := Real.rpow_pos_of_pos (by linarith) a
    rw [Real.rpow_neg (by linarith), le_div_iff₀ (by positivity),
      show C' * (R ^ a)⁻¹ * (32 * W ^ 2) = 32 * C' * W ^ 2 / R ^ a by field_simp,
      div_le_iff₀ hRa0]
    have h2 : 32 * C' * Y ^ 2 ≤ R ^ a := by
      have : 32 * C' * Y ^ 2 ≤ A₀ * Y ^ 2 := by gcongr
      linarith
    calc 32 * C' * W ^ 2 ≤ 32 * C' * (Y ^ 2 * δ) := by gcongr
      _ = δ * (32 * C' * Y ^ 2) := by ring
      _ ≤ δ * R ^ a := by gcongr
  have e2 : δ / (8 * W ^ 2) = δ / (16 * W ^ 2) + δ / (32 * W ^ 2) + δ / (32 * W ^ 2) := by
    field_simp; ring
  rw [e2, mul_add]
  linarith

/-! ## Proposition 3(a) in the form of Theorem 1 -/

set_option maxHeartbeats 400000 in
/-- **Proposition 3(a), the number of operations against the continuous bath.** Let `Γ` be
    sectorial and positive on the real axis. There is `K`, which depends only on `Γ`, such that
    for all `P`, `β`, `T`, `δ` one rule with `K log² Y` nodes, `Y = 4 m (P + 1)(T + β)/δ`, serves
    all rescaled bands `α(v) x + μ(v)` (`BandDrive ℓ_b`) and all Lipschitz drives of the impurity
    (`DriveAdmissible`): with `N ≥ K (P + 1)(ℓ + ℓ_b) Y^K` steps per leg, one program computes,
    for every instance, every correlator `c` of the continuous bath with moving levels on `P + 1`
    folds (`IsDrivenCorrCF`) up to `δ`, in at most
    `exp (K (P + 1) m log² Y) ((J + 1)(1 + B)(1 + ℓ_b))^K` operations, `J = n (N + 1)` steps for
    `n` legs. The correlator exists. -/
theorem band_cost_continuum {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ ℓb : ℝ) (h₀ : Ω → IOp m) (α μ : Ω → ℝ → ℝ)
          (l : List (Ω → FLeg m P)) (N : ℕ), 0 ≤ B → 0 ≤ ℓ → 0 ≤ ℓb →
          DriveAdmissible T B ℓ h₀ l → (∀ ω, BandDrive ℓb (α ω) (μ ω)) → N ≠ 0 →
          K * (P + 1) * (ℓ + ℓb) * (4 * m * (P + 1) * (T + β) / δ) ^ K ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (bandIn Γ q β h₀ α μ (l.flatMap (famRefine N))) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * m * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length * (N + 1) + 1) * (1 + B) * (1 + ℓb)) ^ K ∧
            ∀ ω, (∃ c, IsDrivenCorrCF Γ (Rescaled.band (α ω) (μ ω)) β T (h₀ ω) (l.map (· ω)) c) ∧
              ∀ c, IsDrivenCorrCF Γ (Rescaled.band (α ω) (μ ω)) β T (h₀ ω) (l.map (· ω)) c →
                ‖z ω - c‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · refine ⟨0, fun P β T δ _ _ _ _ hW => absurd hW ?_⟩
    subst hm0; norm_num
  obtain ⟨K₀, C', hK₀, hC', hcore⟩ := band_core.{u} hm G hp
  have ha := G.a_pos
  have hb := bΓ_nonneg Γ
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℕ, k = ⌈1 / a⌉₊ := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k : ℕ, k = ⌈6 * K₀⌉₊ + 3 := ⟨_, rfl⟩
  set A₀ : ℝ := 32 * C' + 1 with hA₀
  have hA₀1 : 1 ≤ A₀ := by linarith
  have hRR : ∀ Y : ℝ, 1 ≤ Y → 1 ≤ (A₀ * Y ^ 2) ^ k₁ ∧ A₀ * Y ^ 2 ≤ ((A₀ * Y ^ 2) ^ k₁ : ℝ) ^ a :=
    fun Y hY => by rw [hk₁]; exact rpow_R ha hA₀1 hY
  clear_value A₀
  obtain ⟨c₀, hc0, hc1, hc2, hc3, hc4⟩ : ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      36 * (50 + 13 * K₀) + (12 + 8 * k₂) ≤ c₀ ∧ 36 * K₀ ≤ c₀ ∧ 128 * C' * A₀ ^ k₁ ≤ c₀ ∧
      16 * (1 + bΓ Γ) ≤ c₀ := by
    have : 0 ≤ 128 * C' * A₀ ^ k₁ := by positivity
    have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg _
    refine ⟨36 * (50 + 13 * K₀) + (12 + 8 * k₂) + 36 * K₀ + 128 * C' * A₀ ^ k₁ +
      16 * (1 + bΓ Γ), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨K, hKc, hK3, hKk⟩ : ∃ K : ℕ, c₀ ≤ K ∧ 3 ≤ K ∧ 2 * k₁ + 4 ≤ K :=
    ⟨⌈c₀⌉₊ + 2 * k₁ + 7, (Nat.le_ceil c₀).trans (Nat.cast_le.mpr (by omega)), by omega,
      by omega⟩
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith [(P.cast_nonneg : (0 : ℝ) ≤ P)]
  have hmP : 1 ≤ 4 * (m : ℝ) * (P + 1) := by nlinarith
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = 4 * m * (P + 1) * (T + β) := ⟨_, rfl⟩
  rw [← hWd] at hW ⊢
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = W / δ := ⟨_, rfl⟩
  rw [← hYd]
  have hδ1 : δ ≤ 1 := by linarith
  have hW0 : 0 < W := by linarith
  have hWeq : W = Y * δ := by rw [hYd]; field_simp
  have hY2 : 2 ≤ Y := by rw [hYd, le_div_iff₀ hδ]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hWY : W ≤ Y := by rw [hWeq]; nlinarith
  have hδY : 1 / δ ≤ Y := by rw [hYd]; gcongr
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hTβ : T + β ≤ W := by rw [hWd]; nlinarith
  have hW2 : W ^ 2 ≤ Y ^ 2 * δ := by
    rw [hWeq]
    have : δ ^ 2 ≤ δ := by nlinarith
    calc (Y * δ) ^ 2 = Y ^ 2 * δ ^ 2 := by ring
      _ ≤ Y ^ 2 * δ := by gcongr
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = δ / (16 * W ^ 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; positivity
  have hε2 : ε < 1 / 2 := by
    rw [hεd, div_lt_iff₀ (by positivity)]; nlinarith
  have hLε : Real.log (1 / ε) ≤ 6 * Real.log Y := by
    have e : 1 / ε = 16 * W * Y := by rw [hεd, hYd]; field_simp
    have h1 : 1 / ε ≤ Y ^ 6 := by
      rw [e]
      have h16 : (16 : ℝ) ≤ Y ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ Y ^ 4 := pow_le_pow_left₀ (by norm_num) hY2 4
      calc 16 * W * Y ≤ Y ^ 4 * Y * Y := by gcongr
        _ = Y ^ 6 := by ring
    calc Real.log (1 / ε) ≤ Real.log (Y ^ 6) := Real.log_le_log (by positivity) h1
      _ = 6 * Real.log Y := by rw [Real.log_pow]; push_cast; ring
  have hL0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  obtain ⟨q, hq1, hrest⟩ := hcore ε hε hε2
  refine ⟨q, ?_, fun Ω B ℓ ℓb h₀ α μ l N hB hℓ hℓb H hbd hN hNK => ?_⟩
  · have hL2 : Real.log (1 / ε) ^ 2 ≤ 36 * Real.log Y ^ 2 := by nlinarith
    calc (q.length : ℝ) ≤ K₀ * Real.log (1 / ε) ^ 2 := hq1
      _ ≤ K₀ * (36 * Real.log Y ^ 2) := mul_le_mul_of_nonneg_left hL2 hK₀.le
      _ = 36 * K₀ * Real.log Y ^ 2 := by ring
      _ ≤ K * Real.log Y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨hR1, hRa⟩ := hRR Y hY1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hYK0 : 0 ≤ Y ^ K := by positivity
  have hNK' : K * Y ^ K * ((P + 1) * (ℓ + ℓb)) ≤ N := Eq.trans_le (by ring) hNK
  have hKY : 0 ≤ K * Y ^ K := mul_nonneg hK0 hYK0
  have hN1 : 128 * C' * A₀ ^ k₁ * ℓb * Y ^ (2 * k₁ + 4) ≤ N := by
    have h2 : Y ^ (2 * k₁ + 4) ≤ Y ^ K := pow_le_pow_right₀ hY1 hKk
    have h3 : ℓb ≤ (P + 1) * (ℓ + ℓb) := by nlinarith
    have h4 : 128 * C' * A₀ ^ k₁ ≤ K := by linarith
    have h5 : 128 * C' * A₀ ^ k₁ * Y ^ (2 * k₁ + 4) ≤ K * Y ^ K :=
      mul_le_mul h4 h2 (by positivity) hK0
    calc 128 * C' * A₀ ^ k₁ * ℓb * Y ^ (2 * k₁ + 4) =
          ℓb * (128 * C' * A₀ ^ k₁ * Y ^ (2 * k₁ + 4)) := by ring
      _ ≤ ℓb * (K * Y ^ K) := mul_le_mul_of_nonneg_left h5 hℓb
      _ = K * Y ^ K * ℓb := by ring
      _ ≤ K * Y ^ K * ((P + 1) * (ℓ + ℓb)) := mul_le_mul_of_nonneg_left h3 hKY
      _ ≤ N := hNK'
  have hη := budget_le hC' (by linarith) hδ hδ1 (by linarith) hY1 hW2 hT (by linarith) hℓb hN0
    hR1 (by rw [mul_pow, ← pow_mul]) hRa hN1
  rw [← hεd] at hη
  have hηW : δ / (8 * W ^ 2) * W ^ 2 = δ / 8 := by field_simp
  have hs : δ / (8 * W ^ 2) * W ^ 2 < 1 / 4 := by rw [hηW]; linarith
  rw [hWd] at hs hη
  obtain ⟨z, k, c1, c2, c3⟩ := hrest Ω P β T (δ / 4) B ℓ ℓb _ _ h₀ α μ l N hβ hT (by linarith)
    (by linarith) hB hℓ hℓb H hbd hN hR1 hη hs
  rw [← hWd] at c3
  refine ⟨z, k, c1, c2.trans ?_, fun ω => ⟨(c3 ω).1, fun c hc => ((c3 ω).2 c hc).trans ?_⟩⟩
  · have hZ := exp_le_pow hK₀.le hLε hY2
    rw [← hk₂] at hZ
    have hYZ : Y ≤ Y ^ k₂ := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ k₂ := pow_le_pow_right₀ hY1 (by omega)
    refine count_le (by positivity) hB hℓb (by linarith) (Real.exp_pos _).le hZ (by linarith)
      (mul_nonneg hβ.le hB) (mul_le_mul_of_nonneg_right (by linarith) hB)
      (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith))
      (log_le_pow hδ hδY hY2 (by omega)) (exp_120 hY2 k₂)
      (expo_band_le hK₀.le hL0 hLε hP1 hm1 (by positivity) (by linarith)) hK3
  · have hTr : 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) ≤ δ / 4 := by
      rw [show 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) =
        4 * (P + 1) * ℓ * (1 + bΓ Γ) * T ^ 2 / N by ring, div_le_iff₀ hN0]
      have hT2 : T ^ 2 ≤ Y ^ 2 * δ :=
        (pow_le_pow_left₀ hT (by linarith) 2).trans hW2
      have hN2 : 16 * (1 + bΓ Γ) * (P + 1) * ℓ * Y ^ 2 ≤ N := by
        have h2 : Y ^ 2 ≤ Y ^ K := pow_le_pow_right₀ hY1 (by omega)
        have h3 : (P + 1) * ℓ ≤ (P + 1) * (ℓ + ℓb) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h4 : 16 * (1 + bΓ Γ) ≤ K := by linarith
        have h5 : 16 * (1 + bΓ Γ) * Y ^ 2 ≤ K * Y ^ K :=
          mul_le_mul h4 h2 (by positivity) hK0
        calc 16 * (1 + bΓ Γ) * (P + 1) * ℓ * Y ^ 2 =
            16 * (1 + bΓ Γ) * Y ^ 2 * ((P + 1) * ℓ) := by ring
          _ ≤ K * Y ^ K * ((P + 1) * (ℓ + ℓb)) :=
            mul_le_mul h5 h3 (mul_nonneg (by linarith) hℓ) hKY
          _ ≤ N := hNK'
      have hc : 0 ≤ 4 * (P + 1) * ℓ * (1 + bΓ Γ) :=
        mul_nonneg (mul_nonneg (by linarith) hℓ) (by linarith)
      calc 4 * (P + 1) * ℓ * (1 + bΓ Γ) * T ^ 2 ≤
            4 * (P + 1) * ℓ * (1 + bΓ Γ) * (Y ^ 2 * δ) := mul_le_mul_of_nonneg_left hT2 hc
        _ = δ / 4 * (16 * (1 + bΓ Γ) * (P + 1) * ℓ * Y ^ 2) := by ring
        _ ≤ δ / 4 * N := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have : 4 * (δ / (8 * W ^ 2) * W ^ 2) = δ / 2 := by rw [hηW]; ring
    linarith

/-- **Proposition 3(a) with the number of operations.** As `band_cost_continuum`: one program
    computes, for every instance, the correlator of the continuous bath with the rescaled band
    `α(v) x + μ(v)` on `P + 1` folds up to `δ` in at most
    `exp (K (P + 1) m log² Y) ((J + 1)(1 + B)(1 + ℓ_b))^K` operations, with `K` independent of the
    band: the cost of Theorem 1 times a polynomial in `ℓ_b` and in the number of steps. -/
theorem band_cost_exp {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ ℓb : ℝ) (h₀ : Ω → IOp m) (α μ : Ω → ℝ → ℝ)
          (l : List (Ω → FLeg m P)) (N : ℕ), 0 ≤ B → 0 ≤ ℓ → 0 ≤ ℓb →
          DriveAdmissible T B ℓ h₀ l → (∀ ω, BandDrive ℓb (α ω) (μ ω)) → N ≠ 0 →
          K * (P + 1) * (ℓ + ℓb) * (4 * m * (P + 1) * (T + β) / δ) ^ K ≤ N →
          ∃ (z : Ω → ℂ) (k : ℕ), Computes (bandIn Γ q β h₀ α μ (l.flatMap (famRefine N))) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * m * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length * (N + 1) + 1) * (1 + B) * (1 + ℓb)) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrCF Γ (Rescaled.band (α ω) (μ ω)) β T (h₀ ω) (l.map (· ω)) c ∧
              ‖z ω - c‖ ≤ δ := by
  obtain ⟨K, h⟩ := band_cost_continuum.{u} G hp
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ2 hW
  refine ⟨q, q1, fun Ω B ℓ ℓb h₀ α μ l N hB hℓ hℓb H hbd hN hNK => ?_⟩
  obtain ⟨z, k, k1, k2, k3⟩ := q2 Ω B ℓ ℓb h₀ α μ l N hB hℓ hℓb H hbd hN hNK
  refine ⟨z, k, k1, k2, fun ω => ?_⟩
  obtain ⟨⟨c, hc⟩, h⟩ := k3 ω
  exact ⟨c, hc, h c hc⟩

end band

end ImpurityComplexity.Folds
