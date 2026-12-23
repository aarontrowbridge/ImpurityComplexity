import ImpurityComplexity.ThermalZeroBetaTheorem
import ImpurityComplexity.BitWeights

/-!
# The program of Theorem 1 for every `β ≥ 0`

`bprog_of_par`: the program of `theorem_one_bits`, with bounds on all values, for `β ≥ 0` and any
rule with bounded thermal factors that gives the correlators of the continuous bath. The parameters
`θ : Par m K` have a positive temperature parameter `θ.β ≥ β` with `θ.T + θ.β = T + β`; `parOf`
takes `θ.T = T/2`. `cost_of_rule_of_nonneg` is the count of `cost_of_rule`, and
`smooth_count_of_nonneg` passes to Lipschitz drives with `⌈4 (1 + b) (P + 1) ℓ T²/δ⌉₊ + 1` steps for
each leg.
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

variable {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-! ## The program with bounds on its values -/

section program
variable {K₀ : ℝ} {β T : ℝ} {q : List (ℂ × ℂ)} {W : ℝ}

set_option maxHeartbeats 400000 in
/-- **The program, with bounds.** For a rule `q` with `θ.M` nodes of norm at most `(W/δ)^K₀` in the
    region of bounded thermal factors, weights and entries of `Γ` at the nodes at most `W`, a
    generator of norm at most `θ.g`, and auxiliary correlators within `θ.δ` of those of the
    continuous bath: one program computes the correlators up to `2 θ.δ` in at most `N³ F` steps,
    with values at most `R`, `5 R ≤ N³ Q W² e^{g(T + β)}`, and divisors at least `e^{-θ.β B}/4`. -/
theorem bprog_of_par (hK₀ : 0 < K₀) (θ : Par m K₀) (hβ : 0 ≤ β) (hβθ : β ≤ θ.β) (hT : 0 ≤ T)
    (hTβ : T + β = θ.T + θ.β) (hM : q.length = θ.M) (hW : 1 ≤ W)
    (hWq : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W)
    (hreg : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)
    (hnode : ∀ p ∈ q, ‖p.1‖ ≤ Real.exp (K₀ * Real.log θ.Y))
    (gen : ∀ (re : Bool) (h : IOp m) (lam : Fin m → ℂ), ‖h‖ ≤ θ.B → (∀ α, ‖lam α‖ ≤ 1) →
      ‖auxGenF (ruleFam Γ q) θ.P β re h lam‖ ≤ θ.g)
    (q4 : ∀ (h₀ : IOp m) (l : List (FStep m θ.P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
      (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
      ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ θ.δ ∧
        Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m θ.P))‖ ∧
        ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
          2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m θ.P))‖)
    {Ω : Type u} {h₀ : Ω → IOp m} {l : List (Ω → FStep m θ.P)} (hJ : l.length = θ.J)
    (H : Admissible T θ.B h₀ l) :
    ∃ (z : Ω → ℂ) (k : ℕ) (R : ℝ), 1 ≤ R ∧
      BComputes R (Real.exp (-θ.β * θ.B) / 4) (inputs Γ q β h₀ l) {z} k ∧
      (k : ℝ) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.F ∧
      (∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ R) ∧
      5 * R ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.Q * (W * W) *
        Real.exp (θ.g * (θ.T + θ.β)) ∧
      ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * θ.δ := by
  obtain ⟨hk, H0, H1, H2⟩ := H
  have hB := θ.B_nonneg
  have hδ := θ.δ_pos
  have hδ1 := θ.δ_lt
  have hin : ruleIn Ω Γ q β ⊆ inputs Γ q β h₀ l := fun x hx => .inr (.inl hx)
  have hg0 : 0 ≤ θ.g := θ.g_nonneg hK₀
  obtain ⟨g, hgdef⟩ : ∃ g, g = θ.g := ⟨_, rfl⟩
  rw [← hgdef] at gen hg0
  obtain ⟨Yk, hYk⟩ : ∃ Yk, Yk = Real.exp (K₀ * Real.log θ.Y) := ⟨_, rfl⟩
  have hYk0 : 0 ≤ Yk := hYk ▸ (Real.exp_pos _).le
  rw [← hYk] at hnode
  have hW2 : 1 ≤ W * W := by nlinarith
  have hWW : W ≤ W * W := le_mul_of_one_le_right (by linarith) hW
  obtain ⟨V, hV⟩ : ∃ V, V = Yk + W * W := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by rw [hV]; linarith
  have hTβ0 : 0 ≤ T + β := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 4 ^ ((θ.P + 1) * m * (q.length + 1)) := ⟨_, rfl⟩
  obtain ⟨d1, d2, d3, d4⟩ := dims_le m θ.P q.length
  rw [← hN] at d1 d2 d3 d4
  obtain ⟨R, hR⟩ : ∃ R, R = genB (2 ^ m) ((θ.P + 1) * (2 * (q.length * m)))
      ((θ.P + 1) * (4 * m)) θ.P θ.B V + evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) +
        (θ.B + (T + β) + 2 * V + 3) := ⟨_, rfl⟩
  have hG0 := genB_nonneg (d := 2 ^ m) (κ := (θ.P + 1) * (2 * (q.length * m)))
    (C := (θ.P + 1) * (4 * m)) (P := θ.P) hB (by linarith : 0 ≤ V)
  have hE1 := (evoBound_spec (N := N) (J := l.length + 1) hg0 le_rfl hTβ0 zero_le_one).1
  have hextra : θ.B + (T + β) + 2 * V + 3 ≤ R := by rw [hR]; linarith
  have h1R : 1 ≤ R := by linarith
  have hvR : genB (2 ^ m) ((θ.P + 1) * (2 * (q.length * m))) ((θ.P + 1) * (4 * m)) θ.P θ.B V +
      evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) ≤ R := by rw [hR]; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.exp (-θ.β * θ.B) / 4 := ⟨_, rfl⟩
  have hgu0 : ∀ p ∈ q, ‖gu β 0 p.1‖ ≤ 2 := fun p hp =>
    AnalyticSectorial.norm_gu_le' le_rfl hβ (hreg p hp)
  have hgu1 : ∀ p ∈ q, ‖gu β β p.1‖ ≤ 2 := fun p hp =>
    AnalyticSectorial.norm_gu_le' hβ le_rfl (hreg p hp)
  have hbW : ∀ α (i : Lex (Fin q.length × Fin m)), ‖(ruleFam Γ q).b α i‖ ≤ W * W := by
    intro α i
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hWq _ (node_mem _)).1 ((hWq _ (node_mem _)).2 _ _) (norm_nonneg _)
      (by linarith)
  have Kn : BKnown (ruleFam Γ q) (inputs Γ q β h₀ l) β V R μ :=
    { w := fun i => hin ⟨_, node_mem (ofLex i).1, .inl rfl⟩
      a := fun _ _ => g_ite gauss.one_mem gauss.zero_mem
      b := fun α i => bcost_mul (hin ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩)
        (hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨(ofLex i).2, α, rfl⟩)))⟩)
        fun _ => (hbW α i).trans (by linarith)
      g0 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩
      g1 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩
      nw := fun i => (hnode _ (node_mem _)).trans (by linarith)
      na := fun _ _ => by
        show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> simp
      nb := fun α i => (hbW α i).trans (by linarith)
      ng0 := fun i => hgu0 _ (node_mem _)
      ng1 := fun i => hgu1 _ (node_mem _)
      one_le := hV1
      le := by linarith }
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = Real.exp (-θ.β * θ.B) / 2 := ⟨_, rfl⟩
  have hz : 0 < z₀ := by rw [hz₀]; positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-θ.β * θ.B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [θ.β_pos])
    rw [hz₀]; linarith
  have hμz : μ = z₀ / 2 := by rw [hμ, hz₀]; ring
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := bcost_values Kn hβ (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inl hx))) (l := l)
    (fun s hs => ⟨fun x hx => .inr (.inr (.inr ⟨s, hs, hx⟩)), hk s hs⟩)
    ((card_auxF m θ.P q.length).trans hN.symm)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_mode m θ.P _) rfl hg0 hT
    (δ := z₀ * θ.δ / 8) (by positivity) (by nlinarith)
    (fun ω => gen _ _ _ (H0 ω).2.2 fun _ => by simp)
    (fun ω s hs => ⟨gen _ _ _ (H1 ω s hs).2.1 (s ω).lam_le, (H1 ω s hs).2.2⟩) H2 hB
    (fun ω i j => Quench.entry_le (H0 ω).2.2 i j)
    (fun s hs ω i j => Quench.entry_le (H1 ω s hs).2.1 i j) hvR
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const l hk
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF (l.map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧ ∃ c, IsCorrF Γ β T (h₀ ω)
      (l.map fun s => s ω) c ∧ ‖c₀ * (za ω / zb ω) - c‖ ≤ 2 * θ.δ := fun ω => by
    obtain ⟨c, c1, c2, c3, c4⟩ := q4 (h₀ ω) (l.map fun s => s ω) (H0 ω).1 (H0 ω).2.1
      (fun s hs => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact ⟨(H1 ω s' hs').1, (H1 ω s' hs').2.2⟩) (by rw [List.map_map]; exact H2 ω)
    have hz2 : z₀ ≤ ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P))‖ := by
      refine le_trans ?_ c3
      rw [hz₀]
      have h1 : β * ‖h₀ ω‖ ≤ θ.β * θ.B :=
        mul_le_mul hβθ (H0 ω).2.2 (norm_nonneg _) θ.β_pos.le
      gcongr ?_ / 2
      exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 hz2 c4 (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P))‖ := hz.trans_le hz2
    have hab : ‖auxValF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) /
        auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact c4
    have hzb : μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P)))
        (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : z₀ * θ.δ / 8 ≤ z₀ / 2 := by nlinarith
      rw [hμz]; linarith
    refine ⟨hzb, ?_, c, c1, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (ruleFam Γ q) β (h₀ ω)
        (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (ruleFam Γ q) β (h₀ ω)
          (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m θ.P))) +
          (auxCorrF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e, two_mul]
      refine norm_add_le_of_le ?_ c2
      rw [norm_mul]
      exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul θ.δ).le
  have h3R : (3 : ℝ) ≤ R := by linarith
  have hprog : BComputes R μ (inputs Γ q β h₀ l) {fun ω => c₀ * (za ω / zb ω)} (k + 3) :=
    hc.bind fun S₁ _ g1 => (bcost_gauss hc₀ (hs1.trans h1R)).mul
      (k' := 1) (BComputes.op (.div (g1 (.inl rfl)) (g1 (.inr rfl)) fun ω => (key ω).1)
        fun ω => (key ω).2.1.trans h3R) fun ω => by
          rw [norm_mul]
          exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
            (by linarith)
  have ht : ∀ ω, ∀ s ∈ l, (s ω).t ≤ T := fun ω s hs => by
    refine le_trans ?_ (H2 ω)
    exact List.single_le_sum (fun x hx => by
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; exact (s' ω).t_nonneg) _
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hinR : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ R := by
    have hb : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ θ.B + (T + β) + 2 * V + 3 := by
      rintro x (hx | ⟨p, hp, hx | hx | hx | hx | ⟨α, α', hx⟩⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨s, hs, hx⟩) ω
      · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ]
        linarith
      · subst hx; exact (hnode p hp).trans (by linarith)
      · subst hx; exact (hWq p hp).1.trans (by linarith)
      · subst hx; exact (hgu0 p hp).trans (by linarith)
      · subst hx; exact (hgu1 p hp).trans (by linarith)
      · subst hx; exact ((hWq p hp).2 α α').trans (by linarith)
      · exact (Quench.entry_le (H0 ω).2.2 i j).trans (by linarith)
      · rcases hx with hx | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨α, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx]
          show ‖((s ω).t : ℂ)‖ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (s ω).t_nonneg]
          linarith [ht ω s hs]
        · exact (Quench.entry_le (H1 ω s hs).2.1 i j).trans (by linarith)
        · exact (Quench.entry_le (H1 ω s hs).2.2 i j).trans (by linarith)
        · exact ((s ω).lam_le α).trans (by linarith)
    exact fun x hx ω => (hb x hx ω).trans hextra
  rw [hgdef, hTβ, hJ, hz₀] at hkle
  have hst := steps_le hK₀ θ d4 (by rw [hN]; exact stageCost_dim m θ.P q.length) hkle
  have hRb : 5 * R ≤ (N : ℝ) ^ 3 * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β)) := by
    have := rb_le (N := N) (d := 2 ^ m) (κ := (θ.P + 1) * (2 * (q.length * m)))
      (C := (θ.P + 1) * (4 * m)) (P := θ.P) (J := l.length) (B := θ.B) (Yk := Yk) (W := W)
      (g := g) (Tβ := T + β) d1 d2 d3 d4 hB hYk0 hW hg0 hTβ0
    rw [← hV, ← hR, hYk, hgdef, hTβ] at this
    exact this
  rw [hN, hM] at hst hRb
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, R, h1R, hμ ▸ hprog, ?_, hinR, hRb,
    fun ω => (key ω).2.2⟩
  push_cast at hst ⊢
  exact hst

end program

/-! ## Parameters for `β ≥ 0` -/

section par
variable {K₀ β T δ B : ℝ}

/-- Parameters for `β ≥ 0`, with half of the time moved into the temperature parameter. -/
noncomputable def parOf (J P M : ℕ) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) (hB : 0 ≤ B)
    (hM : (M : ℝ) ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) : Par m K₀ where
  J := J
  P := P
  M := M
  β := β + T / 2
  T := T / 2
  δ := δ
  B := B
  β_pos := by
    by_contra h
    have h1 : β = 0 := by linarith
    have h2 : T = 0 := by linarith
    rw [h1, h2, add_zero, mul_zero] at hW
    linarith
  T_nonneg := by linarith
  δ_pos := hδ
  δ_lt := hδ1
  W_ge := by rwa [show T / 2 + (β + T / 2) = T + β by ring]
  B_nonneg := hB
  M_le := by rwa [show T / 2 + (β + T / 2) = T + β by ring]

variable (J P M : ℕ) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
  (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) (hB : 0 ≤ B)
  (hM : (M : ℝ) ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2)

lemma parOf_Y : (parOf J P M hβ hT hδ hδ1 hW hB hM).Y = 4 * m * (P + 1) * (T + β) / δ := by
  show 4 * m * (P + 1) * (T / 2 + (β + T / 2)) / δ = _
  rw [show T / 2 + (β + T / 2) = T + β by ring]

lemma parOf_X : (parOf J P M hβ hT hδ hδ1 hW hB hM).X =
    (J + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ) := by
  rw [Par.X, parOf_Y]; rfl

lemma parOf_time : T + β = (parOf J P M hβ hT hδ hδ1 hW hB hM).T +
    (parOf J P M hβ hT hδ hδ1 hW hB hM).β := by
  show T + β = T / 2 + (β + T / 2); ring

lemma parOf_beta : β ≤ (parOf J P M hβ hT hδ hδ1 hW hB hM).β := by
  show β ≤ β + T / 2; linarith

end par

/-- The generator for a rule with nodes at most `(W/δ)^K` and weights of mass at most
    `K log(W/δ)`. -/
lemma gen_of_mass {K₀ β : ℝ} (θ : Par m K₀) {q : List (ℂ × ℂ)} (hβ : 0 ≤ β) (hM : q.length = θ.M)
    (hreg : ∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)
    (hnode : ∀ p ∈ q, ‖p.1‖ ≤ Real.exp (K₀ * Real.log θ.Y)) (hmass : mass Γ q ≤ K₀ * Real.log θ.Y)
    (re : Bool) (h : IOp m) (lam : Fin m → ℂ) (hh : ‖h‖ ≤ θ.B) (hlam : ∀ α, ‖lam α‖ ≤ 1) :
    ‖auxGenF (ruleFam Γ q) θ.P β re h lam‖ ≤ θ.g := by
  refine (norm_gen_le _ β re h hlam (norm_fz_le hnode re) norm_ampX_le
    (norm_ampY_reg hmass hβ hreg re) (card_mode m θ.P _) rfl).trans ?_
  rw [hM]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl

/-- A bound for finitely many weights and values of `Γ`. -/
lemma exists_weight_bound (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W := by
  obtain ⟨W, hW⟩ := ((List.finite_toSet q).image fun p => ‖p.2‖ + ‖Γ p.1‖).bddAbove
  refine ⟨max 1 W, le_max_left _ _, fun p hp => ?_⟩
  have h : ‖p.2‖ + ‖Γ p.1‖ ≤ W := hW ⟨p, hp, rfl⟩
  have h1 := norm_nonneg p.2
  have h2 := norm_nonneg (Γ p.1)
  exact ⟨le_max_of_le_right (by linarith), fun α α' => le_max_of_le_right
    ((norm_apply_le_l2_opNorm _ α α').trans (by linarith))⟩

/-! ## The number of operations for a given rule -/

/-- `cost_of_rule` for `β ≥ 0`: the count for a rule with error `δ/(16 W²)` for the kernels, at most
    `K₀ log²(W/δ)` nodes of norm at most `(W/δ)^K₀` in the region of bounded thermal factors, and
    weights of mass at most `K₀ log(W/δ)`. -/
theorem cost_of_rule_of_nonneg {K₀ : ℝ} (hK₀ : 0 < K₀) {k₀ : ℕ}
    (hk₀ : ∀ θ : Par m K₀, θ.F ≤ θ.X ^ k₀) (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {P : ℕ} {β T δ : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) {q : List (ℂ × ℂ)}
    (q1 : (q.length : ℝ) ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2)
    (q2 : ∀ p ∈ q, (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2) ∧
      ‖p.1‖ ≤ Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)))
    (q3 : mass Γ q ≤ K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ))
    (hq : IsQuad Γ β T (δ / (16 * (4 * m * (P + 1) * (T + β)) ^ 2)) q)
    {Ω : Type u} {B : ℝ} {h₀ : Ω → IOp m} {l : List (Ω → FStep m P)} (hB : 0 ≤ B)
    (H : Admissible T B h₀ l) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
      (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
        ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ k₀ ∧
      ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  set θ := parOf (B := B) l.length P q.length hβ hT hδ hδ1 hW hB q1 with hθ
  have hY : θ.Y = 4 * m * (P + 1) * (T + β) / δ := parOf_Y ..
  have hX : θ.X = (l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ) :=
    parOf_X ..
  obtain ⟨W, hW1, hWq⟩ := exists_weight_bound Γ q
  obtain ⟨z, k, R, -, h1, h2, -, -, h3⟩ := bprog_of_par (Γ := Γ) hK₀ θ hβ (parOf_beta ..) hT
    (parOf_time ..) rfl hW1 hWq (fun p hp => (q2 p hp).1)
    (fun p hp => by rw [hY]; exact (q2 p hp).2)
    (gen_of_mass θ hβ rfl (fun p hp => (q2 p hp).1) (fun p hp => by rw [hY]; exact (q2 p hp).2)
      (by rw [hY]; exact q3))
    (fun h₀ l H hh hl hlT => corr_of_rule_of_nonneg hi hp hβ hδ hδ1 hW hq H hh hl hlT) (Ω := Ω)
    (h₀ := h₀) (l := l) rfl H
  refine ⟨z, k, h1.computes (by positivity), h2.trans ?_, h3⟩
  rw [← hX]
  push_cast
  exact mul_le_mul_of_nonneg_left (hk₀ θ) (by positivity)

/-! ## Lipschitz drives -/

section smooth
variable {P : ℕ} {β T δ ℓ : ℝ}

/-- With `N ≥ 4 (1 + b) (P + 1) ℓ T²/δ` constant steps for each leg, the stepped correlator is
    within `δ` of the driven one, `β ≥ 0`. -/
lemma stepped_near_of_nonneg (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {N : ℕ} (hN : N ≠ 0)
    (hNK : 4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ ≤ N) {c : ℂ}
    (hc : IsCorrF Γ β T h₀ (l.flatMap (FLeg.refine N)) c) :
    ∃ c', IsDrivenCorrF Γ β T h₀ l c' ∧ ‖c - c'‖ ≤ δ := by
  obtain ⟨c', hc'⟩ := exists_corrD_of_nonneg hi hp hβ hT H hh hℓ hl hlT
  refine ⟨c', hc', (stepped_sub_le hi hp hβ hT hh hℓ hl hlT hN hc hc').trans ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [div_le_iff₀ hδ] at hNK
  rw [mul_div_assoc', div_le_iff₀ hN0]
  linarith

/-- `smooth_steps_le` for `β ≥ 0`. -/
lemma smooth_steps_le_of_nonneg {n : ℕ} {c : ℝ} (hW : 1 ≤ 4 * m * (P + 1) * (T + β))
    (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) :
    ((n * (⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 + 1) : ℕ) : ℝ) + 1 ≤
      (c + 3) * (4 * m * (P + 1) * (T + β) / δ) ^ 2 * ((n + 1) * (1 + ℓ)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · have hT0 : 0 < T := by
      rcases hT.eq_or_lt with rfl | h
      · rw [add_zero, mul_zero] at hW; linarith
      · exact h
    have key : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ((n * (⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 + 1) : ℕ) : ℝ) + 1 ≤
          (c + 3) * (4 * m * (P + 1) * (T + b) / δ) ^ 2 * ((n + 1) * (1 + ℓ)) := by
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb : 0 < b := hb
      refine smooth_steps_le (hW.trans ?_) hb hT hδ hδ1 hℓ hc
      gcongr
    refine ge_of_tendsto (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds) key
    have : Continuous fun b : ℝ =>
        (c + 3) * (4 * m * (P + 1) * (T + b) / δ) ^ 2 * ((n + 1) * (1 + ℓ)) := by fun_prop
    exact this.tendsto 0
  · exact smooth_steps_le hW hβ hT hδ hδ1 hℓ hc

/-- **From constant steps to Lipschitz drives, `β ≥ 0`**: a count `E ((J + 1)(1 + B))^K` for `J`
    constant steps gives `E ((c + 3) (W/δ)²)^K ((n + 1)(1 + B)(1 + ℓ))^K` for `n` legs, with
    `⌈c (P + 1) ℓ T²/δ⌉₊ + 1` steps for each leg, `c = 4 (1 + b)`, `b = bΓ Γ`. -/
theorem smooth_count_of_nonneg (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hW : 1 ≤ 4 * m * (P + 1) * (T + β)) {q : List (ℂ × ℂ)} {E : ℝ} (hE : 0 ≤ E) {K : ℕ}
    {Ω : Type u} {B : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) {h₀ : Ω → IOp m}
    (h : ∀ l : List (Ω → FStep m P), Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
      Computes (inputs Γ q β h₀ l) {z} k ∧ (k : ℝ) ≤ E * ((l.length + 1) * (1 + B)) ^ K ∧
        ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ)
    {l : List (Ω → FLeg m P)} (H : DriveAdmissible T B ℓ h₀ l) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (smoothInputs Γ q β h₀ l
        (⌈4 * (1 + bΓ Γ) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
      (k : ℝ) ≤ E * ((4 * (1 + bΓ Γ) + 3) * (4 * m * (P + 1) * (T + β) / δ) ^ 2) ^ K *
        ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
      ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  have hb := bΓ_nonneg Γ
  set c := 4 * (1 + bΓ Γ) with hc
  have hc0 : 0 ≤ c := by positivity
  set N := ⌈c * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1 with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; omega
  have hNK : c * (P + 1) * ℓ * T ^ 2 / δ ≤ N :=
    (Nat.le_ceil _).trans (by rw [hNdef]; push_cast; linarith)
  obtain ⟨z, k, k1, k2, k3⟩ := h _ (H.refine hN)
  rw [length_famRefine_flatMap] at k2
  refine ⟨z, k, k1.mono (inputs_sub Γ q β h₀ l hN) subset_rfl le_rfl, k2.trans ?_, fun ω => ?_⟩
  · have s1 := smooth_steps_le_of_nonneg (n := l.length) hW hβ hT hδ hδ1 hℓ hc0
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hE
    calc _ ≤ (c + 3) * (4 * m * (P + 1) * (T + β) / δ) ^ 2 * ((l.length + 1) * (1 + ℓ)) *
          (1 + B) := by gcongr
      _ = _ := by ring
  · obtain ⟨c₁, hc₁, hz⟩ := k3 ω
    rw [famRefine_flatMap] at hc₁
    obtain ⟨c', hc', h1⟩ := stepped_near_of_nonneg hi hp hβ hT hδ (H.prep ω).1 (H.prep ω).2.1 hℓ
      (H.good ω) (H.time' ω) hN hNK hc₁
    refine ⟨c', hc', ?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (z ω) c₁ c']

end smooth

end ImpurityComplexity.Folds
