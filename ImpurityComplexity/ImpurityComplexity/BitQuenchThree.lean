import ImpurityComplexity.BitQuench

/-!
# Theorem 3 with rounding

`theorem_three_bits`: the program of `theorem_three_cost`, run with every number rounded to
`2^{-b}`, computes the correlators after the quench up to `3δ`, with `b` and the logarithms of all
magnitudes at most `((2+T)/δ)^K · (1 + log W)`, where `W` bounds the weights of the rule and the
values of `Γ` at its nodes.
-/

namespace ImpurityComplexity.Arith

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ} {k : ℕ}

lemma BComputes.norm_le {z : Ω → ℂ} (h : BComputes R μ S {z} k)
    (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R) (ω : Ω) : ‖z ω‖ ≤ R := by
  obtain ⟨l, -, -, h3, h4⟩ := h
  rcases h3 (Set.mem_singleton z) with hz | hz
  · exact hS z hz ω
  · exact h4 z hz ω

end ImpurityComplexity.Arith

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
  {q : List (ℂ × ℂ)} {Rb μ W : ℝ}

/-! ## The program with bounds -/

lemma norm_ruleQ_b_le (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (c k) :
    ‖(ruleQ Γ q).b c k‖ ≤ W * W := by
  set p := q.get (ofLex k).1
  have hp := hW p (List.get_mem _ _)
  show ‖qconj _ (p.2 * Γ p.1 _ _) * qmul _ (fun _ => 1) (fun _ => 1) _‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (qmul_one_le _ _)).trans ?_
  have : ∀ t (x : ℂ), ‖qconj t x‖ = ‖x‖ := fun t x => by unfold qconj; split_ifs <;> simp
  rw [this, norm_mul]
  exact mul_le_mul hp.1 (hp.2 _ _) (norm_nonneg _) ((norm_nonneg _).trans hp.1)

lemma bcost_ruleQ (hS : bathIn Ω Γ q ⊆ S) (h1 : ∀ p ∈ q, ‖p.1‖ ≤ Rb)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hWR : W * W ≤ Rb) (hR1 : 1 ≤ Rb) :
    BComputes Rb μ S (famEnt fun _ : Ω => ruleQ Γ q)
      (q.length * m * 3 + ((m + m) * (q.length * m) * 1 + (m + m) * (q.length * m) * 4)) := by
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have node : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).1) ∈ S :=
    fun j => hS ⟨_, List.get_mem _ _, .inl rfl⟩
  have cw : ∀ j : Lex (Fin q.length × Fin m),
      BComputes Rb μ S {fun _ : Ω => (ruleQ Γ q).w j} 3 := by
    intro j
    have hn := h1 _ (List.get_mem q (ofLex j).1)
    show BComputes Rb μ S {fun _ => qw (q.get (ofLex j).1).1} 3
    unfold qw
    split_ifs
    · exact BComputes.of_subset (sub_single.mpr (node j)) 3
    · exact ((BComputes.of_subset (sub_single.mpr (node j)) 0).star fun _ => hn).neg hR1
        fun _ => by simpa using hn
  have ca : ∀ p : Fin (m + m) × Lex (Fin q.length × Fin m),
      BComputes Rb μ S {fun _ : Ω => (ruleQ Γ q).a p.1 p.2} 1 := fun p =>
    bcost_gauss (g_ite (qmul_gauss _ _) gauss.zero_mem) ((ruleQ_a_le _ _).trans hR1)
  have cb : ∀ p : Fin (m + m) × Lex (Fin q.length × Fin m),
      BComputes Rb μ S {fun _ : Ω => (ruleQ Γ q).b p.1 p.2} 4 := by
    rintro ⟨c, j⟩
    set p := q.get (ofLex j).1
    have hp := hW p (List.get_mem _ _)
    have hx : ‖p.2 * Γ p.1 (ofLex j).2 (chan m c).2‖ ≤ Rb := by
      rw [norm_mul]
      exact (mul_le_mul hp.1 (hp.2 _ _) (norm_nonneg _) ((norm_nonneg _).trans hp.1)).trans hWR
    have h1 := (BComputes.of_subset (R := Rb) (μ := μ)
      (sub_single.mpr (hS ⟨_, List.get_mem _ (ofLex j).1, .inr (.inl rfl)⟩)) 0).mul
        (BComputes.of_subset (sub_single.mpr (hS ⟨_, List.get_mem _ (ofLex j).1,
          .inr (.inr ⟨(ofLex j).2, (chan m c).2, rfl⟩)⟩)) 0) (fun _ => hx)
    have hq : ‖qconj (chan m c).1 (p.2 * Γ p.1 (ofLex j).2 (chan m c).2)‖ ≤ Rb := by
      unfold qconj; split_ifs
      · exact hx
      · rw [Complex.norm_conj]; exact hx
    have h2 : BComputes Rb μ S {fun _ : Ω => qconj (chan m c).1 (p.2 *
        Γ p.1 (ofLex j).2 (chan m c).2)} 2 := by
      unfold qconj
      split_ifs
      · exact h1.le (by norm_num)
      · exact h1.star fun _ => hx
    exact (h2.mul (bcost_gauss (qmul_gauss _ _) ((qmul_one_le _ _).trans hR1)) fun _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (qmul_one_le _ _)).trans hq).le (by norm_num)
  have := (BComputes.range cw).union ((BComputes.range ca).union (BComputes.range cb))
  rw [Fintype.card_prod, Fintype.card_fin, hD] at this
  exact this

lemma norm_chO_le (c : Fin (m + m)) : ‖chO m c‖ ≤ 1 := by
  refine Fin.addCases (fun α => ?_) (fun α => ?_) c
  · rw [chO, Fin.addCases_left, norm_neg, l2_opNorm_conjTranspose]; exact norm_jw_le α
  · rw [chO, Fin.addCases_right]; exact norm_jw_le α

lemma norm_partL_single (o : Bool) (p r : Finset (Fin m)) :
    ‖partL m o (Matrix.single p r 1)‖ ≤ 1 :=
  norm_part_le (norm_single_le' p r) o

lemma bcost_pre {h σ A B : Ω → IOp m} {t t' : Ω → ℝ} {T : ℝ}
    (htt : ∀ ω, 0 ≤ t' ω ∧ t' ω ≤ t ω ∧ t ω ≤ T) (hAB : ∀ ω, ‖A ω‖ ≤ 1 ∧ ‖B ω‖ ≤ 1)
    (h1 : ∀ p ∈ q, ‖p.1‖ ≤ Rb) (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W)
    (hWR : W * W ≤ Rb) (hR1 : 1 ≤ Rb) (hTR : T ≤ Rb) (hd : (2 : ℝ) ^ m * 2 ^ m ≤ Rb) :
    BComputes Rb μ (quenchIn Γ q h σ A B t t') (preIn Γ q A B t t') (preCost m (q.length * m)) := by
  have hd' : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hdR : (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) * (1 * 1) ≤
      Rb := by
    rw [hd']; push_cast; linarith
  have c1 := bcost_ruleQ (Ω := Ω) (S := quenchIn Γ q h σ A B t t') (μ := μ) (Γ := Γ) (q := q)
    (fun x hx => .inr (.inr (.inr (.inr (.inr (.inr hx)))))) h1 hW hWR hR1
  have hz : ∀ ω, ‖(t ω : ℂ) - (t' ω : ℂ)‖ ≤ Rb := fun ω => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [htt ω])]
    linarith [htt ω]
  have c2 : BComputes Rb μ (quenchIn Γ q h σ A B t t') {fun ω => ((t ω - t' ω : ℝ) : ℂ)} 1 :=
    (BComputes.op (.sub (a := fun ω => (t ω : ℂ)) (b := fun ω => (t' ω : ℂ)) (Or.inl rfl)
      (Or.inr (Or.inl rfl))) hz).mono subset_rfl
        (Set.singleton_subset_singleton.mpr (funext fun ω => by push_cast; rfl)) le_rfl le_rfl
  have hA : mEnt A ⊆ quenchIn Γ q h σ A B t t' := fun x hx => .inr (.inr (.inr (.inr (.inl hx))))
  have hB : mEnt B ⊆ quenchIn Γ q h σ A B t t' :=
    fun x hx => .inr (.inr (.inr (.inr (.inr (.inl hx)))))
  have c3 := BComputes.iUnion fun o => bcost_linear (R := Rb) (μ := μ) (partL m o) (gmat_part o) hA
    (c := 1) (q := 1) (fun ω p r => entry_le (hAB ω).1 p r)
    (fun p r a b => entry_le (norm_partL_single o p r) a b) hR1 hdR
  have c4 := BComputes.iUnion fun o => bcost_linear (R := Rb) (μ := μ) (partL m o) (gmat_part o) hB
    (c := 1) (q := 1) (fun ω p r => entry_le (hAB ω).2 p r)
    (fun p r a b => entry_le (norm_partL_single o p r) a b) hR1 hdR
  have c5 := BComputes.iUnion (S := quenchIn Γ q h σ A B t t') (R := Rb) (μ := μ)
    fun c : Fin (m + m) => BComputes.range
      (f := fun p : Finset (Fin m) × Finset (Fin m) => fun _ : Ω => chO m c p.1 p.2)
      fun p => bcost_gauss (gmat_chO c p.1 p.2) ((entry_le (norm_chO_le c) p.1 p.2).trans hR1)
  rw [hd', Fintype.card_bool] at c3 c4
  rw [Fintype.card_fin, Fintype.card_prod, hd'] at c5
  exact c1.union (c2.union (c3.union (c4.union c5)))

lemma bcost_sum4 {f : Bool → Bool → Ω → ℂ} {k : ℕ} (hf : ∀ o o', BComputes Rb μ S {f o o'} k)
    {c : ℝ} (hc : ∀ o o' ω, ‖f o o' ω‖ ≤ c) (hcR : 4 * c ≤ Rb) :
    BComputes Rb μ S {fun ω => ∑ o, ∑ o', f o o' ω} (4 * k + 9) := by
  have h1 := BComputes.range (S := S) (R := Rb) (μ := μ) (f := fun p : Bool × Bool => f p.1 p.2)
    fun p => hf p.1 p.2
  rw [Fintype.card_prod, Fintype.card_bool] at h1
  refine (h1.bind fun S' _ h2 => (bcost_sum Finset.univ (fun o _ => bcost_sum Finset.univ
    (fun o' _ => BComputes.of_subset (sub_single.mpr (h2 ⟨(o, o'), rfl⟩)) 0) fun ω => ?_)
      fun ω => ?_)).le (by simp)
  · simp only [Fintype.sum_bool]
    linarith [hc o true ω, hc o false ω, norm_nonneg (f o true ω)]
  · simp only [Fintype.sum_bool]
    have := norm_add_le (f true true ω) (f true false ω)
    have := norm_add_le (f false true ω) (f false false ω)
    linarith [hc true true ω, hc true false ω, hc false true ω, hc false false ω,
      norm_nonneg (f true true ω)]

section program
variable {Λ T : ℝ} {h σ A B : Ω → IOp m} {t t' : Ω → ℝ} (H : QFam Λ T h σ A B t t')

/-- One part of the correlator, with bounds. -/
lemma bcost_part {k : ℕ} {g δ c₀ : ℝ} (hg : 0 ≤ g) (hgen : ∀ ω, ‖smallGen Γ q k (h ω)‖ ≤ g)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1) {S₁ : Set (Ω → ℂ)}
    (hS : quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t' ⊆ S₁) (hc : 1 ≤ c₀)
    (hn : ∀ p ∈ q, ‖p.1‖ ≤ c₀) (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W)
    (hWc : W * W ≤ c₀) (hΛ : Λ ≤ c₀)
    (hR : genBound (Fintype.card (Finset (Fin m))) (Fintype.card (Lex (Fin q.length × Fin m)))
      (m + m) c₀ + evoBound (Fintype.card (SmallIx m q k)) 2 g 1 T 1 * (1 + 1) ≤ Rb)
    (o o' : Bool) :
    ∃ (z : Ω → ℂ) (n : ℕ), BComputes Rb μ S₁ {z} n ∧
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
  have hh : ∀ s ∈ [stA H o, stB H o'], ∀ ω p r, ‖(s ω).h p r‖ ≤ c₀ := by
    intro s hs ω p r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact (entry_le (norm_of_psd (H.pos ω) (H.le ω)) p r).trans hΛ
    · exact (entry_le (norm_of_psd (H.pos ω) (H.le ω)) p r).trans hΛ
  obtain ⟨z, n, c1, c2, c3⟩ := bcost_qsec (R := (· = 0)) (K := k) (Rb := Rb) (μ := μ)
    (par_parity m) GMat.parity gmat_zeroK (fun a b => by unfold zeroK; split_ifs <;> simp)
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
      linarith) (fun ω p r => norm_entry_le (H.dens ω).1 (H.dens ω).2 p r) hc
    (fun _ j => ruleQ_w_le hn j) (fun _ c j => ruleQ_a_le c j)
    (fun _ c j => (norm_ruleQ_b_le hW c j).trans hWc) hh hR
  rw [hd, hD] at c2
  exact ⟨z, n, c1, c2, c3⟩

end program

/-! ## The size of the bits -/

lemma log_qBound {d D n N : ℕ} {Λ g T W : ℝ} (hΛ : 0 ≤ Λ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hW : 1 ≤ W) :
    Real.log (5 * (4 * (genBound d D n ((1 + Λ) * (1 + g) * (W * W)) +
      evoBound N 2 g 1 T 1 * (1 + 1))) / 1 ^ 2) ≤
      20 * (64 * (((d : ℝ) * d + 1) * (D + 1) * (n + 1)) * (1 + Λ) * (1 + g) +
        12 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g)) + g * T + 2 * Real.log W := by
  set E := Real.exp (g * T) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hg hT)
  have hW2 : 1 ≤ W * W := by nlinarith
  set Q : ℝ := ((d : ℝ) * d + 1) * (D + 1) * (n + 1) with hQ
  have hQ1 : 1 ≤ Q := by
    have : (0 : ℝ) ≤ d * d := by positivity
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith [D.cast_nonneg (α := ℝ)])) (by linarith [n.cast_nonneg (α := ℝ)])
  set c := (1 + Λ) * (1 + g) * (W * W) with hc
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hW2
  have eg : genBound d D n c = 32 * Q * (c + 1) := by unfold genBound; rw [hQ]
  have ee : evoBound N 2 g 1 T 1 = 3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * E * 2 := by
    unfold evoBound; rw [one_pow, mul_one]; ring
  set P := 20 * (64 * Q * (1 + Λ) * (1 + g) + 12 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g))
    with hP
  have hP0 : 0 < P := by positivity
  have a1 : 32 * Q * (c + 1) ≤ 64 * Q * (1 + Λ) * (1 + g) * ((W * W) * E) :=
    calc 32 * Q * (c + 1) ≤ 32 * Q * (2 * c) := by gcongr; linarith
      _ = 64 * Q * (1 + Λ) * (1 + g) * (W * W) * 1 := by rw [hc]; ring
      _ ≤ 64 * Q * (1 + Λ) * (1 + g) * (W * W) * E := by gcongr
      _ = _ := by ring
  have a2 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * E * 2 * (1 + 1) ≤
      12 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * ((W * W) * E) :=
    calc _ = 12 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * (1 * E) := by ring
      _ ≤ _ := by gcongr
  have key : 5 * (4 * (genBound d D n c + evoBound N 2 g 1 T 1 * (1 + 1))) / 1 ^ 2 ≤
      P * ((W * W) * E) := by
    rw [eg, ee, one_pow, div_one, hP]
    nlinarith
  have hpos : 0 < 5 * (4 * (genBound d D n c + evoBound N 2 g 1 T 1 * (1 + 1))) / 1 ^ 2 := by
    rw [eg, ee]; positivity
  calc _ ≤ Real.log (P * ((W * W) * E)) := Real.log_le_log hpos key
    _ = Real.log P + 2 * Real.log W + g * T := by
      rw [Real.log_mul (x := P) hP0.ne' (by positivity),
        Real.log_mul (x := W * W) (y := E) (by positivity) (by positivity),
        Real.log_mul (x := W) (y := W) (by positivity) (by positivity), hE, Real.log_exp]
      ring
    _ ≤ _ := by have := Real.log_le_sub_one_of_pos hP0; linarith

/-- The bound for the bits in the parameters of the count. -/
noncomputable def CPar.B {K : ℝ} (θ : CPar m K) (Λ : ℝ) (k : ℕ) : ℝ :=
  2 * θ.X ^ k * (20 * (64 * (((2 : ℝ) ^ m * 2 ^ m + 1) * (θ.D + 1) * (2 * m + 1)) * (1 + Λ) *
    (1 + θ.g) + 12 * ((θ.N : ℝ) + 1) ^ 3 * (1 + θ.T) * (1 + θ.g)) + θ.g * θ.T) +
    4 * θ.X + 1 + 4 * θ.X ^ k

lemma bits_poly {K Λ : ℝ} (hK : 0 < K) (hΛ : 0 ≤ Λ) (k : ℕ) :
    ∃ k' : ℕ, ∀ θ : CPar m K, θ.B Λ k ≤ θ.X ^ k' := by
  have hX : ∀ θ : CPar m K, 2 ≤ θ.X := fun θ => by linarith [θ.X_ge]
  have c : ∀ {c : ℝ}, 0 ≤ c → Folds.PolyLe (CPar.X (m := m) (K := K)) fun _ => c := .const hX
  have pX : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => θ.X :=
    .of_le fun θ => ⟨by linarith [θ.X_ge], le_rfl⟩
  have pk : Folds.PolyLe (CPar.X (m := m) (K := K)) fun θ => θ.X ^ k :=
    ⟨k, fun θ => ⟨pow_nonneg (by linarith [θ.X_ge]) _, le_rfl⟩⟩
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
  have a2 : (0 : ℝ) ≤ 2 ^ m * 2 ^ m + 1 := by positivity
  have a3 : (0 : ℝ) ≤ 2 * m + 1 := by positivity
  have a4 : (0 : ℝ) ≤ 1 + Λ := by linarith
  have r1 := ((c a2).mul hX (pD.add hX (c zero_le_one))).mul hX (c a3)
  have q1 := (((c (by norm_num : (0 : ℝ) ≤ 64)).mul hX r1).mul hX (c a4)).mul hX
    ((c zero_le_one).add hX pg)
  have pN1 := pN.add hX (c zero_le_one)
  have s1 := (c (by norm_num : (0 : ℝ) ≤ 12)).mul hX ((pN1.mul hX pN1).mul hX pN1)
  have q2 := (s1.mul hX ((c zero_le_one).add hX pT)).mul hX ((c zero_le_one).add hX pg)
  have pP := (c (by norm_num : (0 : ℝ) ≤ 20)).mul hX (q1.add hX q2)
  have u1 := ((c zero_le_two).mul hX pk).mul hX (pP.add hX (pg.mul hX pT))
  have u2 := (u1.add hX ((c (by norm_num : (0 : ℝ) ≤ 4)).mul hX pX)).add hX (c zero_le_one)
  obtain ⟨k', hk'⟩ := u2.add hX ((c (by norm_num : (0 : ℝ) ≤ 4)).mul hX pk)
  refine ⟨k', fun θ => le_trans (le_of_eq ?_) (hk' θ).2⟩
  unfold CPar.B
  beta_reduce
  ring

lemma sq_le_genBound {d D n : ℕ} {c : ℝ} (hc : 0 ≤ c) : (d : ℝ) * d ≤ genBound d D n c := by
  unfold genBound
  have h1 : (0 : ℝ) ≤ d * d := by positivity
  have h2 : (1 : ℝ) ≤ (D + 1) * (n + 1) := one_le_mul_of_one_le_of_one_le
    (by linarith [D.cast_nonneg (α := ℝ)]) (by linarith [n.cast_nonneg (α := ℝ)])
  have h3 : (d : ℝ) * d + 1 ≤ ((d : ℝ) * d + 1) * (D + 1) * (n + 1) := by
    rw [mul_assoc]; nlinarith
  nlinarith

/-! ## Theorem 3 with bits -/

variable {Δ E : ℝ}

/-- **Theorem 3 with rounding.** Under the hypotheses of `theorem_three` there is `K` such that
    for all `T ≥ 0` and `δ < 1/2` the rule `q` and cutoff `k` of `theorem_three` give one program
    for all instances `QFam Λ T`. If the weights of `q` and the entries of `Γ` at its nodes are at
    most `W ≥ 1`, the program has at most `((2+T)/δ)^K` steps, and with
    `b ≤ ((2+T)/δ)^K (1 + log W)` every run in which the inputs and the result of every step are
    rounded to `2^{-b}` computes every value up to `δ`; all values and inputs have modulus at most
    `2^b`. The exact output is within `2δ` of the correlator, so the rounded output is within
    `3δ`. -/
theorem theorem_three_bits {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ (q : List (ℂ × ℂ)) (k : ℕ),
      GoodNodes S s (((2 + T) / δ) ^ K) q ∧
      (q.length : ℝ) ≤ K * Real.log ((2 + T) / δ) ^ 2 ∧
      (Fintype.card (SmallIx m q k) : ℝ) ≤ ((2 + T) / δ) ^ K ∧
      ∀ W : ℝ, 1 ≤ W → (∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) →
      ∀ (Ω : Type u) (h σ A B : Ω → IOp m) (t t' : Ω → ℝ), QFam Λ T h σ A B t t' →
        ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (quenchIn Γ q h σ A B t t') {z} n b δ ∧
          (n : ℝ) ≤ ((2 + T) / δ) ^ K ∧
          (b : ℝ) ≤ ((2 + T) / δ) ^ K * (1 + Real.log W) ∧
          (∀ x ∈ quenchIn Γ q h σ A B t t', ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          ∀ ω, ∃ c, IsQuench Γ Δ E (h ω) (σ ω) (A ω) (B ω) (t ω) (t' ω) c ∧
            ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, H3⟩ := theorem_three (m := m) G hp h0 hΔ hE hΛ
  obtain ⟨k₁, hk₁⟩ := count_poly (m := m) hK₀
  obtain ⟨k₂, hk₂⟩ := bits_poly (m := m) hK₀ hΛ k₁
  refine ⟨max K₀ (max (k₁ : ℝ) k₂), lt_max_of_lt_left hK₀, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨q, k, g1, g2, g3, g4⟩ := H3 T δ hT hδ hδ2
  have hX : 1 ≤ (2 + T) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hmono : ((2 + T) / δ) ^ K₀ ≤ ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)
  have hnat : ∀ j : ℕ, (j : ℝ) ≤ max K₀ (max (k₁ : ℝ) k₂) → ((2 + T) / δ) ^ j ≤
      ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) := fun j hj => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX hj
  have hlog := sq_nonneg (Real.log ((2 + T) / δ))
  refine ⟨q, k, fun p hp => ⟨(g1 p hp).1, (g1 p hp).2.1, (g1 p hp).2.2.trans hmono⟩,
    g2.trans (by gcongr; exact le_max_left _ _), g3.trans hmono,
    fun W hW hWq Ω h σ A B t t' H => ?_⟩
  have hg : ∀ ω, ‖smallGen Γ q k (h ω)‖ ≤ ((2 + T) / δ) ^ K₀ := fun ω =>
    (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).1
  have hg0 : 0 ≤ ((2 + T) / δ) ^ K₀ := by positivity
  have hg1 : 1 ≤ ((2 + T) / δ) ^ K₀ := Real.one_le_rpow hX hK₀.le
  have hnode : ∀ p ∈ q, ‖p.1‖ ≤ ((2 + T) / δ) ^ K₀ := fun p hp => (g1 p hp).2.2
  obtain ⟨g, hgdef⟩ : ∃ g, g = ((2 + T) / δ) ^ K₀ := ⟨_, rfl⟩
  rw [← hgdef] at hg hg0 hg1 hnode
  have hW2 : 1 ≤ W * W := by nlinarith
  have hΛg : 1 ≤ (1 + Λ) * (1 + g) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (1 + Λ) * (1 + g) * (W * W) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c₀ := hc₀ ▸ one_le_mul_of_one_le_of_one_le hΛg hW2
  have hgc : g ≤ c₀ := by
    calc g ≤ 1 * (1 + g) * 1 := by linarith
      _ ≤ c₀ := by rw [hc₀]; gcongr; linarith
  have hWc : W * W ≤ c₀ := by
    calc W * W = 1 * (W * W) := (one_mul _).symm
      _ ≤ c₀ := by rw [hc₀]; gcongr
  have hΛc : Λ ≤ c₀ := by
    calc Λ ≤ (1 + Λ) * 1 * 1 := by linarith
      _ ≤ c₀ := by rw [hc₀]; gcongr; linarith
  have hWc' : W ≤ c₀ := by nlinarith
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨Rp, hRp⟩ : ∃ Rp, Rp = genBound (Fintype.card (Finset (Fin m)))
      (Fintype.card (Lex (Fin q.length × Fin m))) (m + m) c₀ +
        evoBound (Fintype.card (SmallIx m q k)) 2 g 1 T 1 * (1 + 1) := ⟨_, rfl⟩
  obtain ⟨-, r0, -⟩ := genBound_spec (d := Fintype.card (Finset (Fin m)))
    (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m) hc1
  obtain ⟨e1, eT, -, -, -⟩ := evoBound_spec (N := Fintype.card (SmallIx m q k)) (J := 2) hg0
    le_rfl hT zero_le_one
  have hc0R : c₀ ≤ Rp := by rw [hRp]; nlinarith
  have h1R : 1 ≤ Rp := by linarith
  have hTR : T ≤ Rp := by rw [hRp]; nlinarith
  have hdR : (2 : ℝ) ^ m * 2 ^ m ≤ Rp := by
    have h1 := sq_le_genBound (d := Fintype.card (Finset (Fin m)))
      (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m) (by linarith : 0 ≤ c₀)
    have e : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by rw [hd]; push_cast; ring
    rw [e] at h1
    rw [hRp]; nlinarith
  have hin : ∀ x ∈ quenchIn Γ q h σ A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx | hx | hx | hx | hx | hx) ω
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [H.time ω])]
      linarith [H.time ω]
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (H.time ω).1]
      linarith [H.time ω]
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (norm_of_psd (H.pos ω) (H.le ω)) p r).trans (hΛc.trans hc0R)
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (norm_entry_le (H.dens ω).1 (H.dens ω).2 p r).trans h1R
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (H.op ω).1 p r).trans h1R
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (H.op ω).2 p r).trans h1R
    · obtain ⟨p, hp, hx | hx | ⟨α, α', hx⟩⟩ := hx <;> rw [hx]
      · exact (hnode p hp).trans (hgc.trans hc0R)
      · exact (hWq p hp).1.trans (hWc'.trans hc0R)
      · exact ((hWq p hp).2 α α').trans (hWc'.trans hc0R)
  have hpre : ∀ x ∈ preIn Γ q A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx | hx | hx | hx) ω
    · rcases hx with ⟨j, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (ruleQ_w_le hnode j).trans (hgc.trans hc0R)
      · exact (ruleQ_a_le p.1 p.2).trans h1R
      · exact (norm_ruleQ_b_le hWq p.1 p.2).trans (hWc.trans hc0R)
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [H.time ω])]
      linarith [H.time ω]
    · obtain ⟨o, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_part_le (H.op ω).1 o) p r).trans h1R
    · obtain ⟨o, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_part_le (H.op ω).2 o) p r).trans h1R
    · obtain ⟨c, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_chO_le c) p r).trans h1R
  have hS₁ : ∀ x ∈ quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx)
    exacts [hin x hx, hpre x hx]
  have parts := fun o o' => bcost_part H (Rb := Rp) (μ := 1) hg0 hg hT (δ := δ / 4)
    (by positivity) (by linarith) (S₁ := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t')
    subset_rfl hc1 (fun p hp => (hnode p hp).trans hgc) hWq hWc hΛc hRp.ge o o'
  choose zz nn c1 c2 c3 using parts
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = qsecCost (Fintype.card (SmallIx m q k)) (2 ^ m) (q.length * m)
      (m + m) 2 g T 1 (δ / 4) := ⟨_, rfl⟩
  rw [← hQ] at c2
  have c4 := bcost_sum4 (S := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t') (Rb := 4 * Rp)
    (μ := 1) (k := ⌈Q⌉₊) (fun o o' => ((c1 o o').le (Nat.cast_le.mp ((c2 o o').trans
      (Nat.le_ceil Q)))).mono subset_rfl subset_rfl le_rfl (by linarith))
    (fun o o' ω => (c1 o o').norm_le hS₁ ω) le_rfl
  obtain ⟨n, hn⟩ : ∃ n, n = preCost m (q.length * m) + (4 * ⌈Q⌉₊ + 9) := ⟨_, rfl⟩
  have cB : BComputes (4 * Rp) 1 (quenchIn Γ q h σ A B t t') {fun ω => ∑ o, ∑ o', zz o o' ω} n :=
    hn ▸ ((bcost_pre (h := h) (σ := σ) (μ := 1) H.time H.op
      (fun p hp => (hnode p hp).trans (hgc.trans hc0R)) hWq (hWc.trans hc0R) h1R hTR
        hdR).mono subset_rfl subset_rfl le_rfl (by linarith)).bind
      fun S' h1 h2 => c4.mono (Set.union_subset h1 h2) subset_rfl le_rfl le_rfl
  have hR4 : 1 ≤ 4 * Rp := by linarith
  have hBit := cB.bitComputes (ε := δ) (fun x hx ω => (hin x hx ω).trans (by linarith)) hR4
    one_pos le_rfl hδ (by linarith)
  have hn0 : n ≠ 0 := by omega
  obtain ⟨-, hpow⟩ := bits_spec n hR4 one_pos le_rfl hδ (by linarith)
  obtain ⟨θ, eT, eδ, eN, eg, eD⟩ : ∃ θ : CPar m K₀, θ.T = T ∧ θ.δ = δ ∧
      θ.N = Fintype.card (SmallIx m q k) ∧ θ.g = g ∧ θ.D = q.length * m :=
    ⟨⟨T, δ, Fintype.card (SmallIx m q k), g, q.length * m, hT, hδ, hδ2, g3, hg0, hgdef.le,
      by push_cast; nlinarith [g2]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have eX : θ.X = (2 + T) / δ := by unfold CPar.X; rw [eT, eδ]
  have hF : (n : ℝ) ≤ θ.F := by
    have := Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (c2 true true))
    unfold CPar.F
    rw [eD, eN, eg, eT, eδ, ← hQ, hn]
    push_cast
    linarith
  have hnX : (n : ℝ) ≤ ((2 + T) / δ) ^ k₁ := eX ▸ hF.trans (hk₁ θ)
  refine ⟨fun ω => ∑ o, ∑ o', zz o o' ω, n, _, hBit, hnX.trans (hnat k₁ ((le_max_left _ _).trans
    (le_max_right _ _))), ?_, fun x hx ω => (hin x hx ω).trans ((by linarith : Rp ≤ 4 * Rp).trans
      (hpow hn0)), fun ω => ?_⟩
  · have hb := bits_le n hR4 one_pos le_rfl hδ (by linarith)
    have hL := log_qBound (d := Fintype.card (Finset (Fin m)))
      (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m)
      (N := Fintype.card (SmallIx m q k)) hΛ hg0 hT hW
    have eP : ((Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) + 1) *
        (Fintype.card (Lex (Fin q.length × Fin m)) + 1) * (((m + m : ℕ) : ℝ) + 1) =
        ((2 : ℝ) ^ m * 2 ^ m + 1) * (((q.length * m : ℕ) : ℝ) + 1) * (2 * m + 1) := by
      rw [hd, hD]; push_cast; ring
    rw [eP, ← hc₀, ← hRp] at hL
    obtain ⟨P, hP⟩ : ∃ P, P = 20 * (64 * (((2 : ℝ) ^ m * 2 ^ m + 1) *
        (((q.length * m : ℕ) : ℝ) + 1) * (2 * m + 1)) * (1 + Λ) * (1 + g) +
          12 * ((Fintype.card (SmallIx m q k) : ℝ) + 1) ^ 3 * (1 + T) * (1 + g)) := ⟨_, rfl⟩
    rw [← hP] at hL
    have hP0 : 0 ≤ P + g * T := by rw [hP]; positivity
    have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
    have hl0 : 0 ≤ Real.log (5 * (4 * Rp) / 1 ^ 2) := Real.log_nonneg (by
      rw [one_pow, div_one]; linarith)
    have hlogδ : Real.log (2 / (1 * δ)) ≤ 2 * ((2 + T) / δ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / (1 * δ) by positivity)
      have h2 : 2 / (1 * δ) ≤ 2 * ((2 + T) / δ) := by
        rw [one_mul, mul_div_assoc']; gcongr; linarith
      linarith
    have hXk : 0 ≤ ((2 + T) / δ) ^ k₁ := by positivity
    have s1 : (n : ℝ) * Real.log (5 * (4 * Rp) / 1 ^ 2) ≤
        ((2 + T) / δ) ^ k₁ * (P + g * T + 2 * Real.log W) := mul_le_mul hnX hL hl0 hXk
    have eB : θ.B Λ k₁ = 2 * ((2 + T) / δ) ^ k₁ * (P + g * T) + 4 * ((2 + T) / δ) + 1 +
        4 * ((2 + T) / δ) ^ k₁ := by
      unfold CPar.B; rw [eX, eD, eN, eg, eT, hP]
    have hB : θ.B Λ k₁ ≤ ((2 + T) / δ) ^ k₂ := eX ▸ hk₂ θ
    have s0 : 0 ≤ 2 * ((2 + T) / δ) ^ k₁ * (P + g * T) := mul_nonneg (by positivity) hP0
    have s2 : 4 * ((2 + T) / δ) ^ k₁ * Real.log W ≤ θ.B Λ k₁ * Real.log W :=
      mul_le_mul_of_nonneg_right (by rw [eB]; linarith) hlW
    have s3 : θ.B Λ k₁ * (1 + Real.log W) ≤ ((2 + T) / δ) ^ k₂ * (1 + Real.log W) :=
      mul_le_mul_of_nonneg_right hB (by linarith)
    have s4 : ((2 + T) / δ) ^ k₂ * (1 + Real.log W) ≤
        ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) * (1 + Real.log W) :=
      mul_le_mul_of_nonneg_right (hnat k₂ ((le_max_right _ _).trans (le_max_right _ _)))
        (by linarith)
    have s5 : (bits n (4 * Rp) 1 δ : ℝ) ≤ θ.B Λ k₁ * (1 + Real.log W) := by
      rw [mul_add, mul_one]
      linarith [hb, s1, hlogδ, eB, s2, hXk]
    linarith
  · obtain ⟨c, hc1, hc2⟩ := (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).2 (σ ω) (A ω) (B ω)
      (H.dens ω).1 (H.dens ω).2 (H.op ω).1 (H.op ω).2 (t ω) (t' ω) (H.time ω).1 (H.time ω).2.1
      (H.time ω).2.2
    refine ⟨c, hc1, ?_⟩
    have h1 := sum_parts fun o o' => c3 o o' ω
    have e : ∑ o, ∑ o', qsec (· = 0) (ruleQ Γ q) (σ ω ⊗ₖ zeroK k) (twoS (h ω) (H.even ω) (A ω)
        (B ω) o o' (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1) =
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
