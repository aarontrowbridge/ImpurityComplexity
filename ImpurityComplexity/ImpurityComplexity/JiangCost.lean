import ImpurityComplexity.FockMatrixElements
import ImpurityComplexity.CTQMC

/-!
# Cost of the configuration values of CT-QMC

A configuration value is `Tr (X e^{-(t-τ₁)A} X₁ ⋯ Xᵣ e^{-τᵣ A})` (`chainL`; `chain_eq_chainL`
relates it to `CTQMC.chain`). With contractions as insertions it is bounded by `Tr e^{-tA}`
(`norm_trace_chainL_le`), and Taylor-propagating every factor computes it up to
`ε Tr e^{-tA}` in `poly(d, r, BΛ, log 1/ε)` steps (`cost_heatTrace`). For a reference
`A ⊗ 1 + 1 ⊗ Q(h)` with insertions `Bⱼ ⊗ a♯(wⱼ)` the value factorizes (`trace_kron_chainL`) and
the dark factor is the free-fermion `tord` of `Wick` (`chainL_quad`).
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC
open scoped Matrix.Norms.L2Operator Kronecker

/-! ## Chains of insertions -/

section Chain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `e^{-(t-τ₁)A} X₁ e^{-(τ₁-τ₂)A} X₂ ⋯ Xᵣ e^{-τᵣ A}` for the insertions `(τⱼ, Xⱼ)`. -/
noncomputable def chainL (A : Matrix n n ℂ) : ℝ → List (ℝ × Matrix n n ℂ) → Matrix n n ℂ
  | t, [] => heat A (t : ℂ)
  | t, x :: l => heat A ((t - x.1 : ℝ) : ℂ) * x.2 * chainL A x.1 l

/-- The times decrease from `t` to `0`. -/
def Desc : ℝ → List ℝ → Prop
  | t, [] => 0 ≤ t
  | t, τ :: l => τ ≤ t ∧ Desc τ l

lemma Desc.nonneg : ∀ {t : ℝ} {l : List ℝ}, Desc t l → 0 ≤ t
  | _, [], h => h
  | _, _ :: _, h => h.2.nonneg.trans h.1

lemma chain_eq_chainL (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (t : ℝ) (τ : Fin r → ℝ),
      chain A r X t τ = chainL A t (List.ofFn fun j => (τ j, X j))
  | 0, _, _, _ => rfl
  | r + 1, X, t, τ => by
    rw [chain_succ, List.ofFn_succ, chainL, chain_eq_chainL A r]
    rfl

lemma desc_of_simplex : ∀ {r : ℕ} {t : ℝ} {τ : Fin r → ℝ}, 0 ≤ t → τ ∈ simplex r t →
    Desc t (List.ofFn τ)
  | 0, _, _, ht, _ => ht
  | r + 1, t, τ, _, h => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := mem_simplex_succ.mp h
    rw [List.ofFn_succ]
    exact ⟨h1, desc_of_simplex h0 h2⟩

/-- The insertions and a final operator as the slices of a word. -/
def incr : ℝ → List (ℝ × Matrix n n ℂ) → Matrix n n ℂ → List (ℝ × Matrix n n ℂ)
  | t, [], X => [(t, X)]
  | t, x :: l, X => (t - x.1, x.2) :: incr x.1 l X

lemma word_incr (A : Matrix n n ℂ) :
    ∀ (t : ℝ) (l : List (ℝ × Matrix n n ℂ)) (X : Matrix n n ℂ),
      word A (incr t l X) = chainL A t l * X
  | t, [], X => by simp [incr, word, chainL]
  | t, x :: l, X => by
    rw [incr, word, List.map_cons, List.prod_cons, ← word, word_incr A x.1 l X, chainL]
    simp only [Matrix.mul_assoc]

lemma sum_incr : ∀ (t : ℝ) (l : List (ℝ × Matrix n n ℂ)) (X : Matrix n n ℂ),
    ((incr t l X).map Prod.fst).sum = t
  | t, [], X => by simp [incr]
  | t, x :: l, X => by
    rw [incr, List.map_cons, List.sum_cons, sum_incr x.1 l X]; ring

lemma slices_incr : ∀ {t : ℝ} {l : List (ℝ × Matrix n n ℂ)} {X : Matrix n n ℂ},
    Desc t (l.map Prod.fst) → (∀ x ∈ l, ‖x.2‖ ≤ 1) → ‖X‖ ≤ 1 →
      ∀ q ∈ incr t l X, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1
  | t, [], X, hd, _, hX, q, hq => by
    rw [incr, List.mem_singleton] at hq
    subst hq; exact ⟨hd, hX⟩
  | t, x :: l, X, hd, hl, hX, q, hq => by
    rw [incr, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨sub_nonneg.mpr hd.1, hl x List.mem_cons_self⟩
    · exact slices_incr hd.2 (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hX q hq

/-- **Chains are bounded by the partition function** (Schatten-Hölder): for contractions `Xⱼ`,
    `C` and times decreasing from `t` to `0`, `|Tr (C 𝒢)| ≤ Tr e^{-tA}`. -/
theorem norm_trace_chainL_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {t : ℝ}
    {l : List (ℝ × Matrix n n ℂ)} (hd : Desc t (l.map Prod.fst)) (hl : ∀ x ∈ l, ‖x.2‖ ≤ 1)
    {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) :
    ‖trace (C * chainL A t l)‖ ≤ (heat A (t : ℂ)).trace.re := by
  have h := thermal_correlator_le A hA (incr t l C) (by cases l <;> simp [incr])
    (slices_incr hd hl hC) 1 norm_one_matrix_le
  rwa [Matrix.mul_one, word_incr, sum_incr, trace_mul_comm] at h

lemma norm_trace_le_card (M : Matrix n n ℂ) : ‖trace M‖ ≤ Fintype.card n * ‖M‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖M i i‖ ≤ ∑ _i : n, ‖M‖ := Finset.sum_le_sum fun i _ => norm_apply_le_l2_opNorm M i i
    _ = _ := by simp

/-- `Tr e^{-tA} ≥ d e^{-t‖A‖}`. -/
lemma card_le_partition {A : Matrix n n ℂ} (hA : A.IsHermitian) {Λ : ℝ} (hAΛ : ‖A‖ ≤ Λ) {t : ℝ}
    (ht : 0 ≤ t) : (Fintype.card n : ℝ) ≤ Real.exp (t * Λ) * (heat A (t : ℂ)).trace.re := by
  have h := partition_le (A := 0) (B := A) (by simpa using hA) hAΛ ht
  rw [zero_add] at h
  have e : heat (0 : Matrix n n ℂ) (t : ℂ) = 1 := by simp [heat]
  rw [e, trace_one] at h
  simpa using h

end Chain

/-! ## Taylor approximation of a chain -/

section Approx

variable {d : ℕ}

/-- The chain with `e^{-sA}` replaced by `expT N R (-s) A`. -/
noncomputable def chainT (N R : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ℝ → List (ℝ × Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ
  | t, [] => expT N R ((-t : ℝ) : ℂ) A
  | t, x :: l => expT N R ((-(t - x.1) : ℝ) : ℂ) A * x.2 * chainT N R A x.1 l

lemma heat_expT [Nonempty (Fin d)] {A : Matrix (Fin d) (Fin d) ℂ} {Λ : ℝ} (hA : ‖A‖ ≤ Λ)
    {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN0 : N ≠ 0) (hN : s * Λ ≤ N) (R : ℕ) :
    ‖heat A (s : ℂ)‖ ≤ Real.exp (s * Λ) ∧ ‖expT N R ((-s : ℝ) : ℂ) A‖ ≤ Real.exp (s * Λ) ∧
      ‖heat A (s : ℂ) - expT N R ((-s : ℝ) : ℂ) A‖ ≤ N / R.factorial * Real.exp (s * Λ) := by
  have hy : ‖((-s : ℝ) : ℂ) • A‖ ≤ s * Λ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hA hs
  have e : heat A (s : ℂ) = exp (((-s : ℝ) : ℂ) • A) := by
    rw [heat, smul_neg, ← neg_smul, Complex.ofReal_neg]
  obtain ⟨t1, t2⟩ := norm_exp_sub_tay_pow hN0 R hy hN
  refine ⟨?_, t1, ?_⟩
  · rw [e]; exact (ModeWords.norm_exp_le' _).trans (Real.exp_le_exp.mpr hy)
  · rw [e]; exact t2

lemma norm_mul3_le {X Y Z : Matrix (Fin d) (Fin d) ℂ} {a c : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ 1)
    (hZ : ‖Z‖ ≤ c) : ‖X * Y * Z‖ ≤ a * c := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hX
  calc ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ a * 1 * c := by gcongr
    _ = a * c := by ring

/-- **Error of the chain.** With `N ≥ BΛ` Taylor steps of order `R` for each factor,
    `‖𝒢 - 𝒢_T‖ ≤ (r + 1) (N / R!) e^{tΛ}`. -/
lemma chainT_err [Nonempty (Fin d)] {A : Matrix (Fin d) (Fin d) ℂ} {Λ B : ℝ} (hA : ‖A‖ ≤ Λ)
    (hΛ : 0 ≤ Λ) {N : ℕ} (hN0 : N ≠ 0) (hN : B * Λ ≤ N) (R : ℕ) :
    ∀ (l : List (ℝ × Matrix (Fin d) (Fin d) ℂ)) (t : ℝ), t ≤ B → Desc t (l.map Prod.fst) →
      (∀ x ∈ l, ‖x.2‖ ≤ 1) →
      ‖chainL A t l‖ ≤ Real.exp (t * Λ) ∧ ‖chainT N R A t l‖ ≤ Real.exp (t * Λ) ∧
        ‖chainL A t l - chainT N R A t l‖ ≤
          (l.length + 1) * (N / R.factorial * Real.exp (t * Λ))
  | [], t, htB, hd, _ => by
    have ht : 0 ≤ t := hd
    obtain ⟨h1, h2, h3⟩ := heat_expT hA ht hN0
      ((mul_le_mul_of_nonneg_right htB hΛ).trans hN) R
    exact ⟨h1, h2, by simpa [chainL, chainT] using h3⟩
  | x :: l, t, htB, hd, hl => by
    obtain ⟨hx, hd'⟩ := hd
    have hx0 : 0 ≤ x.1 := hd'.nonneg
    have hs : 0 ≤ t - x.1 := sub_nonneg.mpr hx
    obtain ⟨g1, g2, g3⟩ := chainT_err hA hΛ hN0 hN R l x.1 (hx.trans htB) hd'
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨f1, f2, f3⟩ := heat_expT hA hs hN0
      ((mul_le_mul_of_nonneg_right (by linarith) hΛ).trans hN) R
    have hX := hl x List.mem_cons_self
    have ee : Real.exp ((t - x.1) * Λ) * Real.exp (x.1 * Λ) = Real.exp (t * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have hδ : 0 ≤ (N : ℝ) / R.factorial := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [chainL, ← ee]; exact norm_mul3_le f1 hX g1
    · rw [chainT, ← ee]; exact norm_mul3_le f2 hX g2
    · rw [chainL, chainT]
      have e : heat A ((t - x.1 : ℝ) : ℂ) * x.2 * chainL A x.1 l -
          expT N R ((-(t - x.1) : ℝ) : ℂ) A * x.2 * chainT N R A x.1 l =
          (heat A ((t - x.1 : ℝ) : ℂ) - expT N R ((-(t - x.1) : ℝ) : ℂ) A) * x.2 *
            chainL A x.1 l + expT N R ((-(t - x.1) : ℝ) : ℂ) A * x.2 *
              (chainL A x.1 l - chainT N R A x.1 l) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [e]
      have k1 := norm_mul3_le f3 hX g1
      have k2 := norm_mul3_le f2 hX g3
      refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
      rw [List.length_cons, Nat.cast_succ, ← ee]
      ring

/-- The order of the Taylor polynomials for a chain of `k` insertions. -/
noncomputable def chOrder (k : ℕ) (a ε : ℝ) : ℝ := k + 3 * a + 1 + Real.log (1 / ε)

lemma chOrder_spec {k N R : ℕ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (N : ℝ) ≤ a + 2) (hR : 2 * chOrder k a ε + 1 ≤ R) :
    0 ≤ chOrder k a ε ∧ (k + 1) * (N / R.factorial * Real.exp a) * Real.exp a ≤ ε := by
  set Λ := chOrder k a ε with hΛ
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, chOrder]; positivity
  refine ⟨hΛ0, ?_⟩
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have hR' := exp_le_factorial hΛ0 hR
  have e1 : Real.exp Λ = Real.exp (k + 3 * a + 1) * (1 / ε) := by
    rw [hΛ, chOrder, Real.exp_add, Real.exp_log (by positivity)]
  have g1 : (k : ℝ) + 1 ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have g2 : (N : ℝ) ≤ Real.exp (a + 1) := by linarith [Real.add_one_le_exp (a + 1)]
  have g3 : ((k : ℝ) + 1) * N * Real.exp a * Real.exp a ≤ Real.exp (k + 3 * a + 1) := by
    calc ((k : ℝ) + 1) * N * Real.exp a * Real.exp a ≤
        Real.exp k * Real.exp (a + 1) * Real.exp a * Real.exp a := by gcongr
      _ = _ := by simp only [← Real.exp_add]; ring_nf
  calc ((k : ℝ) + 1) * (N / R.factorial * Real.exp a) * Real.exp a =
        ((k : ℝ) + 1) * N * Real.exp a * Real.exp a / R.factorial := by ring
    _ ≤ Real.exp (k + 3 * a + 1) / Real.exp Λ := by gcongr
    _ = ε := by rw [e1]; field_simp

end Approx

/-! ## Cost of a chain trace -/

section Cost

variable {Ω : Type*} {S : Set (Ω → ℂ)} {d : ℕ}

/-- The values of a list of inputs at an instance. -/
def inst {α : Type*} (l : List ((Ω → ℝ) × (Ω → α))) (ω : Ω) : List (ℝ × α) :=
  l.map fun x => (x.1 ω, x.2 ω)

lemma length_inst {α : Type*} (l : List ((Ω → ℝ) × (Ω → α))) (ω : Ω) :
    (inst l ω).length = l.length := List.length_map _

/-- The steps for one factor of a chain. -/
def chStep (d N R : ℕ) : ℕ :=
  2 + d * d + (2 * (d * d) + R * (3 * (d + 1) ^ 3)) + (d * d + N * (d * d * (2 * d + 1))) +
    2 * (d * d * (2 * d + 1)) + 3

lemma cost_chainT (N R : ℕ) {A : Ω → Matrix (Fin d) (Fin d) ℂ} (hA : mEnt A ⊆ S) :
    ∀ (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ))) (t : Ω → ℝ),
      (fun ω => (t ω : ℂ)) ∈ S → (∀ x ∈ l, (fun ω => (x.1 ω : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) →
      Computes S (mEnt fun ω => chainT N R (A ω) (t ω) (inst l ω))
        ((l.length + 1) * chStep d N R)
  | [], t, ht, _ => by
    have e : (fun ω => -((t ω : ℂ))) = fun ω => ((-t ω : ℝ) : ℂ) := by
      funext ω; push_cast; rfl
    have h1 := Computes.neg (Computes.of_subset (S := S) (sub_single.mpr ht) 0)
    rw [e] at h1
    refine (h1.bind fun S₁ s1 t1 => cost_expT (sub_single.mp t1) (hA.trans s1) N R).le ?_
    simp only [chStep, List.length_nil]; omega
  | x :: l, t, ht, hl => by
    obtain ⟨hx1, hx2⟩ := hl x List.mem_cons_self
    have ih := cost_chainT N R hA l x.1 hx1 fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have e : (fun ω => (x.1 ω : ℂ) - (t ω : ℂ)) = fun ω => ((-(t ω - x.1 ω) : ℝ) : ℂ) := by
      funext ω; push_cast; ring
    have hc : Computes S {fun ω => ((-(t ω - x.1 ω) : ℝ) : ℂ)} 1 := by
      rw [← e]; exact .op (.sub hx1 ht)
    refine (ih.bind fun S₁ s1 t1 => (hc.mono s1 subset_rfl le_rfl).bind fun S₂ s2 t2 =>
      (cost_expT (sub_single.mp t2) (hA.trans (s1.trans s2)) N R).bind fun S₃ s3 t3 =>
      (cost_mmul' t3 (hx2.trans (s1.trans (s2.trans s3)))).bind fun S₄ s4 t4 =>
      (cost_mmul' t4 (t1.trans (s2.trans (s3.trans s4))))).mono subset_rfl (le_of_eq ?_) ?_
    · simp only [inst, List.map_cons, chainT]
    · simp only [chStep, List.length_cons, Fintype.card_fin]
      ring_nf; omega

lemma heat_count {d m N R : ℕ} {a Λ : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hN : (N : ℝ) ≤ a + 2)
    (hR : (R : ℝ) ≤ 2 * Λ + 2) :
    (((m + 1) * chStep d N R + (d * d * (2 * d + 1) + (d * (0 + 1) + 1)) : ℕ) : ℝ) ≤
      6 * (m + 2) * (d + 1) ^ 3 * (a + Λ + 4) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = d + 1 := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hx1 : 1 ≤ x := by linarith
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hR0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have x3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have f1 : (d : ℝ) * d * (2 * d + 1) ≤ 2 * x ^ 3 := by
    rw [hx]; nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hd0]
  have f2 : 5 + 4 * ((d : ℝ) * d) ≤ 5 * x ^ 3 := by
    rw [hx]; nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hd0]
  have f3 : (d : ℝ) + 1 ≤ x ^ 3 := by rw [← hx]; exact le_self_pow₀ hx1 (by norm_num)
  have hstep : (chStep d N R : ℝ) ≤ 6 * x ^ 3 * (a + Λ + 4) := by
    have e : (chStep d N R : ℝ) = 5 + 4 * ((d : ℝ) * d) + R * (3 * x ^ 3) +
        (N + 2) * ((d : ℝ) * d * (2 * d + 1)) := by
      simp only [chStep]; push_cast; rw [hx]; ring
    rw [e]
    have g1 : (N + 2 : ℝ) * ((d : ℝ) * d * (2 * d + 1)) ≤ (N + 2) * (2 * x ^ 3) :=
      mul_le_mul_of_nonneg_left f1 (by positivity)
    have g2 : (R : ℝ) * (3 * x ^ 3) ≤ (2 * Λ + 2) * (3 * x ^ 3) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    have g3 : (N + 2 : ℝ) * (2 * x ^ 3) ≤ (a + 4) * (2 * x ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_nonneg ha (le_trans zero_le_one x3), mul_nonneg hΛ (le_trans zero_le_one x3)]
  have htail : (((d * d * (2 * d + 1) + (d * (0 + 1) + 1)) : ℕ) : ℝ) ≤
      6 * x ^ 3 * (a + Λ + 4) := by
    push_cast
    nlinarith [mul_nonneg ha (le_trans zero_le_one x3), mul_nonneg hΛ (le_trans zero_le_one x3)]
  rw [← hx]
  push_cast at hstep htail ⊢
  have h1 : ((m : ℝ) + 1) * chStep d N R ≤ ((m : ℝ) + 1) * (6 * x ^ 3 * (a + Λ + 4)) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  nlinarith

/-- **Cost of a chain trace** (configuration values in the active sector). For Hermitian `A`
    with `‖A‖ ≤ Λ`, insertions `Xⱼ` and `X` with norm at most one and times decreasing from
    `t ≤ B` to `0`, one program computes `Tr (X e^{-(t-τ₁)A} X₁ ⋯ Xᵣ e^{-τᵣ A})` up to
    `ε Tr e^{-tA}` for all instances, in at most `6 (r + 2) (d + 1)³ (BΛ + Λ' + 4)` steps,
    `Λ' = r + 3BΛ + 1 + log (1/ε)`. -/
theorem cost_heatTrace (hd : 0 < d) (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ)))
    (A X : Ω → Matrix (Fin d) (Fin d) ℂ) (t : Ω → ℝ) {Λ B ε : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : ∀ ω, (A ω).IsHermitian) (hAΛ : ∀ ω, ‖A ω‖ ≤ Λ)
    (htB : ∀ ω, t ω ≤ B) (hdesc : ∀ ω, Desc (t ω) ((inst l ω).map Prod.fst))
    (hX : ∀ ω, ‖X ω‖ ≤ 1) (hl : ∀ x ∈ l, ∀ ω, ‖x.2 ω‖ ≤ 1)
    (iA : mEnt A ⊆ S) (iX : mEnt X ⊆ S) (it : (fun ω => (t ω : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun ω => (x.1 ω : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ 6 * (l.length + 2) * (d + 1) ^ 3 * (B * Λ + chOrder l.length (B * Λ) ε + 4) ∧
      ∀ ω, ‖z ω - trace (X ω * chainL (A ω) (t ω) (inst l ω))‖ ≤
        ε * (heat (A ω) (t ω : ℂ)).trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set a := B * Λ with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hΛ
  set Λ' := chOrder l.length a ε with hΛ'
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ'⌉₊ + 1 with hR
  have hN0 : N ≠ 0 := by omega
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ' + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ')]
  obtain ⟨hΛ0, hmain⟩ := chOrder_spec (k := l.length) ha0 hε hε1 hN2 hR1
  have hR2 : (R : ℝ) ≤ 2 * Λ' + 2 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ' by positivity)]
  have comp := (cost_chainT N R iA l t it il).bind fun S₁ s1 t1 =>
    (cost_mmul' (iX.trans s1) t1).bind fun S₂ _ t2 =>
    cost_sum (S := S₂) Finset.univ
      (f := fun i ω => (X ω * chainT N R (A ω) (t ω) (inst l ω)) i i)
      fun i _ => Computes.of_subset (sub_single.mpr (mEnt_sub.mp t2 i i)) 0
  refine ⟨_, _, comp, ?_, fun ω => ?_⟩
  · simp only [Fintype.card_fin, Finset.card_univ]
    exact heat_count ha0 hΛ0 hN2 hR2
  · have hinst : ∀ x ∈ inst l ω, ‖x.2‖ ≤ 1 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hl y hy ω
    obtain ⟨-, -, herr⟩ := chainT_err (hAΛ ω) hΛ hN0 hN1 R (inst l ω) (t ω) (htB ω) (hdesc ω)
      hinst
    have ht0 : 0 ≤ t ω := (hdesc ω).nonneg
    have hc := card_le_partition (hA ω) (hAΛ ω) ht0
    rw [Fintype.card_fin, length_inst] at *
    have hta : t ω * Λ ≤ a := mul_le_mul_of_nonneg_right (htB ω) hΛ
    have hZ : 0 ≤ (heat (A ω) (t ω : ℂ)).trace.re := by
      have := card_le_partition (hA ω) (hAΛ ω) ht0
      rw [Fintype.card_fin] at this
      by_contra hneg
      have : Real.exp (t ω * Λ) * (heat (A ω) (t ω : ℂ)).trace.re < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_not_ge hneg)
      linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
    have e : (∑ i, (X ω * chainT N R (A ω) (t ω) (inst l ω)) i i) -
        trace (X ω * chainL (A ω) (t ω) (inst l ω)) =
        trace (X ω * (chainT N R (A ω) (t ω) (inst l ω) - chainL (A ω) (t ω) (inst l ω))) := by
      rw [Matrix.mul_sub, trace_sub]; rfl
    rw [e]
    set δ := (N : ℝ) / R.factorial
    have hδ : 0 ≤ δ := by positivity
    have hE := Real.exp_le_exp.mpr hta
    calc _ ≤ d * ‖X ω * (chainT N R (A ω) (t ω) (inst l ω) - chainL (A ω) (t ω) (inst l ω))‖ := by
          simpa using norm_trace_le_card (n := Fin d) _
      _ ≤ d * ((l.length + 1) * (δ * Real.exp (t ω * Λ))) := by
          gcongr
          refine (norm_mul_le _ _).trans ?_
          rw [norm_sub_rev]
          exact (mul_le_mul (hX ω) herr (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ ≤ (Real.exp (t ω * Λ) * (heat (A ω) (t ω : ℂ)).trace.re) *
            ((l.length + 1) * (δ * Real.exp (t ω * Λ))) := by gcongr
      _ = ((l.length + 1) * (δ * Real.exp (t ω * Λ)) * Real.exp (t ω * Λ)) *
            (heat (A ω) (t ω : ℂ)).trace.re := by ring
      _ ≤ ((l.length + 1) * (δ * Real.exp a) * Real.exp a) *
            (heat (A ω) (t ω : ℂ)).trace.re := by gcongr
      _ ≤ ε * (heat (A ω) (t ω : ℂ)).trace.re := by gcongr

end Cost

/-! ## Decoupled reference Hamiltonians -/

section Kron

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

lemma kron_one_exp' (X : Matrix n n ℂ) : exp X ⊗ₖ (1 : Matrix p p ℂ) = exp (X ⊗ₖ 1) := by
  let φ : Matrix n n ℂ →ₐ[ℂ] Matrix (n × p) (n × p) ℂ :=
    { toFun := fun X => X ⊗ₖ (1 : Matrix p p ℂ)
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun X Y => add_kronecker X Y 1
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
          one_kronecker_one] }
  have h : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact map_exp_of_mem_ball (𝕂 := ℂ) φ h X (by simp [expSeries_radius_eq_top])

lemma one_kron_exp' (Y : Matrix p p ℂ) : (1 : Matrix n n ℂ) ⊗ₖ exp Y = exp (1 ⊗ₖ Y) := by
  let φ : Matrix p p ℂ →ₐ[ℂ] Matrix (n × p) (n × p) ℂ :=
    { toFun := fun Y => (1 : Matrix n n ℂ) ⊗ₖ Y
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := kronecker_add _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul,
          one_kronecker_one] }
  have h : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact map_exp_of_mem_ball (𝕂 := ℂ) φ h Y (by simp [expSeries_radius_eq_top])

/-- `e^{-z(A ⊗ 1 + 1 ⊗ Q)} = e^{-zA} ⊗ e^{-zQ}`. -/
lemma heat_kron' (A : Matrix n n ℂ) (Q : Matrix p p ℂ) (z : ℂ) :
    heat (A ⊗ₖ 1 + 1 ⊗ₖ Q) z = heat A z ⊗ₖ heat Q z := by
  have e : z • -(A ⊗ₖ 1 + 1 ⊗ₖ Q) = (z • -A) ⊗ₖ 1 + 1 ⊗ₖ (z • -Q) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, kroneckerMap_apply,
      smul_eq_mul]
    ring
  have hc : Commute ((z • -A) ⊗ₖ (1 : Matrix p p ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ (z • -Q)) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [heat, heat, heat, e, Matrix.exp_add_of_commute _ _ hc, ← kron_one_exp', ← one_kron_exp',
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The active parts of the insertions. -/
def fstL (l : List (ℝ × Matrix n n ℂ × Matrix p p ℂ)) : List (ℝ × Matrix n n ℂ) :=
  l.map fun x => (x.1, x.2.1)

/-- The dark parts of the insertions. -/
def sndL (l : List (ℝ × Matrix n n ℂ × Matrix p p ℂ)) : List (ℝ × Matrix p p ℂ) :=
  l.map fun x => (x.1, x.2.2)

/-- The insertions `Bⱼ ⊗ Dⱼ`. -/
def kronList (l : List (ℝ × Matrix n n ℂ × Matrix p p ℂ)) :
    List (ℝ × Matrix (n × p) (n × p) ℂ) :=
  l.map fun x => (x.1, x.2.1 ⊗ₖ x.2.2)

/-- **Chains of decoupled parts factorize.** -/
theorem chainL_kron (A : Matrix n n ℂ) (Q : Matrix p p ℂ) :
    ∀ (t : ℝ) (l : List (ℝ × Matrix n n ℂ × Matrix p p ℂ)),
      chainL (A ⊗ₖ 1 + 1 ⊗ₖ Q) t (kronList l) = chainL A t (fstL l) ⊗ₖ chainL Q t (sndL l)
  | t, [] => by simp only [kronList, fstL, sndL, List.map_nil, chainL, heat_kron']
  | t, x :: l => by
    have ih := chainL_kron A Q x.1 l
    simp only [kronList, fstL, sndL, List.map_cons, chainL] at ih ⊢
    rw [ih, heat_kron', ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- **Configuration values factorize**: `Tr ((X ⊗ 1) 𝒢) = Tr (X 𝒢_A) · Tr 𝒢_Q`. -/
theorem trace_kron_chainL (A X : Matrix n n ℂ) (Q : Matrix p p ℂ) (t : ℝ)
    (l : List (ℝ × Matrix n n ℂ × Matrix p p ℂ)) :
    trace ((X ⊗ₖ 1) * chainL (A ⊗ₖ 1 + 1 ⊗ₖ Q) t (kronList l)) =
      trace (X * chainL A t (fstL l)) * trace (chainL Q t (sndL l)) := by
  rw [chainL_kron, ← mul_kronecker_mul, Matrix.one_mul, trace_kronecker]

end Kron

section Dark

open Free

variable {d L : ℕ}

/-- Chains of the quadratic Hamiltonian are the imaginary-time-ordered products of `Wick`. -/
lemma chainL_quad (h : Matrix (Fin L) (Fin L) ℂ) :
    ∀ (t : ℝ) (l : List (ℝ × Free.Op L)),
      chainL (quad h) t (l.map fun x => (x.1, x.2.mat)) =
        tord h (t : ℂ) (l.map fun x => ((x.1 : ℂ), x.2))
  | t, [] => by simp [chainL, tord, heat, smul_neg]
  | t, x :: l => by
    simp only [List.map_cons, chainL, tord]
    rw [chainL_quad h x.1 l, heat, smul_neg]
    push_cast; rfl

/-- The insertions of a configuration: creators `Bc k ⊗ a†(u k)` at `s k` and annihilators
    `Ba l ⊗ a(v l)` at `t l`, merged by the pattern `p`. -/
noncomputable def cfgList (p : List Bool) (s t : ℕ → ℝ) (Bc Ba : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (u v : ℕ → Fin L → ℂ) :
    List (ℝ × Matrix (Fin d) (Fin d) ℂ × Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :=
  mergeL p (fun k => (s k, Bc k, (Free.Op.cr (u k)).mat))
    (fun l => (t l, Ba l, (Free.Op.an (v l)).mat))

end Dark

end ImpurityComplexity.Arith
