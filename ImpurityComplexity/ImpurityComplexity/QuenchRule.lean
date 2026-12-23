import ImpurityComplexity.QuenchMultiplier

/-!
# Auxiliary modes for quasi-particles and holes

One quadrature rule for `Γ` serves both kinds of channels. The nodes with `Re z > 0` are modes of
frequency `z` for the particle channels; those with `Re z < 0` are modes of frequency `-z̄` for the
hole channels, whose kernels are complex conjugates of integrals over `ω < 0`. `quench_rule`: with
`O(log² (1/ε))` nodes the modes reproduce the kernels of every discrete bath close to `Γ`, for all
channels with holomorphic multipliers.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange Sectorial ComplexConjugate DiscreteModel MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {m L n : ℕ}

/-- The frequency of the modes of a node. -/
noncomputable def qw (z : ℂ) : ℂ := if 0 < z.re then z else -conj z

/-- The multiplier of a channel at a node: particles (`t = true`) use the nodes with `Re z > 0`, holes
    those with `Re z < 0`. -/
noncomputable def qmul (t : Bool) (f f' : ℂ → ℂ) (z : ℂ) : ℂ :=
  if t then (if 0 < z.re then f z else 0) else (if z.re < 0 then conj (f' (-z)) else 0)

/-- Complex conjugation for the hole channels. -/
noncomputable def qconj (t : Bool) (x : ℂ) : ℂ := if t then x else conj x

/-- The auxiliary modes of a quadrature rule for the channels `ch` with multipliers `φ`, where `φ'`
    continues `φ̄` from the real axis: `m` modes for each node. -/
noncomputable def quenchFam (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ))
    (ch : Fin n → Bool × Fin m) (φ φ' : Fin n → ℂ → ℂ) : Fam (Lex (Fin q.length × Fin m)) n where
  w k := qw (q.get (ofLex k).1).1
  a c k := if (ch c).2 = (ofLex k).2 then qmul (ch c).1 (φ c) (φ' c) (q.get (ofLex k).1).1 else 0
  b c k := qconj (ch c).1 ((q.get (ofLex k).1).2 * Γ (q.get (ofLex k).1).1 (ofLex k).2 (ch c).2) *
    qmul (ch c).1 (φ' c) (φ c) (q.get (ofLex k).1).1

variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {ch : Fin n → Bool × Fin m}
  {φ φ' : Fin n → ℂ → ℂ}

lemma qw_im {z : ℂ} : (qw z).im = z.im := by unfold qw; split_ifs <;> simp

lemma qw_re {z : ℂ} : (qw z).re = |z.re| := by
  unfold qw; split_ifs with h
  · rw [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; simp

/-- The modes are damped. -/
lemma quenchFam_im (hq : ∀ p ∈ q, p.1.im < 0) (k : Lex (Fin q.length × Fin m)) :
    ((quenchFam Γ q ch φ φ').w k).im < 0 :=
  qw_im.trans_lt (hq _ (q.get_mem (ofLex k).1))

/-- The modes have positive energies. -/
lemma quenchFam_re (hq : ∀ p ∈ q, p.1.re ≠ 0) (k : Lex (Fin q.length × Fin m)) :
    0 < ((quenchFam Γ q ch φ φ').w k).re :=
  (abs_pos.mpr (hq _ (q.get_mem (ofLex k).1))).trans_eq qw_re.symm

/-! ## The kernels of the auxiliary modes -/

lemma ruleSum_apply (F : ℂ → ℂ) (α α' : Fin m) : ruleSum q (fun z => F z • Γ z) α α' =
    ∑ i, (q.get i).2 * (F (q.get i).1 * Γ (q.get i).1 α α') := by
  have h2 : q = List.ofFn q.get := (List.ofFn_get q).symm
  have h3 : ruleSum q (fun z => F z • Γ z) =
      ∑ i, (q.get i).2 • (F (q.get i).1 • Γ (q.get i).1) := by
    conv_lhs => rw [h2]
    exact ruleSum_ofFn _ _
  rw [h3, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- A sum over the nodes. -/
lemma K0_quenchFam (c c' : Fin n) (s : ℝ) : K0 (quenchFam Γ q ch φ φ') c c' s =
    ∑ i, qmul (ch c).1 (φ c) (φ' c) (q.get i).1 *
      (qconj (ch c').1 ((q.get i).2 * Γ (q.get i).1 (ch c).2 (ch c').2) *
        qmul (ch c').1 (φ' c') (φ c') (q.get i).1) *
      Complex.exp (-Complex.I * qw (q.get i).1 * s) := by
  have h : K0 (quenchFam Γ q ch φ φ') c c' s = ∑ k : Fin q.length × Fin m,
      (if (ch c).2 = k.2 then qmul (ch c).1 (φ c) (φ' c) (q.get k.1).1 else 0) *
        (qconj (ch c').1 ((q.get k.1).2 * Γ (q.get k.1).1 k.2 (ch c').2) *
          qmul (ch c').1 (φ' c') (φ c') (q.get k.1).1) *
        Complex.exp (-Complex.I * qw (q.get k.1).1 * s) := rfl
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (ch c).2 (fun γ _ hγ => by simp [hγ.symm]) (by simp)]
  simp

lemma K0_true {c c' : Fin n} (h : (ch c).1 = true) (h' : (ch c').1 = true) (s : ℝ) :
    K0 (quenchFam Γ q ch φ φ') c c' s =
      ruleSum q (fun z => half 1 (φ c) (φ' c') s z • Γ z) (ch c).2 (ch c').2 := by
  rw [K0_quenchFam, ruleSum_apply, h, h']
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize q.get i = z
  simp only [qmul, qconj, qw, half, ite_true, one_mul, Complex.ofReal_one]
  by_cases hz : 0 < z.1.re
  · simp only [hz, ite_true]; ring
  · simp [hz]

lemma K0_false {c c' : Fin n} (h : (ch c).1 = false) (h' : (ch c').1 = false) (s : ℝ) :
    K0 (quenchFam Γ q ch φ φ') c c' s =
      conj (ruleSum q (fun z => half (-1) (φ' c) (φ c') s z • Γ z) (ch c).2 (ch c').2) := by
  rw [K0_quenchFam, ruleSum_apply, map_sum, h, h']
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize q.get i = z
  simp only [qmul, qconj, qw, half, Bool.false_eq_true, ite_false, neg_one_mul, neg_pos,
    Complex.ofReal_neg, Complex.ofReal_one]
  by_cases hz : z.1.re < 0
  · simp only [hz, not_lt.mpr hz.le, ite_true, ite_false, map_mul, ← Complex.exp_conj, map_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  · simp [hz]

lemma K0_mixed {c c' : Fin n} (h : (ch c).1 ≠ (ch c').1) (s : ℝ) :
    K0 (quenchFam Γ q ch φ φ') c c' s = 0 := by
  rw [K0_quenchFam]
  refine Finset.sum_eq_zero fun i _ => ?_
  generalize q.get i = z
  have e : ∀ f f' g g' : ℂ → ℂ, ∀ t t' : Bool, t ≠ t' → qmul t f f' z.1 * qmul t' g g' z.1 = 0 := by
    intro f f' g g' t t' ht
    have hz : 0 < z.1.re → ¬ z.1.re < 0 := fun h => lt_asymm h
    by_cases h1 : 0 < z.1.re <;> by_cases h2 : z.1.re < 0 <;> cases t <;> cases t' <;>
      simp_all [qmul]
  have := e (φ c) (φ' c) (φ' c') (φ c') _ _ h
  linear_combination qconj (ch c').1 (z.2 * Γ z.1 (ch c).2 (ch c').2) *
    Complex.exp (-Complex.I * qw z.1 * s) * this

/-! ## The kernels of the discrete bath -/

section phys
variable {D : DiscreteModel m L} {Δ E B M ε ε' : ℝ}

lemma K0_phys (c c' : Fin n) (s : ℝ) :
    K0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) c c' s =
      ∑ p, amp D ch (fun c x => φ c x) c p * conj (amp D ch (fun c x => φ c x) c' p) *
        Complex.exp (-Complex.I * (|D.ε p| : ℝ) * s) := rfl

lemma phys_true (hb : ∀ p, Band Δ E (D.ε p)) (hφ : ∀ c, Mult Δ E B M (φ c) (φ' c)) {c c' : Fin n}
    (h : (ch c).1 = true) (h' : (ch c').1 = true) (s : ℝ) :
    K0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) c c' s =
      ∑ p, D.V (ch c).2 p * conj (D.V (ch c').2 p) * half 1 (φ c) (φ' c') s (D.ε p) := by
  rw [K0_phys]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [amp, h, h', half, ite_true, one_mul, Complex.ofReal_one, Complex.ofReal_re]
  by_cases hp : 0 < D.ε p
  · have := hb p
    rw [Band, abs_of_pos hp] at this
    simp only [hp, ite_true, abs_of_pos hp, map_mul, (hφ c').conj_eq _ this.1 this.2]
    ring
  · simp [hp]

lemma phys_false (hΔ : 0 < Δ) (hb : ∀ p, Band Δ E (D.ε p)) (hφ : ∀ c, Mult Δ E B M (φ c) (φ' c))
    {c c' : Fin n} (h : (ch c).1 = false) (h' : (ch c').1 = false) (s : ℝ) :
    K0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) c c' s =
      conj (∑ p, D.V (ch c).2 p * conj (D.V (ch c').2 p) * half (-1) (φ' c) (φ c') s (D.ε p)) := by
  rw [K0_phys, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [amp, h, h', half, Bool.false_eq_true, ite_false, neg_one_mul, neg_pos, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_re]
  have := hb p
  by_cases hp : 0 < D.ε p
  · simp [hp, not_lt.mpr hp.le]
  · have hp' : D.ε p < 0 := by
      rcases (not_lt.mp hp).lt_or_eq with h1 | h1
      · exact h1
      · have := this.1; rw [h1, abs_zero] at this; linarith
    rw [Band, abs_of_neg hp'] at this
    have e := (hφ c).conj_eq _ this.1 this.2
    rw [Complex.ofReal_neg] at e
    simp only [hp, hp', ite_true, ite_false, abs_of_neg hp', map_mul, Complex.conj_conj, e,
      ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf

lemma phys_mixed {c c' : Fin n} (h : (ch c).1 ≠ (ch c').1) (s : ℝ) :
    K0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) c c' s = 0 := by
  rw [K0_phys]
  refine Finset.sum_eq_zero fun p _ => ?_
  have e : amp D ch (fun c x => φ c x) c p * conj (amp D ch (fun c x => φ c x) c' p) = 0 := by
    simp only [amp]
    cases h1 : (ch c).1 <;> cases h2 : (ch c').1
    · exact absurd (h1.trans h2.symm) h
    · by_cases hp : 0 < D.ε p <;> simp [hp]
    · by_cases hp : 0 < D.ε p <;> simp [hp]
    · exact absurd (h1.trans h2.symm) h
  rw [e, zero_mul]

/-! ## Comparison -/

/-- The constant in front of the distance between the discrete bath and `Γ`. -/
noncomputable def Cq (B M Δ T : ℝ) : ℝ := B ^ 2 * (1 + T + 1 / Δ) + 2 * B * M

/-- The two approximations of `∫ F Γ` for the functions `F = half …` of one pair of channels. -/
lemma half_close (h : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    (hD : Approx D Γ Δ E ε') (hΔ : 0 < Δ) (hB : 0 < B) (hM : 0 ≤ M) {e : ℝ} (he : |e| = 1)
    {f f' g g' : ℂ → ℂ} (hf : Mult Δ E B M f f') (hg : Mult Δ E B M g g') {s T : ℝ} (hs : 0 ≤ s)
    (hsT : s ≤ T) (α α' : Fin m) :
    ‖ruleSum q (fun z => half e f g s z • Γ z) α α' -
      ∑ p, D.V α p * conj (D.V α' p) * half e f g s (D.ε p)‖ ≤ B ^ 2 * ε + Cq B M Δ T * ε' := by
  have hB' : (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hB 2).ne'
  have a1 := h _ (half_adm he hB hs hf hg)
  have a2 := hD.scale (show 0 ≤ Cq B M Δ T by have := hs.trans hsT; unfold Cq; positivity)
    (fun x hx => half_bound he hΔ hB hM hs hsT hf hg hx)
    (fun x y hx hy => half_lip he hΔ hB hM hs hsT hf hg hx hy) α α'
  have e1 : (∫ x : ℝ, (((B : ℂ) ^ 2)⁻¹ * half e f g s x) • Γ x) =
      ((B : ℂ) ^ 2)⁻¹ • ∫ x : ℝ, half e f g s x • Γ x := by
    rw [← integral_smul]; simp only [mul_smul]
  have e2 : ruleSum q (fun z => (((B : ℂ) ^ 2)⁻¹ * half e f g s z) • Γ z) =
      ((B : ℂ) ^ 2)⁻¹ • ruleSum q (fun z => half e f g s z • Γ z) := by
    unfold ruleSum
    rw [List.smul_sum, List.map_map]
    congr 2
    funext p
    simp only [Function.comp, mul_smul]
    exact smul_comm _ _ _
  have hn : ‖((B : ℂ) ^ 2)⁻¹‖ = (B ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hB.le]
  rw [e1, e2, ← smul_sub, norm_smul, hn, inv_mul_le_iff₀ (by positivity)] at a1
  have a3 := (norm_apply_le_l2_opNorm _ α α').trans a1
  rw [Matrix.sub_apply] at a3
  calc _ = ‖-((∫ x : ℝ, half e f g s x • Γ x) α α' -
        ruleSum q (fun z => half e f g s z • Γ z) α α') -
      (∑ p, D.V α p * conj (D.V α' p) * half e f g s (D.ε p) -
        (∫ x : ℝ, half e f g s x • Γ x) α α')‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le_of_le (by rwa [norm_neg]) a2

/-- **A quadrature rule gives auxiliary modes** for every discrete bath close to `Γ` and all channels
    with multipliers. -/
theorem quench_close
    (h : ∀ F, Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    (hD : Approx D Γ Δ E ε') (hΔ : 0 < Δ) (hB : 0 < B) (hM : 0 ≤ M)
    (hφ : ∀ c, Mult Δ E B M (φ c) (φ' c)) (T : ℝ) :
    Close0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) (quenchFam Γ q ch φ φ') T
      (B ^ 2 * ε + Cq B M Δ T * ε') := by
  intro c c' s hs hsT
  have h1 := fun (e : ℝ) (he : |e| = 1) (f f' g g' : ℂ → ℂ) (hf : Mult Δ E B M f f')
    (hg : Mult Δ E B M g g') => half_close h hD hΔ hB hM he hf hg hs hsT (ch c).2 (ch c').2
  by_cases hc : (ch c).1 = (ch c').1
  · cases h2 : (ch c').1 <;> rw [h2] at hc
    · rw [K0_false hc h2, phys_false hΔ hD.1 hφ hc h2, ← map_sub, Complex.norm_conj]
      exact h1 (-1) (by simp) _ _ _ _ (hφ c).symm (hφ c')
    · rw [K0_true hc h2, phys_true hD.1 hφ hc h2]
      exact h1 1 (by simp) _ _ _ _ (hφ c) (hφ c').symm
  · rw [K0_mixed hc, phys_mixed hc, sub_zero, norm_zero]
    exact (norm_nonneg _).trans (h1 1 (by simp) _ _ _ _ (hφ c) (hφ c))

end phys

/-- Sectorial densities are integrable. -/
lemma integrable_sectorial {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    Integrable fun x : ℝ => Γ x := by
  obtain ⟨_, -, hq⟩ := quadrature G
  obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
  have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
  simpa using this

/-- **Quadrature for a quench.** For a sectorial density `Γ`, `K log² (1/ε)` nodes in the lower half
    plane reproduce the kernels of every discrete bath close to `Γ` up to `B² ε`, for all channels
    whose multipliers are holomorphic in the sector `|Im ω| < Re ω` and bounded by `B`. -/
theorem quench_rule {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧ (∀ p ∈ q, p.1.im < 0 ∧ p.1.re ≠ 0) ∧
      ∀ (n : ℕ) (ch : Fin n → Bool × Fin m) (φ φ' : Fin n → ℂ → ℂ),
        (∀ k, ((quenchFam Γ q ch φ φ').w k).im < 0) ∧
        ∀ Δ E B M T ε' : ℝ, 0 < Δ → 0 < B → 0 ≤ M → (∀ c, Mult Δ E B M (φ c) (φ' c)) →
          ∀ (L : ℕ) (D : DiscreteModel m L), Approx D Γ Δ E ε' →
            Close0 (qFam (fun p => |D.ε p|) (amp D ch fun c x => φ c x)) (quenchFam Γ q ch φ φ') T
              (B ^ 2 * ε + Cq B M Δ T * ε') := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨K, hK, fun ε hε hε2 => ?_⟩
  obtain ⟨q, h1, h2, -, h4⟩ := hq ε hε hε2
  refine ⟨q, h1, fun p hp => ⟨(h2 p hp).2.1, fun h0 => ?_⟩, fun n ch φ φ' =>
    ⟨quenchFam_im fun p hp => (h2 p hp).2.1, fun Δ E B M T ε' hΔ hB hM hφ L D hD => ?_⟩⟩
  · have := dom_sub G.zero_mem G.σ_pos G.σ_le (h2 p hp).1
    rw [h0, abs_zero] at this
    exact absurd this (not_lt.mpr (abs_nonneg _))
  · exact quench_close (fun F hF => (h4 F hF).2) hD hΔ hB hM hφ T

/-- `quench_rule` for the `m + m` channels of the model without multipliers. -/
theorem quench_rule_one {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧ (∀ p ∈ q, p.1.im < 0 ∧ p.1.re ≠ 0) ∧
      (∀ k, ((quenchFam Γ q (chan m) (fun _ _ => 1) fun _ _ => 1).w k).im < 0) ∧
      ∀ Δ E T ε' : ℝ, 0 < Δ → ∀ (L : ℕ) (D : DiscreteModel m L), Approx D Γ Δ E ε' →
        Close0 (qFam (fun p => |D.ε p|) (amp D (chan m) fun _ _ => 1))
          (quenchFam Γ q (chan m) (fun _ _ => 1) fun _ _ => 1) T (ε + (1 + T + 1 / Δ) * ε') := by
  obtain ⟨K, hK, hq⟩ := quench_rule G
  refine ⟨K, hK, fun ε hε hε2 => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hq ε hε hε2
  obtain ⟨h4, h5⟩ := h3 _ (chan m) (fun _ _ => 1) fun _ _ => 1
  refine ⟨q, h1, h2, h4, fun Δ E T ε' hΔ L D hD => ?_⟩
  have := h5 Δ E 1 0 T ε' hΔ one_pos le_rfl (fun _ => Mult.one le_rfl) L D hD
  simpa [Cq] using this

end ImpurityComplexity.Quench
