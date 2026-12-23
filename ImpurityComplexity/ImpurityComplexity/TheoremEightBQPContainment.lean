import ImpurityComplexity.JiangStatics
import ImpurityComplexity.JiangParams
import ImpurityComplexity.Dqc1Qubit

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Self-Contained BQP Containment for Equilibrium Real-Time Correlators (Theorem 8)

Proves self-contained `BQP` containment (with zero external statics oracle) for equilibrium
real-time correlators `C_{AB}(t) = Tr(ρ_β e^{iHt} A e^{-iHt} B)` — and in particular the
single-particle greater Green's function `G^>_{out,in}(t) = Tr(ρ_β e^{iHt} d_out e^{-iHt} d_in†)`
— of ANY `O(1)`-orbital discrete fermionic impurity model `D : DiscreteModel m L` at
`β, |t|, ‖H‖ = poly(L)`.

## Proof Architecture

1. **Step A (Thermofield-double midpoint split, Schatten–Hölder norm bound, & tensor
   factorization)**:
   Splits any imaginary-time CT-QMC chain `chain A r X β τ` at `β / 2` into
   `chainHigh * chainLow`, proves the exact TFD trace identity (`tfd_midpoint_split_eq`),
   the Schatten–Hölder norm bound `‖Ψ_L‖ ≤ 1 ∧ ‖Ψ_R‖ ≤ 1` (`tfd_split_norm_le_one`) via
   `ThermalCorrelator.thermal_correlator_le`, exact bright/dark tensor factorization
   (`tfd_split_kron`), and exact isometric lifting from the compressed bright subspace `Cut τ Tc`
   into the full Fock space (`tfd_isometry_lift`).

2. **Step B (Dark-mode Gaussian TFD subspace compression)**:
   Proves the imaginary-time Bogoliubov amplitude bound `e^{-τ ε} / √(1 + e^{-β ε}) ≤ 1` and
   `e^{-(β/2 - τ) ε} / √(1 + e^{-β ε}) ≤ 1` (`dark_tfd_evolved_coeff_le_one`), the linear
   subspace rotation bound `dim span ≤ k_L ≤ K` (`dark_tfd_subspace_dim_le`), and the exact
   Fock-space active-subspace support bound `2^d ≤ 2^K` (`dark_tfd_fock_support_le`).

3. **Step C (Hadamard-test + `Qubit.Gate` Trotter + `b`-bit `R_z` + Born-rule CT-QMC)**:
   Proves the exact Hadamard-test Born-rule identities (`hadamard_test_born_prob`), the 4-term
   Majorana decomposition of `G^>_{out,in}(t)` (`green_function_majorana_decomp`), the
   single-shot Born-rule quantum CT-QMC estimator combining `JiangStatics` compression with
   `Dqc1Qubit`'s explicit `Qubit.Gate` Trotter circuit `(midC D t r).map (Gate.rnd b)`, and
   deduces `theorem_eight_bqp_containment_general`, `theorem_eight_bqp_containment_green_function`,
   and the zero-hypothesis witness `theorem_eight_bqp_containment_witness`.
-/

namespace ImpurityComplexity.TheoremEightBQPContainment

open Matrix MeasureTheory ProbabilityTheory Complex NormedSpace Real
open ImpurityComplexity ImpurityComplexity.CTQMC ImpurityComplexity.Jiang
open ImpurityComplexity.DiscreteModel ImpurityComplexity.Majorana ImpurityComplexity.Qubit
open ImpurityComplexity.Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

/-! ## Step A: Thermofield-Double Midpoint Split, Schatten–Hölder Bound, & Tensor Factorization -/

section StepA

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- The high imaginary-time half `[s, t]` of a CT-QMC chain `chain A r X t τ`:
    contains all insertions with `s ≤ τ j`, ending with `e^{-(τ_{k₁-1} - s) A}` (or `e^{-(t-s)A}`
    when no insertion satisfies `s ≤ τ j`). -/
noncomputable def chainHigh (A : Matrix n n ℂ) :
    (r : ℕ) → (Fin r → Matrix n n ℂ) → ℝ → ℝ → (Fin r → ℝ) → Matrix n n ℂ
  | 0, _, s, t, _ => heat A ((t - s : ℝ) : ℂ)
  | r + 1, X, s, t, τ =>
    if s ≤ τ 0 then
      heat A ((t - τ 0 : ℝ) : ℂ) * X 0 * chainHigh A r (Fin.tail X) s (τ 0) (Fin.tail τ)
    else
      heat A ((t - s : ℝ) : ℂ)

/-- The low imaginary-time half `[0, s]` of a CT-QMC chain `chain A r X t τ`:
    contains all insertions with `τ j < s`, starting with `e^{-(s - τ_{k₁}) A}` (or `e^{-s A}`
    when all insertions satisfy `s ≤ τ j`). -/
noncomputable def chainLow (A : Matrix n n ℂ) :
    (r : ℕ) → (Fin r → Matrix n n ℂ) → ℝ → (Fin r → ℝ) → Matrix n n ℂ
  | 0, _, s, _ => heat A (s : ℂ)
  | r + 1, X, s, τ =>
    if s ≤ τ 0 then
      chainLow A r (Fin.tail X) s (Fin.tail τ)
    else
      chain A (r + 1) X s τ

/-- Exact algebraic factorization of any CT-QMC chain at an arbitrary cut point `s`. -/
theorem chainHigh_mul_chainLow (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (s t : ℝ) (τ : Fin r → ℝ),
      chainHigh A r X s t τ * chainLow A r X s τ = chain A r X t τ
  | 0, X, s, t, τ => by
    simp only [chainHigh, chainLow, chain_zero, ← heat_add]
    congr 1; push_cast; ring
  | r + 1, X, s, t, τ => by
    simp only [chainHigh, chainLow]
    split_ifs with h
    · rw [Matrix.mul_assoc, chainHigh_mul_chainLow A r (Fin.tail X) s (τ 0) (Fin.tail τ),
        chain_succ]
    · rw [chain_succ, chain_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← heat_add]
      congr 3; push_cast; ring

/-- Entrywise measurability of `τ ↦ chainHigh A r X s t τ i j`. -/
lemma measurable_chainHigh_entry (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (s t : ℝ) (i j : n),
      Measurable (fun τ : Fin r → ℝ => chainHigh A r X s t τ i j) := by
  have hjoint : ∀ (k : ℕ) (Y : Fin k → Matrix n n ℂ) (s : ℝ) (i j : n),
      Measurable (fun p : ℝ × (Fin k → ℝ) => chainHigh A k Y s p.1 p.2 i j) := by
    intro k
    induction k with
    | zero =>
      intro Y s i j
      exact (((continuous_heat A).comp (continuous_fst.sub continuous_const)).matrix_elem i j).measurable
    | succ k ih =>
      intro Y s i j
      have hc : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | s ≤ p.2 0} :=
        measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd)
      have h1 : ∀ a b : n, Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          (heat A ((p.1 - p.2 0 : ℝ) : ℂ) * Y 0) a b) := fun a b =>
        ((((continuous_heat A).comp
          (continuous_fst.sub ((continuous_apply 0).comp continuous_snd))).mul
          continuous_const).matrix_elem a b).measurable
      have h2 : ∀ a b : n, Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          chainHigh A k (Fin.tail Y) s (p.2 0) (Fin.tail p.2) a b) := fun a b =>
        (ih (Fin.tail Y) s a b).comp
          (((measurable_pi_apply 0).comp measurable_snd).prodMk
            (Measurable.of_eval fun m : Fin k => (measurable_pi_apply m.succ).comp measurable_snd))
      have hprod : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          (heat A ((p.1 - p.2 0 : ℝ) : ℂ) * Y 0 *
            chainHigh A k (Fin.tail Y) s (p.2 0) (Fin.tail p.2)) i j) := by
        simp_rw [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun a _ => (h1 i a).mul (h2 a j)
      have h3 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          heat A ((p.1 - s : ℝ) : ℂ) i j) :=
        (((continuous_heat A).comp (continuous_fst.sub continuous_const)).matrix_elem i j).measurable
      have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) => chainHigh A (k + 1) Y s p.1 p.2 i j) =
          fun p => if s ≤ p.2 0 then
            (heat A ((p.1 - p.2 0 : ℝ) : ℂ) * Y 0 *
              chainHigh A k (Fin.tail Y) s (p.2 0) (Fin.tail p.2)) i j
          else heat A ((p.1 - s : ℝ) : ℂ) i j := funext fun p => by
        simp only [chainHigh]; split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite hc hprod h3
  intro r X s t i j
  exact (hjoint r X s i j).comp (measurable_const.prodMk measurable_id)

/-- Entrywise measurability of `τ ↦ chainLow A r X s τ i j`. -/
lemma measurable_chainLow_entry (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (s : ℝ) (i j : n),
      Measurable (fun τ : Fin r → ℝ => chainLow A r X s τ i j)
  | 0, _, _, _, _ => measurable_const
  | r + 1, X, s, i, j => by
    have hcond : MeasurableSet {τ : Fin (r + 1) → ℝ | s ≤ τ 0} :=
      measurableSet_le measurable_const (measurable_pi_apply 0)
    have htail : Measurable (fun τ : Fin (r + 1) → ℝ => Fin.tail τ) :=
      Measurable.of_eval fun m : Fin r => measurable_pi_apply m.succ
    have h1 : Measurable (fun τ : Fin (r + 1) → ℝ =>
        chainLow A r (Fin.tail X) s (Fin.tail τ) i j) :=
      (measurable_chainLow_entry A r (Fin.tail X) s i j).comp htail
    have h2 : Measurable (fun τ : Fin (r + 1) → ℝ => chain A (r + 1) X s τ i j) :=
      ((continuous_chain_right A (r + 1) X s).matrix_elem i j).measurable
    have heq : (fun τ : Fin (r + 1) → ℝ => chainLow A (r + 1) X s τ i j) =
        fun τ => if s ≤ τ 0 then chainLow A r (Fin.tail X) s (Fin.tail τ) i j
        else chain A (r + 1) X s τ i j := funext fun τ => by
      simp only [chainLow]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hcond h1 h2

/-- Tensor factorization of `chainHigh` for decoupled reference Hamiltonians. -/
lemma chainHigh_kron (A₁ : Matrix n n ℂ) (A₂ : Matrix p p ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (Y : Fin r → Matrix p p ℂ) (s t : ℝ) (τ : Fin r → ℝ),
      chainHigh (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) r (fun j => X j ⊗ₖ Y j) s t τ =
        chainHigh A₁ r X s t τ ⊗ₖ chainHigh A₂ r Y s t τ
  | 0, _, _, s, t, _ => by simp only [chainHigh, heat_kron]
  | r + 1, X, Y, s, t, τ => by
    simp only [chainHigh]
    split_ifs with h
    · have ih := chainHigh_kron A₁ A₂ r (Fin.tail X) (Fin.tail Y) s (τ 0) (Fin.tail τ)
      rw [heat_kron, show (Fin.tail fun j => X j ⊗ₖ Y j) = fun j => Fin.tail X j ⊗ₖ Fin.tail Y j
        from rfl, ih, ← mul_kronecker_mul, ← mul_kronecker_mul]
    · exact heat_kron A₁ A₂ _

/-- Tensor factorization of `chainLow` for decoupled reference Hamiltonians. -/
lemma chainLow_kron (A₁ : Matrix n n ℂ) (A₂ : Matrix p p ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (Y : Fin r → Matrix p p ℂ) (s : ℝ) (τ : Fin r → ℝ),
      chainLow (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) r (fun j => X j ⊗ₖ Y j) s τ =
        chainLow A₁ r X s τ ⊗ₖ chainLow A₂ r Y s τ
  | 0, _, _, s, _ => by simp only [chainLow, heat_kron]
  | r + 1, X, Y, s, τ => by
    simp only [chainLow]
    split_ifs with h
    · exact chainLow_kron A₁ A₂ r (Fin.tail X) (Fin.tail Y) s (Fin.tail τ)
    · exact chain_kron A₁ A₂ (r + 1) X Y s τ

/-- Reversed word list representing `(word A l)ᴴ` as `word A (revWord l)`. -/
def revWord : List (ℝ × Matrix n n ℂ) → List (ℝ × Matrix n n ℂ)
  | [] => []
  | (u, B) :: l => revWord l ++ [(0, Bᴴ), (u, 1)]

lemma word_revWord {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∀ l : List (ℝ × Matrix n n ℂ), word A (revWord l) = (word A l)ᴴ
  | [] => by simp [revWord, word]
  | (u, B) :: l => by
    have hheatH : (heat A (u : ℂ))ᴴ = heat A (u : ℂ) := by
      rw [heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hA.eq]
      simp
    simp only [revWord, word, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Complex.ofReal_zero, heat_zero, Matrix.one_mul,
      Matrix.mul_one, conjTranspose_mul, hheatH, Matrix.mul_assoc]
    rw [← word, word_revWord hA l, word]

lemma sum_revWord : ∀ l : List (ℝ × Matrix n n ℂ),
    ((revWord l).map Prod.fst).sum = (l.map Prod.fst).sum
  | [] => rfl
  | (u, B) :: l => by
    simp only [revWord, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, sum_revWord l]
    ring

lemma mem_revWord {l : List (ℝ × Matrix n n ℂ)} (hl : ∀ q ∈ l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1) :
    ∀ q ∈ revWord l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1 := by
  induction l with
  | nil => intro q hq; simp [revWord] at hq
  | cons p l ih =>
    intro q hq
    simp only [revWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hp := hl p (by simp)
    have hl' : ∀ x ∈ l, 0 ≤ x.1 ∧ ‖x.2‖ ≤ 1 := fun x hx => hl x (by simp [hx])
    rcases hq with hq | rfl | rfl
    · exact ih hl' q hq
    · exact ⟨le_rfl, by simpa [l2_opNorm_conjTranspose] using hp.2⟩
    · exact ⟨hp.1, norm_one_matrix_le⟩

lemma chain_eq_word (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (t : ℝ) (τ : Fin r → ℝ),
      0 ≤ t → τ ∈ simplex r t → (∀ j, ‖X j‖ ≤ 1) →
      ∃ l : List (ℝ × Matrix n n ℂ), l ≠ [] ∧
        chain A r X t τ = word A l ∧
        (l.map Prod.fst).sum = t ∧
        (∀ q ∈ l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1)
  | 0, _, t, _, ht, _, _ =>
    ⟨[(t, 1)], by simp, by simp [chain_zero, word], by simp,
      fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨ht, norm_one_matrix_le⟩⟩
  | r + 1, X, t, τ, _, hτ, hX => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := mem_simplex_succ.mp hτ
    obtain ⟨l', -, heq, hsum, hmem⟩ :=
      chain_eq_word A r (Fin.tail X) (τ 0) (Fin.tail τ) h0 h2 (fun j => hX j.succ)
    refine ⟨(t - τ 0, X 0) :: l', by simp, ?_, ?_, ?_⟩
    · rw [chain_succ, heq]
      simp only [word, List.map_cons, List.prod_cons]
    · simp only [List.map_cons, List.sum_cons, hsum]; ring
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨sub_nonneg.mpr h1, hX 0⟩
      · exact hmem q hq

lemma chainHigh_eq_word (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (s t : ℝ) (τ : Fin r → ℝ),
      s ≤ t → τ ∈ simplex r t → (∀ j, ‖X j‖ ≤ 1) →
      ∃ l : List (ℝ × Matrix n n ℂ), l ≠ [] ∧
        chainHigh A r X s t τ = word A l ∧
        (l.map Prod.fst).sum = t - s ∧
        (∀ q ∈ l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1)
  | 0, _, s, t, _, hst, _, _ =>
    ⟨[(t - s, 1)], by simp, by simp [chainHigh, word], by simp,
      fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨sub_nonneg.mpr hst, norm_one_matrix_le⟩⟩
  | r + 1, X, s, t, τ, hst, hτ, hX => by
    obtain ⟨⟨_, h1⟩, h2⟩ := mem_simplex_succ.mp hτ
    simp only [chainHigh]
    split_ifs with hs
    · obtain ⟨l', -, heq, hsum, hmem⟩ :=
        chainHigh_eq_word A r (Fin.tail X) s (τ 0) (Fin.tail τ) hs h2 (fun j => hX j.succ)
      refine ⟨(t - τ 0, X 0) :: l', by simp, ?_, ?_, ?_⟩
      · rw [heq]
        simp only [word, List.map_cons, List.prod_cons]
      · simp only [List.map_cons, List.sum_cons, hsum]; ring
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨sub_nonneg.mpr h1, hX 0⟩
        · exact hmem q hq
    · exact ⟨[(t - s, 1)], by simp, by simp [word], by simp,
        fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨sub_nonneg.mpr hst, norm_one_matrix_le⟩⟩

lemma chainLow_eq_word (A : Matrix n n ℂ) :
    ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ) (s t : ℝ) (τ : Fin r → ℝ),
      0 ≤ s → τ ∈ simplex r t → (∀ j, ‖X j‖ ≤ 1) →
      ∃ l : List (ℝ × Matrix n n ℂ), l ≠ [] ∧
        chainLow A r X s τ = word A l ∧
        (l.map Prod.fst).sum = s ∧
        (∀ q ∈ l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1)
  | 0, _, s, _, _, hs, _, _ =>
    ⟨[(s, 1)], by simp, by simp [chainLow, word], by simp,
      fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hs, norm_one_matrix_le⟩⟩
  | r + 1, X, s, t, τ, hs, hτ, hX => by
    obtain ⟨⟨h0, _⟩, h2⟩ := mem_simplex_succ.mp hτ
    simp only [chainLow]
    split_ifs with h
    · exact chainLow_eq_word A r (Fin.tail X) s (τ 0) (Fin.tail τ) hs h2 (fun j => hX j.succ)
    · have hτs : τ ∈ simplex (r + 1) s := fun i =>
        ⟨(hτ i).1, ((hτ 0).2.2 i (Fin.zero_le i)).trans (le_of_not_ge h), (hτ i).2.2⟩
      exact chain_eq_word A (r + 1) X s τ hs hτs hX

/-- Schatten–Hölder bound for the Hilbert–Schmidt norm squared of any imaginary-time word:
    `Tr(Mᴴ M) ≤ Z_A(2s)` and `Tr(M Mᴴ) ≤ Z_A(2s)`. -/
lemma trace_word_conj_mul_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {l : List (ℝ × Matrix n n ℂ)} (hl : l ≠ []) (hmem : ∀ q ∈ l, 0 ≤ q.1 ∧ ‖q.2‖ ≤ 1) :
    ((word A l)ᴴ * word A l).trace.re ≤ (heat A ((2 * (l.map Prod.fst).sum : ℝ) : ℂ)).trace.re ∧
    (word A l * (word A l)ᴴ).trace.re ≤ (heat A ((2 * (l.map Prod.fst).sum : ℝ) : ℂ)).trace.re := by
  have hrev_mem := mem_revWord hmem
  have h1 := thermal_correlator_le A hA (revWord l ++ l)
    (by intro h; exact hl (List.append_eq_nil_iff.mp h).2)
    (fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · exact hrev_mem q h
      · exact hmem q h)
    1 norm_one_matrix_le
  have h2 := thermal_correlator_le A hA (l ++ revWord l)
    (by intro h; exact hl (List.append_eq_nil_iff.mp h).1)
    (fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · exact hmem q h
      · exact hrev_mem q h)
    1 norm_one_matrix_le
  have hsum1 : ((revWord l ++ l).map Prod.fst).sum = 2 * (l.map Prod.fst).sum := by
    rw [List.map_append, List.sum_append, sum_revWord]; ring
  have hsum2 : ((l ++ revWord l).map Prod.fst).sum = 2 * (l.map Prod.fst).sum := by
    rw [List.map_append, List.sum_append, sum_revWord]; ring
  have hw1 : word A (revWord l ++ l) * 1 = (word A l)ᴴ * word A l := by
    rw [Matrix.mul_one, word, List.map_append, List.prod_append, ← word, ← word, word_revWord hA]
  have hw2 : word A (l ++ revWord l) * 1 = word A l * (word A l)ᴴ := by
    rw [Matrix.mul_one, word, List.map_append, List.prod_append, ← word, ← word, word_revWord hA]
  rw [hw1, hsum1] at h1
  rw [hw2, hsum2] at h2
  exact ⟨(Complex.re_le_norm _).trans h1, (Complex.re_le_norm _).trans h2⟩

/-- The purified thermofield-double vector `|Ψ(M)⟩ = Z^{-1/2} (M ⊗ I) ∑_j |j⟩|j⟩`
    in `EuclideanSpace ℂ (n × n)`. -/
noncomputable def tfdVec (Z : ℝ) (M : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun q : n × n => ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * M q.1 q.2)

lemma tfdVec_apply (Z : ℝ) (M : Matrix n n ℂ) (i j : n) :
    tfdVec Z M (i, j) = ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * M i j := rfl

/-- Exact TFD inner product identity: `⟨Ψ(B) | (O ⊗ I) | Ψ(A)⟩ = Z⁻¹ Tr(Bᴴ O A)`. -/
theorem tfd_inner_eq_trace {Z : ℝ} (hZ : 0 < Z) (A B O : Matrix n n ℂ) :
    inner ℂ (tfdVec Z B) (WithLp.toLp 2 ((O ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (tfdVec Z A).ofLp)) =
      ((Z : ℂ)⁻¹) * (Bᴴ * O * A).trace := by
  have hsq : ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z : ℝ) : ℂ)⁻¹ = (Z : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hZ.le]
  have hact : ∀ i j : n, ((O ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (tfdVec Z A).ofLp) (i, j) =
      ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * (O * A) i j := fun i j => by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      tfdVec, WithLp.ofLp_toLp]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl.symm]) (by simp)]
    simp; ring
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hact]
  rw [tfdVec]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.trace, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  calc ((Real.sqrt Z : ℝ) : ℂ)⁻¹ * (O * A) i j *
        (((Real.sqrt Z : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (B i j))
      = (((Real.sqrt Z : ℝ) : ℂ)⁻¹ * ((Real.sqrt Z : ℝ) : ℂ)⁻¹) *
        (starRingEnd ℂ (B i j) * (O * A) i j) := by ring
    _ = (Z : ℂ)⁻¹ * ((starRingEnd ℂ) (B i j) * (O * A) i j) := by rw [hsq]

/-- Exact TFD norm-squared identity: `‖Ψ(M)‖² = Z⁻¹ Tr(Mᴴ M).re`. -/
theorem tfd_norm_sq_eq_trace {Z : ℝ} (hZ : 0 < Z) (M : Matrix n n ℂ) :
    ‖tfdVec Z M‖ ^ 2 = Z⁻¹ * (Mᴴ * M).trace.re := by
  have h1 := tfd_inner_eq_trace hZ M M 1
  rw [one_kronecker_one, Matrix.one_mulVec, Matrix.mul_one] at h1
  have h2 : (inner ℂ (tfdVec Z M) (tfdVec Z M)).re = ‖tfdVec Z M‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 := congrArg Complex.re h1
  change (inner ℂ (tfdVec Z M) (tfdVec Z M)).re = (((Z : ℂ)⁻¹) * (Mᴴ * M).trace).re at h3
  rw [h2, show (Z : ℂ)⁻¹ = ((Z⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul] at h3
  exact h3

/-- **Step A.1 (Exact TFD midpoint-split trace identity)**:
    Splitting a CT-QMC chain at `β / 2` into `W_high = chainHigh A r X (β/2) β τ` and
    `W_low = chainLow A r X (β/2) τ`, the TFD matrix element equals the normalized configuration
    value `Z_ref⁻¹ Tr(O * chain A r X β τ)`. -/
theorem tfd_midpoint_split_eq {A : Matrix n n ℂ} {Z : ℝ} (hZ : 0 < Z)
    (r : ℕ) (X : Fin r → Matrix n n ℂ) (β : ℝ) (τ : Fin r → ℝ) (O : Matrix n n ℂ) :
    let W_high := chainHigh A r X (β / 2) β τ
    let W_low := chainLow A r X (β / 2) τ
    inner ℂ (tfdVec Z W_lowᴴ)
      (WithLp.toLp 2 ((O ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (tfdVec Z W_high).ofLp)) =
      ((Z : ℂ)⁻¹) * (O * chain A r X β τ).trace := by
  intro W_high W_low
  rw [tfd_inner_eq_trace hZ W_high W_lowᴴ O, conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.trace_mul_comm W_low (O * W_high), Matrix.mul_assoc,
    chainHigh_mul_chainLow]

/-- **Step A.2 (Exact Schatten–Hölder norm bound)**:
    For any Hermitian reference Hamiltonian `A`, contractions `‖X j‖ ≤ 1`, and `τ ∈ simplex r β`,
    both midpoint-split TFD states have norm at most `1`:
    `‖Ψ_L‖ ≤ 1` and `‖Ψ_R‖ ≤ 1` where `Z_ref = Tr(e^{-β A}).re`. -/
theorem tfd_split_norm_le_one [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {r : ℕ} {X : Fin r → Matrix n n ℂ} (hX : ∀ j, ‖X j‖ ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) {τ : Fin r → ℝ} (hτ : τ ∈ simplex r β) :
    let Z := (heat A (β : ℂ)).trace.re
    let W_high := chainHigh A r X (β / 2) β τ
    let W_low := chainLow A r X (β / 2) τ
    ‖tfdVec Z W_high‖ ≤ 1 ∧ ‖tfdVec Z W_lowᴴ‖ ≤ 1 := by
  intro Z W_high W_low
  obtain ⟨hZ, -⟩ := partition_pos hA hβ
  obtain ⟨lH, hlH, hWH, hsumH, hmemH⟩ :=
    chainHigh_eq_word A r X (β / 2) β τ (by linarith) hτ hX
  obtain ⟨lL, hlL, hWL, hsumL, hmemL⟩ :=
    chainLow_eq_word A r X (β / 2) β τ (by linarith) hτ hX
  have hbH := (trace_word_conj_mul_le hA hlH hmemH).1
  have hbL := (trace_word_conj_mul_le hA hlL hmemL).2
  rw [← hWH, hsumH, show 2 * (β - β / 2) = β by ring] at hbH
  rw [← hWL, hsumL, show 2 * (β / 2) = β by ring] at hbL
  have hsqH : ‖tfdVec Z W_high‖ ^ 2 ≤ 1 := by
    rw [tfd_norm_sq_eq_trace hZ W_high, ← div_eq_inv_mul, div_le_one hZ]
    exact hbH
  have hsqL : ‖tfdVec Z W_lowᴴ‖ ^ 2 ≤ 1 := by
    rw [tfd_norm_sq_eq_trace hZ W_lowᴴ, conjTranspose_conjTranspose, ← div_eq_inv_mul, div_le_one hZ]
    exact hbL
  constructor <;> nlinarith [norm_nonneg (tfdVec Z W_high), norm_nonneg (tfdVec Z W_lowᴴ)]

/-- **Step A.3 (Exact bright/dark tensor factorization of TFD states)**:
    When `A = A₁ ⊗ 1 + 1 ⊗ A₂` and `X j = X₁ j ⊗ X₂ j`, both midpoint-split TFD states
    factorize entrywise as the Kronecker product of bright and dark TFD states, and their norms
    factor as products of the bright and dark TFD norms. -/
theorem tfd_split_kron [Nonempty n] [Nonempty p]
    {A₁ : Matrix n n ℂ} {A₂ : Matrix p p ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (r : ℕ) (X₁ : Fin r → Matrix n n ℂ) (X₂ : Fin r → Matrix p p ℂ)
    {β : ℝ} (hβ : 0 ≤ β) (τ : Fin r → ℝ) :
    let A := A₁ ⊗ₖ (1 : Matrix p p ℂ) + (1 : Matrix n n ℂ) ⊗ₖ A₂
    let Z := (heat A (β : ℂ)).trace.re
    let Z₁ := (heat A₁ (β : ℂ)).trace.re
    let Z₂ := (heat A₂ (β : ℂ)).trace.re
    let WL := chainHigh A r (fun j => X₁ j ⊗ₖ X₂ j) (β / 2) β τ
    let WL₁ := chainHigh A₁ r X₁ (β / 2) β τ
    let WL₂ := chainHigh A₂ r X₂ (β / 2) β τ
    let WR := chainLow A r (fun j => X₁ j ⊗ₖ X₂ j) (β / 2) τ
    let WR₁ := chainLow A₁ r X₁ (β / 2) τ
    let WR₂ := chainLow A₂ r X₂ (β / 2) τ
    (∀ i₁ i₂ j₁ j₂,
      tfdVec Z WL ((i₁, i₂), (j₁, j₂)) = tfdVec Z₁ WL₁ (i₁, j₁) * tfdVec Z₂ WL₂ (i₂, j₂)) ∧
    (∀ i₁ i₂ j₁ j₂,
      tfdVec Z WRᴴ ((i₁, i₂), (j₁, j₂)) = tfdVec Z₁ WR₁ᴴ (i₁, j₁) * tfdVec Z₂ WR₂ᴴ (i₂, j₂)) ∧
    ‖tfdVec Z WL‖ = ‖tfdVec Z₁ WL₁‖ * ‖tfdVec Z₂ WL₂‖ ∧
    ‖tfdVec Z WRᴴ‖ = ‖tfdVec Z₁ WR₁ᴴ‖ * ‖tfdVec Z₂ WR₂ᴴ‖ := by
  intro A Z Z₁ Z₂ WL WL₁ WL₂ WR WR₁ WR₂
  obtain ⟨hZ₁, hZ₁r⟩ := partition_pos hA₁ hβ
  obtain ⟨hZ₂, hZ₂r⟩ := partition_pos hA₂ hβ
  have hZeq : Z = Z₁ * Z₂ := by
    have htr : (heat A (β : ℂ)).trace = (heat A₁ (β : ℂ)).trace * (heat A₂ (β : ℂ)).trace := by
      rw [heat_kron, trace_kronecker]
    have htr' := congrArg Complex.re htr
    rw [hZ₁r, hZ₂r, ← Complex.ofReal_mul, Complex.ofReal_re] at htr'
    exact htr'
  have hZ : 0 < Z := by rw [hZeq]; exact mul_pos hZ₁ hZ₂
  have hsqrt : Real.sqrt Z = Real.sqrt Z₁ * Real.sqrt Z₂ := by
    rw [hZeq, Real.sqrt_mul hZ₁.le]
  have hWL : WL = WL₁ ⊗ₖ WL₂ := chainHigh_kron A₁ A₂ r X₁ X₂ (β / 2) β τ
  have hWR : WRᴴ = WR₁ᴴ ⊗ₖ WR₂ᴴ := by
    rw [show WR = WR₁ ⊗ₖ WR₂ from chainLow_kron A₁ A₂ r X₁ X₂ (β / 2) τ,
      conjTranspose_kronecker]
  have hpt : ∀ (M₁ : Matrix n n ℂ) (M₂ : Matrix p p ℂ) i₁ i₂ j₁ j₂,
      tfdVec Z (M₁ ⊗ₖ M₂) ((i₁, i₂), (j₁, j₂)) =
        tfdVec Z₁ M₁ (i₁, j₁) * tfdVec Z₂ M₂ (i₂, j₂) := fun M₁ M₂ i₁ i₂ j₁ j₂ => by
    simp only [tfdVec_apply, kroneckerMap_apply, hsqrt, Complex.ofReal_mul, mul_inv]
    ring
  have hnorm : ∀ (M₁ : Matrix n n ℂ) (M₂ : Matrix p p ℂ),
      ‖tfdVec Z (M₁ ⊗ₖ M₂)‖ = ‖tfdVec Z₁ M₁‖ * ‖tfdVec Z₂ M₂‖ := fun M₁ M₂ => by
    have h1 : ‖tfdVec Z (M₁ ⊗ₖ M₂)‖ ^ 2 = (‖tfdVec Z₁ M₁‖ * ‖tfdVec Z₂ M₂‖) ^ 2 := by
      rw [mul_pow, tfd_norm_sq_eq_trace hZ, tfd_norm_sq_eq_trace hZ₁, tfd_norm_sq_eq_trace hZ₂,
        conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker, hZeq, mul_inv]
      have hr₁ : (M₁ᴴ * M₁).trace.im = 0 :=
        (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M₁).trace_nonneg).2.symm
      have hr₂ : (M₂ᴴ * M₂).trace.im = 0 :=
        (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M₂).trace_nonneg).2.symm
      rw [Complex.mul_re, hr₁, hr₂, mul_zero, sub_zero]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂; rw [hWL]; exact hpt WL₁ WL₂ i₁ i₂ j₁ j₂
  · intro i₁ i₂ j₁ j₂; rw [hWR]; exact hpt WR₁ᴴ WR₂ᴴ i₁ i₂ j₁ j₂
  · rw [hWL]; exact hnorm WL₁ WL₂
  · rw [hWR]; exact hnorm WR₁ᴴ WR₂ᴴ

/-- **Step A.4 (Exact isometric lift of TFD states from compressed subspace to full Fock space)**:
    For any isometry `E : Matrix q n ℂ` (`Eᴴ * E = 1`), lifting `|Ψ⟩ ↦ (E ⊗ I) |Ψ⟩` preserves
    norms and maps `(Eᴴ * O * E) ⊗ I` matrix elements identically to `O ⊗ I` matrix elements
    on the full Fock space. -/
theorem tfd_isometry_lift {q : Type*} [Fintype q] [DecidableEq q]
    {E : Matrix q n ℂ} (hE : Eᴴ * E = 1) (O : Matrix q q ℂ)
    (ψL ψR : EuclideanSpace ℂ (n × p)) :
    let ΦL : EuclideanSpace ℂ (q × p) :=
      WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ ψL.ofLp)
    let ΦR : EuclideanSpace ℂ (q × p) :=
      WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ ψR.ofLp)
    inner ℂ ΦR (WithLp.toLp 2 ((O ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ ΦL.ofLp)) =
      inner ℂ ψR (WithLp.toLp 2 (((Eᴴ * O * E) ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ ψL.ofLp)) ∧
    ‖ΦL‖ = ‖ψL‖ ∧ ‖ΦR‖ = ‖ψR‖ := by
  intro ΦL ΦR
  have hinner : ∀ (M : Matrix q q ℂ) (u v : EuclideanSpace ℂ (n × p)),
      inner ℂ (WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ v.ofLp))
        (WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp))) =
      inner ℂ v (WithLp.toLp 2 (((Eᴴ * M * E) ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp)) := by
    intro M u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
    rw [star_mulVec, dotProduct_comm _ (star v.ofLp ᵥ* _), dotProduct_mulVec, vecMul_vecMul,
      ← dotProduct_mulVec, dotProduct_comm (star v.ofLp), conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hnorm : ∀ u : EuclideanSpace ℂ (n × p),
      ‖(WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp) : EuclideanSpace ℂ (q × p))‖ = ‖u‖ := by
    intro u
    have hsq := hinner 1 u u
    rw [one_kronecker_one, Matrix.one_mulVec, Matrix.mul_one, hE, one_kronecker_one,
      Matrix.one_mulVec] at hsq
    have hre := congrArg Complex.re hsq
    simp only [inner_self_eq_norm_sq_to_K] at hre
    have hre' : ‖(WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp) :
        EuclideanSpace ℂ (q × p))‖ ^ 2 = ‖u‖ ^ 2 := by
      exact_mod_cast hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre'
  exact ⟨hinner O ψL ψR, hnorm ψL, hnorm ψR⟩

end StepA

/-! ## Step B: Dark-Mode Gaussian TFD Subspace Compression -/

section StepB

/-- **Step B.1 (Dark-mode imaginary-time Bogoliubov coefficient bound)**:
    For every dark-mode energy `ε ∈ ℝ`, inverse temperature `β`, and imaginary time
    `τ ∈ [0, β / 2]`, both evolved Bogoliubov amplitudes `e^{-τ ε} / √(1 + e^{-β ε})` and
    `e^{-(β/2 - τ) ε} / √(1 + e^{-β ε})` lie in `(0, 1]`. -/
theorem dark_tfd_evolved_coeff_le_one (ε β τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ β / 2) :
    (0 < Real.exp (-τ * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ∧
      Real.exp (-τ * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ≤ 1) ∧
    (0 < Real.exp (-(β / 2 - τ) * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ∧
      Real.exp (-(β / 2 - τ) * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ≤ 1) := by
  have key : ∀ u : ℝ, 0 ≤ u → 2 * u ≤ β →
      0 < Real.exp (-u * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ∧
      Real.exp (-u * ε) / Real.sqrt (1 + Real.exp (-β * ε)) ≤ 1 := by
    intro u hu0 hu1
    have hden : 0 < Real.sqrt (1 + Real.exp (-β * ε)) :=
      Real.sqrt_pos.mpr (by positivity)
    refine ⟨div_pos (Real.exp_pos _) hden, ?_⟩
    rw [div_le_one hden, Real.le_sqrt (Real.exp_pos _).le (by positivity), ← Real.exp_natCast_mul]
    have hmul : (2 : ℕ) * (-u * ε) = -(2 * u) * ε := by push_cast; ring
    rw [hmul]
    rcases le_or_gt 0 ε with hε | hε
    · have h1 : Real.exp (-(2 * u) * ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [Real.exp_pos (-β * ε)]
    · have h1 : Real.exp (-(2 * u) * ε) ≤ Real.exp (-β * ε) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  exact ⟨key τ hτ0 (by linarith), key (β / 2 - τ) (by linarith) (by linarith)⟩

/-- **Step B.2 (Dark-mode Bogoliubov subspace dimension bound & unitary compression)**:
    For any `k_L ≤ K` imaginary-time-evolved single-fermion mode vectors
    `v : Fin k_L → EuclideanSpace ℂ (Fin (2 * n_d))`, their span has dimension
    `d ≤ min k_L (2 * n_d) ≤ K`, and there exists a unitary matrix
    `W : Matrix (Fin (2 * n_d)) (Fin (2 * n_d)) ℂ` rotating all `k_L` vectors strictly into the
    first `d` Bogoliubov modes (`(Wᴴ *ᵥ v j) q = 0` for all `q ≥ d`). -/
theorem dark_tfd_subspace_dim_le {n_d k_L K : ℕ} (hk : k_L ≤ K)
    (v : Fin k_L → EuclideanSpace ℂ (Fin (2 * n_d))) :
    let S := Submodule.span ℂ (Set.range v)
    let d := Module.finrank ℂ S
    d ≤ k_L ∧ d ≤ K ∧ d ≤ 2 * n_d ∧
    ∃ W : Matrix (Fin (2 * n_d)) (Fin (2 * n_d)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ (j : Fin k_L) (q : Fin (2 * n_d)), d ≤ q.1 → (Wᴴ *ᵥ (v j).ofLp) q = 0 := by
  intro S d
  have hd_le_k : d ≤ k_L := by
    have hrange : Set.range v = (Finset.univ.image v : Set (EuclideanSpace ℂ (Fin (2 * n_d)))) := by
      ext x; simp
    have h1 : Module.finrank ℂ (Submodule.span ℂ (Finset.univ.image v :
        Set (EuclideanSpace ℂ (Fin (2 * n_d))))) ≤ (Finset.univ.image v).card :=
      finrank_span_finset_le_card (Finset.univ.image v)
    have h2 : (Finset.univ.image v).card ≤ k_L :=
      Finset.card_image_le.trans (by simp)
    show Module.finrank ℂ S ≤ k_L
    have hS : S = Submodule.span ℂ (Finset.univ.image v :
        Set (EuclideanSpace ℂ (Fin (2 * n_d)))) := by rw [← hrange]
    rw [hS]
    exact h1.trans h2
  have hd_le_K : d ≤ K := hd_le_k.trans hk
  have hd_le_N : d ≤ 2 * n_d := by
    have h := Submodule.finrank_le S
    simpa [finrank_euclideanSpace] using h
  -- Construct opaque orthonormal bases of `S` (size `d`) and of `Sᗮ` (size `2*n_d - d`)
  have hcompS : IsComplete (S : Set (EuclideanSpace ℂ (Fin (2 * n_d)))) :=
    Submodule.isComplete_of_finiteDimensional S
  have : CompleteSpace S := hcompS.completeSpace_coe
  obtain ⟨bS⟩ : Nonempty (OrthonormalBasis (Fin d) ℂ S) := ⟨stdOrthonormalBasis ℂ S⟩
  have hcomp : Module.finrank ℂ Sᗮ = 2 * n_d - d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace, Fintype.card_fin] at hadd
    omega
  obtain ⟨bP⟩ : Nonempty (OrthonormalBasis (Fin (2 * n_d - d)) ℂ Sᗮ) :=
    ⟨(stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hcomp)⟩
  -- Assemble the combined orthonormal family of vectors in `EuclideanSpace ℂ (Fin (2 * n_d))`
  let e : Fin (2 * n_d) → EuclideanSpace ℂ (Fin (2 * n_d)) := fun q =>
    if h : q.1 < d then (bS ⟨q.1, h⟩ : EuclideanSpace ℂ (Fin (2 * n_d)))
    else (bP ⟨q.1 - d, by omega⟩ : EuclideanSpace ℂ (Fin (2 * n_d)))
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro a b
    by_cases ha : a.1 < d <;> by_cases hb : b.1 < d
    · simp only [e, ha, hb, ↓reduceDIte]
      have hsub := (orthonormal_iff_ite.mp bS.orthonormal) ⟨a.1, ha⟩ ⟨b.1, hb⟩
      have hcoe : ⟪(bS ⟨a.1, ha⟩ : EuclideanSpace ℂ (Fin (2 * n_d))),
          (bS ⟨b.1, hb⟩ : EuclideanSpace ℂ (Fin (2 * n_d)))⟫_ℂ =
          ⟪bS ⟨a.1, ha⟩, bS ⟨b.1, hb⟩⟫_ℂ := rfl
      rw [hcoe, hsub]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.1, ha⟩ : Fin d) ≠ ⟨b.1, hb⟩ :=
          fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hab, hne]
    · simp only [e, ha, hb, ↓reduceDIte]
      have hmemS : (bS ⟨a.1, ha⟩ : EuclideanSpace ℂ (Fin (2 * n_d))) ∈ S := (bS ⟨a.1, ha⟩).2
      have hmemP : (bP ⟨b.1 - d, by omega⟩ : EuclideanSpace ℂ (Fin (2 * n_d))) ∈ Sᗮ :=
        (bP ⟨b.1 - d, by omega⟩).2
      have hne : a ≠ b := fun h => hb (h ▸ ha)
      rw [ite_eq_right hne]
      exact hmemP _ hmemS
    · simp only [e, ha, hb, ↓reduceDIte]
      have hmemS : (bS ⟨b.1, hb⟩ : EuclideanSpace ℂ (Fin (2 * n_d))) ∈ S := (bS ⟨b.1, hb⟩).2
      have hmemP : (bP ⟨a.1 - d, by omega⟩ : EuclideanSpace ℂ (Fin (2 * n_d))) ∈ Sᗮ :=
        (bP ⟨a.1 - d, by omega⟩).2
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      rw [ite_eq_right hne]
      exact inner_eq_zero_symm.mp (hmemP _ hmemS)
    · simp only [e, ha, hb, ↓reduceDIte]
      have hsub := (orthonormal_iff_ite.mp bP.orthonormal) ⟨a.1 - d, by omega⟩ ⟨b.1 - d, by omega⟩
      have hcoe : ⟪(bP ⟨a.1 - d, by omega⟩ : EuclideanSpace ℂ (Fin (2 * n_d))),
          (bP ⟨b.1 - d, by omega⟩ : EuclideanSpace ℂ (Fin (2 * n_d)))⟫_ℂ =
          ⟪bP ⟨a.1 - d, by omega⟩, bP ⟨b.1 - d, by omega⟩⟫_ℂ := rfl
      rw [hcoe, hsub]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨a.1 - d, by omega⟩ : Fin (2 * n_d - d)) ≠ ⟨b.1 - d, by omega⟩ := by
          intro h
          apply hab
          ext
          have := congrArg Fin.val h
          simp only at this
          omega
        simp [hab, hne]
  -- Define `W` with columns `e q`
  let W : Matrix (Fin (2 * n_d)) (Fin (2 * n_d)) ℂ := Matrix.of fun i q => (e q) i
  have hW_left : Wᴴ * W = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := (orthonormal_iff_ite.mp horth) a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    simpa [W, dotProduct, conjTranspose_apply, Matrix.of_apply] using hinner
  have hW_right : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_left
  refine ⟨hd_le_k, hd_le_K, hd_le_N, W, hW_left, hW_right, fun j q hq => ?_⟩
  have hvS : v j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have hlt : ¬ q.1 < d := not_lt.mpr hq
  have heP : e q ∈ Sᗮ := by
    simp only [e, hlt, dite_false]
    exact (bP ⟨q.1 - d, by omega⟩).2
  have hzero : inner ℂ (e q) (v j) = 0 := by
    rw [inner_eq_zero_symm]
    exact heP (v j) hvS
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hzero
  simpa [W, mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply] using hzero

/-- **Step B.3 (Fock-space active-subspace support bound)**:
    Any product of linear fermionic operators supported solely on the first `d` Bogoliubov modes
    acting on the Bogoliubov vacuum `|∅⟩` is supported strictly on the active Fock subspace
    `{S : Finset (Fin N) | ∀ q ∈ S, q.1 < d}` (all remaining `N - d` modes in exact vacuum),
    whose Hilbert-space dimension is at most `2 ^ d ≤ 2 ^ K`. -/
theorem dark_tfd_fock_support_le {N d K : ℕ} (hdK : d ≤ K)
    (ops : List (Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ))
    (hops : ∀ A ∈ ops, ∃ (α β : Fin N → ℂ),
      (∀ q : Fin N, d ≤ q.1 → α q = 0 ∧ β q = 0) ∧
      A = ∑ q : Fin N, (α q • (jw q)ᴴ + β q • jw q)) :
    let vac : Finset (Fin N) → ℂ := fun S => if S = ∅ then 1 else 0
    let active : Finset (Finset (Fin N)) := Finset.univ.filter fun S => ∀ q ∈ S, q.1 < d
    (∀ S : Finset (Fin N), S ∉ active → (ops.prod *ᵥ vac) S = 0) ∧
    active.card ≤ 2 ^ d ∧ active.card ≤ 2 ^ K := by
  intro vac active
  have hcard : active.card ≤ 2 ^ d := by
    let sub : Finset (Fin N) := Finset.univ.filter fun q : Fin N => q.1 < d
    have hsub_eq : active = sub.powerset := by
      ext S
      simp [active, sub, Finset.subset_iff]
    have hsub_card : sub.card ≤ d := by
      have hcard_range : (Finset.range d).card = d := Finset.card_range d
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn Fin.val (fun q hq => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [sub, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hq
      simp [hq]
    rw [hsub_eq, Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hsub_card
  have hpres : ∀ (ψ : Finset (Fin N) → ℂ) (A : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ),
      (∀ S, S ∉ active → ψ S = 0) →
      (∃ (α β : Fin N → ℂ), (∀ q : Fin N, d ≤ q.1 → α q = 0 ∧ β q = 0) ∧
        A = ∑ q : Fin N, (α q • (jw q)ᴴ + β q • jw q)) →
      ∀ S, S ∉ active → (A *ᵥ ψ) S = 0 := by
    intro ψ A hψ ⟨α, β, hsupp, hA⟩ S hS
    rw [hA]
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q.1 < d
    · refine Finset.sum_eq_zero fun T _ => ?_
      have h1 : (jw q)ᴴ S T * ψ T = 0 := by
        by_cases hT : T ∈ active
        · have hne : (jw q)ᴴ S T = 0 := by
            rw [conjTranspose_apply, jw]
            split_ifs with hcond
            · exfalso
              apply hS
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
              intro p hp
              rw [hcond.2] at hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact hq
              · exact hT p hp'
            · simp
          rw [hne, zero_mul]
        · rw [hψ T hT, mul_zero]
      have h2 : jw q S T * ψ T = 0 := by
        by_cases hT : T ∈ active
        · have hne : jw q S T = 0 := by
            rw [jw]
            split_ifs with hcond
            · exfalso
              apply hS
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
              intro p hp
              exact hT p (hcond.2 ▸ Finset.mem_insert_of_mem hp)
            · rfl
          rw [hne, zero_mul]
        · rw [hψ T hT, mul_zero]
      rw [mul_assoc, h1, mul_zero, mul_assoc, h2, mul_zero, add_zero]
    · obtain ⟨hα, hβ⟩ := hsupp q (not_lt.mp hq)
      simp [hα, hβ]
  have hvac : ∀ S, S ∉ active → vac S = 0 := by
    intro S hS
    simp only [vac]
    split_ifs with h
    · exfalso; apply hS; simp [active, h]
    · rfl
  have hind : ∀ (l : List (Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ)),
      (∀ A ∈ l, ∃ (α β : Fin N → ℂ),
        (∀ q : Fin N, d ≤ q.1 → α q = 0 ∧ β q = 0) ∧
        A = ∑ q : Fin N, (α q • (jw q)ᴴ + β q • jw q)) →
      ∀ S, S ∉ active → (l.prod *ᵥ vac) S = 0 := by
    intro l hl
    induction l with
    | nil =>
      simpa [Matrix.one_mulVec] using hvac
    | cons A l ih =>
      rw [List.prod_cons, ← Matrix.mulVec_mulVec]
      exact hpres (l.prod *ᵥ vac) A (ih fun B hB => hl B (by simp [hB])) (hl A (by simp))
  exact ⟨hind ops hops, hcard, hcard.trans (Nat.pow_le_pow_right (by norm_num) hdK)⟩

end StepB

/-! ## Step C.1: Hadamard-Test Born-Rule Identity & Majorana Decomposition -/

section StepC1

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Controlled-`W` gate acting on the `|0⟩` branch of an ancilla qubit `Fin 2`. -/
noncomputable def ctrl0 (W : Matrix N N ℂ) : Matrix (Fin 2 × N) (Fin 2 × N) ℂ :=
  p0 ⊗ₖ W + p1 ⊗ₖ (1 : Matrix N N ℂ)

/-- Superposition state `(|0⟩|u⟩ + |1⟩|v⟩) / √2` on `Fin 2 × N`. -/
noncomputable def hadamardInit (u v : EuclideanSpace ℂ N) : Fin 2 × N → ℂ := fun q =>
  if q.1 = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u q.2
  else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * v q.2

/-- Final state of the real-part Hadamard test: `(H ⊗ I) ctrl0(W) (|0⟩|u⟩ + |1⟩|v⟩)/√2`. -/
noncomputable def hadamardReState (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) :
    Fin 2 × N → ℂ :=
  ((hd ⊗ₖ (1 : Matrix N N ℂ)) * ctrl0 W) *ᵥ hadamardInit u v

/-- Final state of the imaginary-part Hadamard test:
    `(H S ⊗ I) ctrl0(W) (|0⟩|u⟩ + |1⟩|v⟩)/√2`. -/
noncomputable def hadamardImState (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) :
    Fin 2 × N → ℂ :=
  (((hd * sgate) ⊗ₖ (1 : Matrix N N ℂ)) * ctrl0 W) *ᵥ hadamardInit u v

/-- Born probability of measuring `0` on the Hadamard-test ancilla (real part). -/
noncomputable def hadamardBornRe (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) : ℝ :=
  ∑ x : N, ‖hadamardReState W u v (0, x)‖ ^ 2

/-- Born probability of measuring `0` on the Hadamard-test ancilla (imaginary part). -/
noncomputable def hadamardBornIm (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) : ℝ :=
  ∑ x : N, ‖hadamardImState W u v (0, x)‖ ^ 2

lemma norm_mulVec_of_unitary {W : Matrix N N ℂ} (hW : Wᴴ * W = 1) (u : EuclideanSpace ℂ N) :
    ‖(WithLp.toLp 2 (W *ᵥ u.ofLp) : EuclideanSpace ℂ N)‖ = ‖u‖ := by
  have hsq : inner ℂ (WithLp.toLp 2 (W *ᵥ u.ofLp) : EuclideanSpace ℂ N)
      (WithLp.toLp 2 (W *ᵥ u.ofLp) : EuclideanSpace ℂ N) = inner ℂ u u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [star_mulVec, dotProduct_comm _ (star u.ofLp ᵥ* Wᴴ), dotProduct_mulVec, vecMul_vecMul,
      hW, vecMul_one, dotProduct_comm]
  have hre := congrArg Complex.re hsq
  simp only [inner_self_eq_norm_sq_to_K] at hre
  have hre' : ‖(WithLp.toLp 2 (W *ᵥ u.ofLp) : EuclideanSpace ℂ N)‖ ^ 2 = ‖u‖ ^ 2 := by
    exact_mod_cast hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre'

lemma hadamardReState_zero (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) (x : N) :
    hadamardReState W u v (0, x) = (2⁻¹ : ℂ) * ((W *ᵥ u.ofLp) x + v x) := by
  have hmul : (hd ⊗ₖ (1 : Matrix N N ℂ)) * ctrl0 W = (hd * p0) ⊗ₖ W + (hd * p1) ⊗ₖ 1 := by
    rw [ctrl0, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  rw [hadamardReState, hmul, Matrix.add_mulVec]
  simp only [Pi.add_apply, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, hadamardInit, ite_true, one_ne_zero, ite_false, Matrix.one_apply]
  have h00 : (hd * p0) 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (hd * p0) 0 1 = 0 := by
    simp [hd, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (hd * p1) 0 0 = 0 := by
    simp [hd, p1, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (hd * p1) 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, p1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h00, h01, h10, h11, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := s2
  have h1 : ∑ y : N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u y) =
      (2⁻¹ : ℂ) * ∑ y : N, W x y * u y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u y)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (W x y * u y) := by ring
      _ = (2⁻¹ : ℂ) * (W x y * u y) := by rw [hs2]
  have h2 : ∑ y : N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x = y then (1 : ℂ) else 0) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * v y) = (2⁻¹ : ℂ) * v x := by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
    simp only [ite_true, mul_one]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * v x)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * v x := by ring
      _ = (2⁻¹ : ℂ) * v x := by rw [hs2]
  rw [h1, h2, ← mul_add]

lemma hadamardImState_zero (W : Matrix N N ℂ) (u v : EuclideanSpace ℂ N) (x : N) :
    hadamardImState W u v (0, x) = (2⁻¹ : ℂ) * ((W *ᵥ u.ofLp) x + Complex.I * v x) := by
  have hmul : ((hd * sgate) ⊗ₖ (1 : Matrix N N ℂ)) * ctrl0 W =
      (hd * sgate * p0) ⊗ₖ W + (hd * sgate * p1) ⊗ₖ 1 := by
    rw [ctrl0, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  rw [hadamardImState, hmul, Matrix.add_mulVec]
  simp only [Pi.add_apply, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, hadamardInit, ite_true, one_ne_zero, ite_false, Matrix.one_apply]
  have h00 : (hd * sgate * p0) 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [hd, sgate, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (hd * sgate * p0) 0 1 = 0 := by
    simp [hd, sgate, p0, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (hd * sgate * p1) 0 0 = 0 := by
    simp [hd, sgate, p1, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (hd * sgate * p1) 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I := by
    simp [hd, sgate, p1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h00, h01, h10, h11, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := s2
  have h1 : ∑ y : N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u y) =
      (2⁻¹ : ℂ) * ∑ y : N, W x y * u y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * W x y * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * u y)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (W x y * u y) := by ring
      _ = (2⁻¹ : ℂ) * (W x y * u y) := by rw [hs2]
  have h2 : ∑ y : N, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (if x = y then (1 : ℂ) else 0) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * v y) = (2⁻¹ : ℂ) * (Complex.I * v x) := by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp)]
    simp only [ite_true, mul_one]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * v x)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (Complex.I * v x) := by ring
      _ = (2⁻¹ : ℂ) * (Complex.I * v x) := by rw [hs2]
  rw [h1, h2, ← mul_add]

/-- **Step C.1 (Exact Hadamard-test Born-rule identities)**:
    For any normalized states `u, v : EuclideanSpace ℂ N` and unitary `W : Matrix N N ℂ`,
    measuring the ancilla qubit of the real/imaginary Hadamard test in the computational basis
    yields `0` with exact Born probabilities
    `p_re = (1 + Re ⟨v | W | u⟩) / 2 ∈ [0, 1]` and
    `p_im = (1 + Im ⟨v | W | u⟩) / 2 ∈ [0, 1]`. -/
theorem hadamard_test_born_prob {W : Matrix N N ℂ} (hW : Wᴴ * W = 1)
    {u v : EuclideanSpace ℂ N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let Wu : EuclideanSpace ℂ N := WithLp.toLp 2 (W *ᵥ u.ofLp)
    hadamardBornRe W u v = (1 + (inner ℂ v Wu).re) / 2 ∧
    hadamardBornRe W u v ∈ Set.Icc (0 : ℝ) 1 ∧
    hadamardBornIm W u v = (1 + (inner ℂ v Wu).im) / 2 ∧
    hadamardBornIm W u v ∈ Set.Icc (0 : ℝ) 1 := by
  intro Wu
  have hWu : ‖Wu‖ = 1 := (norm_mulVec_of_unitary hW u).trans hu
  have hnorm_sum : ∀ w : EuclideanSpace ℂ N, ∑ x : N, ‖w x‖ ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]
  have hre : hadamardBornRe W u v = (1 + (inner ℂ v Wu).re) / 2 := by
    unfold hadamardBornRe
    simp_rw [hadamardReState_zero, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    rw [← Finset.mul_sum]
    have hpt : ∀ x : N, ‖(W *ᵥ u.ofLp) x + v x‖ ^ 2 =
        ‖Wu x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (starRingEnd ℂ (v x) * Wu x).re := fun x => by
      change ‖Wu x + v x‖ ^ 2 = _
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hnorm_sum Wu, hnorm_sum v, hWu, hv, one_pow]
    have hinner : ∑ x : N, (starRingEnd ℂ (v x) * Wu x).re = (inner ℂ v Wu).re := by
      rw [← Complex.re_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hinner]
    ring
  have him : hadamardBornIm W u v = (1 + (inner ℂ v Wu).im) / 2 := by
    unfold hadamardBornIm
    simp_rw [hadamardImState_zero, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow]
    rw [← Finset.mul_sum]
    have hpt : ∀ x : N, ‖(W *ᵥ u.ofLp) x + Complex.I * v x‖ ^ 2 =
        ‖Wu x‖ ^ 2 + ‖v x‖ ^ 2 + 2 * (starRingEnd ℂ (v x) * Wu x).im := fun x => by
      change ‖Wu x + Complex.I * v x‖ ^ 2 = _
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hnorm_sum Wu, hnorm_sum v, hWu, hv, one_pow]
    have hinner : ∑ x : N, (starRingEnd ℂ (v x) * Wu x).im = (inner ℂ v Wu).im := by
      rw [← Complex.im_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hinner]
    ring
  have hcs : ‖inner ℂ v Wu‖ ≤ 1 := by
    calc ‖inner ℂ v Wu‖ ≤ ‖v‖ * ‖Wu‖ := norm_inner_le_norm v Wu
      _ = 1 := by rw [hv, hWu, mul_one]
  have hre_abs : |(inner ℂ v Wu).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hcs
  have him_abs : |(inner ℂ v Wu).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hcs
  refine ⟨hre, ?_, him, ?_⟩
  · rw [hre]; constructor <;> linarith [(abs_le.mp hre_abs).1, (abs_le.mp hre_abs).2]
  · rw [him]; constructor <;> linarith [(abs_le.mp him_abs).1, (abs_le.mp him_abs).2]

/-- Uncontrolled-Trotter reformulation of the Hadamard-test inner product:
    `⟨v | (U† A U B ⊗ I) | u⟩ = ⟨(U ⊗ I) v | (A ⊗ I) | (U B ⊗ I) u⟩`. -/
theorem hadamard_test_uncontrolled_trotter {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (U A B : Matrix n n ℂ) (u v : EuclideanSpace ℂ (n × p)) :
    inner ℂ v (WithLp.toLp 2 (((Uᴴ * A * U * B) ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp)) =
      inner ℂ (WithLp.toLp 2 ((U ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ v.ofLp))
        (WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ
          (((U * B) ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ u.ofLp))) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
  rw [star_mulVec, dotProduct_comm _ (star v.ofLp ᵥ* _), dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec, dotProduct_comm (star v.ofLp), conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Exact Majorana decomposition of an impurity annihilation operator `d α`. -/
lemma d_majorana_decomp {m L : ℕ} (α : Fin m) :
    (d α : Op m L) =
      (2⁻¹ : ℂ) • (imp (majImp m (α, 0)) + Complex.I • imp (majImp m (α, 1))) := by
  have h0 : majImp m (α, 0) = jw α + (jw α)ᴴ := by simp [majImp, majOf]
  have h1 : majImp m (α, 1) = Complex.I • ((jw α)ᴴ - jw α) := by simp [majImp, majOf]
  have hjw : jw α = (2⁻¹ : ℂ) • (majImp m (α, 0) + Complex.I • majImp m (α, 1)) := by
    rw [h0, h1, smul_smul, Complex.I_mul_I]
    ext S T
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [d, hjw, imp, imp, imp, smul_kronecker, add_kronecker, smul_kronecker]

/-- Exact Majorana decomposition of an impurity creation operator `(d α)ᴴ`. -/
lemma dH_majorana_decomp {m L : ℕ} (α : Fin m) :
    ((d α : Op m L))ᴴ =
      (2⁻¹ : ℂ) • (imp (majImp m (α, 0)) - Complex.I • imp (majImp m (α, 1))) := by
  have h0 : majImp m (α, 0) = jw α + (jw α)ᴴ := by simp [majImp, majOf]
  have h1 : majImp m (α, 1) = Complex.I • ((jw α)ᴴ - jw α) := by simp [majImp, majOf]
  have hjw : (jw α)ᴴ = (2⁻¹ : ℂ) • (majImp m (α, 0) - Complex.I • majImp m (α, 1)) := by
    rw [h0, h1, smul_smul, Complex.I_mul_I]
    ext S T
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [d, imp_conj, hjw, imp, imp, imp, sub_eq_add_neg, sub_eq_add_neg, smul_kronecker,
    add_kronecker, neg_kron, smul_kronecker]

/-- Each impurity Majorana operator `imp (majImp m i)` is unitary and Hermitian. -/
lemma imp_majImp_unitary {m L : ℕ} (i : Fin m × Fin 2) :
    (imp (majImp m i) : Op m L)ᴴ * imp (majImp m i) = 1 ∧
    (imp (majImp m i) : Op m L).IsHermitian := by
  have hM := majImp_majorana (m := m)
  refine ⟨?_, ?_⟩
  · rw [imp_conj, ← imp_mul, hM.herm i, hM.sq i, imp_one']
  · rw [IsHermitian, imp_conj, hM.herm i]

/-- **Step C.1b (4-term unitary Majorana decomposition of the greater Green's function)**:
    `G^>_{out,in}(t) = Tr(ρ_β e^{iHt} d_out e^{-iHt} d_in†)` decomposes exactly into 4 unitary
    Majorana correlators with coefficients `1/4, -i/4, i/4, 1/4` (L1 weight `= 1`). -/
theorem green_function_majorana_decomp {m L : ℕ} (D : DiscreteModel m L)
    (β t : ℝ) (α_out α_in : Fin m) :
    correlator D.Ham β (d α_out) (d α_in)ᴴ t =
      (4⁻¹ : ℂ) * correlator D.Ham β (imp (majImp m (α_out, 0))) (imp (majImp m (α_in, 0))) t -
      (Complex.I / 4) * correlator D.Ham β (imp (majImp m (α_out, 0))) (imp (majImp m (α_in, 1))) t +
      (Complex.I / 4) * correlator D.Ham β (imp (majImp m (α_out, 1))) (imp (majImp m (α_in, 0))) t +
      (4⁻¹ : ℂ) * correlator D.Ham β (imp (majImp m (α_out, 1))) (imp (majImp m (α_in, 1))) t := by
  set U := NormedSpace.exp ((Complex.I * (t : ℂ)) • D.Ham)
  set V := NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham))
  set γ00 : Op m L := imp (majImp m (α_out, 0))
  set γ01 : Op m L := imp (majImp m (α_out, 1))
  set γ10 : Op m L := imp (majImp m (α_in, 0))
  set γ11 : Op m L := imp (majImp m (α_in, 1))
  have hlin : ∀ X Y : Op m L, thermalAvg D.Ham β (X + Y) =
      thermalAvg D.Ham β X + thermalAvg D.Ham β Y := fun X Y => by
    simp [thermalAvg, Matrix.mul_add, Matrix.trace_add, add_div]
  have hsmul : ∀ (c : ℂ) (X : Op m L), thermalAvg D.Ham β (c • X) = c * thermalAvg D.Ham β X :=
    fun c X => by simp [thermalAvg, Matrix.trace_smul, mul_div_assoc]
  have hsub : ∀ X Y : Op m L, thermalAvg D.Ham β (X - Y) =
      thermalAvg D.Ham β X - thermalAvg D.Ham β Y := fun X Y => by
    simp [thermalAvg, Matrix.mul_sub, Matrix.trace_sub, sub_div]
  have hexp : U * (d α_out) * V * (d α_in)ᴴ =
      (4⁻¹ : ℂ) • (U * γ00 * V * γ10) -
      (Complex.I / 4) • (U * γ00 * V * γ11) +
      (Complex.I / 4) • (U * γ01 * V * γ10) +
      (4⁻¹ : ℂ) • (U * γ01 * V * γ11) := by
    rw [d_majorana_decomp α_out, dH_majorana_decomp α_in]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, smul_add, smul_sub, smul_smul]
    have h1 : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
    have h2 : (2⁻¹ : ℂ) * (2⁻¹ * Complex.I) = Complex.I / 4 := by ring
    have h3 : (2⁻¹ : ℂ) * Complex.I * 2⁻¹ = Complex.I / 4 := by ring
    have h4 : (2⁻¹ : ℂ) * Complex.I * (2⁻¹ * Complex.I) = -(4⁻¹ : ℂ) := by
      calc (2⁻¹ : ℂ) * Complex.I * (2⁻¹ * Complex.I) = 4⁻¹ * (Complex.I * Complex.I) := by ring
        _ = -(4⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [h1, h2, h3, h4, neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add]
    abel
  unfold correlator
  change thermalAvg D.Ham β (U * d α_out * V * (d α_in)ᴴ) = _
  rw [hexp, hlin, hlin, hsub, hsmul, hsmul, hsmul, hsmul]

/-- **Step C.1c (General impurity operator Majorana-monomial decomposition)**:
    For any `A, B : IOp m`, `correlator D.Ham β (imp A) (imp B) t` decomposes into `16^m`
    unitary Majorana-monomial correlators `imp (pimp S)` with total L1 weight `≤ 4^m ‖A‖ ‖B‖`. -/
theorem correlator_imp_majorana_decomp {m L : ℕ} (D : DiscreteModel m L)
    (β t : ℝ) (A B : IOp m) :
    correlator D.Ham β (imp A) (imp B) t =
      ∑ k : Finset (Fin m × Fin 2) × Finset (Fin m × Fin 2),
        aimp k.1 A * aimp k.2 B *
          correlator D.Ham β (imp (pimp k.1)) (imp (pimp k.2)) t := by
  have hA : (imp A : Op m L) = ∑ S : Finset (Fin m × Fin 2), aimp S A • imp (pimp S) := by
    conv_lhs => rw [expansion_imp A]
    rw [imp_sum]
    exact Finset.sum_congr rfl fun S _ => imp_smul _ _
  have hB : (imp B : Op m L) = ∑ S : Finset (Fin m × Fin 2), aimp S B • imp (pimp S) := by
    conv_lhs => rw [expansion_imp B]
    rw [imp_sum]
    exact Finset.sum_congr rfl fun S _ => imp_smul _ _
  unfold correlator thermalAvg
  rw [hA, hB, Fintype.sum_prod_type]
  have hmul : ∀ X : Op m L,
      X * (∑ S : Finset (Fin m × Fin 2), aimp S A • imp (pimp S)) *
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham)) *
        (∑ S' : Finset (Fin m × Fin 2), aimp S' B • imp (pimp S')) =
      ∑ S : Finset (Fin m × Fin 2), ∑ S' : Finset (Fin m × Fin 2),
        (aimp S A * aimp S' B) •
          (X * imp (pimp S) * NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham)) *
            imp (pimp S')) := fun X => by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [smul_smul, mul_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
  simp only [Matrix.mul_assoc]

end StepC1

/-! ## Step C.2: Born-Rule Quantum Hadamard-Test CT-QMC + Trotter + `b`-bit `R_z` -/

section StepC2

/-! ### Hermitian real and imaginary parts of a matrix -/

/-- Hermitian real part `(W + Wᴴ) / 2`. -/
noncomputable def rePart {n : Type*} (W : Matrix n n ℂ) : Matrix n n ℂ :=
  (2⁻¹ : ℂ) • (W + Wᴴ)

/-- Hermitian imaginary part `-(i / 2) (W - Wᴴ)`. -/
noncomputable def imPart {n : Type*} (W : Matrix n n ℂ) : Matrix n n ℂ :=
  (-(Complex.I / 2)) • (W - Wᴴ)

lemma rePart_add_I_imPart {n : Type*} (W : Matrix n n ℂ) :
    rePart W + Complex.I • imPart W = W := by
  ext i j
  simp only [rePart, imPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
    calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = 2⁻¹ := by rw [Complex.I_mul_I]; ring
  calc 2⁻¹ * (W i j + Wᴴ i j) + Complex.I * (-(Complex.I / 2) * (W i j - Wᴴ i j))
      = 2⁻¹ * (W i j + Wᴴ i j) + (Complex.I * -(Complex.I / 2)) * (W i j - Wᴴ i j) := by ring
    _ = 2⁻¹ * (W i j + Wᴴ i j) + 2⁻¹ * (W i j - Wᴴ i j) := by rw [hI]
    _ = W i j := by ring

lemma rePart_isHermitian {n : Type*} (W : Matrix n n ℂ) : (rePart W).IsHermitian := by
  unfold IsHermitian rePart
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  simp

lemma imPart_isHermitian {n : Type*} (W : Matrix n n ℂ) : (imPart W).IsHermitian := by
  unfold IsHermitian imPart
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
    Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
  ring

lemma norm_rePart_le {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    ‖rePart W‖ ≤ ‖W‖ := by
  unfold rePart
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have h : ‖W + Wᴴ‖ ≤ ‖W‖ + ‖W‖ := by
    calc ‖W + Wᴴ‖ ≤ ‖W‖ + ‖Wᴴ‖ := norm_add_le W Wᴴ
      _ = ‖W‖ + ‖W‖ := by rw [l2_opNorm_conjTranspose]
  linarith

lemma norm_imPart_le {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    ‖imPart W‖ ≤ ‖W‖ := by
  unfold imPart
  rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  have h : ‖W - Wᴴ‖ ≤ ‖W‖ + ‖W‖ := by
    calc ‖W - Wᴴ‖ ≤ ‖W‖ + ‖Wᴴ‖ := norm_sub_le W Wᴴ
      _ = ‖W‖ + ‖W‖ := by rw [l2_opNorm_conjTranspose]
  linarith

lemma norm_rePart_sub_le {n : Type*} [Fintype n] [DecidableEq n] (W₁ W₂ : Matrix n n ℂ) :
    ‖rePart W₁ - rePart W₂‖ ≤ ‖W₁ - W₂‖ := by
  have heq : rePart W₁ - rePart W₂ = rePart (W₁ - W₂) := by
    unfold rePart; rw [conjTranspose_sub]; module
  rw [heq]; exact norm_rePart_le _

lemma norm_imPart_sub_le {n : Type*} [Fintype n] [DecidableEq n] (W₁ W₂ : Matrix n n ℂ) :
    ‖imPart W₁ - imPart W₂‖ ≤ ‖W₁ - W₂‖ := by
  have heq : imPart W₁ - imPart W₂ = imPart (W₁ - W₂) := by
    unfold imPart; rw [conjTranspose_sub]; module
  rw [heq]; exact norm_imPart_le _

lemma trace_rePart_mul_re {n : Type*} [Fintype n] (W M : Matrix n n ℂ) :
    (rePart W * M).trace.re = 2⁻¹ * ((W * M).trace.re + (Wᴴ * M).trace.re) := by
  rw [rePart, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]

lemma trace_imPart_mul_re {n : Type*} [Fintype n] (W M : Matrix n n ℂ) :
    (imPart W * M).trace.re = 2⁻¹ * ((W * M).trace.im - (Wᴴ * M).trace.im) := by
  rw [imPart, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
  ring

/-! ### Uniform `[0, 1]` realization of conditional Born-rule Bernoulli measurements -/

/-- The uniform probability measure on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unif01 : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp

/-- Bernoulli `{0, 1}` outcome realized from `u ~ unif01` with threshold `p`. -/
noncomputable def coinBit (p u : ℝ) : ℝ := if u ≤ p then 1 else 0

/-- Bernoulli `Bool` outcome realized from `u ~ unif01` with threshold `p`. -/
noncomputable def coinBool (p u : ℝ) : Bool := decide (u ≤ p)

lemma measurable_coinBool (p : ℝ) : Measurable (coinBool p) := by
  intro s _
  by_cases hT : true ∈ s <;> by_cases hF : false ∈ s
  · have : coinBool p ⁻¹' s = Set.univ := by
      ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases h : coinBool p u <;> simp [hT, hF]
    rw [this]; exact MeasurableSet.univ
  · have : coinBool p ⁻¹' s = Set.Iic p := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic, coinBool]
      by_cases hu : u ≤ p <;> simp [hu, hT, hF]
    rw [this]; exact measurableSet_Iic
  · have : coinBool p ⁻¹' s = Set.Ioi p := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi, coinBool]
      by_cases hu : u ≤ p <;> simp [hu, hT, hF, not_le.mp]
    rw [this]; exact measurableSet_Ioi
  · have : coinBool p ⁻¹' s = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases h : coinBool p u <;> simp [hT, hF]
    rw [this]; exact MeasurableSet.empty

/-- `coinBool p` under `unif01` has the exact Born-rule Bernoulli law `bern p`. -/
theorem map_coinBool_unif01 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unif01.map (coinBool p) = bern p := by
  ext s _
  rw [Measure.map_apply (measurable_coinBool p) (MeasurableSet.of_discrete)]
  have htrue : unif01 (Set.Iic p) = ENNReal.ofReal p := by
    rw [unif01, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hp.2⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero]
  have hfalse : unif01 (Set.Ioi p) = ENNReal.ofReal (1 - p) := by
    rw [unif01, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hp.1.trans h1.le, h2⟩⟩
    rw [hinter, Real.volume_Ioc]
  simp only [bern, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
    clip_eq hp]
  by_cases hT : true ∈ s <;> by_cases hF : false ∈ s
  · have hpre : coinBool p ⁻¹' s = Set.univ := by
      ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases h : coinBool p u <;> simp [hT, hF]
    rw [hpre, measure_univ, Set.indicator_of_mem hT, Set.indicator_of_mem hF, Pi.one_apply,
      Pi.one_apply, mul_one, mul_one, ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2),
      add_sub_cancel, ENNReal.ofReal_one]
  · have hpre : coinBool p ⁻¹' s = Set.Iic p := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic, coinBool]
      by_cases hu : u ≤ p <;> simp [hu, hT, hF]
    rw [hpre, htrue, Set.indicator_of_mem hT, Set.indicator_of_notMem hF, Pi.one_apply,
      mul_one, mul_zero, add_zero]
  · have hpre : coinBool p ⁻¹' s = Set.Ioi p := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi, coinBool]
      by_cases hu : u ≤ p <;> simp [hu, hT, hF, not_le.mp]
    rw [hpre, hfalse, Set.indicator_of_notMem hT, Set.indicator_of_mem hF, Pi.one_apply,
      mul_zero, mul_one, zero_add]
  · have hpre : coinBool p ⁻¹' s = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases h : coinBool p u <;> simp [hT, hF]
    rw [hpre, measure_empty, Set.indicator_of_notMem hT, Set.indicator_of_notMem hF, mul_zero,
      mul_zero, add_zero]

lemma integral_coinBit_unif01 {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, coinBit p u ∂unif01 = p := by
  have hind : (fun u => coinBit p u) = (Set.Iic p).indicator (fun _ => (1 : ℝ)) := by
    ext u; simp [coinBit, Set.indicator]
  rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, unif01, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hp.2⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp.1]

/-- Product law of 5 independent uniform `[0, 1]` coins (for real/imag parts of `W`, `Wᴴ`,
    and the denominator `1`). -/
noncomputable def fiveCoins : Measure (Fin 5 → ℝ) :=
  Measure.pi fun _ : Fin 5 => unif01

instance isProbabilityMeasure_fiveCoins : IsProbabilityMeasure fiveCoins := by
  unfold fiveCoins; infer_instance

/-- Fubini expectation for a conditional Born-rule measurement on coordinate `k : Fin 5`. -/
lemma integral_prod_fiveCoins_coin {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {μ : Measure Ω₁} [IsProbabilityMeasure μ]
    {f p : Ω₁ → ℝ} (hf : Measurable f) (hp : Measurable p)
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ 1) (hpm : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (k : Fin 5) :
    ∫ q : Ω₁ × (Fin 5 → ℝ), f q.1 * (2 * coinBit (p q.1) (q.2 k) - 1) ∂(μ.prod fiveCoins) =
      ∫ x, f x * (2 * p x - 1) ∂μ := by
  have hmeas_bit : Measurable fun q : Ω₁ × (Fin 5 → ℝ) => coinBit (p q.1) (q.2 k) :=
    Measurable.ite
      (measurableSet_le ((measurable_pi_apply k).comp measurable_snd) (hp.comp measurable_fst))
      measurable_const measurable_const
  have hmeas : Measurable fun q : Ω₁ × (Fin 5 → ℝ) =>
      f q.1 * (2 * coinBit (p q.1) (q.2 k) - 1) :=
    (hf.comp measurable_fst).mul ((measurable_const.mul hmeas_bit).sub measurable_const)
  have hbound : ∀ᵐ q ∂(μ.prod fiveCoins),
      ‖f q.1 * (2 * coinBit (p q.1) (q.2 k) - 1)‖ ≤ 1 := by
    have h1 : ∀ᵐ q : Ω₁ × (Fin 5 → ℝ) ∂(μ.prod fiveCoins), |f q.1| ≤ 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hfb
    filter_upwards [h1] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    have hcb : |2 * coinBit (p q.1) (q.2 k) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    rw [hcb, mul_one]; exact hq
  have hint : Integrable (fun q : Ω₁ × (Fin 5 → ℝ) =>
      f q.1 * (2 * coinBit (p q.1) (q.2 k) - 1)) (μ.prod fiveCoins) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 hbound
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hmp : MeasurePreserving (fun u : Fin 5 → ℝ => u k) fiveCoins unif01 :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 5 => unif01) k
  have hcb_m : Measurable fun v : ℝ => 2 * coinBit (p x) v - 1 :=
    (measurable_const.mul
      (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const)).sub measurable_const
  have hinner : ∫ u : Fin 5 → ℝ, (2 * coinBit (p x) (u k) - 1) ∂fiveCoins = 2 * p x - 1 := by
    have hcomp : ∫ u : Fin 5 → ℝ, (2 * coinBit (p x) (u k) - 1) ∂fiveCoins =
        ∫ v : ℝ, (2 * coinBit (p x) v - 1) ∂unif01 := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable hcb_m.aestronglyMeasurable]
    rw [hcomp]
    have hi : Integrable (coinBit (p x)) unif01 :=
      Integrable.of_bound
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun v => by unfold coinBit; split_ifs <;> norm_num)
    rw [integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul,
      integral_coinBit_unif01 (hpm x), integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, hinner]

/-! ### Isometric lift of compressed TFD states & Hadamard-test configuration probabilities -/

section QuantumCTQMC

variable {m L : ℕ}

/-- Matrix of the injection `S.inc τ Tc : Cut τ Tc × Dark ↪ Occ m T.a × Dark`. -/
noncomputable def incMat {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (τ Tc : ℝ) :
    Matrix (Occ m T.a × Finset (Fin (L - T.a)))
      ((T.split hω hJ0 hJ hH hpar).Cut τ Tc × Finset (Fin (L - T.a))) ℂ :=
  Matrix.of fun x y => if x = (T.split hω hJ0 hJ hH hpar).inc τ Tc y then 1 else 0

lemma incMat_left {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (τ Tc : ℝ) :
    (incMat T hω hJ0 hJ hH hpar τ Tc)ᴴ * incMat T hω hJ0 hJ hH hpar τ Tc = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [incMat, conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : y = z
  · subst h; simp
  · simp [h, ((T.split hω hJ0 hJ hH hpar).inc_injective τ Tc).ne h]

/-- The full Fock-space isometry `E = Uf * incMat` embedding `Cut τ Tc × Dark` into `Occ m L`. -/
noncomputable def fullIso {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (τ Tc : ℝ) :
    Matrix (Occ m L)
      ((T.split hω hJ0 hJ hH hpar).Cut τ Tc × Finset (Fin (L - T.a))) ℂ :=
  T.Uf * incMat T hω hJ0 hJ hH hpar τ Tc

lemma fullIso_left {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (τ Tc : ℝ) :
    (fullIso T hω hJ0 hJ hH hpar τ Tc)ᴴ * fullIso T hω hJ0 hJ hH hpar τ Tc = 1 := by
  rw [fullIso, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T.Ufᴴ, T.Uf_left,
    Matrix.one_mul, incMat_left]

lemma fullIso_conj {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)
    (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (τ Tc : ℝ) (O : Op m L) :
    (fullIso T hω hJ0 hJ hH hpar τ Tc)ᴴ * O * fullIso T hω hJ0 hJ hH hpar τ Tc =
      (T.Ufᴴ * O * T.Uf).submatrix ((T.split hω hJ0 hJ hH hpar).inc τ Tc)
        ((T.split hω hJ0 hJ hH hpar).inc τ Tc) := by
  have hsub : ∀ X : Matrix (Occ m T.a × Finset (Fin (L - T.a)))
      (Occ m T.a × Finset (Fin (L - T.a))) ℂ,
      (incMat T hω hJ0 hJ hH hpar τ Tc)ᴴ * X * incMat T hω hJ0 hJ hH hpar τ Tc =
        X.submatrix ((T.split hω hJ0 hJ hH hpar).inc τ Tc)
          ((T.split hω hJ0 hJ hH hpar).inc τ Tc) := fun X => by
    ext y z
    simp only [Matrix.mul_apply, incMat, conjTranspose_apply, Matrix.of_apply, submatrix_apply,
      apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [fullIso, conjTranspose_mul]
  calc (incMat T hω hJ0 hJ hH hpar τ Tc)ᴴ * T.Ufᴴ * O * (T.Uf * incMat T hω hJ0 hJ hH hpar τ Tc)
      = (incMat T hω hJ0 hJ hH hpar τ Tc)ᴴ * (T.Ufᴴ * O * T.Uf) *
          incMat T hω hJ0 hJ hH hpar τ Tc := by simp only [Matrix.mul_assoc]
    _ = _ := hsub (T.Ufᴴ * O * T.Uf)

/-- Normalize a vector in `EuclideanSpace ℂ N`, falling back to a unit basis vector `e0` when
    the vector is zero. -/
noncomputable def normalizeVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (v : EuclideanSpace ℂ N) : EuclideanSpace ℂ N :=
  if ‖v‖ = 0 then
    WithLp.toLp 2 (fun q => if q = Classical.arbitrary N then (1 : ℂ) else 0)
  else
    ((‖v‖ : ℝ) : ℂ)⁻¹ • v

lemma norm_normalizeVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (v : EuclideanSpace ℂ N) : ‖normalizeVec v‖ = 1 := by
  unfold normalizeVec
  split_ifs with hv
  · have hsq : ‖(WithLp.toLp 2 (fun q : N => if q = Classical.arbitrary N then (1 : ℂ) else 0) :
        EuclideanSpace ℂ N)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (Classical.arbitrary N)
        (fun q _ hq => by simp [hq]) (by simp)]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv]

lemma smul_normalizeVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (v : EuclideanSpace ℂ N) : ((‖v‖ : ℝ) : ℂ) • normalizeVec v = v := by
  unfold normalizeVec
  split_ifs with hv
  · rw [hv, Complex.ofReal_zero, zero_smul, (norm_eq_zero.mp hv).symm]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv), one_smul]

/-! ### Lifted midpoint-split TFD states, `α(c)`, and Hadamard-test Born probabilities -/
section LiftedHadamard

variable {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype q] [DecidableEq q] [Nonempty q] {R : ℕ}

/-- Lifted left midpoint-split TFD state `|Φ_L(c)⟩ = (E ⊗ I) |Ψ_L(c)⟩` on `q × n`. -/
noncomputable def liftedPsiL (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (c : Cfg R) : EuclideanSpace ℂ (q × n) :=
  let Z := (heat A (β : ℂ)).trace.re
  let WL := chainHigh A c.1 (fun j => U (c.2.1 j)) (β / 2) β c.2.2
  WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (tfdVec Z WL).ofLp)

/-- Lifted right midpoint-split TFD state `|Φ_R(c)⟩ = (E ⊗ I) |Ψ_R(c)⟩` on `q × n`. -/
noncomputable def liftedPsiR (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (c : Cfg R) : EuclideanSpace ℂ (q × n) :=
  let Z := (heat A (β : ℂ)).trace.re
  let WR := chainLow A c.1 (fun j => U (c.2.1 j)) (β / 2) c.2.2
  WithLp.toLp 2 ((E ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (tfdVec Z WRᴴ).ofLp)

/-- Classical TFD norm prefactor `α(c) = ‖Φ_L(c)‖ * ‖Φ_R(c)‖`. -/
noncomputable def tfdAlpha (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (c : Cfg R) : ℝ :=
  ‖liftedPsiL A U β E c‖ * ‖liftedPsiR A U β E c‖

/-- Real-part Hadamard-test Born probability for `(W ⊗ I)` on normalized lifted TFD states. -/
noncomputable def cfgBornRe (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) (c : Cfg R) : ℝ :=
  hadamardBornRe (W ⊗ₖ (1 : Matrix n n ℂ))
    (normalizeVec (liftedPsiL A U β E c)) (normalizeVec (liftedPsiR A U β E c))

/-- Imaginary-part Hadamard-test Born probability for `(W ⊗ I)` on normalized lifted TFD states. -/
noncomputable def cfgBornIm (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) (c : Cfg R) : ℝ :=
  hadamardBornIm (W ⊗ₖ (1 : Matrix n n ℂ))
    (normalizeVec (liftedPsiL A U β E c)) (normalizeVec (liftedPsiR A U β E c))

lemma tfdAlpha_le_one {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Fin R → Matrix n n ℂ}
    (hU : ∀ b, ‖U b‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1)
    {c : Cfg R} (hc : c.2.2 ∈ simplex c.1 β) :
    0 ≤ tfdAlpha A U β E c ∧ tfdAlpha A U β E c ≤ 1 := by
  have h1 := (tfd_isometry_lift hE (1 : Matrix q q ℂ)
    (tfdVec (heat A (β : ℂ)).trace.re (chainHigh A c.1 (fun j => U (c.2.1 j)) (β / 2) β c.2.2))
    (tfdVec (heat A (β : ℂ)).trace.re (chainLow A c.1 (fun j => U (c.2.1 j)) (β / 2) c.2.2)ᴴ)).2
  obtain ⟨hL, hR⟩ := tfd_split_norm_le_one hA (fun j => hU (c.2.1 j)) hβ hc
  unfold tfdAlpha liftedPsiL liftedPsiR
  rw [h1.1, h1.2]
  exact ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),
    mul_le_of_le_one_left (norm_nonneg _) hL |>.trans hR⟩

lemma cfgBorn_mem {A : Matrix n n ℂ} {U : Fin R → Matrix n n ℂ} {β : ℝ}
    {E : Matrix q n ℂ} {W : Matrix q q ℂ} (hW : Wᴴ * W = 1) (c : Cfg R) :
    cfgBornRe A U β E W c ∈ Set.Icc (0 : ℝ) 1 ∧ cfgBornIm A U β E W c ∈ Set.Icc (0 : ℝ) 1 := by
  have hWk : (W ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (W ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW, Matrix.one_mul,
      one_kronecker_one]
  have h := hadamard_test_born_prob hWk
    (norm_normalizeVec (liftedPsiL A U β E c)) (norm_normalizeVec (liftedPsiR A U β E c))
  exact ⟨h.2.1, h.2.2.2⟩

/-- Exact identity linking the Hadamard-test Born probabilities to the compressed CT-QMC
    configuration value `(Eᴴ * W * E * chain(c)).trace / Z_ref`. -/
theorem tfdAlpha_mul_hadamard_eq {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Fin R → Matrix n n ℂ) {β : ℝ} (hβ : 0 ≤ β) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1)
    {W : Matrix q q ℂ} (hW : Wᴴ * W = 1) (c : Cfg R) :
    tfdAlpha A U β E c * (2 * cfgBornRe A U β E W c - 1) =
      ((Eᴴ * W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re /
        (heat A (β : ℂ)).trace.re ∧
    tfdAlpha A U β E c * (2 * cfgBornIm A U β E W c - 1) =
      ((Eᴴ * W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.im /
        (heat A (β : ℂ)).trace.re := by
  obtain ⟨hZ, -⟩ := partition_pos hA hβ
  have hWk : (W ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (W ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW, Matrix.one_mul,
      one_kronecker_one]
  set ΦL := liftedPsiL A U β E c
  set ΦR := liftedPsiR A U β E c
  have hborn := hadamard_test_born_prob hWk (norm_normalizeVec ΦL) (norm_normalizeVec ΦR)
  have h2re : 2 * cfgBornRe A U β E W c - 1 =
      (inner ℂ (normalizeVec ΦR)
        (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (normalizeVec ΦL).ofLp))).re := by
    change 2 * hadamardBornRe (W ⊗ₖ 1) (normalizeVec ΦL) (normalizeVec ΦR) - 1 = _
    rw [hborn.1]; ring
  have h2im : 2 * cfgBornIm A U β E W c - 1 =
      (inner ℂ (normalizeVec ΦR)
        (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (normalizeVec ΦL).ofLp))).im := by
    change 2 * hadamardBornIm (W ⊗ₖ 1) (normalizeVec ΦL) (normalizeVec ΦR) - 1 = _
    rw [hborn.2.2.1]; ring
  have hscale : ((tfdAlpha A U β E c : ℝ) : ℂ) *
      inner ℂ (normalizeVec ΦR)
        (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (normalizeVec ΦL).ofLp)) =
      inner ℂ ΦR (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ΦL.ofLp)) := by
    have hL : WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ΦL.ofLp) =
        ((‖ΦL‖ : ℝ) : ℂ) •
          WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (normalizeVec ΦL).ofLp) := by
      have hΦL : ΦL.ofLp = ((‖ΦL‖ : ℝ) : ℂ) • (normalizeVec ΦL).ofLp :=
        congrArg WithLp.ofLp (smul_normalizeVec ΦL).symm
      rw [hΦL, Matrix.mulVec_smul]
      rfl
    conv_rhs => rw [← smul_normalizeVec ΦR, hL]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [tfdAlpha, Complex.ofReal_mul]
    ring
  have htr : inner ℂ ΦR (WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ΦL.ofLp)) =
      (((heat A (β : ℂ)).trace.re : ℂ)⁻¹) *
        ((Eᴴ * W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace := by
    have h1 := (tfd_isometry_lift hE W
      (tfdVec (heat A (β : ℂ)).trace.re (chainHigh A c.1 (fun j => U (c.2.1 j)) (β / 2) β c.2.2))
      (tfdVec (heat A (β : ℂ)).trace.re (chainLow A c.1 (fun j => U (c.2.1 j)) (β / 2) c.2.2)ᴴ)).1
    exact h1.trans (tfd_midpoint_split_eq hZ c.1 (fun j => U (c.2.1 j)) β c.2.2 (Eᴴ * W * E))
  have hcomb := hscale.trans htr
  have hre := congrArg Complex.re hcomb
  have him := congrArg Complex.im hcomb
  rw [Complex.re_ofReal_mul, show (((heat A (β : ℂ)).trace.re : ℂ)⁻¹) =
    ((((heat A (β : ℂ)).trace.re)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    ← div_eq_inv_mul] at hre
  rw [Complex.im_ofReal_mul, show (((heat A (β : ℂ)).trace.re : ℂ)⁻¹) =
    ((((heat A (β : ℂ)).trace.re)⁻¹ : ℝ) : ℂ) by simp, Complex.im_ofReal_mul,
    ← div_eq_inv_mul] at him
  rw [h2re, h2im]
  exact ⟨hre, him⟩

/-! ### Measurability of `tfdAlpha`, `cfgBornRe`, `cfgBornIm` -/

lemma measurable_liftedPsiL_entry (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (x : q × n) :
    Measurable fun c : Cfg R => liftedPsiL A U β E c x := by
  refine measurable_cfg fun r => measurable_from_prod_countable_right fun a => ?_
  have h : (fun τ : Fin r → ℝ => liftedPsiL A U β E ⟨r, (a, τ)⟩ x) = fun τ =>
      ∑ p : n × n, (E ⊗ₖ (1 : Matrix n n ℂ)) x p *
        (((Real.sqrt (heat A (β : ℂ)).trace.re : ℝ) : ℂ)⁻¹ *
          chainHigh A r (fun j => U (a j)) (β / 2) β τ p.1 p.2) := rfl
  rw [h]
  exact Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (measurable_const.mul (measurable_chainHigh_entry A r _ (β / 2) β p.1 p.2))

lemma measurable_liftedPsiR_entry (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (x : q × n) :
    Measurable fun c : Cfg R => liftedPsiR A U β E c x := by
  refine measurable_cfg fun r => measurable_from_prod_countable_right fun a => ?_
  have h : (fun τ : Fin r → ℝ => liftedPsiR A U β E ⟨r, (a, τ)⟩ x) = fun τ =>
      ∑ p : n × n, (E ⊗ₖ (1 : Matrix n n ℂ)) x p *
        (((Real.sqrt (heat A (β : ℂ)).trace.re : ℝ) : ℂ)⁻¹ *
          star (chainLow A r (fun j => U (a j)) (β / 2) τ p.2 p.1)) := rfl
  rw [h]
  exact Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (measurable_const.mul
      (Complex.continuous_conj.measurable.comp (measurable_chainLow_entry A r _ (β / 2) p.2 p.1)))

lemma measurable_norm_of_entries {α N : Type*} [MeasurableSpace α] [Fintype N] [DecidableEq N]
    {f : α → EuclideanSpace ℂ N} (hf : ∀ x : N, Measurable fun a => f a x) :
    Measurable fun a => ‖f a‖ := by
  have heq : (fun a => ‖f a‖) = fun a => Real.sqrt (∑ x : N, ‖f a x‖ ^ 2) := funext fun a => by
    rw [EuclideanSpace.norm_eq]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun x _ => (continuous_norm.measurable.comp (hf x)).pow_const 2)

lemma measurable_normalizeVec_entry {α N : Type*} [MeasurableSpace α] [Fintype N] [DecidableEq N]
    [Nonempty N] {f : α → EuclideanSpace ℂ N} (hf : ∀ x : N, Measurable fun a => f a x) (x : N) :
    Measurable fun a => normalizeVec (f a) x := by
  have hnorm : Measurable fun a => ‖f a‖ := measurable_norm_of_entries hf
  have heq : (fun a => normalizeVec (f a) x) = fun a =>
      if ‖f a‖ = 0 then (if x = Classical.arbitrary N then (1 : ℂ) else 0)
      else ((‖f a‖ : ℝ) : ℂ)⁻¹ * f a x := funext fun a => by
    by_cases h0 : ‖f a‖ = 0
    · simp only [normalizeVec, h0, ↓reduceIte]
    · simp only [normalizeVec, h0, ↓reduceIte]; rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const
    ((Complex.measurable_ofReal.comp hnorm).inv.mul (hf x))

lemma measurable_tfdAlpha (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) : Measurable (tfdAlpha A U β E) :=
  (measurable_norm_of_entries (measurable_liftedPsiL_entry A U β E)).mul
    (measurable_norm_of_entries (measurable_liftedPsiR_entry A U β E))

lemma measurable_cfgBornRe (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) : Measurable (cfgBornRe A U β E W) := by
  have hL := measurable_normalizeVec_entry (measurable_liftedPsiL_entry A U β E)
  have hR := measurable_normalizeVec_entry (measurable_liftedPsiR_entry A U β E)
  have heq : cfgBornRe A U β E W = fun c =>
      ∑ x : q × n, ‖(2⁻¹ : ℂ) * ((∑ y : q × n, (W ⊗ₖ (1 : Matrix n n ℂ)) x y *
        normalizeVec (liftedPsiL A U β E c) y) + normalizeVec (liftedPsiR A U β E c) x)‖ ^ 2 :=
    funext fun c => by
      unfold cfgBornRe hadamardBornRe
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hadamardReState_zero]; rfl
  rw [heq]
  exact Finset.measurable_sum _ fun x _ =>
    (continuous_norm.measurable.comp (measurable_const.mul
      ((Finset.measurable_sum _ fun y _ => measurable_const.mul (hL y)).add (hR x)))).pow_const 2

lemma measurable_cfgBornIm (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) : Measurable (cfgBornIm A U β E W) := by
  have hL := measurable_normalizeVec_entry (measurable_liftedPsiL_entry A U β E)
  have hR := measurable_normalizeVec_entry (measurable_liftedPsiR_entry A U β E)
  have heq : cfgBornIm A U β E W = fun c =>
      ∑ x : q × n, ‖(2⁻¹ : ℂ) * ((∑ y : q × n, (W ⊗ₖ (1 : Matrix n n ℂ)) x y *
        normalizeVec (liftedPsiL A U β E c) y) +
          Complex.I * normalizeVec (liftedPsiR A U β E c) x)‖ ^ 2 :=
    funext fun c => by
      unfold cfgBornIm hadamardBornIm
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hadamardImState_zero]; rfl
  rw [heq]
  exact Finset.measurable_sum _ fun x _ =>
    (continuous_norm.measurable.comp (measurable_const.mul
      ((Finset.measurable_sum _ fun y _ => measurable_const.mul (hL y)).add
        (measurable_const.mul (hR x))))).pow_const 2

/-! ### Single-shot quantum Hadamard-test CT-QMC estimator for a unitary `W_trot` -/

/-- One single-shot sample space: a CT-QMC configuration plus 5 Born-rule Hadamard-test coins. -/
abbrev ShotSample (R : ℕ) := Cfg R × (Fin 5 → ℝ)

/-- Probability law of one single-shot quantum CT-QMC draw. -/
noncomputable def oneShotLaw (β : ℝ) (v : Fin R → ℝ) (K : ℕ) : Measure (ShotSample R) :=
  (law β v K).prod fiveCoins

/-- Probability law of a sequence of independent single-shot quantum CT-QMC draws. -/
noncomputable def qShotLaw (β : ℝ) (v : Fin R → ℝ) (K : ℕ) : Measure (ℕ → ShotSample R) :=
  Measure.infinitePi fun _ => oneShotLaw β v K

/-- Single-shot real-part numerator sample (average of Born outcomes for `W` and `Wᴴ`). -/
noncomputable def qNumRe (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) (s : ShotSample R) : ℝ :=
  CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
    (2⁻¹ * ((2 * coinBit (cfgBornRe A U β E W s.1) (s.2 0) - 1) +
            (2 * coinBit (cfgBornRe A U β E Wᴴ s.1) (s.2 1) - 1)))

/-- Single-shot imaginary-part numerator sample (half-difference of Born outcomes for `W`, `Wᴴ`). -/
noncomputable def qNumIm (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) (s : ShotSample R) : ℝ :=
  CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
    (2⁻¹ * ((2 * coinBit (cfgBornIm A U β E W s.1) (s.2 2) - 1) -
            (2 * coinBit (cfgBornIm A U β E Wᴴ s.1) (s.2 3) - 1)))

/-- Single-shot denominator sample (Born outcome for `1`). -/
noncomputable def qDen (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) (s : ShotSample R) : ℝ :=
  CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
    (2 * coinBit (cfgBornRe A U β E 1 s.1) (s.2 4) - 1)

/-- The complex quantum Hadamard-test CT-QMC estimator from `M` single-shot samples. -/
noncomputable def qEstComplex (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    (β : ℝ) (E : Matrix q n ℂ) (W : Matrix q q ℂ) (M : ℕ) (ω : ℕ → ShotSample R) : ℂ :=
  let ybar := sampleMean (fun i ω => qDen A U v β E (ω i)) M ω
  let xre := sampleMean (fun i ω => qNumRe A U v β E W (ω i)) M ω
  let xim := sampleMean (fun i ω => qNumIm A U v β E W (ω i)) M ω
  if gap β v / 2 < ybar then
    ((xre / ybar : ℝ) : ℂ) + Complex.I * ((xim / ybar : ℝ) : ℂ)
  else 0

lemma measurable_sgn_cfg (v : Fin R → ℝ) :
    Measurable fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 :=
  measurable_cfg fun r => measurable_from_prod_countable_right fun a =>
    measurable_const (a := CTQMC.sgn v r a)

lemma measurable_qNumRe (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) : Measurable (qNumRe A U v β E W) := by
  have hc0 : Measurable fun s : ShotSample R => coinBit (cfgBornRe A U β E W s.1) (s.2 0) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd)
      ((measurable_cfgBornRe A U β E W).comp measurable_fst)) measurable_const measurable_const
  have hc1 : Measurable fun s : ShotSample R => coinBit (cfgBornRe A U β E Wᴴ s.1) (s.2 1) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 1).comp measurable_snd)
      ((measurable_cfgBornRe A U β E Wᴴ).comp measurable_fst)) measurable_const measurable_const
  exact (((measurable_sgn_cfg v).comp measurable_fst).mul
    ((measurable_tfdAlpha A U β E).comp measurable_fst)).mul
    (measurable_const.mul
      (((measurable_const.mul hc0).sub measurable_const).add
        ((measurable_const.mul hc1).sub measurable_const)))

lemma measurable_qNumIm (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) (W : Matrix q q ℂ) : Measurable (qNumIm A U v β E W) := by
  have hc2 : Measurable fun s : ShotSample R => coinBit (cfgBornIm A U β E W s.1) (s.2 2) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 2).comp measurable_snd)
      ((measurable_cfgBornIm A U β E W).comp measurable_fst)) measurable_const measurable_const
  have hc3 : Measurable fun s : ShotSample R => coinBit (cfgBornIm A U β E Wᴴ s.1) (s.2 3) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 3).comp measurable_snd)
      ((measurable_cfgBornIm A U β E Wᴴ).comp measurable_fst)) measurable_const measurable_const
  exact (((measurable_sgn_cfg v).comp measurable_fst).mul
    ((measurable_tfdAlpha A U β E).comp measurable_fst)).mul
    (measurable_const.mul
      (((measurable_const.mul hc2).sub measurable_const).sub
        ((measurable_const.mul hc3).sub measurable_const)))

lemma measurable_qDen (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ) (β : ℝ)
    (E : Matrix q n ℂ) : Measurable (qDen A U v β E) := by
  have hc4 : Measurable fun s : ShotSample R => coinBit (cfgBornRe A U β E 1 s.1) (s.2 4) :=
    Measurable.ite (measurableSet_le ((measurable_pi_apply 4).comp measurable_snd)
      ((measurable_cfgBornRe A U β E 1).comp measurable_fst)) measurable_const measurable_const
  exact (((measurable_sgn_cfg v).comp measurable_fst).mul
    ((measurable_tfdAlpha A U β E).comp measurable_fst)).mul
    ((measurable_const.mul hc4).sub measurable_const)

lemma integral_qNumRe {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Fin R → Matrix n n ℂ} (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ)
    {β : ℝ} (hβ : 0 < β) (K : ℕ) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1)
    {W : Matrix q q ℂ} (hW : Wᴴ * W = 1) :
    ∫ s, qNumRe A U v β E W s ∂oneShotLaw β v K =
      ((Eᴴ * rePart W * E) * expansion A (∑ b, (v b : ℂ) • U b) K β).trace.re /
        (expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re) := by
  have : IsProbabilityMeasure (law β v K) := isProbabilityMeasure_law hβ
  have : IsProbabilityMeasure (oneShotLaw β v K) := by unfold oneShotLaw; infer_instance
  have hWH : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hW
  have hfs_bound : ∀ᵐ c ∂law β v K, |CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c| ≤ 1 := by
    filter_upwards [ae_mem_simplex (β := β) (v := v) (K := K)] with c hc
    obtain ⟨h0, h1⟩ := tfdAlpha_le_one hA hU hβ.le hE hc
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 (abs_sgn_le v _ _)).trans h1
  have hfs_meas : Measurable fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c :=
    (measurable_sgn_cfg v).mul (measurable_tfdAlpha A U β E)
  have hsplit : qNumRe A U v β E W = fun s =>
      2⁻¹ * (CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornRe A U β E W s.1) (s.2 0) - 1)) +
      2⁻¹ * (CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornRe A U β E Wᴴ s.1) (s.2 1) - 1)) := funext fun s => by
    unfold qNumRe; ring
  have hi_term : ∀ (W' : Matrix q q ℂ) (k : Fin 5),
      Integrable (fun s : ShotSample R =>
        CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornRe A U β E W' s.1) (s.2 k) - 1)) (oneShotLaw β v K) := fun W' k => by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((hfs_meas.comp measurable_fst).mul
        ((measurable_const.mul (Measurable.ite (measurableSet_le
          ((measurable_pi_apply k).comp measurable_snd)
          ((measurable_cfgBornRe A U β E W').comp measurable_fst))
          measurable_const measurable_const)).sub measurable_const)).aestronglyMeasurable
    · filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        hfs_bound] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have hcb : |2 * coinBit (cfgBornRe A U β E W' s.1) (s.2 k) - 1| = 1 := by
        unfold coinBit; split_ifs <;> norm_num
      rw [hcb, mul_one]; exact hs
  rw [hsplit, integral_add ((hi_term W 0).const_mul _) ((hi_term Wᴴ 1).const_mul _),
    integral_const_mul, integral_const_mul]
  unfold oneShotLaw
  rw [integral_prod_fiveCoins_coin hfs_meas (measurable_cfgBornRe A U β E W) hfs_bound
      (fun c => (cfgBorn_mem hW c).1) 0,
    integral_prod_fiveCoins_coin hfs_meas (measurable_cfgBornRe A U β E Wᴴ) hfs_bound
      (fun c => (cfgBorn_mem hWH c).1) 1]
  have hhi : ∀ (W' : Matrix q q ℂ), W'ᴴ * W' = 1 →
      Integrable (fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c *
        (2 * cfgBornRe A U β E W' c - 1)) (law β v K) := fun W' hW' => by
    refine Integrable.of_bound (hfs_meas.mul ((measurable_const.mul
      (measurable_cfgBornRe A U β E W')).sub measurable_const)).aestronglyMeasurable 1 ?_
    filter_upwards [hfs_bound] with c hc
    obtain ⟨hp0, hp1⟩ := (cfgBorn_mem (A := A) (U := U) (β := β) (E := E) hW' c).1
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [← mul_add, ← integral_add (hhi W hW) (hhi Wᴴ hWH), ← integral_const_mul]
  have hpt : (fun c : Cfg R => 2⁻¹ *
      (CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c * (2 * cfgBornRe A U β E W c - 1) +
       CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c * (2 * cfgBornRe A U β E Wᴴ c - 1))) =
      sample A U v β (Eᴴ * rePart W * E) := funext fun c => by
    have h1 := (tfdAlpha_mul_hadamard_eq hA U hβ.le hE hW c).1
    have h2 := (tfdAlpha_mul_hadamard_eq hA U hβ.le hE hWH c).1
    simp only [mul_assoc, h1, h2]
    unfold sample
    have hre : ((Eᴴ * rePart W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re =
        2⁻¹ * (((Eᴴ * W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re +
               ((Eᴴ * Wᴴ * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re) := by
      rw [rePart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
    rw [hre]; ring
  rw [hpt, integral_sample hβ (Eᴴ * rePart W * E)]

lemma integral_qNumIm {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Fin R → Matrix n n ℂ} (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ)
    {β : ℝ} (hβ : 0 < β) (K : ℕ) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1)
    {W : Matrix q q ℂ} (hW : Wᴴ * W = 1) :
    ∫ s, qNumIm A U v β E W s ∂oneShotLaw β v K =
      ((Eᴴ * imPart W * E) * expansion A (∑ b, (v b : ℂ) • U b) K β).trace.re /
        (expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re) := by
  have : IsProbabilityMeasure (law β v K) := isProbabilityMeasure_law hβ
  have : IsProbabilityMeasure (oneShotLaw β v K) := by unfold oneShotLaw; infer_instance
  have hWH : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hW
  have hfs_bound : ∀ᵐ c ∂law β v K, |CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c| ≤ 1 := by
    filter_upwards [ae_mem_simplex (β := β) (v := v) (K := K)] with c hc
    obtain ⟨h0, h1⟩ := tfdAlpha_le_one hA hU hβ.le hE hc
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 (abs_sgn_le v _ _)).trans h1
  have hfs_meas : Measurable fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c :=
    (measurable_sgn_cfg v).mul (measurable_tfdAlpha A U β E)
  have hsplit : qNumIm A U v β E W = fun s =>
      2⁻¹ * (CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornIm A U β E W s.1) (s.2 2) - 1)) -
      2⁻¹ * (CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornIm A U β E Wᴴ s.1) (s.2 3) - 1)) := funext fun s => by
    unfold qNumIm; ring
  have hi_term : ∀ (W' : Matrix q q ℂ) (k : Fin 5),
      Integrable (fun s : ShotSample R =>
        CTQMC.sgn v s.1.1 s.1.2.1 * tfdAlpha A U β E s.1 *
          (2 * coinBit (cfgBornIm A U β E W' s.1) (s.2 k) - 1)) (oneShotLaw β v K) := fun W' k => by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((hfs_meas.comp measurable_fst).mul
        ((measurable_const.mul (Measurable.ite (measurableSet_le
          ((measurable_pi_apply k).comp measurable_snd)
          ((measurable_cfgBornIm A U β E W').comp measurable_fst))
          measurable_const measurable_const)).sub measurable_const)).aestronglyMeasurable
    · filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        hfs_bound] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      have hcb : |2 * coinBit (cfgBornIm A U β E W' s.1) (s.2 k) - 1| = 1 := by
        unfold coinBit; split_ifs <;> norm_num
      rw [hcb, mul_one]; exact hs
  rw [hsplit, integral_sub ((hi_term W 2).const_mul _) ((hi_term Wᴴ 3).const_mul _),
    integral_const_mul, integral_const_mul]
  unfold oneShotLaw
  rw [integral_prod_fiveCoins_coin hfs_meas (measurable_cfgBornIm A U β E W) hfs_bound
      (fun c => (cfgBorn_mem hW c).2) 2,
    integral_prod_fiveCoins_coin hfs_meas (measurable_cfgBornIm A U β E Wᴴ) hfs_bound
      (fun c => (cfgBorn_mem hWH c).2) 3]
  have hhi : ∀ (W' : Matrix q q ℂ), W'ᴴ * W' = 1 →
      Integrable (fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c *
        (2 * cfgBornIm A U β E W' c - 1)) (law β v K) := fun W' hW' => by
    refine Integrable.of_bound (hfs_meas.mul ((measurable_const.mul
      (measurable_cfgBornIm A U β E W')).sub measurable_const)).aestronglyMeasurable 1 ?_
    filter_upwards [hfs_bound] with c hc
    obtain ⟨hp0, hp1⟩ := (cfgBorn_mem (A := A) (U := U) (β := β) (E := E) hW' c).2
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [← mul_sub, ← integral_sub (hhi W hW) (hhi Wᴴ hWH), ← integral_const_mul]
  have hpt : (fun c : Cfg R => 2⁻¹ *
      (CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c * (2 * cfgBornIm A U β E W c - 1) -
       CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c * (2 * cfgBornIm A U β E Wᴴ c - 1))) =
      sample A U v β (Eᴴ * imPart W * E) := funext fun c => by
    have h1 := (tfdAlpha_mul_hadamard_eq hA U hβ.le hE hW c).2
    have h2 := (tfdAlpha_mul_hadamard_eq hA U hβ.le hE hWH c).2
    simp only [mul_assoc, h1, h2]
    unfold sample
    have him : ((Eᴴ * imPart W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.re =
        2⁻¹ * (((Eᴴ * W * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.im -
               ((Eᴴ * Wᴴ * E) * chain A c.1 (fun j => U (c.2.1 j)) β c.2.2).trace.im) := by
      rw [imPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [him]; ring
  rw [hpt, integral_sample hβ (Eᴴ * imPart W * E)]

lemma integral_qDen {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Fin R → Matrix n n ℂ} (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ)
    {β : ℝ} (hβ : 0 < β) (K : ℕ) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1) :
    ∫ s, qDen A U v β E s ∂oneShotLaw β v K =
      (expansion A (∑ b, (v b : ℂ) • U b) K β).trace.re /
        (expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re) := by
  have : IsProbabilityMeasure (law β v K) := isProbabilityMeasure_law hβ
  have h1u : (1 : Matrix q q ℂ)ᴴ * (1 : Matrix q q ℂ) = 1 := by simp
  have hfs_bound : ∀ᵐ c ∂law β v K, |CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c| ≤ 1 := by
    filter_upwards [ae_mem_simplex (β := β) (v := v) (K := K)] with c hc
    obtain ⟨h0, h1⟩ := tfdAlpha_le_one hA hU hβ.le hE hc
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 (abs_sgn_le v _ _)).trans h1
  have hfs_meas : Measurable fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c :=
    (measurable_sgn_cfg v).mul (measurable_tfdAlpha A U β E)
  unfold qDen oneShotLaw
  rw [integral_prod_fiveCoins_coin hfs_meas (measurable_cfgBornRe A U β E 1) hfs_bound
    (fun c => (cfgBorn_mem h1u c).1) 4]
  have hpt : (fun c : Cfg R => CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c *
      (2 * cfgBornRe A U β E 1 c - 1)) = sample A U v β 1 := funext fun c => by
    have h1 := (tfdAlpha_mul_hadamard_eq hA U hβ.le hE h1u c).1
    rw [Matrix.mul_one, hE] at h1
    rw [mul_assoc, h1]; unfold sample; ring
  rw [hpt, integral_sample hβ 1, Matrix.one_mul]

lemma abs_expansion_trace_div_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Fin R → Matrix n n ℂ} (hU : ∀ b, ‖U b‖ ≤ 1) (v : Fin R → ℝ)
    {β : ℝ} (hβ : 0 < β) (K : ℕ) (X : Matrix n n ℂ) :
    |(X * expansion A (∑ b, (v b : ℂ) • U b) K β).trace.re /
      (expPartial K (β * totalWeight v) * (heat A (β : ℂ)).trace.re)| ≤ ‖X‖ := by
  have : IsProbabilityMeasure (law β v K) := isProbabilityMeasure_law hβ
  rw [← integral_sample (A := A) (U := U) (v := v) (K := K) hβ X]
  have habs : ∀ᵐ c ∂law β v K, ‖sample A U v β X c‖ ≤ ‖X‖ := by
    filter_upwards [ae_mem_simplex (β := β) (v := v) (K := K)] with c hc
    rw [Real.norm_eq_abs]
    by_cases hX0 : ‖X‖ = 0
    · have hXz : X = 0 := norm_eq_zero.mp hX0
      simp [sample, hXz]
    · have hXp : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
      have h1 := abs_sample_le (v := v) hA hU hβ.le (X := ((‖X‖⁻¹ : ℝ) : ℂ) • X) (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hXp.le),
          inv_mul_cancel₀ hXp.ne']) hc
      have hsc : sample A U v β (((‖X‖⁻¹ : ℝ) : ℂ) • X) c = ‖X‖⁻¹ * sample A U v β X c := by
        unfold sample
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr hXp), inv_mul_le_iff₀ hXp, mul_one] at h1
      exact h1
  calc |∫ c, sample A U v β X c ∂law β v K|
      = ‖∫ c, sample A U v β X c ∂law β v K‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ c, ‖sample A U v β X c‖ ∂law β v K := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖X‖ ∂law β v K := by
        refine integral_mono_ae ?_ (integrable_const _) habs
        exact (Integrable.of_bound (measurable_sample A U v β X).aestronglyMeasurable ‖X‖ habs).norm
    _ = ‖X‖ := by rw [integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 600000 in
/-- **Core Quantum Hadamard-Test CT-QMC Theorem (with Trotter/approximation error `ε_tr`)**:
    Given `H = A + ∑ v_b U_b` on `n`, isometry `E : Matrix q n ℂ`, unitary `W_exact` and unitary
    approximation `W_trot` with `‖W_trot - W_exact‖ ≤ ε_tr`, the single-shot Born-rule
    Hadamard-test CT-QMC estimator `qEstComplex` over `M` i.i.d. configurations estimates
    `thermalAvg (A + ∑ v_b U_b) β (Eᴴ * W_exact * E)` to error `ε` with probability `≥ 1 - δ`. -/
theorem quantum_ctqmc_unitary {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {U : Fin R → Matrix n n ℂ} (hU : ∀ b, ‖U b‖ ≤ 1)
    {v : Fin R → ℝ} (hV : (∑ b, (v b : ℂ) • U b).IsHermitian)
    {β : ℝ} (hβ : 0 < β) {E : Matrix q n ℂ} (hE : Eᴴ * E = 1)
    {W_exact W_trot : Matrix q q ℂ} (hWe : W_exactᴴ * W_exact = 1) (hWt : W_trotᴴ * W_trot = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (happrox : ‖W_trot - W_exact‖ ≤ (ε / 2) * gap β v / 16)
    {K : ℕ} (hK : 4 * Real.exp 1 * (β * totalWeight v) + Real.logb 2 (16 / (ε / 2)) ≤ K)
    {M : ℕ} (hM : 512 / ((ε / 2) * gap β v) ^ 2 * Real.log (6 / δ) ≤ M) :
    1 - δ ≤ (qShotLaw β v K).real {ω |
      ‖qEstComplex A U v β E W_trot M ω -
        thermalAvg (A + ∑ b, (v b : ℂ) • U b) β (Eᴴ * W_exact * E)‖ ≤ ε} := by
  have : IsProbabilityMeasure (law β v K) := isProbabilityMeasure_law hβ
  have : IsProbabilityMeasure (oneShotLaw β v K) := by unfold oneShotLaw; infer_instance
  have : IsProbabilityMeasure (qShotLaw β v K) := by unfold qShotLaw; infer_instance
  set V := ∑ b, (v b : ℂ) • U b
  set Wtot := totalWeight v
  set C := expPartial K (β * Wtot)
  set Zr := (heat A (β : ℂ)).trace.re
  set Z := (heat (A + V) (β : ℂ)).trace.re
  set G := expansion A V K β
  have hW0 : 0 ≤ Wtot := totalWeight_nonneg v
  have hVW : ‖V‖ ≤ Wtot := norm_sum_smul_le U hU v
  have hZr : 0 < Zr := (partition_pos hA hβ.le).1
  have hZ : 0 < Z := (partition_pos (hA.add hV) hβ.le).1
  have hC : 0 < C := expPartial_pos K (mul_nonneg hβ.le hW0)
  have hCe : C ≤ Real.exp (β * Wtot) := expPartial_le_exp K (mul_nonneg hβ.le hW0)
  have hZrZ : Zr ≤ Real.exp (β * Wtot) * Z := partition_le (hA.add hV) hVW hβ.le
  set O_re : Matrix n n ℂ := Eᴴ * rePart W_exact * E
  set O_im : Matrix n n ℂ := Eᴴ * imPart W_exact * E
  set Ot_re : Matrix n n ℂ := Eᴴ * rePart W_trot * E
  set Ot_im : Matrix n n ℂ := Eᴴ * imPart W_trot * E
  have hWe_norm : ‖W_exact‖ ≤ 1 := norm_isometry_le hWe
  have hO_re_h : O_re.IsHermitian := isHermitian_conjTranspose_mul_mul E (rePart_isHermitian W_exact)
  have hO_im_h : O_im.IsHermitian := isHermitian_conjTranspose_mul_mul E (imPart_isHermitian W_exact)
  have hO_re_1 : ‖O_re‖ ≤ 1 := (norm_conj_le hE _).trans ((norm_rePart_le _).trans hWe_norm)
  have hO_im_1 : ‖O_im‖ ≤ 1 := (norm_conj_le hE _).trans ((norm_imPart_le _).trans hWe_norm)
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε21 : ε / 2 ≤ 1 := by linarith
  obtain ⟨_, T2, T3_re, T4_re⟩ := truncation hA hV hVW hβ.le hO_re_h hO_re_1 hε2 hε21
    (exp_mul_tail_le (mul_nonneg hβ.le hW0) hε2 hε21 hK)
  obtain ⟨_, _, T3_im, T4_im⟩ := truncation hA hV hVW hβ.le hO_im_h hO_im_1 hε2 hε21
    (exp_mul_tail_le (mul_nonneg hβ.le hW0) hε2 hε21 hK)
  have hd : 0 < gap β v := by unfold gap; positivity
  have hCZ : C * Zr * gap β v ≤ 15 / 16 * Z := by
    have hE' : Real.exp (β * Wtot) * Real.exp (β * Wtot) * Real.exp (-(2 * β * Wtot)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show β * Wtot + β * Wtot + -(2 * β * Wtot) = 0 by ring,
        Real.exp_zero]
    have h1 : C * Zr ≤ Real.exp (β * Wtot) * (Real.exp (β * Wtot) * Z) :=
      mul_le_mul hCe hZrZ hZr.le (Real.exp_pos _).le
    calc C * Zr * gap β v ≤ Real.exp (β * Wtot) * (Real.exp (β * Wtot) * Z) * gap β v :=
          mul_le_mul_of_nonneg_right h1 hd.le
      _ = 15 / 16 * Z * (Real.exp (β * Wtot) * Real.exp (β * Wtot) * Real.exp (-(2 * β * Wtot))) := by
          unfold gap; ring
      _ = 15 / 16 * Z := by rw [hE', mul_one]
  have hG : 0 < G.trace.re := by linarith
  have hCZr : 0 < C * Zr := mul_pos hC hZr
  set xre := (O_re * G).trace.re / (C * Zr)
  set xim := (O_im * G).trace.re / (C * Zr)
  set xtre := (Ot_re * G).trace.re / (C * Zr)
  set xtim := (Ot_im * G).trace.re / (C * Zr)
  set y := G.trace.re / (C * Zr)
  have hy : gap β v ≤ y := by
    rw [le_div_iff₀ hCZr]
    have h15 : 15 / 16 * Z ≤ G.trace.re := by
      have := (abs_le.mp T2).1
      linarith
    linarith
  have hy0 : 0 < y := hd.trans_le hy
  have hxre_y : |xre| ≤ 6 / 5 * y := by
    rw [show xre = (O_re * G).trace.re / G.trace.re * y by simp only [xre, y]; field_simp,
      abs_mul, abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_right T4_re.le hy0.le
  have hxim_y : |xim| ≤ 6 / 5 * y := by
    rw [show xim = (O_im * G).trace.re / G.trace.re * y by simp only [xim, y]; field_simp,
      abs_mul, abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_right T4_im.le hy0.le
  have hdiff_re : |xtre - xre| ≤ (ε / 2) * gap β v / 16 := by
    have heq : xtre - xre = ((Ot_re - O_re) * G).trace.re / (C * Zr) := by
      simp only [xtre, xre, ← sub_div, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
    rw [heq]
    have hn : ‖Ot_re - O_re‖ ≤ ‖W_trot - W_exact‖ := by
      have : Ot_re - O_re = Eᴴ * (rePart W_trot - rePart W_exact) * E := by
        simp only [Ot_re, O_re, Matrix.mul_sub, Matrix.sub_mul]
      rw [this]
      exact (norm_conj_le hE _).trans (norm_rePart_sub_le _ _)
    exact (abs_expansion_trace_div_le hA hU v hβ K _).trans (hn.trans happrox)
  have hdiff_im : |xtim - xim| ≤ (ε / 2) * gap β v / 16 := by
    have heq : xtim - xim = ((Ot_im - O_im) * G).trace.re / (C * Zr) := by
      simp only [xtim, xim, ← sub_div, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
    rw [heq]
    have hn : ‖Ot_im - O_im‖ ≤ ‖W_trot - W_exact‖ := by
      have : Ot_im - O_im = Eᴴ * (imPart W_trot - imPart W_exact) * E := by
        simp only [Ot_im, O_im, Matrix.mul_sub, Matrix.sub_mul]
      rw [this]
      exact (norm_conj_le hE _).trans (norm_imPart_sub_le _ _)
    exact (abs_expansion_trace_div_le hA hU v hβ K _).trans (hn.trans happrox)
  have hfs_bound : ∀ᵐ c ∂law β v K, |CTQMC.sgn v c.1 c.2.1 * tfdAlpha A U β E c| ≤ 1 := by
    filter_upwards [ae_mem_simplex (β := β) (v := v) (K := K)] with c hc
    obtain ⟨h0, h1⟩ := tfdAlpha_le_one hA hU hβ.le hE hc
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 (abs_sgn_le v _ _)).trans h1
  have hmean_re : ∫ s, qNumRe A U v β E W_trot s ∂oneShotLaw β v K = xtre :=
    integral_qNumRe hA hU v hβ K hE hWt
  have hmean_im : ∫ s, qNumIm A U v β E W_trot s ∂oneShotLaw β v K = xtim :=
    integral_qNumIm hA hU v hβ K hE hWt
  have hmean_den : ∫ s, qDen A U v β E s ∂oneShotLaw β v K = y :=
    integral_qDen hA hU v hβ K hE
  set P := qShotLaw β v K
  show 1 - δ ≤ P.real _
  have hind_coord : iIndepFun (fun i (ω : ℕ → ShotSample R) => ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => measurable_pi_apply i]
    simp only [P, qShotLaw, Measure.infinitePi_map_eval]
    exact Measure.map_id
  set th := (ε / 2) * gap β v / 8
  have hth : 0 < th := by positivity
  have hth2 : 0 < th / 2 := half_pos hth
  have hhoeff : ∀ (F : ShotSample R → ℝ) (p0 : ℝ),
      Measurable F → (∀ᵐ s ∂oneShotLaw β v K, F s ∈ Set.Icc (-1 : ℝ) 1) →
      (∫ s, F s ∂oneShotLaw β v K = p0) →
      P.real {ω | th / 2 ≤ |sampleMean (fun i ω => F (ω i)) M ω - p0|} ≤ δ / 3 := by
    intro F p0 hFm hFb hFp
    have h1 := hoeffding_pm (P := P) (X := fun i ω => F (ω i)) (p := p0)
      (hind_coord.comp (fun _ => F) fun _ => hFm)
      (fun i => hFm.comp (measurable_pi_apply i))
      (fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable
        (by rw [show P.map (fun ω : ℕ → ShotSample R => ω i) = oneShotLaw β v K from
              Measure.infinitePi_map_eval _ i]; exact hFb))
      (fun i => by
        show ∫ ω, F (ω i) ∂P = p0
        rw [← integral_map (measurable_pi_apply i).aemeasurable hFm.aestronglyMeasurable,
          show P.map (fun ω : ℕ → ShotSample R => ω i) = oneShotLaw β v K from
            Measure.infinitePi_map_eval _ i, hFp])
      M hth2.le
    have h2 : 2 * Real.exp (-(M * (th / 2) ^ 2 / 2)) ≤ δ / 3 := by
      have hlog : Real.log (6 / δ) ≤ M * (th / 2) ^ 2 / 2 := by
        have hM' : 2 / (th / 2) ^ 2 * Real.log (6 / δ) ≤ M := by
          convert hM using 2; simp only [th]; ring
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hM'
        linarith
      have hexp : Real.exp (-(M * (th / 2) ^ 2 / 2)) ≤ δ / 6 := by
        calc Real.exp (-(M * (th / 2) ^ 2 / 2)) ≤ Real.exp (-Real.log (6 / δ)) :=
              Real.exp_le_exp.mpr (neg_le_neg hlog)
          _ = δ / 6 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      linarith
    exact h1.trans h2
  have hb_re : ∀ᵐ s ∂oneShotLaw β v K, qNumRe A U v β E W_trot s ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      hfs_bound] with s hs
    apply abs_le.mp
    unfold qNumRe
    rw [abs_mul]
    have hcb0 : |2 * coinBit (cfgBornRe A U β E W_trot s.1) (s.2 0) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    have hcb1 : |2 * coinBit (cfgBornRe A U β E W_trotᴴ s.1) (s.2 1) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    have havg : |2⁻¹ * ((2 * coinBit (cfgBornRe A U β E W_trot s.1) (s.2 0) - 1) +
        (2 * coinBit (cfgBornRe A U β E W_trotᴴ s.1) (s.2 1) - 1))| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have := abs_add_le (2 * coinBit (cfgBornRe A U β E W_trot s.1) (s.2 0) - 1)
        (2 * coinBit (cfgBornRe A U β E W_trotᴴ s.1) (s.2 1) - 1)
      linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans havg
  have hb_im : ∀ᵐ s ∂oneShotLaw β v K, qNumIm A U v β E W_trot s ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      hfs_bound] with s hs
    apply abs_le.mp
    unfold qNumIm
    rw [abs_mul]
    have hcb2 : |2 * coinBit (cfgBornIm A U β E W_trot s.1) (s.2 2) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    have hcb3 : |2 * coinBit (cfgBornIm A U β E W_trotᴴ s.1) (s.2 3) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    have havg : |2⁻¹ * ((2 * coinBit (cfgBornIm A U β E W_trot s.1) (s.2 2) - 1) -
        (2 * coinBit (cfgBornIm A U β E W_trotᴴ s.1) (s.2 3) - 1))| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have := abs_sub (2 * coinBit (cfgBornIm A U β E W_trot s.1) (s.2 2) - 1)
        (2 * coinBit (cfgBornIm A U β E W_trotᴴ s.1) (s.2 3) - 1)
      linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans havg
  have hb_den : ∀ᵐ s ∂oneShotLaw β v K, qDen A U v β E s ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      hfs_bound] with s hs
    apply abs_le.mp
    unfold qDen
    rw [abs_mul]
    have hcb4 : |2 * coinBit (cfgBornRe A U β E 1 s.1) (s.2 4) - 1| = 1 := by
      unfold coinBit; split_ifs <;> norm_num
    rw [hcb4, mul_one]; exact hs
  have hp1 := hhoeff (qNumRe A U v β E W_trot) xtre (measurable_qNumRe A U v β E W_trot) hb_re hmean_re
  have hp2 := hhoeff (qNumIm A U v β E W_trot) xtim (measurable_qNumIm A U v β E W_trot) hb_im hmean_im
  have hp3 := hhoeff (qDen A U v β E) y (measurable_qDen A U v β E) hb_den hmean_den
  let t1 : Set (ℕ → ShotSample R) :=
    {ω | th / 2 ≤ |sampleMean (fun i ω => qNumRe A U v β E W_trot (ω i)) M ω - xtre|}
  let t2 : Set (ℕ → ShotSample R) :=
    {ω | th / 2 ≤ |sampleMean (fun i ω => qNumIm A U v β E W_trot (ω i)) M ω - xtim|}
  let t3 : Set (ℕ → ShotSample R) :=
    {ω | th / 2 ≤ |sampleMean (fun i ω => qDen A U v β E (ω i)) M ω - y|}
  have hp_union : P.real (t1 ∪ (t2 ∪ t3)) ≤ δ := by
    calc P.real (t1 ∪ (t2 ∪ t3))
        ≤ P.real t1 + P.real (t2 ∪ t3) := measureReal_union_le t1 (t2 ∪ t3)
      _ ≤ P.real t1 + (P.real t2 + P.real t3) := add_le_add le_rfl (measureReal_union_le t2 t3)
      _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hp1 (add_le_add hp2 hp3)
      _ = δ := by ring
  refine prob_ge_one_sub (t := t1 ∪ (t2 ∪ t3)) (fun ω => ?_) hp_union
  by_cases h1 : ω ∈ t1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ω ∈ t2
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ω ∈ t3
  · exact Or.inr (Or.inr (Or.inr h3))
  left
  simp only [t1, t2, t3, Set.mem_ofPred_eq, not_le] at h1 h2 h3
  set a_re := sampleMean (fun i ω => qNumRe A U v β E W_trot (ω i)) M ω
  set a_im := sampleMean (fun i ω => qNumIm A U v β E W_trot (ω i)) M ω
  set b := sampleMean (fun i ω => qDen A U v β E (ω i)) M ω
  have hare : |a_re - xre| ≤ th := by
    have hre1 : |xtre - xre| ≤ th / 2 := by simp only [th]; linarith [hdiff_re]
    calc |a_re - xre| = |(a_re - xtre) + (xtre - xre)| := by ring_nf
      _ ≤ |a_re - xtre| + |xtre - xre| := abs_add_le _ _
      _ ≤ th / 2 + th / 2 := add_le_add h1.le hre1
      _ = th := by ring
  have haim : |a_im - xim| ≤ th := by
    have him1 : |xtim - xim| ≤ th / 2 := by simp only [th]; linarith [hdiff_im]
    calc |a_im - xim| = |(a_im - xtim) + (xtim - xim)| := by ring_nf
      _ ≤ |a_im - xtim| + |xtim - xim| := abs_add_le _ _
      _ ≤ th / 2 + th / 2 := add_le_add h2.le him1
      _ = th := by ring
  have hby : |b - y| ≤ th := by linarith
  have hb : 7 / 8 * gap β v ≤ b := by
    have := (abs_le.mp hby).1
    have hth_le : th ≤ gap β v / 8 := by
      simp only [th]
      have := mul_le_mul_of_nonneg_right hε21 hd.le
      linarith
    linarith
  have hb0 : 0 < b := by linarith
  have hgood : gap β v / 2 < b := by linarith
  have hqeq : qEstComplex A U v β E W_trot M ω =
      ((a_re / b : ℝ) : ℂ) + Complex.I * ((a_im / b : ℝ) : ℂ) := by
    unfold qEstComplex
    dsimp only
    exact ite_eq_left hgood
  have hre_err : ‖((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re‖ ≤ ε / 2 := by
    have hr := abs_div_sub_div_le hy0 hb0 hxre_y hare hby
    have hr' : (1 + 6 / 5) * th / b ≤ 11 / 35 * (ε / 2) := by
      rw [div_le_iff₀ hb0]
      simp only [th]
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 11 / 35 * (ε / 2))]
    have hmu : xre / y = (O_re * G).trace.re / G.trace.re := by simp only [xre, y]; field_simp
    calc ‖((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re‖
        ≤ ‖((a_re / b : ℝ) : ℂ) - ((xre / y : ℝ) : ℂ)‖ +
          ‖((xre / y : ℝ) : ℂ) - thermalAvg (A + V) β O_re‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 11 / 35 * (ε / 2) + 2 * (ε / 2) / 15 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hr.trans hr') (by rw [hmu]; exact T3_re)
      _ ≤ ε / 2 := by linarith
  have him_err : ‖((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im‖ ≤ ε / 2 := by
    have hr := abs_div_sub_div_le hy0 hb0 hxim_y haim hby
    have hr' : (1 + 6 / 5) * th / b ≤ 11 / 35 * (ε / 2) := by
      rw [div_le_iff₀ hb0]
      simp only [th]
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 11 / 35 * (ε / 2))]
    have hmu : xim / y = (O_im * G).trace.re / G.trace.re := by simp only [xim, y]; field_simp
    calc ‖((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im‖
        ≤ ‖((a_im / b : ℝ) : ℂ) - ((xim / y : ℝ) : ℂ)‖ +
          ‖((xim / y : ℝ) : ℂ) - thermalAvg (A + V) β O_im‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 11 / 35 * (ε / 2) + 2 * (ε / 2) / 15 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hr.trans hr') (by rw [hmu]; exact T3_im)
      _ ≤ ε / 2 := by linarith
  have hdecomp : thermalAvg (A + V) β (Eᴴ * W_exact * E) =
      thermalAvg (A + V) β O_re + Complex.I * thermalAvg (A + V) β O_im := by
    have hW : Eᴴ * W_exact * E = O_re + Complex.I • O_im := by
      conv_lhs => rw [← rePart_add_I_imPart W_exact]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hW]
    simp [thermalAvg, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, add_div, mul_div_assoc]
  simp only [Set.mem_ofPred_eq, hqeq, hdecomp]
  have hsub : ((a_re / b : ℝ) : ℂ) + Complex.I * ((a_im / b : ℝ) : ℂ) -
      (thermalAvg (A + V) β O_re + Complex.I * thermalAvg (A + V) β O_im) =
      (((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re) +
      Complex.I * (((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im) := by ring
  rw [hsub]
  calc ‖(((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re) +
          Complex.I * (((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im)‖
      ≤ ‖((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re‖ +
        ‖Complex.I * (((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im)‖ := norm_add_le _ _
    _ = ‖((a_re / b : ℝ) : ℂ) - thermalAvg (A + V) β O_re‖ +
        ‖((a_im / b : ℝ) : ℂ) - thermalAvg (A + V) β O_im‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ε / 2 + ε / 2 := add_le_add hre_err him_err
    _ = ε := add_halves ε

lemma measurable_qEstComplex {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype q] [DecidableEq q] [Nonempty q] {R : ℕ}
    (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (v : Fin R → ℝ)
    (β : ℝ) (E : Matrix q n ℂ) (W : Matrix q q ℂ) (M : ℕ) :
    Measurable (qEstComplex A U v β E W M) := by
  have hm : ∀ (F : ShotSample R → ℝ), Measurable F →
      Measurable fun ω : ℕ → ShotSample R => sampleMean (fun i ω => F (ω i)) M ω := fun F hF => by
    unfold sampleMean
    exact (Finset.measurable_sum _ fun i _ => hF.comp (measurable_pi_apply i)).div_const _
  have hden := hm (qDen A U v β E) (measurable_qDen A U v β E)
  have hre := hm (qNumRe A U v β E W) (measurable_qNumRe A U v β E W)
  have him := hm (qNumIm A U v β E W) (measurable_qNumIm A U v β E W)
  unfold qEstComplex
  exact Measurable.ite (measurableSet_lt measurable_const hden)
    ((Complex.measurable_ofReal.comp (hre.div hden)).add
      (measurable_const.mul (Complex.measurable_ofReal.comp (him.div hden))))
    measurable_const

end LiftedHadamard

end QuantumCTQMC

end StepC2

/-! ## Step C.3: Explicit `Qubit.Gate` Trotter + Polynomial Resources + Theorem 8 BQP Containment -/

section StepC3

open ImpurityComplexity.Folds

/-! ### Explicit `Qubit.Gate` Trotter + `b`-bit `R_z` circuit error & gate count -/

section TrotterGateBounds

variable {m L : ℕ}

lemma midC_length_le (D : DiscreteModel m L) (t : ℝ) (r : ℕ) :
    (midC D t r).length ≤ 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) := by
  have hstep : (stepC D (t / r)).length ≤ 6 * (4 ^ m + 4 * m * L + L) * (m + L) := by
    unfold stepC
    rw [List.length_flatMap]
    have hmap : ∀ x ∈ (Finset.univ : Finset (QTerm m L)).toList,
        (rotC (str x) (coef D x * (t / r))).length ≤ 6 * (m + L) := fun x _ => by
      have hrot := (rotC_spec (str x) (supp_str x) (coef D x * (t / r))).2.1
      have hcard : (supp (str x)).card ≤ m + L := by
        calc (supp (str x)).card ≤ Fintype.card (Qubit.Mode m L) := Finset.card_le_univ _
          _ = m + L := by simp [Qubit.Mode]
      omega
    have hsum : ((Finset.univ : Finset (QTerm m L)).toList.map
        fun x => (rotC (str x) (coef D x * (t / r))).length).sum ≤
        (Finset.univ : Finset (QTerm m L)).toList.length * (6 * (m + L)) := by
      have := List.sum_le_length_nsmul
        ((Finset.univ : Finset (QTerm m L)).toList.map
          fun x => (rotC (str x) (coef D x * (t / r))).length) (6 * (m + L)) (by
          intro a ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact hmap x hx)
      simpa [List.length_map] using this
    have hlen : (Finset.univ : Finset (QTerm m L)).toList.length ≤ 4 ^ m + 4 * m * L + L := by
      rw [Finset.length_toList, Finset.card_univ]
      exact card_qterm
    calc ((Finset.univ : Finset (QTerm m L)).toList.map
            fun x => (rotC (str x) (coef D x * (t / r))).length).sum
        ≤ (Finset.univ : Finset (QTerm m L)).toList.length * (6 * (m + L)) := hsum
      _ ≤ (4 ^ m + 4 * m * L + L) * (6 * (m + L)) := Nat.mul_le_mul_right _ hlen
      _ = 6 * (4 ^ m + 4 * m * L + L) * (m + L) := by ring
  unfold midC
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  calc r * (stepC D (t / r)).length
      ≤ r * (6 * (4 ^ m + 4 * m * L + L) * (m + L)) := Nat.mul_le_mul_left r hstep
    _ = 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) := by ring

lemma countP_isRz_midC_le (D : DiscreteModel m L) (t : ℝ) (r : ℕ) :
    (midC D t r).countP Gate.isRz ≤ r * (4 ^ m + 4 * m * L + L) := by
  have hstep : (stepC D (t / r)).countP Gate.isRz ≤ 4 ^ m + 4 * m * L + L := by
    unfold stepC
    have hflat : ∀ xs : List (QTerm m L),
        (xs.flatMap fun x => rotC (str x) (coef D x * (t / r))).countP Gate.isRz = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.countP_append, ih,
          (rotC_spec (str x) (supp_str x) (coef D x * (t / r))).2.2.2, List.length_cons, add_comm]
    rw [hflat, Finset.length_toList, Finset.card_univ]
    exact card_qterm
  unfold midC
  have hrep : ∀ k : ℕ, (List.replicate k (stepC D (t / r))).flatten.countP Gate.isRz =
      k * (stepC D (t / r)).countP Gate.isRz := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih, Nat.succ_mul, add_comm]
  rw [hrep]
  exact Nat.mul_le_mul_left r hstep

lemma norm_qlist_sum_le' (D : DiscreteModel m L) :
    ((qlist D).map norm).sum ≤ 2 ^ m * D.lam := by
  have hpstr : ∀ a : Mode m L → Fin 4, ‖pstr a‖ ≤ 1 := fun a =>
    norm_isometry_le (by rw [pstr_herm, pstr_sq])
  unfold qlist
  rw [List.map_map, Finset.sum_map_toList]
  calc ∑ x : QTerm m L, ‖(coef D x : ℂ) • pstr (str x)‖
      ≤ ∑ x : QTerm m L, |coef D x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hpstr _)
    _ ≤ 2 ^ m * D.lam := sum_abs_coef_le D

lemma ham_isHermitian (D : DiscreteModel m L) (hH : D.Himp.IsHermitian) :
    D.Ham.IsHermitian := by
  rw [← D.sum_terms]
  exact isHermitian_list_sum (D.terms_herm hH)

lemma stepE_eq_exp_neg (H : Op m L) (t : ℝ) :
    stepE H t = NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
  unfold stepE; rw [neg_smul]

lemma stepE_conj_eq_exp {H : Op m L} (hH : H.IsHermitian) (t : ℝ) :
    (stepE H t)ᴴ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [stepE, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
  congr 1
  simp [Complex.conj_ofReal]

/-- Operator-norm error of approximating the Heisenberg product `e^{iHt} U_A e^{-iHt} U_B`
    by the `b`-bit rounded `Qubit.Gate` Trotter circuit `U_trot = circOp ((midC D t r).map (Gate.rnd b))`. -/
theorem norm_heis_trotter_rnd_le (D : DiscreteModel m L) (hH : D.Himp.IsHermitian)
    {U_A U_B : Op m L} (hUA : U_Aᴴ * U_A = 1) (hUB : U_Bᴴ * U_B = 1)
    (t : ℝ) {r b : ℕ} (hr0 : r ≠ 0) (hr : (2 : ℝ) ^ m * D.lam * |t| ≤ r) :
    let U_trot : Op m L := circOp ((midC D t r).map (Gate.rnd b))
    let W_exact : Op m L :=
      NormedSpace.exp ((Complex.I * (t : ℂ)) • D.Ham) * U_A *
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham)) * U_B
    let W_trot : Op m L := U_trotᴴ * U_A * U_trot * U_B
    ‖W_trot - W_exact‖ ≤
      4 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / r +
      (r * (4 ^ m + 4 * m * L + L) : ℝ) / (2 * (2 : ℝ) ^ b) := by
  intro U_trot W_exact W_trot
  set T : Op m L := trotter (qlist D) t r
  set E : Op m L := stepE (qlist D).sum t
  have hU_u : U_trotᴴ * U_trot = 1 := circOp_unitary _
  have hU_n : ‖U_trot‖ ≤ 1 := norm_isometry_le hU_u
  have hE_u : Eᴴ * E = 1 := stepE_unitary (isHermitian_list_sum (qlist_herm D)) t
  have hE_n : ‖E‖ ≤ 1 := norm_isometry_le hE_u
  have hA_n : ‖U_A‖ ≤ 1 := norm_isometry_le hUA
  have hB_n : ‖U_B‖ ≤ 1 := norm_isometry_le hUB
  have hWe_eq : W_exact = Eᴴ * U_A * E * U_B := by
    simp only [W_exact, ← stepE_eq_exp_neg, ← stepE_conj_eq_exp (ham_isHermitian D hH),
      phase D hH t U_A, E]
  have hTrot : ‖T - E‖ ≤ 2 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / r := by
    have hq_lam : ((qlist D).map norm).sum * |t| ≤ r :=
      (mul_le_mul_of_nonneg_right (norm_qlist_sum_le' D) (abs_nonneg t)).trans hr
    have h1 := trotter_error (qlist_herm D) t hr0 hq_lam
    refine h1.trans ?_
    have hq0 : 0 ≤ ((qlist D).map norm).sum := List.sum_nonneg (by simp)
    rw [mul_pow, mul_pow]
    gcongr
    exact norm_qlist_sum_le' D
  have hRnd : ‖U_trot - T‖ ≤ (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b) := by
    rw [norm_sub_rev]
    change ‖trotter (qlist D) t r - circOp ((midC D t r).map (Gate.rnd b))‖ ≤ _
    rw [← circOp_midC D t r]
    refine (norm_round_le b (midC D t r)).trans ?_
    have hc : ((midC D t r).countP Gate.isRz : ℝ) ≤ (r * (4 ^ m + 4 * m * L + L) : ℝ) := by
      exact_mod_cast countP_isRz_midC_le D t r
    exact div_le_div_of_nonneg_right hc (by positivity)
  have hUE : ‖U_trot - E‖ ≤ 2 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / r +
      (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b) := by
    calc ‖U_trot - E‖ = ‖(U_trot - T) + (T - E)‖ := by abel_nf
      _ ≤ ‖U_trot - T‖ + ‖T - E‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [hWe_eq]
  have hsub : W_trot - Eᴴ * U_A * E * U_B = (U_trotᴴ * U_A * U_trot - Eᴴ * U_A * E) * U_B := by
    simp only [W_trot, Matrix.sub_mul]
  rw [hsub]
  calc ‖(U_trotᴴ * U_A * U_trot - Eᴴ * U_A * E) * U_B‖
      ≤ ‖U_trotᴴ * U_A * U_trot - Eᴴ * U_A * E‖ * ‖U_B‖ := norm_mul_le _ _
    _ ≤ (2 * ‖U_trot - E‖ * ‖U_A‖) * ‖U_B‖ :=
        mul_le_mul_of_nonneg_right (norm_heis_sub_le hU_n hE_n) (norm_nonneg _)
    _ ≤ (2 * ‖U_trot - E‖ * 1) * 1 := by gcongr
    _ = 2 * ‖U_trot - E‖ := by ring
    _ ≤ 2 * (2 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / r +
          (r * (4 ^ m + 4 * m * L + L) : ℝ) / (4 * (2 : ℝ) ^ b)) := by linarith
    _ = _ := by ring

end TrotterGateBounds

/-! ### Explicit BQP algorithm parameters and polynomial bounds in `Q` -/

/-- Shared parameter bundle for uniform polynomial resource bounds of Theorem 8 BQP containment. -/
structure BQPParam where
  L : ℕ
  X : ℝ
  lam : ℝ
  t : ℝ
  δ : ℝ
  η : ℝ
  X_nonneg : 0 ≤ X
  lam_nonneg : 0 ≤ lam
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  η_pos : 0 < η
  η_le : η ≤ 1

/-- Depth weight cap `τ = log(L + 1) / 8`. -/
noncomputable def bqpTau (L : ℕ) : ℝ := Real.log ((L : ℝ) + 1) / 8

/-- Upper bound on the number of energy bands `log₂(1 + X) + 2`. -/
noncomputable def bqpBands (X : ℝ) : ℝ := Real.logb 2 (1 + X) + 2

/-- Bright subspace cutoff `Tc` (matching `JiangParams.le_Tc` at accuracy `δ / 4`). -/
noncomputable def bqpTc (m L : ℕ) (X δ : ℝ) : ℝ :=
  4 * Real.log (2 * (16 * (1 + (L : ℝ) ^ 2 * X) / δ) ^ 4) + 2 * Real.log 2 +
    128 * m * bqpBands X

/-- Lower bound on the denominator gap `g = (15 / 16) e^{-72 m log(L + 2)}`. -/
noncomputable def bqpGap (m L : ℕ) : ℝ :=
  15 / 16 * Real.exp (-(72 * m * Real.log ((L : ℝ) + 2)))

/-- CT-QMC truncation order `K = ⌈4 e (36 m log(L + 2)) + log₂(64 / δ)⌉₊`. -/
noncomputable def bqpK (m L : ℕ) (δ : ℝ) : ℕ :=
  ⌈4 * Real.exp 1 * (36 * m * Real.log ((L : ℝ) + 2)) + Real.logb 2 (64 / δ)⌉₊

/-- CT-QMC single-shot sample count `M = ⌈512 / ((δ / 4) g)² log(6 / η)⌉₊`. -/
noncomputable def bqpM (m L : ℕ) (δ η : ℝ) : ℕ :=
  ⌈512 / ((δ / 4) * bqpGap m L) ^ 2 * Real.log (6 / η)⌉₊

/-- Compressed bright-space dimension bound `d = ⌈exp(8 Tc + 3(m + 4m(bands + 1) + 1))⌉₊`. -/
noncomputable def bqpD (m L : ℕ) (X δ : ℝ) : ℕ :=
  ⌈Real.exp (8 * bqpTc m L X δ + 3 * (m + 4 * m * (bqpBands X + 1) + 1))⌉₊

/-- Trotter step count `r`. -/
noncomputable def bqpR (m L : ℕ) (lam t δ : ℝ) : ℕ :=
  max 1 (max ⌈(2 : ℝ) ^ m * lam * |t|⌉₊
    ⌈512 * ((2 : ℝ) ^ m * lam * t) ^ 2 / (δ * bqpGap m L)⌉₊)

/-- `R_z` bit precision `b`. -/
noncomputable def bqpB (m L : ℕ) (lam t δ : ℝ) : ℕ :=
  ⌈Real.logb 2 (1 + 64 * (bqpR m L lam t δ : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L))⌉₊

/-- Unified polynomial base `Q = (L + 2)(1 + X)(1 + lam)(1 + |t|)(1 / δ)(1 + log(1 / η))`. -/
noncomputable def BQPParam.Q (θ : BQPParam) : ℝ :=
  ((θ.L : ℝ) + 2) * (1 + θ.X) * (1 + θ.lam) * (1 + |θ.t|) * (1 / θ.δ) *
    (1 + Real.log (1 / θ.η))

namespace BQPParam

lemma log_η_nonneg (θ : BQPParam) : 0 ≤ Real.log (1 / θ.η) :=
  Real.log_nonneg (by rw [le_div_iff₀ θ.η_pos]; linarith [θ.η_le])

lemma two_le_Q (θ : BQPParam) : 2 ≤ θ.Q := by
  have h1 : (2 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  unfold Q
  calc (2 : ℝ) = 2 * 1 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

lemma bqpGap_pos (m L : ℕ) : 0 < bqpGap m L := by unfold bqpGap; positivity

lemma poly_L : PolyLe Q fun θ => (θ.L : ℝ) + 2 := .of_le fun θ => by
  have h1 : (0 : ℝ) ≤ θ.L + 2 := by positivity
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h1, ?_⟩
  unfold Q
  calc (θ.L : ℝ) + 2 = ((θ.L : ℝ) + 2) * 1 * 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_X : PolyLe Q fun θ => 1 + θ.X := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 0 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h2, ?_⟩
  unfold Q
  calc 1 + θ.X = 1 * (1 + θ.X) * 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_lam : PolyLe Q fun θ => 1 + θ.lam := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 0 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h3, ?_⟩
  unfold Q
  calc 1 + θ.lam = 1 * 1 * (1 + θ.lam) * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_t : PolyLe Q fun θ => 1 + |θ.t| := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 0 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h4, ?_⟩
  unfold Q
  calc 1 + |θ.t| = 1 * 1 * 1 * (1 + |θ.t|) * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_inv_δ : PolyLe Q fun θ => 1 / θ.δ := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 0 ≤ 1 / θ.δ := by have := θ.δ_pos; positivity
  have h6 : 1 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h5, ?_⟩
  unfold Q
  calc 1 / θ.δ = 1 * 1 * 1 * 1 * (1 / θ.δ) * 1 := by ring
    _ ≤ _ := by gcongr

lemma poly_η : PolyLe Q fun θ => 1 + Real.log (1 / θ.η) := .of_le fun θ => by
  have h1 : (1 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
  have h2 : 1 ≤ 1 + θ.X := by linarith [θ.X_nonneg]
  have h3 : 1 ≤ 1 + θ.lam := by linarith [θ.lam_nonneg]
  have h4 : 1 ≤ 1 + |θ.t| := by linarith [abs_nonneg θ.t]
  have h5 : 1 ≤ 1 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have h6 : 0 ≤ 1 + Real.log (1 / θ.η) := by linarith [θ.log_η_nonneg]
  refine ⟨h6, ?_⟩
  unfold Q
  calc 1 + Real.log (1 / θ.η) = 1 * 1 * 1 * 1 * 1 * (1 + Real.log (1 / θ.η)) := by ring
    _ ≤ _ := by gcongr

lemma poly_const {c : ℝ} (hc : 0 ≤ c) : PolyLe Q fun _ => c := .const two_le_Q hc

lemma poly_pow {f : BQPParam → ℝ} (hf : PolyLe Q f) (k : ℕ) : PolyLe Q fun θ => f θ ^ k := by
  induction k with
  | zero => simpa using poly_const zero_le_one
  | succ k ih => simpa only [pow_succ] using ih.mul two_le_Q hf

lemma poly_ceil {f : BQPParam → ℝ} (hf : PolyLe Q f) : PolyLe Q fun θ => (⌈f θ⌉₊ : ℝ) := by
  obtain ⟨k, hk⟩ := hf
  exact (PolyLe.add two_le_Q ⟨k, hk⟩ (poly_const zero_le_one)).mono fun θ =>
    ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hk θ).1).le⟩

lemma poly_inv_gap (m : ℕ) : PolyLe Q fun θ => 1 / bqpGap m θ.L := by
  refine ((poly_const (c := 16 / 15) (by norm_num)).mul two_le_Q
    (poly_pow poly_L (72 * m))).mono fun θ => ⟨(one_div_pos.mpr (bqpGap_pos m θ.L)).le, le_of_eq ?_⟩
  have h : ((θ.L : ℝ) + 2) ^ (72 * m) = Real.exp (72 * m * Real.log ((θ.L : ℝ) + 2)) := by
    rw [show 72 * (m : ℝ) * Real.log ((θ.L : ℝ) + 2) =
        (72 * m : ℕ) * Real.log ((θ.L : ℝ) + 2) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
  rw [h, bqpGap, Real.exp_neg]
  field_simp

lemma poly_bands (c : ℕ) : PolyLe Q fun θ => Real.exp (c * bqpBands θ.X) := by
  refine ((poly_pow poly_X (2 * c)).mul two_le_Q
    (poly_const (c := Real.exp (2 * c)) (Real.exp_pos _).le)).mono fun θ =>
      ⟨(Real.exp_pos _).le, ?_⟩
  have hX : 0 < 1 + θ.X := by linarith [θ.X_nonneg]
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : Real.logb 2 (1 + θ.X) ≤ 2 * Real.log (1 + θ.X) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + θ.X by linarith [θ.X_nonneg])]
  calc Real.exp (c * bqpBands θ.X)
      ≤ Real.exp ((2 * c : ℕ) * Real.log (1 + θ.X) + 2 * c) := by
        refine Real.exp_le_exp.mpr ?_
        unfold bqpBands; push_cast
        nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) c)]
    _ = (1 + θ.X) ^ (2 * c) * Real.exp (2 * c) := by
        rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hX]

lemma poly_D (m : ℕ) : PolyLe Q fun θ => (bqpD m θ.L θ.X θ.δ : ℝ) := by
  have h1 : PolyLe Q fun θ => 16 * (1 + (θ.L : ℝ) ^ 2 * θ.X) / θ.δ :=
    ((poly_const (c := 16) (by norm_num)).mul two_le_Q (((poly_pow poly_L 2).mul two_le_Q
      poly_X).mul two_le_Q poly_inv_δ)).mono fun θ => by
      have hL := Nat.cast_nonneg (α := ℝ) θ.L
      have hX := θ.X_nonneg
      have hδ := θ.δ_pos
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc, div_eq_mul_one_div (1 + _)]
      gcongr
      nlinarith [mul_nonneg hL hX, mul_nonneg (mul_nonneg hL hL) hX]
  have hTc : PolyLe Q fun θ => Real.exp (8 * bqpTc m θ.L θ.X θ.δ) := by
    refine (((poly_pow ((poly_const (c := 2) (by norm_num)).mul two_le_Q (poly_pow h1 4)) 32).mul
      two_le_Q (poly_const (c := 2 ^ 16) (by norm_num))).mul two_le_Q
        (poly_bands (1024 * m))).mono fun θ => ⟨(Real.exp_pos _).le, le_of_eq ?_⟩
    have hpos : 0 < 2 * (16 * (1 + (θ.L : ℝ) ^ 2 * θ.X) / θ.δ) ^ 4 := by
      have := θ.X_nonneg; have := θ.δ_pos; positivity
    rw [show 8 * bqpTc m θ.L θ.X θ.δ =
        (32 : ℕ) * Real.log (2 * (16 * (1 + (θ.L : ℝ) ^ 2 * θ.X) / θ.δ) ^ 4) +
        (16 : ℕ) * Real.log 2 + (1024 * m : ℕ) * bqpBands θ.X by unfold bqpTc; push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hpos,
      Real.exp_log (by norm_num)]
  refine poly_ceil ((hTc.mul two_le_Q ((poly_bands (12 * m)).mul two_le_Q
    (poly_const (c := Real.exp (15 * m + 3)) (Real.exp_pos _).le))).mono fun θ =>
      ⟨(Real.exp_pos _).le, le_of_eq ?_⟩)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; push_cast; ring

lemma poly_two_pow_K (m : ℕ) : PolyLe Q fun θ => (2 : ℝ) ^ bqpK m θ.L θ.δ := by
  refine (((poly_const (c := 128) (by norm_num)).mul two_le_Q poly_inv_δ).mul two_le_Q
    (poly_pow poly_L (432 * m))).mono fun θ => ⟨by positivity, ?_⟩
  have hlogL : 0 ≤ Real.log ((θ.L : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) θ.L])
  have h64 : (1 : ℝ) ≤ 64 / θ.δ := by rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_le]
  have hlog64 : 0 ≤ Real.logb 2 (64 / θ.δ) := Real.logb_nonneg (by norm_num) h64
  have hnonneg : 0 ≤ 4 * Real.exp 1 * (36 * m * Real.log ((θ.L : ℝ) + 2)) +
      Real.logb 2 (64 / θ.δ) := by positivity
  have hK : (bqpK m θ.L θ.δ : ℝ) ≤
      4 * Real.exp 1 * (36 * m * Real.log ((θ.L : ℝ) + 2)) + Real.logb 2 (64 / θ.δ) + 1 :=
    (Nat.ceil_lt_add_one hnonneg).le
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (bqpK m θ.L θ.δ : ℝ) * Real.log 2 ≤
      Real.log (128 / θ.δ) + (432 * m : ℕ) * Real.log ((θ.L : ℝ) + 2) := by
    have hlogb : Real.logb 2 (64 / θ.δ) * Real.log 2 = Real.log (64 / θ.δ) := by
      rw [Real.logb, div_mul_cancel₀ _ hl2_pos.ne']
    have hlog128 : Real.log (64 / θ.δ) + Real.log 2 = Real.log (128 / θ.δ) := by
      rw [← Real.log_mul (by have := θ.δ_pos; positivity) (by norm_num)]
      congr 1; ring
    have hcoeff : 4 * Real.exp 1 * (36 * (m : ℝ) * Real.log ((θ.L : ℝ) + 2)) * Real.log 2 ≤
        (432 * m : ℕ) * Real.log ((θ.L : ℝ) + 2) := by
      push_cast
      have hm : 0 ≤ (m : ℝ) * Real.log ((θ.L : ℝ) + 2) := by positivity
      have h1 : 4 * Real.exp 1 * 36 * Real.log 2 ≤ 432 := by nlinarith [Real.exp_pos 1]
      nlinarith
    calc (bqpK m θ.L θ.δ : ℝ) * Real.log 2
        ≤ (4 * Real.exp 1 * (36 * m * Real.log ((θ.L : ℝ) + 2)) +
            Real.logb 2 (64 / θ.δ) + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hK hl2_pos.le
      _ = 4 * Real.exp 1 * (36 * m * Real.log ((θ.L : ℝ) + 2)) * Real.log 2 +
          (Real.logb 2 (64 / θ.δ) * Real.log 2 + Real.log 2) := by ring
      _ = 4 * Real.exp 1 * (36 * m * Real.log ((θ.L : ℝ) + 2)) * Real.log 2 +
          Real.log (128 / θ.δ) := by rw [hlogb, hlog128]
      _ ≤ _ := by linarith
  calc (2 : ℝ) ^ bqpK m θ.L θ.δ
      = Real.exp ((bqpK m θ.L θ.δ : ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log (128 / θ.δ) + (432 * m : ℕ) * Real.log ((θ.L : ℝ) + 2)) :=
        Real.exp_le_exp.mpr hmul
    _ = 128 / θ.δ * ((θ.L : ℝ) + 2) ^ (432 * m) := by
        rw [Real.exp_add, Real.exp_log (by have := θ.δ_pos; positivity),
          Real.exp_natCast_mul, Real.exp_log (by positivity)]
    _ = 128 * (1 / θ.δ) * ((θ.L : ℝ) + 2) ^ (432 * m) := by ring

lemma poly_M (m : ℕ) : PolyLe Q fun θ => (bqpM m θ.L θ.δ θ.η : ℝ) := by
  have hlog : PolyLe Q fun θ => Real.log (6 / θ.η) := by
    refine ((poly_const (c := 2) (by norm_num)).mul two_le_Q poly_η).mono fun θ => ?_
    have h6 : 0 < 6 / θ.η := by have := θ.η_pos; positivity
    have hlog0 : 0 ≤ Real.log (6 / θ.η) :=
      Real.log_nonneg (by rw [le_div_iff₀ θ.η_pos]; linarith [θ.η_le])
    have hl6 : Real.log 6 ≤ 2 := by
      have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : (6 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
        nlinarith
      exact (Real.log_le_log (by norm_num) h2).trans (by rw [Real.log_exp])
    refine ⟨hlog0, ?_⟩
    rw [show 6 / θ.η = 6 * (1 / θ.η) by ring,
      Real.log_mul (by norm_num) (by have := θ.η_pos; positivity)]
    linarith [θ.log_η_nonneg]
  refine poly_ceil ((((poly_const (c := 8192) (by norm_num)).mul two_le_Q
    ((poly_pow poly_inv_δ 2).mul two_le_Q (poly_pow (poly_inv_gap m) 2))).mul two_le_Q hlog).mono
    fun θ => ?_)
  have hδ := θ.δ_pos
  have hg := bqpGap_pos m θ.L
  have hlog0 : 0 ≤ Real.log (6 / θ.η) :=
    Real.log_nonneg (by rw [le_div_iff₀ θ.η_pos]; linarith [θ.η_le])
  refine ⟨by positivity, le_of_eq ?_⟩
  field_simp; ring

lemma poly_R (m : ℕ) : PolyLe Q fun θ => (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) := by
  have h1 : PolyLe Q fun θ => (2 : ℝ) ^ m * θ.lam * |θ.t| :=
    (((poly_const (c := (2 : ℝ) ^ m) (by positivity)).mul two_le_Q poly_lam).mul two_le_Q
      poly_t).mono fun θ => ⟨mul_nonneg (mul_nonneg (by positivity) θ.lam_nonneg) (abs_nonneg _), by
      have := θ.lam_nonneg; have := abs_nonneg θ.t
      calc (2 : ℝ) ^ m * θ.lam * |θ.t| ≤ (2 : ℝ) ^ m * (1 + θ.lam) * (1 + |θ.t|) := by gcongr <;> linarith⟩
  have h2 : PolyLe Q fun θ => 512 * ((2 : ℝ) ^ m * θ.lam * θ.t) ^ 2 / (θ.δ * bqpGap m θ.L) :=
    ((((poly_const (c := 512) (by norm_num)).mul two_le_Q (poly_pow h1 2)).mul two_le_Q
      poly_inv_δ).mul two_le_Q (poly_inv_gap m)).mono fun θ => by
      have hδ := θ.δ_pos; have hg := bqpGap_pos m θ.L
      refine ⟨by positivity, le_of_eq ?_⟩
      simp only [mul_pow, sq_abs]
      field_simp
  refine ((poly_const zero_le_one).add two_le_Q ((poly_ceil h1).add two_le_Q (poly_ceil h2))).mono
    fun θ => ⟨Nat.cast_nonneg _, ?_⟩
  unfold bqpR
  push_cast
  have hmax : (max (1 : ℕ) (max ⌈(2 : ℝ) ^ m * θ.lam * |θ.t|⌉₊
      ⌈512 * ((2 : ℝ) ^ m * θ.lam * θ.t) ^ 2 / (θ.δ * bqpGap m θ.L)⌉₊) : ℝ) ≤
      1 + (⌈(2 : ℝ) ^ m * θ.lam * |θ.t|⌉₊ : ℝ) +
        (⌈512 * ((2 : ℝ) ^ m * θ.lam * θ.t) ^ 2 / (θ.δ * bqpGap m θ.L)⌉₊ : ℝ) := by
    have a0 : (0 : ℝ) ≤ (⌈(2 : ℝ) ^ m * θ.lam * |θ.t|⌉₊ : ℝ) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ (⌈512 * ((2 : ℝ) ^ m * θ.lam * θ.t) ^ 2 / (θ.δ * bqpGap m θ.L)⌉₊ : ℝ) :=
      Nat.cast_nonneg _
    push_cast
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

lemma poly_B (m : ℕ) : PolyLe Q fun θ => (bqpB m θ.L θ.lam θ.t θ.δ : ℝ) := by
  have hinner : PolyLe Q fun θ =>
      1 + 64 * (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) * (4 ^ m + 4 * m * θ.L + θ.L) /
        (θ.δ * bqpGap m θ.L) := by
    have hpolyL : PolyLe Q fun θ => ((4 : ℝ) ^ m + 4 * m * θ.L + θ.L) :=
      ((poly_const (c := (4 : ℝ) ^ m) (by positivity)).add two_le_Q
        (((poly_const (c := 4 * m + 1) (by positivity)).mul two_le_Q poly_L))).mono fun θ =>
        ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) θ.L]⟩
    refine ((poly_const zero_le_one).add two_le_Q
      ((((poly_const (c := 64) (by norm_num)).mul two_le_Q (poly_R m)).mul two_le_Q
        hpolyL).mul two_le_Q (poly_inv_δ.mul two_le_Q (poly_inv_gap m)))).mono fun θ => by
      have hδ := θ.δ_pos; have hg := bqpGap_pos m θ.L
      refine ⟨by positivity, le_of_eq ?_⟩
      field_simp
  refine poly_ceil (((poly_const (c := 2) (by norm_num)).mul two_le_Q hinner).mono fun θ => ?_)
  have hδ := θ.δ_pos; have hg := bqpGap_pos m θ.L
  set v := 1 + 64 * (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) * (4 ^ m + 4 * m * θ.L + θ.L) /
    (θ.δ * bqpGap m θ.L)
  have hv1 : 1 ≤ v := by
    have hnonneg : (0 : ℝ) ≤
        64 * (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) * (4 ^ m + 4 * m * θ.L + θ.L) / (θ.δ * bqpGap m θ.L) :=
      by positivity
    simp only [v]; linarith
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨Real.logb_nonneg (by norm_num) hv1, ?_⟩
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have hle := Real.log_le_sub_one_of_pos (show 0 < v by linarith)
  nlinarith

lemma poly_gates (m : ℕ) : PolyLe Q fun θ =>
    6 * (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) * (4 ^ m + 4 * m * θ.L + θ.L) * (m + θ.L) := by
  have h1 : PolyLe Q fun θ => ((4 : ℝ) ^ m + 4 * m * θ.L + θ.L) :=
    ((poly_const (c := (4 : ℝ) ^ m) (by positivity)).add two_le_Q
      ((poly_const (c := 4 * m + 1) (by positivity)).mul two_le_Q poly_L)).mono fun θ =>
      ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) θ.L]⟩
  have h2 : PolyLe Q fun θ => ((m : ℝ) + θ.L) :=
    ((poly_const (c := (m : ℝ)) (Nat.cast_nonneg m)).add two_le_Q poly_L).mono fun θ =>
      ⟨by positivity, by linarith [Nat.cast_nonneg (α := ℝ) θ.L]⟩
  exact (((poly_const (c := 6) (by norm_num)).mul two_le_Q (poly_R m)).mul two_le_Q h1).mul
    two_le_Q h2

/-- **All BQP containment resources are uniformly polynomial in `Q`** with an exponent `C`
    depending ONLY on the number of impurity orbitals `m`. -/
theorem poly_all_resources (m : ℕ) : ∃ C : ℕ, ∀ θ : BQPParam,
    (bqpD m θ.L θ.X θ.δ : ℝ) ≤ θ.Q ^ C ∧
    (2 : ℝ) ^ bqpK m θ.L θ.δ ≤ θ.Q ^ C ∧
    (bqpM m θ.L θ.δ θ.η : ℝ) ≤ θ.Q ^ C ∧
    (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) ≤ θ.Q ^ C ∧
    (bqpB m θ.L θ.lam θ.t θ.δ : ℝ) ≤ θ.Q ^ C ∧
    6 * (bqpR m θ.L θ.lam θ.t θ.δ : ℝ) * (4 ^ m + 4 * m * θ.L + θ.L) * (m + θ.L) ≤ θ.Q ^ C ∧
    5 * (bqpM m θ.L θ.δ θ.η : ℝ) ≤ θ.Q ^ C := by
  obtain ⟨c1, h1⟩ := poly_D m
  obtain ⟨c2, h2⟩ := poly_two_pow_K m
  obtain ⟨c3, h3⟩ := poly_M m
  obtain ⟨c4, h4⟩ := poly_R m
  obtain ⟨c5, h5⟩ := poly_B m
  obtain ⟨c6, h6⟩ := poly_gates m
  obtain ⟨c7, h7⟩ := (poly_const (c := 5) (by norm_num)).mul two_le_Q (poly_M m)
  set C := c1 + c2 + c3 + c4 + c5 + c6 + c7
  have key : ∀ (θ : BQPParam) {a : ℝ} {c : ℕ}, 0 ≤ a ∧ a ≤ θ.Q ^ c → c ≤ C → a ≤ θ.Q ^ C :=
    fun θ _ _ h hc => h.2.trans (pow_le_pow_right₀ (by linarith [θ.two_le_Q]) hc)
  exact ⟨C, fun θ => ⟨key θ (h1 θ) (by omega), key θ (h2 θ) (by omega), key θ (h3 θ) (by omega),
    key θ (h4 θ) (by omega), key θ (h5 θ) (by omega), key θ (h6 θ) (by omega),
    key θ (h7 θ) (by omega)⟩⟩

end BQPParam

/-! ### Helper lemmas for `bqp_trotter_unitary_correlator` -/

lemma bqp_hTc_le {m L : ℕ} (D : DiscreteModel m L)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ0 : 0 < δ)
    (T : DarkForm D (freq L β)) :
    let hω : 0 < freq L β := Par.freq_pos hβ
    let τ := bqpTau L
    4 * Real.log (2 / ((δ / 4) / (4 * (1 + β * ((L : ℝ) ^ 2 * E)))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hE0 hE hH hpar).κ) *
        (1 + 4 * (T.depthModel hω hE0 hE hH hpar).η (DepthModel.hcap τ) β *
          Real.exp ((T.depthModel hω hE0 hE hH hpar).η (DepthModel.hcap τ) β) /
            (Real.exp 1 * β * freq L β))) ≤ bqpTc m L (β * E) δ := by
  intro hω τ
  let θJ : Par :=
    { L := L, X := β * E, κ := 1, δ := 1, η := 1,
      X_nonneg := mul_nonneg hβ.le hE0, one_le_κ := le_rfl,
      δ_pos := zero_lt_one, δ_le := le_rfl, η_pos := zero_lt_one, η_le := le_rfl }
  have hη_le : (T.depthModel hω hE0 hE hH hpar).η (DepthModel.hcap τ) β ≤ 1 :=
    Par.eta_le_one (θ := θJ) hβ T hE0 hE hH hpar
  have hnlev : (nlev (freq L β) E : ℝ) + 1 ≤ bqpBands (β * E) :=
    Par.nlev_le (θ := θJ) hβ hE0 le_rfl
  have hη0' : 0 ≤ (T.depthModel hω hE0 hE hH hpar).η (DepthModel.hcap τ) β :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hκ := T.depthModel_kappa hω hE0 hE hH hpar
  set ηv := (T.depthModel hω hE0 hE hH hpar).η (DepthModel.hcap τ) β
  set κv := (T.depthModel hω hE0 hE hH hpar).κ
  have h1 : 2 / ((δ / 4) / (4 * (1 + β * ((L : ℝ) ^ 2 * E)))) ^ 4 =
      2 * (16 * (1 + (L : ℝ) ^ 2 * (β * E)) / δ) ^ 4 := by field_simp; ring
  have h3 : 1 + 4 * ηv * Real.exp ηv / (Real.exp 1 * β * freq L β) ≤ 2 := by
    have h4 : 4 * Real.exp 1 ≤ Real.exp 1 * β * freq L β := by
      rw [mul_assoc, show β * freq L β = 9 * Real.log ((L : ℝ) + 2) from Par.mul_freq hβ]
      have hlog2 : Real.log 2 ≤ Real.log ((L : ℝ) + 2) :=
        Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L])
      nlinarith [Real.exp_pos 1, Real.log_two_gt_d9]
    have h5 : 4 * ηv * Real.exp ηv ≤ 4 * Real.exp 1 := by
      calc 4 * ηv * Real.exp ηv ≤ 4 * 1 * Real.exp 1 := by gcongr
        _ = 4 * Real.exp 1 := by ring
    have : 4 * ηv * Real.exp ηv / (Real.exp 1 * β * freq L β) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le (by positivity) h4)]; exact h5.trans h4
    linarith
  have h0 : 0 < 1 + 4 * ηv * Real.exp ηv / (Real.exp 1 * β * freq L β) := by positivity
  rw [h1, Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
  have h4 := Real.log_le_log h0 h3
  have h6 : κv ≤ 8 * m * bqpBands (β * E) := hκ.trans (by gcongr)
  unfold bqpTc
  linarith

lemma submatrix_add_smul {a b : Type*} (X Y : Matrix a a ℂ) (c : ℂ) (f : b → a) :
    (X + c • Y).submatrix f f = X.submatrix f f + c • Y.submatrix f f := by
  ext i j; rfl

lemma thermalAvg_add_I_smul {q' : Type*} [Fintype q'] [DecidableEq q']
    (H' A' B' : Matrix q' q' ℂ) (β : ℝ) :
    thermalAvg H' β (A' + Complex.I • B') =
      thermalAvg H' β A' + Complex.I * thermalAvg H' β B' := by
  simp [thermalAvg, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, add_div, mul_div_assoc]

lemma bqp_card_cut_le {m L : ℕ} (D : DiscreteModel m L)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (T : DarkForm D (freq L β)) :
    let hω : 0 < freq L β := Par.freq_pos hβ
    let τ := bqpTau L
    let Tc := bqpTc m L (β * E) δ
    Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc) ∧
    Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) ≤ bqpD m L (β * E) δ := by
  intro hω τ Tc
  let θJ : Par :=
    { L := L, X := β * E, κ := 1, δ := 1, η := 1,
      X_nonneg := mul_nonneg hβ.le hE0, one_le_κ := le_rfl,
      δ_pos := zero_lt_one, δ_le := le_rfl, η_pos := zero_lt_one, η_le := le_rfl }
  have hτ0 : 0 ≤ τ := θJ.τ_nonneg
  have hcard_exp : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1 :=
    Par.card_mul_exp_le (θ := θJ) T
  have hnlev : (nlev (freq L β) E : ℝ) + 1 ≤ bqpBands (β * E) :=
    Par.nlev_le (θ := θJ) hβ hE0 le_rfl
  have hTc := bqp_hTc_le D hH hpar hE0 hE hβ hδ0 T
  obtain ⟨hcard_cut, hne⟩ :=
    T.card_cut_darkForm_le hω hE0 hE hH hpar hβ hτ0 (by positivity : (0 : ℝ) < δ / 4)
      (by linarith) (Θ := (L : ℝ) ^ 2 * E)
      (by have := Par.card_res_le (θ := θJ) T; gcongr)
      hTc hcard_exp
  refine ⟨hne, ?_⟩
  have hD : (Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) : ℝ) ≤ bqpD m L (β * E) δ := by
    refine hcard_cut.trans (le_trans (Real.exp_le_exp.mpr ?_) (Nat.le_ceil _))
    have h4 := mul_le_mul_of_nonneg_left hnlev (show (0 : ℝ) ≤ 12 * m by positivity)
    linarith
  exact_mod_cast hD

lemma bqp_compression_err {m L : ℕ} (D : DiscreteModel m L)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (T : DarkForm D (freq L β)) (W : Op m L) (hW : Wᴴ * W = 1) :
    let hω : 0 < freq L β := Par.freq_pos hβ
    let S := T.split hω hE0 hE hH hpar
    let τ := bqpTau L
    let Tc := bqpTc m L (β * E) δ
    ‖thermalAvg (S.Hc τ Tc) β
        ((fullIso T hω hE0 hE hH hpar τ Tc)ᴴ * W * fullIso T hω hE0 hE hH hpar τ Tc) -
      thermalAvg D.Ham β W‖ ≤ δ / 2 := by
  intro hω S τ Tc
  let θJ : Par :=
    { L := L, X := β * E, κ := 1, δ := 1, η := 1,
      X_nonneg := mul_nonneg hβ.le hE0, one_le_κ := le_rfl,
      δ_pos := zero_lt_one, δ_le := le_rfl, η_pos := zero_lt_one, η_le := le_rfl }
  have hτ0 : 0 ≤ τ := θJ.τ_nonneg
  have hcard_exp : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1 :=
    Par.card_mul_exp_le (θ := θJ) T
  have hTc := bqp_hTc_le D hH hpar hE0 hE hβ hδ0 T
  obtain ⟨-, -, -, hcomp⟩ := S.split_compression
    (χ := (Fintype.card T.K.Res : ℝ) + S.Φ.c + 1) hβ hτ0 (by positivity : (0 : ℝ) < δ / 4)
    (by linarith) (Θ := (L : ℝ) ^ 2 * E)
    (by have := Par.card_res_le (θ := θJ) T; gcongr; exact le_rfl)
    hTc hcard_exp (by have := Nat.cast_nonneg (α := ℝ) S.Φ.c; linarith)
    (by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = 1))
      have h : ((Finset.univ.filter (S.M.depth · = 1)).card : ℝ) ≤ Fintype.card T.K.Res := by
        exact_mod_cast this
      linarith)
    (fun d => by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = d))
      have h : ((Finset.univ.filter (S.M.depth · = d)).card : ℝ) ≤ Fintype.card T.K.Res := by
        exact_mod_cast this
      have := Nat.cast_nonneg (α := ℝ) S.Φ.c
      linarith)
  have hconj : thermalAvg D.Ham β W = thermalAvg S.H β (T.Ufᴴ * W * T.Uf) := by
    rw [T.split_H hω hE0 hE hH hpar, thermalAvg_conj T.Uf_left T.Uf_right]
  rw [hconj, fullIso_conj]
  set X_re := T.Ufᴴ * rePart W * T.Uf
  set X_im := T.Ufᴴ * imPart W * T.Uf
  have hW_norm : ‖W‖ ≤ 1 := norm_isometry_le hW
  have hX_re_norm : ‖X_re‖ ≤ 1 :=
    (norm_conj_le T.Uf_left _).trans ((norm_rePart_le _).trans hW_norm)
  have hX_im_norm : ‖X_im‖ ≤ 1 :=
    (norm_conj_le T.Uf_left _).trans ((norm_imPart_le _).trans hW_norm)
  have hX_sum : T.Ufᴴ * W * T.Uf = X_re + Complex.I • X_im := by
    conv_lhs => rw [← rePart_add_I_imPart W]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hX_sum, submatrix_add_smul, thermalAvg_add_I_smul, thermalAvg_add_I_smul]
  set a1 := thermalAvg (S.Hc τ Tc) β (X_re.submatrix (S.inc τ Tc) (S.inc τ Tc))
  set a2 := thermalAvg (S.Hc τ Tc) β (X_im.submatrix (S.inc τ Tc) (S.inc τ Tc))
  set b1 := thermalAvg S.H β X_re
  set b2 := thermalAvg S.H β X_im
  have hre_c : ‖a1 - b1‖ ≤ δ / 4 := by
    rw [norm_sub_rev]
    exact (hcomp X_re).trans (mul_le_of_le_one_right (by positivity) hX_re_norm)
  have him_c : ‖a2 - b2‖ ≤ δ / 4 := by
    rw [norm_sub_rev]
    exact (hcomp X_im).trans (mul_le_of_le_one_right (by positivity) hX_im_norm)
  have hdiff : a1 + Complex.I * a2 - (b1 + Complex.I * b2) =
      (a1 - b1) + Complex.I * (a2 - b2) := by ring
  rw [hdiff]
  calc ‖(a1 - b1) + Complex.I * (a2 - b2)‖
      ≤ ‖a1 - b1‖ + ‖Complex.I * (a2 - b2)‖ := norm_add_le _ _
    _ = ‖a1 - b1‖ + ‖a2 - b2‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ δ / 4 + δ / 4 := add_le_add hre_c him_c
    _ = δ / 2 := by ring

lemma bqp_trotter_approx_le {m L : ℕ} (D : DiscreteModel m L) (hH : D.Himp.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (T : DarkForm D (freq L β))
    {U_A U_B : Op m L} (hUA : U_Aᴴ * U_A = 1) (hUB : U_Bᴴ * U_B = 1) :
    let r := bqpR m L D.lam t δ
    let b := bqpB m L D.lam t δ
    let U_trot : Op m L := circOp ((midC D t r).map (Gate.rnd b))
    let W_exact : Op m L :=
      NormedSpace.exp ((Complex.I * (t : ℂ)) • D.Ham) * U_A *
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham)) * U_B
    let W_trot : Op m L := U_trotᴴ * U_A * U_trot * U_B
    ‖W_trot - W_exact‖ ≤ ((δ / 2) / 2) * gap β T.vw / 16 := by
  intro r b U_trot W_exact W_trot
  let θJ : Par :=
    { L := L
      X := 0
      κ := 1
      δ := 1
      η := 1
      X_nonneg := le_rfl
      one_le_κ := le_rfl
      δ_pos := zero_lt_one
      δ_le := le_rfl
      η_pos := zero_lt_one
      η_le := le_rfl }
  have hgap : bqpGap m L ≤ gap β T.vw := Par.g_le_gap (θ := θJ) hβ T
  have hr0 : r ≠ 0 := by
    have : 1 ≤ bqpR m L D.lam t δ := le_max_left _ _
    change bqpR m L D.lam t δ ≠ 0; omega
  have hr_lam : (2 : ℝ) ^ m * D.lam * |t| ≤ r := by
    have h1 : ⌈(2 : ℝ) ^ m * D.lam * |t|⌉₊ ≤ bqpR m L D.lam t δ :=
      (le_max_left _ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hr_trot : 512 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / (δ * bqpGap m L) ≤ r := by
    have h1 : ⌈512 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / (δ * bqpGap m L)⌉₊ ≤ bqpR m L D.lam t δ :=
      (le_max_right _ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have h1 := norm_heis_trotter_rnd_le D hH hUA hUB t (b := b) hr0 hr_lam
  have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hgpos : 0 < bqpGap m L := BQPParam.bqpGap_pos m L
  have ht1 : 4 * ((2 : ℝ) ^ m * D.lam * t) ^ 2 / r ≤ δ * bqpGap m L / 128 := by
    rw [div_le_iff₀ hrpos]
    have hmul := (div_le_iff₀ (mul_pos hδ0 hgpos)).mp hr_trot
    linarith
  have hb_pow : 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L) ≤ (2 : ℝ) ^ b := by
    have hpos : 0 < 1 + 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L) := by
      positivity
    have hle := Nat.le_ceil
      (Real.logb 2 (1 + 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L)))
    calc 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L)
        ≤ 1 + 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L) := by linarith
      _ = (2 : ℝ) ^ Real.logb 2
            (1 + 64 * (r : ℝ) * (4 ^ m + 4 * m * L + L) / (δ * bqpGap m L)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
  have ht2 : (r * (4 ^ m + 4 * m * L + L) : ℝ) / (2 * (2 : ℝ) ^ b) ≤ δ * bqpGap m L / 128 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (mul_pos hδ0 hgpos)).mp hb_pow
    linarith
  have hgap_le : δ * bqpGap m L / 64 ≤ ((δ / 2) / 2) * gap β T.vw / 16 := by
    have : δ * bqpGap m L / 64 = ((δ / 2) / 2) * bqpGap m L / 16 := by ring
    rw [this]; gcongr
  linarith

/-! ### Self-contained BQP unitary correlator theorem on any `DiscreteModel m L` -/

/-- **Unitary Correlator BQP Containment (`bqp_trotter_unitary_correlator`)**:
    For ANY `D : DiscreteModel m L` with Hermitian parity-even `D.Himp`, bath bound `|ε p| ≤ E`,
    `β > 0`, `t : ℝ`, `δ ∈ (0, 1]`, `η ∈ (0, 1]`, dark form `T : DarkForm D (freq L β)`, and
    ANY unitary operators `U_A, U_B : Op m L`, using the explicit `b`-bit rounded `Qubit.Gate`
    Trotter circuit `trotCirc = (midC D t r).map (Gate.rnd b)`, the single-shot Born-rule
    Hadamard-test CT-QMC estimator estimates `correlator D.Ham β U_A U_B t` to error `δ` with
    probability `≥ 1 - η`, with explicit bright dimension `≤ bqpD`, order `K = bqpK`, samples
    `M = bqpM`, Trotter steps `r = bqpR`, bit precision `b = bqpB`, and gate count
    `trotCirc.length ≤ 6 r (4^m + 4mL + L)(m + L)`. -/
theorem bqp_trotter_unitary_correlator {m L : ℕ} (D : DiscreteModel m L)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
    {β : ℝ} (hβ : 0 < β) (t : ℝ)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (T : DarkForm D (freq L β))
    {U_A U_B : Op m L} (hUA : U_Aᴴ * U_A = 1) (hUB : U_Bᴴ * U_B = 1) :
    let ω := freq L β
    have hω : 0 < ω := Par.freq_pos hβ
    let τ := bqpTau L
    let Tc := bqpTc m L (β * E) δ
    let K := bqpK m L δ
    let M := bqpM m L δ η
    let r := bqpR m L D.lam t δ
    let b := bqpB m L D.lam t δ
    let trotCirc : List (Gate m L) := (midC D t r).map (Gate.rnd b)
    let U_trot : Op m L := circOp trotCirc
    let W_trot : Op m L := U_trotᴴ * U_A * U_trot * U_B
    ∃ (hne : Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc)),
      haveI : Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc) := hne
      Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) ≤ bqpD m L (β * E) δ ∧
      trotCirc.length ≤ 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) ∧
      1 - η ≤ (qShotLaw β T.vw K).real {ω_s |
        ‖qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
            (fun j => (T.vB j ⊗ₖ T.vD j).submatrix
              ((T.split hω hE0 hE hH hpar).inc τ Tc)
              ((T.split hω hE0 hE hH hpar).inc τ Tc))
            T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) W_trot M ω_s -
          correlator D.Ham β U_A U_B t‖ ≤ δ} := by
  intro ω hω τ Tc K M r b trotCirc U_trot W_trot
  obtain ⟨hne, hcard_cut⟩ := bqp_card_cut_le D hH hpar hE0 hE hβ hδ0 hδ1 T
  refine ⟨hne, hcard_cut, by rw [List.length_map]; exact midC_length_le D t r, ?_⟩
  let S := T.split hω hE0 hE hH hpar
  obtain ⟨hV, hU, -, -⟩ := T.vres_split hω
  let Ucomp : Fin (T.a * 2) →
      Matrix (S.Cut τ Tc × Finset (Fin (L - T.a))) (S.Cut τ Tc × Finset (Fin (L - T.a))) ℂ :=
    fun j => (T.vB j ⊗ₖ T.vD j).submatrix (S.inc τ Tc) (S.inc τ Tc)
  have hUcomp : ∀ j, ‖Ucomp j‖ ≤ 1 := fun j =>
    (norm_submatrix_le _ (S.inc_injective τ Tc)).trans (hU j)
  have hsum : S.Aref τ Tc + ∑ j, (T.vw j : ℂ) • Ucomp j = S.Hc τ Tc := by
    rw [Split.Hc_eq, Split.Aref]
    congr 1
    change ∑ j, (T.vw j : ℂ) • Ucomp j = T.Vres.submatrix (S.inc τ Tc) (S.inc τ Tc)
    rw [hV]; ext z w; simp [Ucomp, Matrix.sum_apply]
  have hVh : (∑ j, (T.vw j : ℂ) • Ucomp j).IsHermitian := by
    have : ∑ j, (T.vw j : ℂ) • Ucomp j = S.Vr.submatrix (S.inc τ Tc) (S.inc τ Tc) := by
      change ∑ j, (T.vw j : ℂ) • Ucomp j = T.Vres.submatrix (S.inc τ Tc) (S.inc τ Tc)
      rw [hV]; ext z w; simp [Ucomp, Matrix.sum_apply]
    rw [this]; exact S.Vr_herm.submatrix (S.inc τ Tc)
  have hunit4 : ∀ {U A B : Op m L}, Uᴴ * U = 1 → Aᴴ * A = 1 → Bᴴ * B = 1 →
      (Uᴴ * A * U * B)ᴴ * (Uᴴ * A * U * B) = 1 := fun {U A B} hU' hA' hB' => by
    have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A, hA', Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, hB']
  let W_exact : Op m L :=
    NormedSpace.exp ((Complex.I * (t : ℂ)) • D.Ham) * U_A *
      NormedSpace.exp (-((Complex.I * (t : ℂ)) • D.Ham)) * U_B
  have hWe_u : W_exactᴴ * W_exact = 1 := by
    have hWe_rw : W_exact = (stepE D.Ham t)ᴴ * U_A * stepE D.Ham t * U_B := by
      simp only [W_exact, ← stepE_eq_exp_neg, ← stepE_conj_eq_exp (ham_isHermitian D hH)]
    rw [hWe_rw]
    exact hunit4 (stepE_unitary (ham_isHermitian D hH) t) hUA hUB
  have hWt_u : W_trotᴴ * W_trot = 1 := hunit4 (circOp_unitary _) hUA hUB
  let θJ : Par :=
    { L := L, X := 0, κ := 1, δ := 1, η := 1,
      X_nonneg := le_rfl, one_le_κ := le_rfl,
      δ_pos := zero_lt_one, δ_le := le_rfl, η_pos := zero_lt_one, η_le := le_rfl }
  have hwt : β * totalWeight T.vw ≤ 36 * m * Real.log ((L : ℝ) + 2) :=
    Par.weight_le (θ := θJ) hβ T
  have hgap : bqpGap m L ≤ gap β T.vw := Par.g_le_gap (θ := θJ) hβ T
  have hK_le : 4 * Real.exp 1 * (β * totalWeight T.vw) + Real.logb 2 (16 / ((δ / 2) / 2)) ≤ K := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show 16 / ((δ / 2) / 2) = 64 / δ by ring]
    have := mul_le_mul_of_nonneg_left hwt (show 0 ≤ 4 * Real.exp 1 by positivity)
    linarith
  have hM_le : 512 / (((δ / 2) / 2) * gap β T.vw) ^ 2 * Real.log (6 / η) ≤ M := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hlog0 : 0 ≤ Real.log (6 / η) :=
      Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
    have hg0 : 0 < bqpGap m L := BQPParam.bqpGap_pos m L
    have h1 : (δ / 4) * bqpGap m L ≤ ((δ / 2) / 2) * gap β T.vw := by
      rw [show (δ / 2) / 2 = δ / 4 by ring]; gcongr
    gcongr
  have happrox := bqp_trotter_approx_le D hH hβ t hδ0 T hUA hUB
  have hq := quantum_ctqmc_unitary (S.Aref_herm τ Tc) hUcomp hVh hβ
    (fullIso_left T hω hE0 hE hH hpar τ Tc) hWe_u hWt_u (half_pos hδ0) (by linarith) hη0
    happrox hK_le hM_le
  have hcomp_err : ‖thermalAvg (S.Hc τ Tc) β
        ((fullIso T hω hE0 hE hH hpar τ Tc)ᴴ * W_exact * fullIso T hω hE0 hE hH hpar τ Tc) -
      correlator D.Ham β U_A U_B t‖ ≤ δ / 2 :=
    bqp_compression_err D hH hpar hE0 hE hβ hδ0 hδ1 T W_exact hWe_u
  have : IsProbabilityMeasure (law β T.vw K) := isProbabilityMeasure_law hβ
  have : IsProbabilityMeasure (oneShotLaw β T.vw K) := by unfold oneShotLaw; infer_instance
  have : IsProbabilityMeasure (qShotLaw β T.vw K) := by unfold qShotLaw; infer_instance
  refine hq.trans (measureReal_mono fun ω_s hω_s => ?_)
  simp only [Set.mem_ofPred_eq] at hω_s ⊢
  rw [hsum] at hω_s
  calc ‖qEstComplex (S.Aref τ Tc) Ucomp T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) W_trot M ω_s -
          correlator D.Ham β U_A U_B t‖
      ≤ ‖qEstComplex (S.Aref τ Tc) Ucomp T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) W_trot M ω_s -
          thermalAvg (S.Hc τ Tc) β
            ((fullIso T hω hE0 hE hH hpar τ Tc)ᴴ * W_exact * fullIso T hω hE0 hE hH hpar τ Tc)‖ +
        ‖thermalAvg (S.Hc τ Tc) β
            ((fullIso T hω hE0 hE hH hpar τ Tc)ᴴ * W_exact * fullIso T hω hE0 hE hH hpar τ Tc) -
          correlator D.Ham β U_A U_B t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hω_s hcomp_err
    _ = δ := add_halves δ

/-! ### Finite linear combination of unitary correlators on a product probability space -/

theorem bqp_lincomb_unitary_correlators {m L : ℕ} (D : DiscreteModel m L)
    (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
    {β : ℝ} (hβ : 0 < β) (t : ℝ)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (coeff : ι → ℂ) (U_A U_B : ι → Op m L)
    (hUA : ∀ j, (U_A j)ᴴ * U_A j = 1) (hUB : ∀ j, (U_B j)ᴴ * U_B j = 1)
    {W_tot : ℝ} (hW1 : 1 ≤ W_tot) (hWsum : ∑ j : ι, ‖coeff j‖ ≤ W_tot) :
    let δ_e := δ / W_tot
    let η_e := η / (Fintype.card ι : ℝ)
    let ω := freq L β
    have hω : 0 < ω := Par.freq_pos hβ
    let τ := bqpTau L
    let Tc := bqpTc m L (β * E) δ_e
    let M := bqpM m L δ_e η_e
    let r := bqpR m L D.lam t δ_e
    let b := bqpB m L D.lam t δ_e
    let trotCirc : List (Gate m L) := (midC D t r).map (Gate.rnd b)
    let U_trot : Op m L := circOp trotCirc
    ∃ (T : DarkForm D ω)
      (hne : Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc))
      (P : Measure (ι → ℕ → ShotSample (T.a * 2))),
      IsProbabilityMeasure P ∧
      Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) ≤ bqpD m L (β * E) δ_e ∧
      trotCirc.length ≤ 6 * r * (4 ^ m + 4 * m * L + L) * (m + L) ∧
      haveI : Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc) := hne
      let est : (ι → ℕ → ShotSample (T.a * 2)) → ℂ := fun ω_all =>
        ∑ j : ι, coeff j *
          qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
            (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
              ((T.split hω hE0 hE hH hpar).inc τ Tc)
              ((T.split hω hE0 hE hH hpar).inc τ Tc))
            T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) (U_trotᴴ * U_A j * U_trot * U_B j) M
            (ω_all j)
      1 - η ≤ P.real {ω_all |
        ‖est ω_all - ∑ j : ι, coeff j * correlator D.Ham β (U_A j) (U_B j) t‖ ≤ δ} := by
  intro δ_e η_e ω hω τ Tc M r b trotCirc U_trot
  let K := bqpK m L δ_e
  have hWpos : 0 < W_tot := lt_of_lt_of_le zero_lt_one hW1
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hδe0 : 0 < δ_e := div_pos hδ0 hWpos
  have hδe1 : δ_e ≤ 1 := (div_le_one hWpos).mpr (hδ1.trans hW1)
  have hηe0 : 0 < η_e := div_pos hη0 hcard_pos
  have hηe1 : η_e ≤ 1 := (div_le_one hcard_pos).mpr (hη1.trans hcard_ge1)
  -- Construct ONE shared dark form `T` and run `bqp_trotter_unitary_correlator` for every `j : ι`
  obtain ⟨K0⟩ := exists_krylovForm D ω
  obtain ⟨T, -⟩ := exists_darkForm K0
  have : IsProbabilityMeasure (law β T.vw K) := isProbabilityMeasure_law hβ
  have : IsProbabilityMeasure (oneShotLaw β T.vw K) := by unfold oneShotLaw; infer_instance
  have : IsProbabilityMeasure (qShotLaw β T.vw K) := by unfold qShotLaw; infer_instance
  let P : Measure (ι → ℕ → ShotSample (T.a * 2)) := Measure.pi fun _ : ι => qShotLaw β T.vw K
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  let j0 : ι := Classical.arbitrary ι
  obtain ⟨hne, hcard_cut, hlen_circ, _⟩ :=
    bqp_trotter_unitary_correlator D hH hpar hE0 hE hβ t hδe0 hδe1 hηe0 hηe1 T (hUA j0) (hUB j0)
  have : Nonempty ((T.split hω hE0 hE hH hpar).Cut τ Tc) := hne
  refine ⟨T, hne, P, hP, hcard_cut, hlen_circ, ?_⟩
  let est : (ι → ℕ → ShotSample (T.a * 2)) → ℂ := fun ω_all =>
    ∑ j : ι, coeff j *
      qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
        (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
          ((T.split hω hE0 hE hH hpar).inc τ Tc)
          ((T.split hω hE0 hE hH hpar).inc τ Tc))
        T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) (U_trotᴴ * U_A j * U_trot * U_B j) M
        (ω_all j)
  let G : ι → Set (ℕ → ShotSample (T.a * 2)) := fun j =>
    {ω_s | ‖qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
      (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
        ((T.split hω hE0 hE hH hpar).inc τ Tc)
        ((T.split hω hE0 hE hH hpar).inc τ Tc))
      T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) (U_trotᴴ * U_A j * U_trot * U_B j) M ω_s -
      correlator D.Ham β (U_A j) (U_B j) t‖ ≤ δ_e}
  let B : ι → Set (ι → ℕ → ShotSample (T.a * 2)) := fun j =>
    (fun ω_all : ι → ℕ → ShotSample (T.a * 2) => ω_all j) ⁻¹' (G j)ᶜ
  have hG_meas : ∀ j : ι, MeasurableSet (G j) := fun j =>
    measurableSet_le
      ((measurable_qEstComplex _ _ _ _ _ _ _).sub measurable_const).norm
      measurable_const
  have hB_le : ∀ j : ι, P.real (B j) ≤ η_e := fun j => by
    obtain ⟨_, _, _, hj⟩ :=
      bqp_trotter_unitary_correlator D hH hpar hE0 hE hβ t hδe0 hδe1 hηe0 hηe1 T (hUA j) (hUB j)
    have hmp : MeasurePreserving (fun ω_all : ι → ℕ → ShotSample (T.a * 2) => ω_all j)
        P (qShotLaw β T.vw K) :=
      MeasureTheory.measurePreserving_eval (fun _ : ι => qShotLaw β T.vw K) j
    have hpre : P.real (B j) = (qShotLaw β T.vw K).real (G j)ᶜ := by
      simp only [measureReal_def, B]
      rw [hmp.measure_preimage (hG_meas j).compl.nullMeasurableSet]
    rw [hpre, probReal_compl_eq_one_sub (hG_meas j)]
    linarith
  have hunion : P.real (⋃ j ∈ (Finset.univ : Finset ι), B j) ≤ η := by
    calc P.real (⋃ j ∈ (Finset.univ : Finset ι), B j)
        ≤ ∑ j ∈ (Finset.univ : Finset ι), P.real (B j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset ι), η_e := Finset.sum_le_sum fun j _ => hB_le j
      _ = (Fintype.card ι : ℝ) * (η / (Fintype.card ι : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = η := mul_div_cancel₀ η hcard_pos.ne'
  refine prob_ge_one_sub (t := ⋃ j ∈ (Finset.univ : Finset ι), B j) (fun ω_all => ?_) hunion
  by_cases hall : ∀ j : ι, ω_all j ∈ G j
  · left
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.sum_sub_distrib]
    have hfact : ∀ j : ι,
        coeff j * qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
          (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
            ((T.split hω hE0 hE hH hpar).inc τ Tc)
            ((T.split hω hE0 hE hH hpar).inc τ Tc))
          T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) (U_trotᴴ * U_A j * U_trot * U_B j) M
          (ω_all j) -
        coeff j * correlator D.Ham β (U_A j) (U_B j) t =
        coeff j * (qEstComplex ((T.split hω hE0 hE hH hpar).Aref τ Tc)
          (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
            ((T.split hω hE0 hE hH hpar).inc τ Tc)
            ((T.split hω hE0 hE hH hpar).inc τ Tc))
          T.vw β (fullIso T hω hE0 hE hH hpar τ Tc) (U_trotᴴ * U_A j * U_trot * U_B j) M
          (ω_all j) -
          correlator D.Ham β (U_A j) (U_B j) t) := fun j => by ring
    simp_rw [hfact]
    calc ‖∑ j : ι, coeff j * _‖
        ≤ ∑ j : ι, ‖coeff j * _‖ := norm_sum_le _ _
      _ = ∑ j : ι, ‖coeff j‖ * ‖_‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j : ι, ‖coeff j‖ * δ_e :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hall j) (norm_nonneg _)
      _ = (∑ j : ι, ‖coeff j‖) * δ_e := (Finset.sum_mul _ _ _).symm
      _ ≤ W_tot * (δ / W_tot) := mul_le_mul_of_nonneg_right hWsum hδe0.le
      _ = δ := mul_div_cancel₀ δ hWpos.ne'
  · right
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact Set.mem_biUnion (Finset.mem_univ j) hj

/-! ### Main Theorem 8 BQP Containment Theorems & Non-Vacuous Witness -/

lemma lam_nonneg {m L : ℕ} (D : DiscreteModel m L) : 0 ≤ D.lam := by
  unfold DiscreteModel.lam
  have h1 : 0 ≤ ‖D.Himp‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ α : Fin m, ∑ p : Fin L, ‖D.V α p‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 : 0 ≤ ∑ p : Fin L, |D.ε p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- **Theorem 8 — Self-Contained `BQP` Containment (General Bounded Impurity Correlators)**:
    For every fixed number of impurity orbitals `m : ℕ`, there exists a polynomial degree
    `C : ℕ` (depending ONLY on `m`) such that for ANY discrete fermionic impurity model
    `D : DiscreteModel m L` with Hermitian parity-even `D.Himp`, bath energy bound
    `∀ p, |D.ε p| ≤ E`, inverse temperature `β > 0`, real time `t : ℝ`, accuracy `δ ∈ (0, 1]`,
    failure probability `η ∈ (0, 1]`, and ANY bounded impurity operators `A, B : IOp m` with
    `‖A‖ ≤ 1, ‖B‖ ≤ 1`:
    letting `Q = (L + 2)(1 + β E)(1 + D.lam)(1 + |t|)(1 / δ)(1 + log(1 / η))`, there is an
    explicit randomized quantum algorithm using `Qubit.Gate` Trotter circuits with `b`-bit
    rounded `R_z` gates, dark-form bright-space compression `Cut τ Tc`, and single-shot Born-rule
    Hadamard-test CT-QMC sampling that estimates `correlator D.Ham β (imp A) (imp B) t` to
    additive error `δ` with probability at least `1 - η`, while ALL resources —
    compressed bright dimension `|Cut τ Tc|`, dark-mode active Bogoliubov Fock dimension `2^K`,
    CT-QMC sample count `M`, Trotter steps `r`, `R_z` bit precision `b`, 1- and 2-qubit Trotter
    gate count `trotCirc.length`, and total quantum circuit runs `16^m · 5 M` — are bounded by
    `Q ^ C`! -/
theorem theorem_eight_bqp_containment_general (m : ℕ) :
    ∃ C : ℕ, ∀ {L : ℕ} (D : DiscreteModel m L)
      (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
      {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
      {β : ℝ} (hβ : 0 < β) (t : ℝ)
      {δ η : ℝ}, 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
      ∀ {A B : IOp m}, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      let Q : ℝ := ((L : ℝ) + 2) * (1 + β * E) * (1 + D.lam) * (1 + |t|) * (1 / δ) *
        (1 + Real.log (1 / η))
      let ω := freq L β
      have hω : 0 < ω := Par.freq_pos hβ
      ∃ (τ Tc : ℝ) (K M r b : ℕ) (T : DarkForm D ω)
        (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (est : Ω → ℂ),
        let trotCirc : List (Gate m L) := (midC D t r).map (Gate.rnd b)
        1 - η ≤ P.real {ω_all | ‖est ω_all - correlator D.Ham β (imp A) (imp B) t‖ ≤ δ} ∧
        (Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) : ℝ) ≤ Q ^ C ∧
        (2 : ℝ) ^ K ≤ Q ^ C ∧
        (M : ℝ) ≤ Q ^ C ∧
        (r : ℝ) ≤ Q ^ C ∧
        (b : ℝ) ≤ Q ^ C ∧
        (trotCirc.length : ℝ) ≤ Q ^ C ∧
        ((16 ^ m * (5 * M) : ℕ) : ℝ) ≤ Q ^ C := by
  obtain ⟨C0, hC0⟩ := BQPParam.poly_all_resources m
  -- Account for the fixed-`m` factor `4^m` in `δ_e = δ / 4^m` and `16^m` in `η_e = η / 16^m`
  -- Since `Q ≥ 2`, `4^m * (1 + 4 * m) ≤ Q ^ (6 * m + 2)`, so `Q_e ≤ Q ^ (6 * m + 3)`
  refine ⟨C0 * (6 * m + 4) + (4 * m + 1), ?_⟩
  intro L D hH hpar E hE0 hE β hβ t δ η hδ0 hδ1 hη0 hη1 A B hA hB Q ω hω
  let ι := Finset (Fin m × Fin 2) × Finset (Fin m × Fin 2)
  have hcard_ι : Fintype.card ι = 16 ^ m := by
    simp only [ι, Fintype.card_prod, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]
    have h1 : 2 ^ (m * 2) = 4 ^ m := by rw [mul_comm, pow_mul]; norm_num
    rw [h1, ← mul_pow]; norm_num
  have hW1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hWsum : ∑ k : ι, ‖aimp k.1 A * aimp k.2 B‖ ≤ (4 : ℝ) ^ m := by
    calc ∑ k : ι, ‖aimp k.1 A * aimp k.2 B‖
        = ∑ S : Finset (Fin m × Fin 2), ∑ S' : Finset (Fin m × Fin 2),
            ‖aimp S A‖ * ‖aimp S' B‖ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => norm_mul _ _
      _ = (∑ S, ‖aimp S A‖) * (∑ S', ‖aimp S' B‖) := by
          rw [Finset.sum_mul_sum]
      _ ≤ (2 ^ m * ‖A‖) * (2 ^ m * ‖B‖) :=
          mul_le_mul (sum_norm_aimp_le A) (sum_norm_aimp_le B)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ ≤ (2 ^ m * 1) * (2 ^ m * 1) := by gcongr
      _ = (4 : ℝ) ^ m := by rw [mul_one, ← mul_pow]; norm_num
  have hpimp_u : ∀ S : Finset (Fin m × Fin 2), (imp (pimp S) : Op m L)ᴴ * imp (pimp S) = 1 :=
    fun S => by
      rw [imp_conj, ← imp_mul, majImp_majorana.hmono_unitary S, imp_one']
  obtain ⟨T, hne, P, hP, hcard_cut, hlen_circ, hprob⟩ :=
    bqp_lincomb_unitary_correlators D hH hpar hE0 hE hβ t hδ0 hδ1 hη0 hη1
      (ι := ι) (fun k => aimp k.1 A * aimp k.2 B)
      (fun k => imp (pimp k.1)) (fun k => imp (pimp k.2))
      (fun k => hpimp_u k.1) (fun k => hpimp_u k.2) hW1 hWsum
  set δ_e := δ / (4 : ℝ) ^ m
  set η_e := η / (Fintype.card ι : ℝ)
  have hδe0 : 0 < δ_e := by positivity
  have hδe1 : δ_e ≤ 1 := (div_le_one (by positivity)).mpr (hδ1.trans hW1)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hηe0 : 0 < η_e := div_pos hη0 hcard_pos
  have hηe1 : η_e ≤ 1 := (div_le_one hcard_pos).mpr (hη1.trans hcard_ge1)
  let θ_e : BQPParam :=
    { L := L
      X := β * E
      lam := D.lam
      t := t
      δ := δ_e
      η := η_e
      X_nonneg := mul_nonneg hβ.le hE0
      lam_nonneg := lam_nonneg D
      δ_pos := hδe0
      δ_le := hδe1
      η_pos := hηe0
      η_le := hηe1 }
  let θ : BQPParam :=
    { L := L
      X := β * E
      lam := D.lam
      t := t
      δ := δ
      η := η
      X_nonneg := mul_nonneg hβ.le hE0
      lam_nonneg := lam_nonneg D
      δ_pos := hδ0
      δ_le := hδ1
      η_pos := hη0
      η_le := hη1 }
  have hQ_eq : θ.Q = Q := rfl
  have hQ2 : 2 ≤ Q := hQ_eq ▸ θ.two_le_Q
  -- Bound `θ_e.Q ≤ Q ^ (6 * m + 4)`
  have hQe_le : θ_e.Q ≤ Q ^ (6 * m + 4) := by
    have hinv_δ : 1 / δ_e = (4 : ℝ) ^ m * (1 / δ) := by simp only [δ_e]; field_simp
    have hlog_η : 1 + Real.log (1 / η_e) ≤ (1 + 4 * m) * (1 + Real.log (1 / η)) := by
      have h16 : (1 / η_e) = (16 : ℝ) ^ m * (1 / η) := by
        simp only [η_e, hcard_ι]; push_cast; field_simp
      have hl16 : Real.log ((16 : ℝ) ^ m) ≤ 4 * m := by
        rw [Real.log_pow]
        have h1 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
        rw [h1]
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [h16, Real.log_mul (by positivity) (by positivity)]
      nlinarith [θ.log_η_nonneg]
    have hcoeff : (4 : ℝ) ^ m * (1 + 4 * m) ≤ (2 : ℝ) ^ (6 * m + 3) := by
      have h1 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h2 : (1 : ℝ) + 4 * m ≤ (2 : ℝ) ^ (4 * m + 3) := by
        have hnat : 1 + 4 * m ≤ 2 ^ (4 * m + 3) := by
          have := Nat.lt_two_pow_self (n := 4 * m + 3)
          omega
        exact_mod_cast hnat
      rw [h1, show 6 * m + 3 = 2 * m + (4 * m + 3) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hQpos : 0 ≤ ((L : ℝ) + 2) * (1 + β * E) * (1 + D.lam) * (1 + |t|) * (1 / δ) := by
      have := lam_nonneg D; positivity
    calc θ_e.Q
        = ((L : ℝ) + 2) * (1 + β * E) * (1 + D.lam) * (1 + |t|) * ((4 : ℝ) ^ m * (1 / δ)) *
            (1 + Real.log (1 / η_e)) := by
          simp only [BQPParam.Q, θ_e, hinv_δ]
      _ ≤ ((L : ℝ) + 2) * (1 + β * E) * (1 + D.lam) * (1 + |t|) * ((4 : ℝ) ^ m * (1 / δ)) *
            ((1 + 4 * m) * (1 + Real.log (1 / η))) :=
          mul_le_mul_of_nonneg_left hlog_η (by have := lam_nonneg D; positivity)
      _ = ((4 : ℝ) ^ m * (1 + 4 * m)) * Q := by simp only [Q]; ring
      _ ≤ (2 : ℝ) ^ (6 * m + 3) * Q := mul_le_mul_of_nonneg_right hcoeff (by linarith)
      _ ≤ Q ^ (6 * m + 3) * Q := by gcongr
      _ = Q ^ (6 * m + 4) := by rw [← pow_succ]
  obtain ⟨hD, h2K, hM, hR, hB, hG, h5M⟩ := hC0 θ_e
  have hQe_pow : θ_e.Q ^ C0 ≤ Q ^ (C0 * (6 * m + 4)) := by
    calc θ_e.Q ^ C0 ≤ (Q ^ (6 * m + 4)) ^ C0 :=
          pow_le_pow_left₀ (by linarith [θ_e.two_le_Q]) hQe_le C0
      _ = Q ^ (C0 * (6 * m + 4)) := by rw [← pow_mul, mul_comm]
  have hlift : ∀ x : ℝ, x ≤ θ_e.Q ^ C0 → x ≤ Q ^ (C0 * (6 * m + 4) + (4 * m + 1)) := fun x hx =>
    hx.trans (hQe_pow.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have : Nonempty ((T.split hω hE0 hE hH hpar).Cut (bqpTau L) (bqpTc m L (β * E) δ_e)) := hne
  let U_trot : Op m L := circOp ((midC D t (bqpR m L D.lam t δ_e)).map
    (Gate.rnd (bqpB m L D.lam t δ_e)))
  let est : (ι → ℕ → ShotSample (T.a * 2)) → ℂ := fun ω_all =>
    ∑ k : ι, (aimp k.1 A * aimp k.2 B) *
      qEstComplex ((T.split hω hE0 hE hH hpar).Aref (bqpTau L) (bqpTc m L (β * E) δ_e))
        (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
          ((T.split hω hE0 hE hH hpar).inc (bqpTau L) (bqpTc m L (β * E) δ_e))
          ((T.split hω hE0 hE hH hpar).inc (bqpTau L) (bqpTc m L (β * E) δ_e)))
        T.vw β (fullIso T hω hE0 hE hH hpar (bqpTau L) (bqpTc m L (β * E) δ_e))
        (U_trotᴴ * imp (pimp k.1) * U_trot * imp (pimp k.2)) (bqpM m L δ_e η_e) (ω_all k)
  refine ⟨bqpTau L, bqpTc m L (β * E) δ_e, bqpK m L δ_e, bqpM m L δ_e η_e,
    bqpR m L D.lam t δ_e, bqpB m L D.lam t δ_e, T,
    ι → ℕ → ShotSample (T.a * 2), inferInstance, P, hP, est, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [correlator_imp_majorana_decomp D β t A B]; exact hprob
  · exact (Nat.cast_le.mpr hcard_cut).trans (hlift _ hD)
  · exact hlift _ h2K
  · exact hlift _ hM
  · exact hlift _ hR
  · exact hlift _ hB
  · have hlen_r : (((midC D t (bqpR m L D.lam t δ_e)).map
        (Gate.rnd (bqpB m L D.lam t δ_e))).length : ℝ) ≤
        6 * (bqpR m L D.lam t δ_e : ℝ) * (4 ^ m + 4 * m * L + L) * (m + L) := by
      exact_mod_cast hlen_circ
    exact hlen_r.trans (hlift _ hG)
  · have h16 : ((16 : ℝ) ^ m) ≤ Q ^ (4 * m + 1) := by
      calc (16 : ℝ) ^ m = (2 : ℝ) ^ (4 * m) := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
        _ ≤ Q ^ (4 * m) := pow_le_pow_left₀ (by norm_num) hQ2 (4 * m)
        _ ≤ Q ^ (4 * m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ((16 ^ m * (5 * bqpM m L δ_e η_e) : ℕ) : ℝ)
        = (16 : ℝ) ^ m * (5 * (bqpM m L δ_e η_e : ℝ)) := by push_cast; ring
      _ ≤ Q ^ (4 * m + 1) * θ_e.Q ^ C0 := mul_le_mul h16 h5M (by positivity) (by positivity)
      _ ≤ Q ^ (4 * m + 1) * Q ^ (C0 * (6 * m + 4)) := by gcongr
      _ = Q ^ (C0 * (6 * m + 4) + (4 * m + 1)) := by rw [← pow_add, add_comm]

/-- **Theorem 8 — Self-Contained `BQP` Containment for the Single-Particle Greater Green's Function**:
    Specializes directly to `G^>_{out,in}(t) = Tr(ρ_β e^{iHt} d_out e^{-iHt} d_in†)` at
    `δ = 1 / 10` and `η = 1 / 3` (matching Theorem 8's `BQP`-completeness decision threshold),
    using the exact 4-term unitary Majorana decomposition (`green_function_majorana_decomp`),
    with total quantum circuit runs `20 * M` and all 7 resources bounded by `Q ^ C` for
    `Q = (L + 2)(1 + β E)(1 + D.lam)(1 + |t|)` and `C` depending ONLY on `m`. -/
theorem theorem_eight_bqp_containment_green_function (m : ℕ) :
    ∃ C : ℕ, ∀ {L : ℕ} (D : DiscreteModel m L)
      (hH : D.Himp.IsHermitian) (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
      {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ p, |D.ε p| ≤ E)
      {β : ℝ} (hβ : 0 < β) (t : ℝ) (α_out α_in : Fin m),
      let Q : ℝ := ((L : ℝ) + 2) * (1 + β * E) * (1 + D.lam) * (1 + |t|)
      let ω := freq L β
      have hω : 0 < ω := Par.freq_pos hβ
      ∃ (τ Tc : ℝ) (K M r b : ℕ) (T : DarkForm D ω)
        (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (est : Ω → ℂ),
        let trotCirc : List (Gate m L) := (midC D t r).map (Gate.rnd b)
        (2 : ℝ) / 3 ≤ P.real {ω_all |
          ‖est ω_all - correlator D.Ham β (d α_out) (d α_in)ᴴ t‖ ≤ 1 / 10} ∧
        (Fintype.card ((T.split hω hE0 hE hH hpar).Cut τ Tc) : ℝ) ≤ Q ^ C ∧
        (2 : ℝ) ^ K ≤ Q ^ C ∧
        (M : ℝ) ≤ Q ^ C ∧
        (r : ℝ) ≤ Q ^ C ∧
        (b : ℝ) ≤ Q ^ C ∧
        (trotCirc.length : ℝ) ≤ Q ^ C ∧
        ((4 * (5 * M) : ℕ) : ℝ) ≤ Q ^ C := by
  obtain ⟨C0, hC0⟩ := BQPParam.poly_all_resources m
  -- For `δ = 1/10`, `η_e = 1/12`: `(1 / (1/10)) * (1 + log 12) ≤ 10 * 4 = 40 ≤ 2^6 ≤ Q^6`
  refine ⟨C0 * 7 + 3, ?_⟩
  intro L D hH hpar E hE0 hE β hβ t α_out α_in Q ω hω
  let coeff : Fin 4 → ℂ := ![4⁻¹, -(Complex.I / 4), Complex.I / 4, 4⁻¹]
  let UA : Fin 4 → Op m L :=
    ![imp (majImp m (α_out, 0)), imp (majImp m (α_out, 0)),
      imp (majImp m (α_out, 1)), imp (majImp m (α_out, 1))]
  let UB : Fin 4 → Op m L :=
    ![imp (majImp m (α_in, 0)), imp (majImp m (α_in, 1)),
      imp (majImp m (α_in, 0)), imp (majImp m (α_in, 1))]
  have hUA : ∀ j : Fin 4, (UA j)ᴴ * UA j = 1 := fun j => by
    fin_cases j <;> exact (imp_majImp_unitary _).1
  have hUB : ∀ j : Fin 4, (UB j)ᴴ * UB j = 1 := fun j => by
    fin_cases j <;> exact (imp_majImp_unitary _).1
  have hWsum : ∑ j : Fin 4, ‖coeff j‖ ≤ (1 : ℝ) := by
    rw [Fin.sum_univ_four]
    simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      norm_inv, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have hdecomp : correlator D.Ham β (d α_out) (d α_in)ᴴ t =
      ∑ j : Fin 4, coeff j * correlator D.Ham β (UA j) (UB j) t := by
    rw [Fin.sum_univ_four, green_function_majorana_decomp]
    simp only [coeff, UA, UB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  obtain ⟨T, hne, P, hP, hcard_cut, hlen_circ, hprob⟩ :=
    bqp_lincomb_unitary_correlators D hH hpar hE0 hE hβ t
      (δ := 1 / 10) (η := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ι := Fin 4) coeff UA UB hUA hUB le_rfl hWsum
  have hδe : (1 : ℝ) / 10 / 1 = 1 / 10 := by norm_num
  have hηe : (1 : ℝ) / 3 / (Fintype.card (Fin 4) : ℝ) = 1 / 12 := by norm_num
  let θ_e : BQPParam :=
    { L := L
      X := β * E
      lam := D.lam
      t := t
      δ := 1 / 10 / 1
      η := 1 / 3 / (Fintype.card (Fin 4) : ℝ)
      X_nonneg := mul_nonneg hβ.le hE0
      lam_nonneg := lam_nonneg D
      δ_pos := by norm_num
      δ_le := by norm_num
      η_pos := by norm_num
      η_le := by norm_num }
  have hQ2 : 2 ≤ Q := by
    have h1 : (2 : ℝ) ≤ L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have h2 : 1 ≤ 1 + β * E := by linarith [mul_nonneg hβ.le hE0]
    have h3 : 1 ≤ 1 + D.lam := by linarith [lam_nonneg D]
    have h4 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    unfold Q
    calc (2 : ℝ) = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hQe_le : θ_e.Q ≤ Q ^ 7 := by
    have hlog12 : Real.log 12 ≤ 3 := by
      have he3 : (12 : ℝ) ≤ Real.exp 3 := by
        have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
        calc (12 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
      exact (Real.log_le_log (by norm_num) he3).trans (by rw [Real.log_exp])
    have hconst : (1 / (1 / 10 / 1 : ℝ)) * (1 + Real.log (1 / (1 / 3 / (Fintype.card (Fin 4) : ℝ)))) ≤
        (2 : ℝ) ^ 6 := by
      simp only [Fintype.card_fin]
      rw [show (1 : ℝ) / (1 / 10 / 1) = 10 by norm_num,
        show (1 : ℝ) / (1 / 3 / (4 : ℕ)) = 12 by norm_num]
      linarith
    calc θ_e.Q
        = Q * ((1 / (1 / 10 / 1 : ℝ)) *
            (1 + Real.log (1 / (1 / 3 / (Fintype.card (Fin 4) : ℝ))))) := by
          simp only [BQPParam.Q, θ_e, Q]
          rw [mul_assoc]
      _ ≤ Q * (2 : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hconst (by linarith)
      _ ≤ Q * Q ^ 6 := by gcongr
      _ = Q ^ 7 := (pow_succ' Q 6).symm
  obtain ⟨hD, h2K, hM, hR, hB, hG, h5M⟩ := hC0 θ_e
  have hQe_pow : θ_e.Q ^ C0 ≤ Q ^ (C0 * 7) := by
    calc θ_e.Q ^ C0 ≤ (Q ^ 7) ^ C0 :=
          pow_le_pow_left₀ (by linarith [θ_e.two_le_Q]) hQe_le C0
      _ = Q ^ (C0 * 7) := by rw [← pow_mul, mul_comm]
  have hlift : ∀ x : ℝ, x ≤ θ_e.Q ^ C0 → x ≤ Q ^ (C0 * 7 + 3) := fun x hx =>
    hx.trans (hQe_pow.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have : Nonempty ((T.split hω hE0 hE hH hpar).Cut (bqpTau L) (bqpTc m L (β * E) (1 / 10 / 1))) :=
    hne
  let U_trot : Op m L := circOp ((midC D t (bqpR m L D.lam t (1 / 10 / 1))).map
    (Gate.rnd (bqpB m L D.lam t (1 / 10 / 1))))
  let est : (Fin 4 → ℕ → ShotSample (T.a * 2)) → ℂ := fun ω_all =>
    ∑ j : Fin 4, coeff j *
      qEstComplex ((T.split hω hE0 hE hH hpar).Aref (bqpTau L) (bqpTc m L (β * E) (1 / 10 / 1)))
        (fun idx => (T.vB idx ⊗ₖ T.vD idx).submatrix
          ((T.split hω hE0 hE hH hpar).inc (bqpTau L) (bqpTc m L (β * E) (1 / 10 / 1)))
          ((T.split hω hE0 hE hH hpar).inc (bqpTau L) (bqpTc m L (β * E) (1 / 10 / 1))))
        T.vw β (fullIso T hω hE0 hE hH hpar (bqpTau L) (bqpTc m L (β * E) (1 / 10 / 1)))
        (U_trotᴴ * UA j * U_trot * UB j)
        (bqpM m L (1 / 10 / 1) (1 / 3 / (Fintype.card (Fin 4) : ℝ))) (ω_all j)
  refine ⟨bqpTau L, bqpTc m L (β * E) (1 / 10 / 1), bqpK m L (1 / 10 / 1),
    bqpM m L (1 / 10 / 1) (1 / 3 / (Fintype.card (Fin 4) : ℝ)),
    bqpR m L D.lam t (1 / 10 / 1), bqpB m L D.lam t (1 / 10 / 1), T,
    Fin 4 → ℕ → ShotSample (T.a * 2), inferInstance, P, hP, est, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdecomp]
    exact (by norm_num : (2 : ℝ) / 3 = 1 - 1 / 3).symm ▸ hprob
  · exact (Nat.cast_le.mpr hcard_cut).trans (hlift _ hD)
  · exact hlift _ h2K
  · exact hlift _ hM
  · exact hlift _ hR
  · exact hlift _ hB
  · have hlen_r : (((midC D t (bqpR m L D.lam t (1 / 10 / 1))).map
        (Gate.rnd (bqpB m L D.lam t (1 / 10 / 1)))).length : ℝ) ≤
        6 * (bqpR m L D.lam t (1 / 10 / 1) : ℝ) * (4 ^ m + 4 * m * L + L) * (m + L) := by
      exact_mod_cast hlen_circ
    exact hlen_r.trans (hlift _ hG)
  · have h4 : (4 : ℝ) ≤ Q ^ 3 := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ Q ^ 2 := pow_le_pow_left₀ (by norm_num) hQ2 2
        _ ≤ Q ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
    calc ((4 * (5 * bqpM m L (1 / 10 / 1) (1 / 3 / (Fintype.card (Fin 4) : ℝ))) : ℕ) : ℝ)
        = 4 * (5 * (bqpM m L (1 / 10 / 1) (1 / 3 / (Fintype.card (Fin 4) : ℝ)) : ℝ)) := by
          push_cast; ring
      _ ≤ Q ^ 3 * θ_e.Q ^ C0 := mul_le_mul h4 h5M (by positivity) (by positivity)
      _ ≤ Q ^ 3 * Q ^ (C0 * 7) := by gcongr
      _ = Q ^ (C0 * 7 + 3) := by rw [← pow_add, add_comm]

/-- Concrete 1-orbital, 1-bath-mode witness model for `theorem_eight_bqp_containment_witness`. -/
def witnessModel : DiscreteModel 1 1 where
  Himp := 0
  ε := fun _ => 1
  V := fun _ _ => 1

/-- **Non-vacuous concrete witness (`theorem_eight_bqp_containment_witness`)**:
    Unconditionally instantiates `theorem_eight_bqp_containment_green_function` on
    `witnessModel : DiscreteModel 1 1` at `β = 1, t = 1`, verifying that the hypotheses of
    Theorem 8 BQP containment are satisfiable and non-vacuous. -/
theorem theorem_eight_bqp_containment_witness :
    ∃ (C K M r b : ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (est : Ω → ℂ),
      let Q : ℝ := ((1 : ℝ) + 2) * (1 + 1 * 1) * (1 + witnessModel.lam) * (1 + |(1 : ℝ)|)
      let trotCirc : List (Gate 1 1) := (midC witnessModel 1 r).map (Gate.rnd b)
      (2 : ℝ) / 3 ≤ P.real {ω_all |
        ‖est ω_all - correlator witnessModel.Ham 1 (d 0) (d 0)ᴴ 1‖ ≤ 1 / 10} ∧
      (2 : ℝ) ^ K ≤ Q ^ C ∧
      (M : ℝ) ≤ Q ^ C ∧
      (r : ℝ) ≤ Q ^ C ∧
      (b : ℝ) ≤ Q ^ C ∧
      (trotCirc.length : ℝ) ≤ Q ^ C ∧
      ((4 * (5 * M) : ℕ) : ℝ) ≤ Q ^ C := by
  obtain ⟨C, hC⟩ := theorem_eight_bqp_containment_green_function 1
  have hH : witnessModel.Himp.IsHermitian := isHermitian_zero
  have hpar : parity (Fin 1) * witnessModel.Himp = witnessModel.Himp * parity (Fin 1) := by
    simp [witnessModel]
  have hE : ∀ p : Fin 1, |witnessModel.ε p| ≤ (1 : ℝ) := fun _ => by simp [witnessModel]
  obtain ⟨_, _, K, M, r, b, _, Ω, hΩ, P, hP, est, hprob, _, h2K, hM, hR, hB, hG, h20M⟩ :=
    hC witnessModel hH hpar zero_le_one hE zero_lt_one (1 : ℝ) 0 0
  exact ⟨C, K, M, r, b, Ω, hΩ, P, hP, est, hprob, h2K, hM, hR, hB, hG, h20M⟩

end StepC3

end ImpurityComplexity.TheoremEightBQPContainment
