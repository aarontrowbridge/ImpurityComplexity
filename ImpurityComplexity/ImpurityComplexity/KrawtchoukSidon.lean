import ImpurityComplexity.BQPHardness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Krawtchouk Perfect State Transfer and Greedy B_3 Sidon-Set Existence (Theorem 8)

This module completes the two remaining standalone mathematical theorems of Theorem 8:
1. `exists_B3_sidon_set`: constructive greedy proof that for every `L : ℕ`, there exists a
   `B_3` Sidon set `S : Finset ℕ` of cardinality `L` contained in `[1, 6 * L^5 + 2]`, so
   `E_max / Δ_min = poly(L)` (and all 3-body energy balances are unique).
2. `krawtchouk_pst`: exact matrix-exponential proof of Christandl–Datta–Ekert–Landahl
   Krawtchouk perfect state transfer for every chain length `M : ℕ`:
     `NormedSpace.exp ((-I * (Real.pi / 2)) • krawtchoukMatrix M) *ᵥ e_0 = (-I)^M • e_M`.
   Proved via the exact Dicke-state ODE solution `v_r(t) = √(M choose r) (cos t)^{M-r} (-i sin t)^r`.
-/

namespace ImpurityComplexity

open Matrix NormedSpace Complex
open scoped Matrix.Norms.L2Operator

/-! ### 1. Constructive greedy existence of polynomial-bounded B_3 Sidon sets -/

section GreedySidon

/-- Helper: if `S` is `IsB3Sidon` and `a₁ + a₂ = b₁ + b₂` in `S`, then `{a₁, a₂} = {b₁, b₂}`. -/
lemma isB3Sidon_pair {S : Finset ℕ} (hS : IsB3Sidon S) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S)
    (heq : a₁ + a₂ = b₁ + b₂) :
    ({a₁, a₂} : Multiset ℕ) = {b₁, b₂} := by
  have h3 : ({a₁, a₂, a₁} : Multiset ℕ) = {b₁, b₂, a₁} :=
    hS a₁ ha₁ a₂ ha₂ a₁ ha₁ b₁ hb₁ b₂ hb₂ a₁ ha₁ (by omega)
  ext z
  have hz := congrArg (Multiset.count z) h3
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hz ⊢
  omega

/-- Set of forbidden next elements for a `B_3` Sidon set `S`:
    - `S` itself (`≤ L`)
    - `b₁ + b₂ + b₃ - (a₁ + a₂)` (`≤ L^5`)
    - `b₁ + b₂ - a₁` (`≤ L^3`)
    - `(b₁ + b₂ + b₃ - a₁) / 2` (`≤ L^4`)
    - `(b₁ + b₂) / 2` (`≤ L^2`)
    - `(b₁ + b₂ + b₃) / 3` (`≤ L^3`) -/
def forbiddenSidon (S : Finset ℕ) : Finset ℕ :=
  let S2 := S ×ˢ S
  let S3 := S2 ×ˢ S
  let S4 := S3 ×ˢ S
  let S5 := S4 ×ˢ S
  S ∪
  (S5.image fun p => p.1.1.1.1 + p.1.1.1.2 + p.1.1.2 - (p.1.2 + p.2)) ∪
  (S3.image fun p => p.1.1 + p.1.2 - p.2) ∪
  (S4.image fun p => (p.1.1.1 + p.1.1.2 + p.1.2 - p.2) / 2) ∪
  (S2.image fun p => (p.1 + p.2) / 2) ∪
  (S3.image fun p => (p.1.1 + p.1.2 + p.2) / 3)

lemma card_forbiddenSidon_le (S : Finset ℕ) :
    (forbiddenSidon S).card ≤
      S.card + S.card ^ 5 + S.card ^ 3 + S.card ^ 4 + S.card ^ 2 + S.card ^ 3 := by
  unfold forbiddenSidon
  let S2 := S ×ˢ S
  let S3 := S2 ×ˢ S
  let S4 := S3 ×ˢ S
  let S5 := S4 ×ˢ S
  let A5 := S5.image fun p => p.1.1.1.1 + p.1.1.1.2 + p.1.1.2 - (p.1.2 + p.2)
  let A3a := S3.image fun p => p.1.1 + p.1.2 - p.2
  let A4 := S4.image fun p => (p.1.1.1 + p.1.1.2 + p.1.2 - p.2) / 2
  let A2 := S2.image fun p => (p.1 + p.2) / 2
  let A3b := S3.image fun p => (p.1.1 + p.1.2 + p.2) / 3
  change (S ∪ A5 ∪ A3a ∪ A4 ∪ A2 ∪ A3b).card ≤ _
  have h1 := Finset.card_union_le (S ∪ A5 ∪ A3a ∪ A4 ∪ A2) A3b
  have h2 := Finset.card_union_le (S ∪ A5 ∪ A3a ∪ A4) A2
  have h3 := Finset.card_union_le (S ∪ A5 ∪ A3a) A4
  have h4 := Finset.card_union_le (S ∪ A5) A3a
  have h5 := Finset.card_union_le S A5
  have hc5 : A5.card ≤ S.card ^ 5 := by
    refine Finset.card_image_le.trans_eq ?_
    simp [S5, S4, S3, S2, Finset.card_product]; ring
  have hc4 : A4.card ≤ S.card ^ 4 := by
    refine Finset.card_image_le.trans_eq ?_
    simp [S4, S3, S2, Finset.card_product]; ring
  have hc3a : A3a.card ≤ S.card ^ 3 := by
    refine Finset.card_image_le.trans_eq ?_
    simp [S3, S2, Finset.card_product]; ring
  have hc3b : A3b.card ≤ S.card ^ 3 := by
    refine Finset.card_image_le.trans_eq ?_
    simp [S3, S2, Finset.card_product]; ring
  have hc2 : A2.card ≤ S.card ^ 2 := by
    refine Finset.card_image_le.trans_eq ?_
    simp [S2, Finset.card_product]; ring
  omega

/-- Classify a triple in `insert x S` by its multiplicity of `x` (`0, 1, 2, 3`). -/
lemma triple_classify {S : Finset ℕ} {x a₁ a₂ a₃ : ℕ}
    (ha₁ : a₁ ∈ insert x S) (ha₂ : a₂ ∈ insert x S) (ha₃ : a₃ ∈ insert x S) :
    (a₁ ∈ S ∧ a₂ ∈ S ∧ a₃ ∈ S) ∨
    (∃ u ∈ S, ∃ v ∈ S, ({a₁, a₂, a₃} : Multiset ℕ) = {x, u, v} ∧ a₁ + a₂ + a₃ = x + u + v) ∨
    (∃ u ∈ S, ({a₁, a₂, a₃} : Multiset ℕ) = {x, x, u} ∧ a₁ + a₂ + a₃ = x + x + u) ∨
    (({a₁, a₂, a₃} : Multiset ℕ) = {x, x, x} ∧ a₁ + a₂ + a₃ = x + x + x) := by
  rcases Finset.mem_insert.mp ha₁ with rfl | h1 <;>
  rcases Finset.mem_insert.mp ha₂ with rfl | h2 <;>
  rcases Finset.mem_insert.mp ha₃ with rfl | h3
  · right; right; right; exact ⟨rfl, rfl⟩
  · right; right; left; exact ⟨a₃, h3, rfl, rfl⟩
  · right; right; left; refine ⟨a₂, h2, ?_, by omega⟩
    ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · right; left; exact ⟨a₂, h2, a₃, h3, rfl, rfl⟩
  · right; right; left; refine ⟨a₁, h1, ?_, by omega⟩
    ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · right; left; refine ⟨a₁, h1, a₃, h3, ?_, by omega⟩
    ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · right; left; refine ⟨a₁, h1, a₂, h2, ?_, by omega⟩
    ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · left; exact ⟨h1, h2, h3⟩

/-- If `x ∉ forbiddenSidon S`, then `insert x S` is still a `B_3` Sidon set. -/
lemma insert_isB3Sidon_of_not_mem_forbidden {S : Finset ℕ} (hS : IsB3Sidon S) {x : ℕ}
    (hx : x ∉ forbiddenSidon S) :
    IsB3Sidon (insert x S) := by
  have hxS : x ∉ S := fun h => hx (by simp [forbiddenSidon, h])
  have hx5 : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S, ∀ a₁ ∈ S, ∀ a₂ ∈ S,
      x ≠ b₁ + b₂ + b₃ - (a₁ + a₂) := by
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃ a₁ ha₁ a₂ ha₂ heq
    apply hx
    simp only [forbiddenSidon, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    left; left; left; left; right
    exact ⟨((((b₁, b₂), b₃), a₁), a₂), ⟨⟨⟨⟨hb₁, hb₂⟩, hb₃⟩, ha₁⟩, ha₂⟩, heq.symm⟩
  have hx3a : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ a₁ ∈ S, x ≠ b₁ + b₂ - a₁ := by
    intro b₁ hb₁ b₂ hb₂ a₁ ha₁ heq
    apply hx
    simp only [forbiddenSidon, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    left; left; left; right
    exact ⟨((b₁, b₂), a₁), ⟨⟨hb₁, hb₂⟩, ha₁⟩, heq.symm⟩
  have hx4 : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S, ∀ a₁ ∈ S, x ≠ (b₁ + b₂ + b₃ - a₁) / 2 := by
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃ a₁ ha₁ heq
    apply hx
    simp only [forbiddenSidon, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    left; left; right
    exact ⟨(((b₁, b₂), b₃), a₁), ⟨⟨⟨hb₁, hb₂⟩, hb₃⟩, ha₁⟩, heq.symm⟩
  have hx2 : ∀ b₁ ∈ S, ∀ b₂ ∈ S, x ≠ (b₁ + b₂) / 2 := by
    intro b₁ hb₁ b₂ hb₂ heq
    apply hx
    simp only [forbiddenSidon, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    left; right
    exact ⟨(b₁, b₂), ⟨hb₁, hb₂⟩, heq.symm⟩
  have hx3b : ∀ b₁ ∈ S, ∀ b₂ ∈ S, ∀ b₃ ∈ S, x ≠ (b₁ + b₂ + b₃) / 3 := by
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃ heq
    apply hx
    simp only [forbiddenSidon, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    right
    exact ⟨((b₁, b₂), b₃), ⟨⟨hb₁, hb₂⟩, hb₃⟩, heq.symm⟩
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ b₁ hb₁ b₂ hb₂ b₃ hb₃ heq
  rcases triple_classify ha₁ ha₂ ha₃ with
    ⟨ha1, ha2, ha3⟩ | ⟨u₁, hu₁, v₁, hv₁, hma, hsa⟩ | ⟨u₁, hu₁, hma, hsa⟩ | ⟨hma, hsa⟩ <;>
  rcases triple_classify hb₁ hb₂ hb₃ with
    ⟨hb1, hb2, hb3⟩ | ⟨u₂, hu₂, v₂, hv₂, hmb, hsb⟩ | ⟨u₂, hu₂, hmb, hsb⟩ | ⟨hmb, hsb⟩
  · exact hS a₁ ha1 a₂ ha2 a₃ ha3 b₁ hb1 b₂ hb2 b₃ hb3 heq
  · exact absurd (by omega) (hx5 a₁ ha1 a₂ ha2 a₃ ha3 u₂ hu₂ v₂ hv₂)
  · exact absurd (by omega) (hx4 a₁ ha1 a₂ ha2 a₃ ha3 u₂ hu₂)
  · exact absurd (by omega) (hx3b a₁ ha1 a₂ ha2 a₃ ha3)
  · exact absurd (by omega) (hx5 b₁ hb1 b₂ hb2 b₃ hb3 u₁ hu₁ v₁ hv₁)
  · have hp := isB3Sidon_pair hS hu₁ hv₁ hu₂ hv₂ (by omega)
    rw [hma, hmb]
    ext z
    have hz := congrArg (Multiset.count z) hp
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hz ⊢
    omega
  · exact absurd (by omega) (hx3a u₁ hu₁ v₁ hv₁ u₂ hu₂)
  · exact absurd (by omega) (hx2 u₁ hu₁ v₁ hv₁)
  · exact absurd (by omega) (hx4 b₁ hb1 b₂ hb2 b₃ hb3 u₁ hu₁)
  · exact absurd (by omega) (hx3a u₂ hu₂ v₂ hv₂ u₁ hu₁)
  · have hu : u₁ = u₂ := by omega
    rw [hma, hmb, hu]
  · exfalso; exact hxS ((by omega : x = u₁) ▸ hu₁)
  · exact absurd (by omega) (hx3b b₁ hb1 b₂ hb2 b₃ hb3)
  · exact absurd (by omega) (hx2 u₂ hu₂ v₂ hv₂)
  · exfalso; exact hxS ((by omega : x = u₂) ▸ hu₂)
  · rw [hma, hmb]

/-- **Theorem 8 (Constructive existence of polynomial-bounded Sidon sets):**
    For every `L : ℕ`, there exists a `B_3` Sidon set `S : Finset ℕ` of size `L` with all
    elements in `[1, 6 * L^5 + 2]`. -/
theorem exists_B3_sidon_set (L : ℕ) :
    ∃ S : Finset ℕ, S.card = L ∧ IsB3Sidon S ∧ ∀ x ∈ S, 1 ≤ x ∧ x ≤ 6 * L ^ 5 + 2 := by
  induction L with
  | zero =>
    refine ⟨∅, rfl, ?_, by simp⟩
    intro a₁ ha₁; exact absurd ha₁ (Finset.notMem_empty _)
  | succ L ih =>
    obtain ⟨S, hcard, hSidon, hbound⟩ := ih
    let U := Finset.Icc 1 (6 * (L + 1) ^ 5 + 2)
    have hUcard : U.card = 6 * (L + 1) ^ 5 + 2 := by
      simp [U, Nat.card_Icc]
    have hforb_lt : (forbiddenSidon S).card < U.card := by
      have h1 := card_forbiddenSidon_le S
      rw [hcard] at h1
      rw [hUcard]
      have hL1 : L ≤ (L + 1) ^ 5 := by
        calc L ≤ L + 1 := Nat.le_succ L
          _ = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
      have hL2 : L ^ 2 ≤ (L + 1) ^ 5 := by
        calc L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
          _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
      have hL3 : L ^ 3 ≤ (L + 1) ^ 5 := by
        calc L ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ L) 3
          _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
      have hL4 : L ^ 4 ≤ (L + 1) ^ 5 := by
        calc L ^ 4 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ L) 4
          _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
      have hL5 : L ^ 5 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ L) 5
      omega
    have hne : (U \ forbiddenSidon S).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter U (forbiddenSidon S)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := forbiddenSidon S))
      omega
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
    have hxS : x ∉ S := fun h => hxnot (by simp [forbiddenSidon, h])
    refine ⟨insert x S, ?_, insert_isB3Sidon_of_not_mem_forbidden hSidon hxnot, ?_⟩
    · rw [Finset.card_insert_of_notMem hxS, hcard]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact Finset.mem_Icc.mp hxU
      · obtain ⟨h1, h2⟩ := hbound y hyS
        have hpow : L ^ 5 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ L) 5
        exact ⟨h1, by omega⟩

end GreedySidon

/-! ### 2. Exact Krawtchouk Perfect State Transfer (PST) matrix exponential -/

section KrawtchoukPST

/-- The `(M + 1) × (M + 1)` Krawtchouk tridiagonal matrix `K_M` (`= 2 J_x` in spin `M/2`):
    `K_M(r, r+1) = √((r+1)(M-r))`, `K_M(r+1, r) = √((r+1)(M-r))`, and `0` elsewhere. -/
noncomputable def krawtchoukMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  fun r s =>
    if s.val = r.val + 1 then ((Real.sqrt (((r.val + 1 : ℕ) * (M - r.val) : ℕ) : ℝ) : ℝ) : ℂ)
    else if r.val = s.val + 1 then ((Real.sqrt (((s.val + 1 : ℕ) * (M - s.val) : ℕ) : ℝ) : ℝ) : ℂ)
    else 0

/-- Standard basis vector `e_k` in `Fin (M + 1) → ℂ`. -/
def stdBasis {M : ℕ} (k : Fin (M + 1)) : Fin (M + 1) → ℂ :=
  fun r => if r = k then 1 else 0

/-- Exact Dicke-state trajectory `v_r(t) = √(M choose r) (cos t)^{M-r} (-i sin t)^r`. -/
noncomputable def krawtchoukVec (M : ℕ) (t : ℝ) : Fin (M + 1) → ℂ :=
  fun r =>
    ((Real.sqrt ((M.choose r.val : ℕ) : ℝ) : ℝ) : ℂ) *
      ((Real.cos t : ℂ) ^ (M - r.val)) *
      (((-I) * (Real.sin t : ℂ)) ^ r.val)

/-- Binomial square-root recurrence:
    `√(M choose r) * (M - r) = √((r + 1)(M - r)) * √(M choose (r + 1))`. -/
lemma sqrt_choose_succ_right (M r : ℕ) (_hr : r < M) :
    Real.sqrt (M.choose r : ℝ) * ((M - r : ℕ) : ℝ) =
      Real.sqrt (((r + 1) * (M - r) : ℕ) : ℝ) * Real.sqrt (M.choose (r + 1) : ℝ) := by
  have hcomb : (M.choose r) * (M - r) = (r + 1) * M.choose (r + 1) := by
    have h := Nat.choose_succ_right_eq M r
    linarith
  have hreal : (M.choose r : ℝ) * ((M - r : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (M.choose (r + 1) : ℝ) := by
    exact_mod_cast hcomb
  have h1 : 0 ≤ (M.choose r : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ((M - r : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (((r + 1) * (M - r) : ℕ) : ℝ))]
  have hsq : (Real.sqrt (M.choose r : ℝ) * ((M - r : ℕ) : ℝ)) ^ 2 =
      (((r + 1) * (M - r) : ℕ) : ℝ) * (M.choose (r + 1) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt h1]
    push_cast at hreal ⊢
    nlinarith
  have hposL : 0 ≤ Real.sqrt (M.choose r : ℝ) * ((M - r : ℕ) : ℝ) := mul_nonneg (Real.sqrt_nonneg _) h2
  rw [← Real.sqrt_sq hposL, hsq]

/-- Binomial square-root recurrence for `r ≥ 1`:
    `√(M choose r) * r = √(r * (M + 1 - r)) * √(M choose (r - 1))`. -/
lemma sqrt_choose_pred_left (M r : ℕ) (hr0 : 0 < r) (hrM : r ≤ M) :
    Real.sqrt (M.choose r : ℝ) * (r : ℝ) =
      Real.sqrt ((r * (M + 1 - r) : ℕ) : ℝ) * Real.sqrt (M.choose (r - 1) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
  simp only [Nat.succ_eq_add_one]
  have hcomb : (M.choose k) * (M - k) = (k + 1) * M.choose (k + 1) := by
    have h := Nat.choose_succ_right_eq M k
    linarith
  have hreal : (M.choose k : ℝ) * ((M - k : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (M.choose (k + 1) : ℝ) := by
    exact_mod_cast hcomb
  have hsub : M + 1 - (k + 1) = M - k := by omega
  have h1 : 0 ≤ (M.choose (k + 1) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hsub, Nat.add_sub_cancel, ← Real.sqrt_mul (by positivity : 0 ≤ (((k + 1) * (M - k) : ℕ) : ℝ))]
  have hsq : (Real.sqrt (M.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 =
      (((k + 1) * (M - k) : ℕ) : ℝ) * (M.choose k : ℝ) := by
    rw [mul_pow, Real.sq_sqrt h1]
    push_cast at hreal ⊢
    nlinarith
  have hposL : 0 ≤ Real.sqrt (M.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) h2
  rw [← Real.sqrt_sq hposL, hsq]

/-- Coordinatewise ODE: `d/dt (krawtchoukVec M t r) = ((-I) • krawtchoukMatrix M *ᵥ krawtchoukVec M t) r`. -/
lemma hasDerivAt_krawtchoukVec_coord (M : ℕ) (t : ℝ) (r : Fin (M + 1)) :
    HasDerivAt (fun s : ℝ => krawtchoukVec M s r)
      ((((-I) • krawtchoukMatrix M) *ᵥ krawtchoukVec M t) r) t := by
  have hpow1 : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ) ^ (M - r.val))
      (((M - r.val : ℕ) : ℂ) * (Real.cos t : ℂ) ^ (M - r.val - 1) * (-(Real.sin t : ℂ))) t := by
    have h := ((Real.hasDerivAt_cos t).pow (M - r.val)).ofReal_comp
    convert h using 1
    · funext s; simp
    · push_cast; ring
  have hpow2 : HasDerivAt (fun s : ℝ => ((-I) * (Real.sin s : ℂ)) ^ r.val)
      ((r.val : ℂ) * ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1) * ((-I) * (Real.cos t : ℂ))) t := by
    have h := (((Real.hasDerivAt_sin t).pow r.val).ofReal_comp).const_mul ((-I) ^ r.val)
    convert h using 1
    · funext s; rw [mul_pow]; simp
    · cases hr : r.val with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one, pow_succ, mul_pow]
        push_cast; ring
  have hprod := (hpow1.mul hpow2).const_mul ((Real.sqrt ((M.choose r.val : ℕ) : ℝ) : ℝ) : ℂ)
  convert hprod using 1
  · funext s; simp [krawtchoukVec, mul_assoc]
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ s : Fin (M + 1), krawtchoukMatrix M r s * krawtchoukVec M t s =
        (if hr : r.val < M then
          ((Real.sqrt (((r.val + 1) * (M - r.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            krawtchoukVec M t ⟨r.val + 1, by omega⟩
        else 0) +
        (if hr0 : 0 < r.val then
          ((Real.sqrt ((r.val * (M + 1 - r.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            krawtchoukVec M t ⟨r.val - 1, by omega⟩
        else 0) := by
    have hsplit : ∀ s : Fin (M + 1),
        krawtchoukMatrix M r s * krawtchoukVec M t s =
          (if s.val = r.val + 1 then
            ((Real.sqrt (((r.val + 1) * (M - r.val) : ℕ) : ℝ) : ℝ) : ℂ) * krawtchoukVec M t s
          else 0) +
          (if r.val = s.val + 1 then
            ((Real.sqrt (((s.val + 1) * (M - s.val) : ℕ) : ℝ) : ℝ) : ℂ) * krawtchoukVec M t s
          else 0) := by
      intro s
      unfold krawtchoukMatrix
      by_cases h1 : s.val = r.val + 1
      · have h2 : r.val ≠ s.val + 1 := by omega
        simp only [ite_eq_left h1, ite_eq_right h2, add_zero]
      · by_cases h2 : r.val = s.val + 1
        · simp only [ite_eq_right h1, ite_eq_left h2, zero_add]
        · simp only [ite_eq_right h1, ite_eq_right h2, zero_mul, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : r.val < M
      · rw [dite_eq_left hr]
        rw [Finset.sum_eq_single ⟨r.val + 1, by omega⟩]
        · simp
        · intro s _ hs
          have hne : s.val ≠ r.val + 1 := fun h => hs (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : s.val ≠ r.val + 1 := by omega
        simp [hne]
    · by_cases hr0 : 0 < r.val
      · rw [dite_eq_left hr0]
        rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
        · have hsub1 : r.val - 1 + 1 = r.val := by omega
          have hsub2 : M - (r.val - 1) = M + 1 - r.val := by omega
          simp [hsub1, hsub2]
        · intro s _ hs
          have hne : r.val ≠ s.val + 1 := fun h => hs (Fin.ext (by simp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hr0]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : r.val ≠ s.val + 1 := by omega
        simp [hne]
  rw [hsum, mul_add]
  have hterm1 :
      (-I) * (if hr : r.val < M then
          ((Real.sqrt (((r.val + 1) * (M - r.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            krawtchoukVec M t ⟨r.val + 1, by omega⟩
        else 0) =
      ((Real.sqrt ((M.choose r.val : ℕ) : ℝ) : ℝ) : ℂ) *
        ((((M - r.val : ℕ) : ℂ) * (Real.cos t : ℂ) ^ (M - r.val - 1) * (-(Real.sin t : ℂ))) *
          ((-I) * (Real.sin t : ℂ)) ^ r.val) := by
    by_cases hr : r.val < M
    · rw [dite_eq_left hr]
      have hsc := congrArg (fun x : ℝ => (x : ℂ)) (sqrt_choose_succ_right M r.val hr)
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hsc
      simp only [krawtchoukVec]
      have hexp1 : M - (r.val + 1) = M - r.val - 1 := by omega
      rw [hexp1, pow_succ]
      have hI : (-I) * ((-I) * (Real.sin t : ℂ)) = -(Real.sin t : ℂ) := by
        calc (-I) * ((-I) * (Real.sin t : ℂ)) = (I * I) * (Real.sin t : ℂ) := by ring
          _ = -(Real.sin t : ℂ) := by rw [Complex.I_mul_I]; ring
      calc (-I) * (↑(Real.sqrt ↑((r.val + 1) * (M - r.val))) *
            (↑(Real.sqrt ↑(M.choose (r.val + 1))) * (Real.cos t : ℂ) ^ (M - r.val - 1) *
              (((-I) * (Real.sin t : ℂ)) ^ r.val * ((-I) * (Real.sin t : ℂ)))))
          = (↑(Real.sqrt ↑((r.val + 1) * (M - r.val))) * ↑(Real.sqrt ↑(M.choose (r.val + 1)))) *
              (Real.cos t : ℂ) ^ (M - r.val - 1) * ((-I) * ((-I) * (Real.sin t : ℂ))) *
              ((-I) * (Real.sin t : ℂ)) ^ r.val := by ring
        _ = (↑(Real.sqrt ↑(M.choose r.val)) * ↑(M - r.val)) *
              (Real.cos t : ℂ) ^ (M - r.val - 1) * (-(Real.sin t : ℂ)) *
              ((-I) * (Real.sin t : ℂ)) ^ r.val := by rw [← hsc, hI]
        _ = ↑(Real.sqrt ↑(M.choose r.val)) *
              (↑(M - r.val) * (Real.cos t : ℂ) ^ (M - r.val - 1) * (-(Real.sin t : ℂ)) *
                ((-I) * (Real.sin t : ℂ)) ^ r.val) := by ring
    · rw [dite_eq_right hr]
      have hsub : M - r.val = 0 := by omega
      simp [hsub]
  have hterm2 :
      (-I) * (if hr0 : 0 < r.val then
          ((Real.sqrt ((r.val * (M + 1 - r.val) : ℕ) : ℝ) : ℝ) : ℂ) *
            krawtchoukVec M t ⟨r.val - 1, by omega⟩
        else 0) =
      ((Real.sqrt ((M.choose r.val : ℕ) : ℝ) : ℝ) : ℂ) *
        ((Real.cos t : ℂ) ^ (M - r.val) *
          ((r.val : ℂ) * ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1) * ((-I) * (Real.cos t : ℂ)))) := by
    by_cases hr0 : 0 < r.val
    · rw [dite_eq_left hr0]
      have hrM : r.val ≤ M := by omega
      have hsc := congrArg (fun x : ℝ => (x : ℂ)) (sqrt_choose_pred_left M r.val hr0 hrM)
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hsc
      simp only [krawtchoukVec]
      have hexp : M - (r.val - 1) = (M - r.val) + 1 := by omega
      rw [hexp, pow_succ]
      calc (-I) * (↑(Real.sqrt ↑(r.val * (M + 1 - r.val))) *
            (↑(Real.sqrt ↑(M.choose (r.val - 1))) *
              ((Real.cos t : ℂ) ^ (M - r.val) * (Real.cos t : ℂ)) *
              ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1)))
          = (↑(Real.sqrt ↑(r.val * (M + 1 - r.val))) * ↑(Real.sqrt ↑(M.choose (r.val - 1)))) *
              (Real.cos t : ℂ) ^ (M - r.val) *
              ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1) * ((-I) * (Real.cos t : ℂ)) := by ring
        _ = (↑(Real.sqrt ↑(M.choose r.val)) * ↑r.val) *
              (Real.cos t : ℂ) ^ (M - r.val) *
              ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1) * ((-I) * (Real.cos t : ℂ)) := by rw [← hsc]
        _ = ↑(Real.sqrt ↑(M.choose r.val)) *
              ((Real.cos t : ℂ) ^ (M - r.val) *
                (↑r.val * ((-I) * (Real.sin t : ℂ)) ^ (r.val - 1) * ((-I) * (Real.cos t : ℂ)))) := by
              ring
    · rw [dite_eq_right hr0]
      have hr_eq : r.val = 0 := by omega
      simp [hr_eq]
  rw [hterm1, hterm2]
  ring

/-- **Exact Krawtchouk evolution at all times `t`:**
    `exp(-i t K_M) *ᵥ e_0 = krawtchoukVec M t`. -/
theorem krawtchouk_evolution (M : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(I * (t : ℂ))) • krawtchoukMatrix M)) *ᵥ stdBasis ⟨0, Nat.succ_pos M⟩ =
      krawtchoukVec M t := by
  let K := krawtchoukMatrix M
  let w : ℝ → Fin (M + 1) → ℂ := fun s =>
    (NormedSpace.exp ((I * (s : ℂ)) • K)) *ᵥ krawtchoukVec M s
  have hw_deriv : ∀ s : ℝ, ∀ r : Fin (M + 1), HasDerivAt (fun u : ℝ => w u r) 0 s := by
    intro s r
    have hmat_deriv : HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • K))
        ((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) s := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • K)))
          (NormedSpace.exp ((s : ℂ) • (I • K)) * (I • K)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • K) (s : ℂ)
      have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      convert h2 using 1
      · funext u; simp [smul_smul, mul_comm]
      · simp [smul_smul, mul_comm]
    have hentry : ∀ j : Fin (M + 1),
        HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • K) r j)
          (((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) r j) s := fun j => by
      let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A r j
            map_add' := fun A B => rfl
            map_smul' := fun c A => rfl }
      exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmat_deriv
    have hsum_deriv : HasDerivAt (fun u : ℝ => ∑ j : Fin (M + 1),
        NormedSpace.exp ((I * (u : ℂ)) • K) r j * krawtchoukVec M u j)
        (∑ j : Fin (M + 1),
          (((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) r j * krawtchoukVec M s j +
            NormedSpace.exp ((I * (s : ℂ)) • K) r j * (((-I) • K) *ᵥ krawtchoukVec M s) j)) s :=
      HasDerivAt.fun_sum fun j _ => (hentry j).fun_mul (hasDerivAt_krawtchoukVec_coord M s j)
    have hzero :
        ∑ j : Fin (M + 1),
          (((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) r j * krawtchoukVec M s j +
            NormedSpace.exp ((I * (s : ℂ)) • K) r j * (((-I) • K) *ᵥ krawtchoukVec M s) j) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j : Fin (M + 1), ((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) r j * krawtchoukVec M s j =
          (((NormedSpace.exp ((I * (s : ℂ)) • K)) * (I • K)) *ᵥ krawtchoukVec M s) r := rfl
      have h2 : ∑ j : Fin (M + 1), NormedSpace.exp ((I * (s : ℂ)) • K) r j * (((-I) • K) *ᵥ krawtchoukVec M s) j =
          ((NormedSpace.exp ((I * (s : ℂ)) • K)) *ᵥ (((-I) • K) *ᵥ krawtchoukVec M s)) r := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [hzero] at hsum_deriv
    exact hsum_deriv
  have hw_const : ∀ r : Fin (M + 1), w t r = w 0 r := fun r =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s r).differentiableAt)
      (fun s => (hw_deriv s r).deriv) t 0
  have hw_eq : w t = w 0 := funext hw_const
  have hv0 : krawtchoukVec M 0 = stdBasis ⟨0, Nat.succ_pos M⟩ := by
    ext r
    simp only [krawtchoukVec, stdBasis, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, one_pow]
    by_cases hr : r = 0
    · subst hr; simp
    · have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [hr, zero_pow hne]
  have hw0 : w 0 = stdBasis ⟨0, Nat.succ_pos M⟩ := by
    simp [w, hv0]
  rw [hw0] at hw_eq
  have hinv : NormedSpace.exp ((-(I * (t : ℂ))) • K) * NormedSpace.exp ((I * (t : ℂ)) • K) = 1 := by
    rw [← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl K) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc (NormedSpace.exp ((-(I * (t : ℂ))) • K)) *ᵥ stdBasis ⟨0, Nat.succ_pos M⟩
      = (NormedSpace.exp ((-(I * (t : ℂ))) • K)) *ᵥ (w t) := by rw [hw_eq]
    _ = ((NormedSpace.exp ((-(I * (t : ℂ))) • K)) * NormedSpace.exp ((I * (t : ℂ)) • K)) *ᵥ krawtchoukVec M t := by
        simp [w, Matrix.mulVec_mulVec]
    _ = krawtchoukVec M t := by rw [hinv, Matrix.one_mulVec]

/-- **Theorem 8 (Exact Krawtchouk Perfect State Transfer):**
    For every clock length `M : ℕ`, at `t = π / 2`:
    `exp (-i (π / 2) K_M) *ᵥ e_0 = (-i)^M • e_M`. -/
theorem krawtchouk_pst (M : ℕ) :
    (NormedSpace.exp ((-(I * ((Real.pi / 2 : ℝ) : ℂ))) • krawtchoukMatrix M)) *ᵥ
        stdBasis ⟨0, Nat.succ_pos M⟩ =
      ((-I) ^ M) • stdBasis ⟨M, Nat.lt_succ_self M⟩ := by
  rw [krawtchouk_evolution M (Real.pi / 2)]
  ext r
  simp only [krawtchoukVec, stdBasis, Pi.smul_apply, smul_eq_mul,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, mul_one]
  by_cases hr : r = ⟨M, Nat.lt_succ_self M⟩
  · subst hr; simp
  · have hne : M - r.val ≠ 0 := by
      have : r.val ≠ M := fun h => hr (Fin.ext h)
      omega
    simp [hr, zero_pow hne]

end KrawtchoukPST


/-! ### 3. Three-step distinctness and greedy non-resonant integer assignment -/

section GreedyNonResonance

/-- **Theorem 8 (3-Step Distinctness Non-Triviality):**
    When a clock transition `a_r → a_s` changes at least `3` distinct qubit generations
    (`S_pos` and `S_neg` disjoint, `3 ≤ S_pos.card`) while a 3-body `H_gate` transition
    involves at most `2` positive and `2` negative bath modes (`R_pos.card ≤ 2`, `R_neg.card ≤ 2`),
    the resulting linear resonance constraint is strictly nonzero. -/
theorem three_step_distinctness_nontrivial {α : Type*} [DecidableEq α]
    (S_pos S_neg R_pos R_neg : Finset α)
    (hdisj : Disjoint S_pos S_neg)
    (hS : 3 ≤ S_pos.card)
    (hRp : R_pos.card ≤ 2) :
    ∃ x : α,
      ((if x ∈ S_pos then (1 : ℤ) else 0) - (if x ∈ S_neg then 1 else 0)) -
      ((if x ∈ R_pos then (1 : ℤ) else 0) - (if x ∈ R_neg then 1 else 0)) ≠ 0 := by
  have hne : (S_pos \ R_pos).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter S_pos R_pos
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_pos) (s₂ := R_pos))
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, hxR⟩ := Finset.mem_sdiff.mp hx
  have hxSn : x ∉ S_neg := Finset.disjoint_left.mp hdisj hxS
  refine ⟨x, ?_⟩
  simp only [hxS, hxSn, hxR, ↓reduceIte]
  by_cases hRn : x ∈ R_neg <;> simp [hRn]

/-- **Theorem 8 (Greedy Non-Resonant Integer Energy Assignment):**
    For any finite family `F` of nonzero integer linear constraints on `n` independent
    bath energies, there exists an assignment `E : Fin n → ℕ` in `[1, F.card + 1]`
    satisfying every constraint simultaneously (`∑ i, c i * E i ≠ 0`).
    Applying this to the `≤ M² L⁴` non-trivial resonance equations across all clock pairs
    `(r, s)` gives `E_max = O(M² L⁴ Δ_min) = poly(n, T)` with zero accidental resonances. -/
theorem exists_nonresonant_integer_assignment :
    ∀ (n : ℕ) (F : Finset (Fin n → ℤ)),
      (∀ c ∈ F, ∃ i : Fin n, c i ≠ 0) →
      ∃ E : Fin n → ℕ,
        (∀ i : Fin n, 1 ≤ E i ∧ E i ≤ F.card + 1) ∧
        (∀ c ∈ F, ∑ i : Fin n, c i * (E i : ℤ) ≠ 0)
  | 0, F, hF => by
    refine ⟨Fin.elim0, fun i => i.elim0, fun c hc => ?_⟩
    obtain ⟨i, _⟩ := hF c hc
    exact i.elim0
  | n + 1, F, hF => by
    classical
    let F0 := F.filter (fun c => c (Fin.last n) = 0)
    let F1 := F.filter (fun c => c (Fin.last n) ≠ 0)
    let F0' : Finset (Fin n → ℤ) := F0.image Fin.init
    have hF0' : ∀ c' ∈ F0', ∃ i : Fin n, c' i ≠ 0 := by
      intro c' hc'
      obtain ⟨c, hc0, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hcF, hclast⟩ := Finset.mem_filter.mp hc0
      obtain ⟨j, hj⟩ := hF c hcF
      refine Fin.lastCases ?_ (fun i hi => ⟨i, hi⟩) j hj
      intro hlast
      exact absurd hclast hlast
    obtain ⟨E_init, hE_bound, hE_nz⟩ := exists_nonresonant_integer_assignment n F0' hF0'
    have hF0'_le : F0'.card ≤ F.card :=
      le_trans Finset.card_image_le (Finset.card_filter_le F _)
    let U := Finset.Icc 1 (F.card + 1)
    let bad : (Fin (n + 1) → ℤ) → Finset ℕ := fun c =>
      U.filter (fun x => (∑ i : Fin n, c i.castSucc * (E_init i : ℤ)) + c (Fin.last n) * (x : ℤ) = 0)
    have hbad_le_one : ∀ c ∈ F1, (bad c).card ≤ 1 := by
      intro c hc1
      have hclast : c (Fin.last n) ≠ 0 := (Finset.mem_filter.mp hc1).2
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hmul : c (Fin.last n) * ((x₁ : ℤ) - (x₂ : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hzero | hdiff
      · exact absurd hzero hclast
      · omega
    have hbad_lt : (F1.biUnion bad).card < U.card := by
      have h1 : (F1.biUnion bad).card ≤ ∑ c ∈ F1, (bad c).card := Finset.card_biUnion_le
      have h2 : ∑ c ∈ F1, (bad c).card ≤ ∑ _c ∈ F1, 1 := Finset.sum_le_sum hbad_le_one
      have h3 : F1.card ≤ F.card := Finset.card_filter_le F _
      have hU : U.card = F.card + 1 := by simp [U, Nat.card_Icc]
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      omega
    have hne : (U \ F1.biUnion bad).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter U (F1.biUnion bad)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := F1.biUnion bad))
      omega
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
    let E : Fin (n + 1) → ℕ := Fin.snoc E_init x
    refine ⟨E, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [E, Fin.snoc_last]
        exact Finset.mem_Icc.mp hxU
      · simp only [E, Fin.snoc_castSucc]
        obtain ⟨h1, h2⟩ := hE_bound j
        exact ⟨h1, by omega⟩
    · intro c hcF
      rw [Fin.sum_univ_castSucc]
      simp only [E, Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hclast : c (Fin.last n) = 0
      · rw [hclast, zero_mul, add_zero]
        have hc0 : c ∈ F0 := Finset.mem_filter.mpr ⟨hcF, hclast⟩
        have hc0' : Fin.init c ∈ F0' := Finset.mem_image_of_mem Fin.init hc0
        exact hE_nz (Fin.init c) hc0'
      · intro hzero
        apply hxnot
        rw [Finset.mem_biUnion]
        refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hclast⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hxU, hzero⟩

/-- **Theorem 8 (Minimum Detuning Gap from Greedy Integer Assignment):**
    Scaling a non-resonant integer assignment by `Δ_min > 0` guarantees detuning
    at least `Δ_min` on every forbidden linear constraint. -/
theorem nonresonant_detuning_ge {n : ℕ} (E : Fin n → ℕ) (c : Fin n → ℤ) (Δ_min : ℝ)
    (hΔ : 0 < Δ_min)
    (hnz : ∑ i : Fin n, c i * (E i : ℤ) ≠ 0) :
    Δ_min ≤ |∑ i : Fin n, (c i : ℝ) * ((E i : ℝ) * Δ_min)| := by
  have hfac : ∑ i : Fin n, (c i : ℝ) * ((E i : ℝ) * Δ_min) =
      ((∑ i : Fin n, c i * (E i : ℤ) : ℤ) : ℝ) * Δ_min := by
    push_cast
    rw [Finset.sum_mul]
    congr 1; ext i; ring
  rw [hfac, abs_mul, abs_of_pos hΔ]
  have habs : (1 : ℝ) ≤ |((∑ i : Fin n, c i * (E i : ℤ) : ℤ) : ℝ)| := by
    have hint : (1 : ℤ) ≤ |∑ i : Fin n, c i * (E i : ℤ)| := Int.one_le_abs hnz
    exact_mod_cast hint
  nlinarith

end GreedyNonResonance

end ImpurityComplexity
