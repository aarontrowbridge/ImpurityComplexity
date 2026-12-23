import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# Factorial growth of nested commutators

`S k` is the set of monomials `O b₁ ⋯ b_k` with `‖O‖ ≤ 1` and normalized bath modes. One commutator
with `H` maps `S k` into combinations of `S j`, `j ≤ k + 1`, of total weight `(k + 1) Λ`. This alone
gives `‖ad_H^n A‖ ≤ n! Λ^n` for `A ∈ S 0`. The statement holds for any graded linear map.
-/

namespace ImpurityComplexity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- `x` is a finite combination of elements of `S j`, `j ≤ k`, with total weight at most `c`. -/
def Weighted (S : ℕ → Set E) (k : ℕ) (c : ℝ) (x : E) : Prop :=
  ∃ l : List (ℂ × E), (∀ p ∈ l, ∃ j ≤ k, p.2 ∈ S j) ∧
    (l.map fun p => ‖p.1‖).sum ≤ c ∧ x = (l.map fun p => p.1 • p.2).sum

lemma Weighted.map {S : ℕ → Set E} {Λ : ℝ} (hΛ : 0 ≤ Λ) (D : E →ₗ[ℂ] E)
    (hD : ∀ k, ∀ x ∈ S k, Weighted S (k + 1) ((k + 1) * Λ) (D x)) {k : ℕ} {c : ℝ} {x : E}
    (hx : Weighted S k c x) : Weighted S (k + 1) ((k + 1) * Λ * c) (D x) := by
  obtain ⟨l, hl, hc, rfl⟩ := hx
  suffices h : Weighted S (k + 1) ((k + 1) * Λ * (l.map fun p => ‖p.1‖).sum)
      (D (l.map fun p => p.1 • p.2).sum) by
    obtain ⟨m, h1, h2, h3⟩ := h
    exact ⟨m, h1, h2.trans (by gcongr), h3⟩
  clear hc
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih fun q hq => hl q (by simp [hq])
    obtain ⟨j, hj, hp⟩ := hl p (by simp)
    obtain ⟨m', h1', h2', h3'⟩ := hD j p.2 hp
    refine ⟨(m'.map fun q => (p.1 * q.1, q.2)) ++ m, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        obtain ⟨i, hi, h⟩ := h1' r hr
        exact ⟨i, by omega, h⟩
      · exact h1 q hq
    · have e : ((m'.map fun q => (p.1 * q.1, q.2)).map fun q => ‖q.1‖).sum
          = ‖p.1‖ * (m'.map fun q => ‖q.1‖).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]; simp [Function.comp_def]
      have hj' : ((j : ℝ) + 1) * Λ ≤ (k + 1) * Λ := by gcongr
      rw [List.map_append, List.sum_append, e, List.map_cons, List.sum_cons, mul_add,
        mul_comm _ ‖p.1‖]
      gcongr
      exact h2'.trans hj'
    · have e : ((m'.map fun q => (p.1 * q.1, q.2)).map fun q => q.1 • q.2).sum
          = p.1 • (m'.map fun q => q.1 • q.2).sum := by
        rw [List.map_map, List.smul_sum, List.map_map]; simp [Function.comp_def, mul_smul]
      rw [List.map_append, List.sum_append, e, List.map_cons, List.sum_cons, map_add, map_smul,
        h3, ← h3']

/-- **Factorial bound.** `‖D^n a‖ ≤ n! Λ^n` for `a ∈ S 0`. -/
theorem nested_commutator_bound {S : ℕ → Set E} {Λ : ℝ} (hΛ : 0 ≤ Λ) (D : E →ₗ[ℂ] E)
    (hS : ∀ k, ∀ x ∈ S k, ‖x‖ ≤ 1)
    (hD : ∀ k, ∀ x ∈ S k, Weighted S (k + 1) ((k + 1) * Λ) (D x))
    {a : E} (ha : a ∈ S 0) (n : ℕ) : ‖(D ^ n) a‖ ≤ n.factorial * Λ ^ n := by
  have hw : Weighted S n (n.factorial * Λ ^ n) ((D ^ n) a) := by
    induction n with
    | zero => exact ⟨[(1, a)], by
        intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨0, le_rfl, ha⟩, by simp, by simp⟩
    | succ n ih =>
      have h := ih.map hΛ D hD
      have e : (D ^ (n + 1)) a = D ((D ^ n) a) := by rw [pow_succ']; rfl
      rw [e]
      convert h using 1
      push_cast [Nat.factorial_succ]; ring
  obtain ⟨l, hl, hc, h⟩ := hw
  rw [h]
  refine le_trans ?_ hc
  clear hc h
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨j, _, hp⟩ := hl p (by simp)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun q hq => hl q (by simp [hq])))
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hS j _ hp)

end ImpurityComplexity
