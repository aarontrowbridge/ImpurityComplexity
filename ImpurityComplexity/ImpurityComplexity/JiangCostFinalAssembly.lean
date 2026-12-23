import ImpurityComplexity.JiangCostFinalEvent
import ImpurityComplexity.JiangFamilyBasis

/-!
# From the runs to the correlator

`correlator_of_values`: numbers within `δ'` of the thermal averages of the monomials `γ_S`,
`S ⊆ frameSet ι`, give `C_AB(t)` to error `δ` when `4^(m (N+1)) δ' 6^(N+1) ≤ δ/2`.
`cost_assembly`: from the values, the scales, the entries of the model and the weights of the
continuation, the estimate takes at most `4^(m+M) + compCost m M L N` arithmetic operations.
`cost_from_runs` adds the scales (`cost_scales`) and one run for each monomial.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange Arith
open scoped Matrix.Norms.L2Operator

variable {m L : ℕ}

/-- The estimate of `C_AB(t)` from the values `z S` of the monomials `γ_S`, `S ⊆ frameSet ι`. -/
noncomputable def corrEst {N M : ℕ} (D : DiscreteModel m L) (A B : IOp m)
    (P : Fin M → Fin m × Fin N) (hP : D.Pivots P) (ι : Fin M ↪ Fin L) (w : ℕ → ℂ)
    (z : Finset ((Fin m ⊕ Fin L) × Fin 2) → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), w k * staticEst D.Ham (imp A) (imp B)
    (D.majU (D.rot P ι hP.indep)) (frameSet ι) z k

/-- **Error of the correlator from the errors of the monomials** (`theorem_five_computed` for
    values that are known only on the monomials that enter). -/
theorem correlator_of_values (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 ≤ β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) {M : ℕ}
    (P : Fin M → Fin m × Fin N) (hP : D.Pivots P) (ι : Fin M ↪ Fin L) {δ' : ℝ}
    (hδ' : 4 ^ (m * (N + 1)) * δ' * 6 ^ (N + 1) ≤ δ / 2)
    {z : Finset ((Fin m ⊕ Fin L) × Fin 2) → ℂ} (hz : ∀ S ∈ (frameSet (m := m) ι).powerset,
      ‖z S - thermalAvg D.Ham β (mono (D.majU (D.rot P ι hP.indep)) S)‖ ≤ δ') :
    ‖corrEst D A B P hP ι (weight b ϑ t N) z - correlator D.Ham β (imp A) (imp B) t‖ ≤ δ := by
  let O : StaticsOracle D.Ham β (D.majU (D.rot P ι hP.indep)) δ' :=
    { query := fun S => if S ∈ (frameSet (m := m) ι).powerset then z S
        else thermalAvg D.Ham β (mono (D.majU (D.rot P ι hP.indep)) S)
      err := fun S => by
        split_ifs with hS
        · exact hz S hS
        · rw [sub_self, norm_zero]
          exact (norm_nonneg _).trans (hz ∅ (Finset.empty_mem_powerset _)) }
  have h := theorem_five_computed D hev hh hHi hE hE0 hΛdef hΛ hβ hA1 hB1 hb hϑ t hδ hN P hP ι O hδ'
  have e : ∀ k, staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι)
      O.query k = staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι) z k :=
    fun k => Finset.sum_congr rfl fun S hS => by simp [O, hS]
  simp only [e] at h
  rw [norm_sub_rev]
  exact h

variable {Ω : Type*} {N M : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
  (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)

/-- The weights of the continuation. -/
def weightIn (N : ℕ) (w : ℕ → Ω → ℂ) : Set (Ω → ℂ) := {z | ∃ k ≤ N, z = w k}

/-- The scales `s_S` and the values `z S` of the monomials. -/
def valIn (z : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) : Set (Ω → ℂ) :=
  {f | ∃ S ∈ (frameSet (m := m) ι).powerset, f = (fun ω => (D ω).scl P ι S) ∨ f = z S}

/-- **Operation count of the assembly.** From the entries of the model, the weights of the
    continuation, and for each monomial its scale `s_S = ∏ ‖w_k‖` and its value, the estimate
    `corrEst` takes at most `4^(m+M) + compCost m M L N` operations. -/
theorem cost_assembly {S₀ : Set (Ω → ℂ)}
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ)
    (z : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) (h1 : modelIn D A B ⊆ S₀)
    (h2 : weightIn N w ⊆ S₀) (h3 : valIn D P ι z ⊆ S₀) :
    Computes S₀ {fun ω => corrEst (D ω) (A ω) (B ω) P (hP ω) ι (fun k => w k ω) fun S => z S ω}
      (4 ^ (m + M) + compCost m M L N) := by
  have c1 := Computes.biUnion (S := S₀) (k := 1) (frameSet (m := m) ι).powerset
    (T := fun S => {fun ω => (D ω).scl P ι S * z S ω}) fun S hS =>
      cost_mul (h3 ⟨S, hS, Or.inl rfl⟩) (h3 ⟨S, hS, Or.inr rfl⟩)
  rw [Finset.card_powerset, card_frameSet, pow_mul, mul_one, show 2 ^ 2 = 4 from rfl] at c1
  refine c1.bind fun S₁ s1 g1 => ?_
  refine (cost_theorem_five_computed D A B P ι hev hP w z).mono ?_ subset_rfl le_rfl
  rintro f ((hf | ⟨k, hk, rfl⟩) | ⟨S, hS, rfl⟩)
  · exact s1 (h1 hf)
  · exact s1 (h2 ⟨k, hk, rfl⟩)
  · exact g1 (Set.mem_biUnion hS rfl)

/-- The operation count of everything except the runs. -/
def restCost (m M L N : ℕ) : ℕ :=
  (M * L * N + M * ((M + 1) * (5 * L + 2)) +
    (M * (1 + L) + 4 ^ (m + M) * (4 * (m + M) + 1))) +
    (4 ^ (m + M) + compCost m M L N)

lemma restCost_le {m M L N T : ℕ} (hL : L ≤ T) (hN : N + 1 ≤ T) (hM : M + 1 ≤ T) (hmM : m + M ≤ T)
    (h4 : 4 ^ (m + M) ≤ T) : restCost m M L N ≤ 200 * T ^ 4 := by
  have h16 : 16 ^ (m + M) ≤ T ^ 2 := by
    rw [show 16 = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h4 2
  have hT : 1 ≤ T := by omega
  have hc := compCost_le m M L N
  have a1 : M * L * N ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hL) (by omega)
  have a2 : M * ((M + 1) * (5 * L + 2)) ≤ T * (T * (7 * T)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (by omega))
  have a6 : M * (1 + L) ≤ T * (2 * T) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : 4 ^ (m + M) * (4 * (m + M) + 1) ≤ T * (5 * T) := Nat.mul_le_mul h4 (by omega)
  have a4 : (13 * N + 4 * (m + M) + 4 * L + 60) * 16 ^ (m + M) ≤ (81 * T) * T ^ 2 :=
    Nat.mul_le_mul (by omega) h16
  have a5 : 9 * (M + 1) ^ 2 * (L + 1) * (N + 1) ≤ 9 * T ^ 2 * (2 * T) * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hM 2)) (by omega)) hN
  have p1 : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
  have p2 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by norm_num)
  have p3 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by norm_num)
  unfold restCost
  nlinarith

/-- **From the runs to the correlator.** If one run per monomial takes `k` steps, the estimate takes
    `4^(m+M) k + restCost m M L N` steps. -/
theorem cost_from_runs {S₀ : Set (Ω → ℂ)}
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ)
    (z : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) (h1 : modelIn D A B ⊆ S₀)
    (h2 : weightIn N w ⊆ S₀) {k : ℕ}
    (h3 : ∀ S ∈ (frameSet (m := m) ι).powerset, ComputesRt S₀ {z S} k) :
    ComputesRt S₀ {fun ω => corrEst (D ω) (A ω) (B ω) P (hP ω) ι (fun k => w k ω) fun S => z S ω}
      (4 ^ (m + M) * k + restCost m M L N) := by
  have c1 := ComputesRt.biUnion (frameSet (m := m) ι).powerset (T := fun S => {z S}) h3
  rw [Finset.card_powerset, card_frameSet, pow_mul, show 2 ^ 2 = 4 from rfl] at c1
  rw [restCost, ← add_assoc]
  refine (c1.union (cost_scales D A B P ι (fun ω => (hP ω).indep) h1)).bindA fun S₁ s1 g1 =>
    cost_assembly D A B P ι hev hP w z (h1.trans s1) (h2.trans s1) ?_
  rintro f ⟨S, hS, rfl | rfl⟩
  · exact g1 (Or.inr ⟨S, hS, rfl⟩)
  · exact g1 (Or.inl (Set.mem_biUnion hS rfl))

end ImpurityComplexity.Jiang
