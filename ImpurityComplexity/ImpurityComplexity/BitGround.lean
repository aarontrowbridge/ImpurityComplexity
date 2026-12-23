import ImpurityComplexity.BitGroundRule
import ImpurityComplexity.BitGroundSec
import ImpurityComplexity.BitGapped

/-!
# The program of Theorem 2 with bounds

`bcost_auxGround` and `bcost_ground`: the program of `cost_ground` with bounds on all values and
divisors. The values are bounded by the data of the bath, `E`, the rows, the static matrix and the
shift of the power method; the divisors are `z ∓ iE`, `R² + z²` and the traces of the power method.
-/

namespace ImpurityComplexity.Arith

variable {Ω : Type*} {S T : Set (Ω → ℂ)} {R μ : ℝ} {k : ℕ}

lemma BComputes.bound (h : BComputes R μ S T k) (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R) :
    ∀ a ∈ T, ∀ ω, ‖a ω‖ ≤ R := by
  obtain ⟨l, -, -, h3, h4⟩ := h
  intro a ha ω
  rcases h3 ha with ha | ha
  exacts [hS a ha ω, h4 a ha ω]

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate Sectorial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m M n₀ : ℕ} {Ω : Type u} {S : Set (Ω → ℂ)} {Rb μ : ℝ}

lemma norm_stateL_single {k : ℕ} (p r : Kept m M k) (a b : Occ m M) :
    ‖stateL m M k (Matrix.single p r 1) a b‖ ≤ 1 := by
  show ‖((phase m M)ᴴ * fill k (Matrix.single p r 1) * phase m M) a b‖ ≤ 1
  rw [phase, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, norm_mul, norm_star, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, mul_one, fill]
  split_ifs
  · rw [Matrix.single_apply]; split_ifs <;> simp
  · simp

section aux
variable {Sx : Finset ℝ} {s Rn W : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)}
  {E : ℝ} {k : ℕ}

lemma norm_ruleG_b_le (h0 : (0 : ℝ) ∈ Sx) (hs : 0 < s) (hs1 : s ≤ 1) (hq : GoodNodes Sx s Rn q)
    (hE0 : 0 < E) (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (c j) :
    ‖(ruleG Γ q E n₀).b c j‖ ≤ W * W * (1 + 2 / E) ^ n₀ := by
  set p := q.get (ofLex j).1
  have hp := hW p (List.get_mem _ _)
  show ‖qconj _ (p.2 * Γ p.1 _ _) * qmul _ _ _ _‖ ≤ _
  rw [norm_mul]
  have e : ∀ t (x : ℂ), ‖qconj t x‖ = ‖x‖ := fun t x => by unfold qconj; split_ifs <;> simp
  rw [e, norm_mul]
  exact mul_le_mul (mul_le_mul hp.1 (hp.2 _ _) (norm_nonneg _) hW0)
    (qmul_le (mult_gφ hE0 hE0 c).symm (by positivity)
      (dom_sub h0 hs hs1 (hq _ (List.get_mem _ _)).1) _) (norm_nonneg _) (mul_self_nonneg W)

/-- The numbers computed before the evolution, with bounds. -/
lemma bcost_auxPre (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hs : 0 < s) (hs1 : s ≤ 1) (hq : GoodNodes Sx s Rn q) (hRn : 0 ≤ Rn)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2) (hBR : (W * W + 1) * (1 + 2 / E) ^ (n₀ + 1) ≤ Rb)
    {u : ℝ} (hu : 0 < u) (hu1 : (fun _ => ((u : ℂ))⁻¹) ∈ S) (huR : u ≤ Rb)
    {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hU : ∀ ω a c, ‖U ω a c‖ ≤ u)
    (hUS : mEnt U ⊆ S) {h A B : Ω → IOp m} (hhS : mEnt h ⊆ S) (hAS : mEnt A ⊆ S)
    (hBS : mEnt B ⊆ S) {σ : Ω → Matrix (Kept m M k) (Kept m M k) ℂ} (hσS : mEnt σ ⊆ S)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hh : ∀ ω i j, ‖h ω i j‖ ≤ Λ) (hA : ∀ ω, ‖A ω‖ ≤ 1)
    (hB : ∀ ω, ‖B ω‖ ≤ 1) (hσ : ∀ ω p r, ‖σ ω p r‖ ≤ 1)
    (hΛR : (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) ≤ Rb) (hMR : (M : ℝ) ≤ Rb)
    (hKR : (Fintype.card (Kept m M k) : ℝ) * Fintype.card (Kept m M k) ≤ Rb) :
    BComputes Rb μ S (auxPreIn Γ q E k u U h A B σ) (auxPre m M n₀ (q.length * m) k) := by
  have hρ : (1 : ℝ) ≤ (1 + 2 / E) ^ (n₀ + 1) := one_le_pow₀ (by
    have : 0 < 2 / E := by positivity
    linarith)
  have hR1 : (1 : ℝ) ≤ Rb :=
    (one_le_mul_of_one_le_of_one_le (by nlinarith [mul_self_nonneg W]) hρ).trans hBR
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  have hdΛ : (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) * (Λ * 1) ≤
      Rb := by
    rw [hd]; push_cast; nlinarith
  have hd1 : (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) * (1 * 1) ≤
      Rb := by
    rw [hd]; push_cast; nlinarith
  have c1 := bcost_ruleG (n₀ := n₀) (μ := μ) hS hE hE0 h0 hs hs1 hq hRn hW hW0 hRE hμ hBR
  have c2 := bcost_linear (R := Rb) (μ := μ) (extL m M) (fun i j => GMat.ext (GMat.single i j))
    hhS (c := Λ) (q := 1) hh
    (fun p r i j => entry_le ((Exchange.norm_ext_le _).trans (norm_single_le' p r)) i j) hR1 hdΛ
  have c3 := BComputes.iUnion fun o => bcost_linear (R := Rb) (μ := μ)
    ((extL m M).comp (partL m o)) (fun i j => GMat.ext (gmat_part o i j)) hAS (c := 1) (q := 1)
    (fun ω i j => entry_le (hA ω) i j)
    (fun p r i j => entry_le ((Exchange.norm_ext_le _).trans (norm_partL_single o p r)) i j) hR1
    hd1
  have c4 := BComputes.iUnion fun o => bcost_linear (R := Rb) (μ := μ)
    ((extL m M).comp (partL m o)) (fun i j => GMat.ext (gmat_part o i j)) hBS (c := 1) (q := 1)
    (fun ω i j => entry_le (hB ω) i j)
    (fun p r i j => entry_le ((Exchange.norm_ext_le _).trans (norm_partL_single o p r)) i j) hR1
    hd1
  have c5 := BComputes.iUnion (S := S) (R := Rb) (μ := μ) fun c : Fin (Nch m n₀) =>
    BComputes.range (f := fun p : Occ m M × Occ m M => fun _ : Ω => evolO m M n₀ c p.1 p.2)
      fun p => bcost_gauss (gmat_evolO c p.1 p.2) ((entry_le (norm_evolO_le c) _ _).trans hR1)
  have hx : ∀ c a ω, ‖((u : ℂ))⁻¹ * star (U ω a c)‖ ≤ 1 := fun c a ω => by
    rw [norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le]
    rw [inv_mul_le_iff₀ hu, mul_one]; exact hU ω a c
  have c6 := BComputes.iUnion (S := S) (R := Rb) (μ := μ) fun c : Fin (Nch m n₀) =>
    bcost_lincomb (x := fun a ω => ((u : ℂ))⁻¹ * star (U ω a c)) (k := 2)
      (fun a => ((BComputes.of_subset (sub_single.mpr hu1) 0).mul
        ((BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hUS a c)) 0).star
          fun ω => (hU ω a c).trans huR) fun ω => (hx c a ω).trans hR1).le (by norm_num))
      (Q := fun a => ef (parity (Fin m)) a) (fun a => GMat.ef GMat.parity a) (c := 1) (q := 1)
      (fun a ω => hx c a ω) (fun a i j => entry_le (norm_ef_le norm_parity_le a) i j) hR1
      (by rw [Fintype.card_fin]; linarith)
  have c7 := BComputes.range (S := S) (R := Rb) (μ := μ)
    (f := fun p : Occ m M × Occ m M => fun _ : Ω => (0 : ℂ)) fun p => bcost_zero (by linarith)
  have c8 := bcost_linear (R := Rb) (μ := μ) (stateL m M k) (fun p r => gmat_stateL p r) hσS
    (c := 1) (q := 1) hσ (fun p r a b => norm_stateL_single p r a b) hR1 (by linarith)
  have := c1.union (c2.union (c3.union (c4.union (c5.union (c6.union (c7.union c8))))))
  refine this.mono subset_rfl (fun x hx => hx) (le_of_eq ?_) le_rfl
  simp only [auxPre, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]

/-- **The auxiliary correlator with bounds.** `cost_auxGround` with values at most `4 Rb`. -/
theorem bcost_auxGround (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hs : 0 < s) (hs1 : s ≤ 1) (hq : GoodNodes Sx s Rn q) (hRn : 0 ≤ Rn)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2) (hBR : (W * W + 1) * (1 + 2 / E) ^ (n₀ + 1) ≤ Rb)
    {u : ℝ} (hu : 0 < u) (hu1 : (fun _ => ((u : ℂ))⁻¹) ∈ S)
    (hu2 : (fun _ => ((Real.pi / 2 * u : ℝ) : ℂ)) ∈ S) (huR : u ≤ Rb)
    {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hU : ∀ ω c, ∑ a, ‖U ω a c‖ ≤ u)
    (hUS : mEnt U ⊆ S) {h A B : Ω → IOp m} (hh : ∀ ω, HasPar (parity (Fin m)) (h ω) false)
    (hhS : mEnt h ⊆ S) (hAS : mEnt A ⊆ S) (hBS : mEnt B ⊆ S) (hA : ∀ ω, ‖A ω‖ ≤ 1)
    (hB : ∀ ω, ‖B ω‖ ≤ 1) {t : Ω → ℝ} (ht : ∀ ω, 0 ≤ t ω) (htS : (fun ω => (t ω : ℂ)) ∈ S)
    {T : ℝ} (htT : ∀ ω, t ω ≤ T) {σ : Ω → Matrix (Kept m M k) (Kept m M k) ℂ}
    (hσS : mEnt σ ⊆ S) (hσ : ∀ ω, (σ ω).PosSemidef ∧ (σ ω).trace = 1)
    {g δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg1 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k (ext (Fin M) (h ω)) (evolO m M n₀)
      true‖ ≤ g)
    (hg2 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k 0 (swapO (U ω) u) false‖ ≤ g)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hhΛ : ∀ ω, ‖h ω‖ ≤ Λ) (hSR : ∀ x ∈ S, ∀ ω, ‖x ω‖ ≤ Rb)
    (hΛR : (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) ≤ Rb) (hMR : (M : ℝ) ≤ Rb)
    (hKR : (Fintype.card (Kept m M k) : ℝ) * Fintype.card (Kept m M k) ≤ Rb)
    {c₀ : ℝ} (hc : 1 ≤ c₀) (hc₀ : Rn + (W * W + 1) * (1 + 2 / E) ^ n₀ + Λ ≤ c₀)
    (hR : genBound (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) c₀ +
      evoBound (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k)) 2 g 1
        (T + Real.pi / 2 * u) 1 * (1 + 1) ≤ Rb) :
    ∃ (z : Ω → ℂ) (n : ℕ), BComputes (4 * Rb) μ S {z} n ∧
      (n : ℝ) ≤ auxPre m M n₀ (q.length * m) k + 4 * (qsecCost
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k)) (2 ^ m * 2 ^ M)
        (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ + 1) + 9 ∧
      ∀ ω, ‖z ω - auxGround Γ q E k (U ω) hu (hU ω) (h ω) (hh ω) (fill k (σ ω)) (A ω) (B ω)
        (ht ω)‖ ≤ 4 * δ := by
  have hd : Fintype.card (Occ m M) = 2 ^ m * 2 ^ M := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hB0 : (0 : ℝ) ≤ (1 + 2 / E) ^ n₀ := by positivity
  have hWB : W * W * (1 + 2 / E) ^ n₀ ≤ c₀ := by nlinarith
  have hBc : (1 + 2 / E) ^ n₀ ≤ c₀ := by nlinarith [mul_self_nonneg W]
  have hRc : Rn ≤ c₀ := by nlinarith [mul_self_nonneg W]
  have hΛc : Λ ≤ c₀ := by nlinarith [mul_self_nonneg W]
  have hUu : ∀ ω a c, ‖U ω a c‖ ≤ u := fun ω a c =>
    (Finset.single_le_sum (f := fun a => ‖U ω a c‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)).trans (hU ω c)
  have cP := bcost_auxPre (μ := μ) (Rb := Rb) hS hE hE0 h0 hs hs1 hq hRn hW hW0 hRE hμ hBR hu hu1
    huR hUu hUS hhS hAS hBS hσS hΛ (fun ω i j => entry_le (hhΛ ω) i j) hA hB
    (fun ω p r => norm_entry_le' (hσ ω).1 (hσ ω).2 p r) hΛR hMR hKR
  set S₁ := S ∪ auxPreIn Γ q E k u U h A B σ with hS₁
  have hP : ∀ x ∈ auxPreIn Γ q E k u U h A B σ, x ∈ S₁ := fun x hx => .inr hx
  have hin : ∀ x ∈ S, x ∈ S₁ := fun x hx => .inl hx
  have hS₁R : ∀ x ∈ S₁, ∀ ω, ‖x ω‖ ≤ Rb := by
    rintro x (hx | hx)
    exacts [hSR x hx, cP.bound hSR x hx]
  set sA : Bool → Ω → QStep (aP m M) (Nch m n₀) := fun o ω =>
    evolStep M n₀ (h ω) (hh ω) (ht ω) (part (A ω) o) o (part_par _ o) with hsA
  set sB : Bool → Ω → QStep (aP m M) (Nch m n₀) := fun o ω =>
    swapStep (U ω) hu (hU ω) (part (B ω) o) o (part_par _ o) with hsB
  have hT' : 0 ≤ T + Real.pi / 2 * u := by positivity
  have parts : ∀ o o', ∃ (z : Ω → ℂ) (n : ℕ), BComputes Rb μ S₁ {z} n ∧
      (n : ℝ) ≤ qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
        (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ ∧
      ∀ ω, ‖z ω - qsec (· = 0) (ruleG Γ q E n₀) (stateL m M k (σ ω) ⊗ₖ zeroK k)
        ([sA o, sB o'].map fun s => s ω)‖ ≤ δ := by
    intro o o'
    have hl : ∀ s ∈ [sA o, sB o'], qIn s ⊆ S₁ ∧ QKind s := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · refine ⟨?_, true, true, o, fun ω => ⟨rfl, rfl, rfl⟩⟩
        rintro x (hx | hx | hx | hx)
        · rw [Set.mem_singleton_iff.mp hx]; exact hin _ htS
        · exact hP x (.inr (.inl hx))
        · exact hP x (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o, hx⟩))))
        · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
          exact hP x (.inr (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨c, hc⟩))))))
      · refine ⟨?_, false, true, o', fun ω => ⟨rfl, rfl, rfl⟩⟩
        rintro x (hx | hx | hx | hx)
        · rw [Set.mem_singleton_iff.mp hx]; exact hin _ hu2
        · exact hP x (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
        · exact hP x (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨o', hx⟩)))))
        · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
          exact hP x (.inr (.inr (.inr (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨c, hc⟩)))))))
    have hhs : ∀ s ∈ [sA o, sB o'], ∀ ω p r, ‖(s ω).h p r‖ ≤ c₀ := by
      intro s hs ω p r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact (entry_le ((Exchange.norm_ext_le _).trans (hhΛ ω)) p r).trans hΛc
      · show ‖(0 : Matrix (Occ m M) (Occ m M) ℂ) p r‖ ≤ c₀
        rw [Matrix.zero_apply, norm_zero]; linarith
    obtain ⟨z, n, c1, c2, c3⟩ := bcost_qsec' (R := (· = 0)) (K := k) (Rb := Rb) (μ := μ) aP_par
      (GMat.parity.kron GMat.parity) gmat_zeroK (fun a b => by unfold zeroK; split_ifs <;> simp)
      (G' := fun _ : Ω => ruleG Γ q E n₀) (fun x hx => hP x (.inl hx))
      (σ := fun ω => stateL m M k (σ ω))
      (fun x hx => hP x (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx))))))))
      hl hg hT' le_rfl hδ hδ1 (by
        intro ω s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨hg1 ω, (Exchange.norm_ext_le _).trans (norm_part_le (hA ω) o)⟩
        · exact ⟨hg2 ω, (Exchange.norm_ext_le _).trans (norm_part_le (hB ω) o')⟩) (by
        intro ω
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        show t ω + (Real.pi / 2 * u + 0) ≤ T + Real.pi / 2 * u
        linarith [htT ω]) (fun ω a b => norm_stateL_le (hσ ω).1 (hσ ω).2 a b) hc
      (fun _ j => (ruleG_w_le hq j).trans hRc)
      (fun _ c j => (ruleG_a_le h0 hs hs1 hq hE0 hE0 c j).trans hBc)
      (fun _ c j => (norm_ruleG_b_le h0 hs hs1 hq hE0 hW hW0 c j).trans hWB) hhs
      (by rw [hd, hD]; exact hR)
    rw [hd, hD] at c2
    exact ⟨z, n, c1, c2, c3⟩
  choose zz nn c1 c2 c3 using parts
  set Q := qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
    (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ with hQ
  have hR0 : 0 ≤ Rb := by
    have := one_le_pow₀ (n := n₀ + 1) (show (1 : ℝ) ≤ 1 + 2 / E by
      have : 0 < 2 / E := by positivity
      linarith)
    nlinarith [mul_self_nonneg W]
  have c4 := bcost_sum4 (S := S₁) (Rb := 4 * Rb) (μ := μ) (k := ⌈Q⌉₊)
    (fun o o' => ((c1 o o').le (Nat.cast_le.mp ((c2 o o').trans (Nat.le_ceil Q)))).mono
      subset_rfl subset_rfl le_rfl (by linarith))
    (fun o o' ω => (c1 o o').norm_le hS₁R ω) le_rfl
  refine ⟨fun ω => ∑ o, ∑ o', zz o o' ω, auxPre m M n₀ (q.length * m) k + (4 * ⌈Q⌉₊ + 9),
    (cP.mono subset_rfl subset_rfl le_rfl (by linarith)).bind fun S' h1 h2 =>
      c4.mono (Set.union_subset h1 h2) subset_rfl le_rfl le_rfl, ?_, fun ω => ?_⟩
  · have := Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (c2 true true))
    push_cast
    linarith
  · exact sum_parts fun o o' => c3 o o' ω

end aux

lemma norm_mul_entry_le {α β γ : Type*} [Fintype β] {X : Matrix α β ℂ} {Y : Matrix β γ ℂ}
    {x y : ℝ} (hx : ∀ i j, ‖X i j‖ ≤ x) (hy : ∀ i j, ‖Y i j‖ ≤ y) (i : α) (j : γ) :
    ‖(X * Y) i j‖ ≤ Fintype.card β * (x * y) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l, ‖X i l * Y l j‖ ≤ ∑ _l : β, x * y := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hx i l) (hy l j) (norm_nonneg _) ((norm_nonneg _).trans (hx i l))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma norm_cef_le (c : Fin (m + m)) (a : Fin M) :
    ‖(ext (Fin M) (chO m c))ᴴ * ef (parity (Fin m)) a‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul ((Exchange.norm_ext_le _).trans (chO_le c)) (norm_ef_le norm_parity_le a)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma norm_efc_le (c : Fin (m + m)) (a : Fin M) :
    ‖(ef (parity (Fin m)) a)ᴴ * ext (Fin M) (chO m c)‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul (norm_ef_le norm_parity_le a) ((Exchange.norm_ext_le _).trans (chO_le c))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma norm_eff_le (a b : Fin M) :
    ‖(ef (parity (Fin m)) a)ᴴ * ef (parity (Fin m)) b‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_mul (norm_ef_le norm_parity_le a) (norm_ef_le norm_parity_le b) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **The static matrix with bounds.** `cost_statH` if the entries of `h`, `U`, `G`, `W` are at
    most `Λ`, `β`, `γ`, `γ`. -/
lemma bcost_statH {h : Ω → IOp m} {U : Ω → Matrix (Fin M) (Fin (Nch m n₀)) ℂ}
    {G W : Ω → Matrix (Fin (Nch m n₀)) (Fin (Nch m n₀)) ℂ} (hh : mEnt h ⊆ S) (hU : mEnt U ⊆ S)
    (hG : mEnt G ⊆ S) (hW : mEnt W ⊆ S) (K : ℕ) {Λ β γ : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hhb : ∀ ω i j, ‖h ω i j‖ ≤ Λ) (hUb : ∀ ω a c, ‖U ω a c‖ ≤ β)
    (hGb : ∀ ω c c', ‖G ω c c'‖ ≤ γ) (hWb : ∀ ω c c', ‖W ω c c'‖ ≤ γ)
    (hR : 1 + β + Nch m n₀ * (β * γ) + Nch m n₀ * (Nch m n₀ * (β * γ) * β) +
      ((2 ^ m * 2 ^ m : ℝ) * Λ + 2 * ((m + m) * M * (Nch m n₀ * (β * γ))) +
        M * M * (Nch m n₀ * (Nch m n₀ * (β * γ) * β))) ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => keep K (statH (h ω) (U ω) (G ω) (W ω)))
      (statCost m M (Nch m n₀)) := by
  set P := (Nch m n₀ : ℝ) * (β * γ) with hP
  set Q := (Nch m n₀ : ℝ) * (P * β) with hQ
  have hN0 : (0 : ℝ) ≤ Nch m n₀ := Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hL5 : (0 : ℝ) ≤ (2 ^ m * 2 ^ m : ℝ) * Λ := by positivity
  have hL6 : (0 : ℝ) ≤ (m + m) * M * P := by positivity
  have hL8 : (0 : ℝ) ≤ M * M * Q := by positivity
  have hR1 : 1 ≤ Rb := by linarith
  have hβR : β ≤ Rb := by linarith
  have hPR : P ≤ Rb := by linarith
  have hQR : Q ≤ Rb := by linarith
  have eUh : ∀ ω i j, ‖(U ω)ᴴ i j‖ ≤ β := fun ω i j => by
    rw [conjTranspose_apply, norm_star]; exact hUb ω j i
  have eGU : ∀ ω i j, ‖(G ω * (U ω)ᴴ) i j‖ ≤ P := fun ω i j =>
    (norm_mul_entry_le (hGb ω) (eUh ω) i j).trans (le_of_eq (by rw [Fintype.card_fin, hP]; ring))
  have eUW : ∀ ω i j, ‖(U ω * W ω) i j‖ ≤ P := fun ω i j =>
    (norm_mul_entry_le (hUb ω) (hWb ω) i j).trans (le_of_eq (by rw [Fintype.card_fin]))
  have eUWU : ∀ ω i j, ‖(U ω * W ω * (U ω)ᴴ) i j‖ ≤ Q := fun ω i j =>
    (norm_mul_entry_le (eUW ω) (eUh ω) i j).trans (le_of_eq (by rw [Fintype.card_fin]))
  have c1 : BComputes Rb μ S (mEnt fun ω => (U ω)ᴴ) (Nch m n₀ * M * 1) := by
    have := bcost_ent (S := S) (R := Rb) (μ := μ) (X := fun ω => (U ω)ᴴ) (c := 1) fun i j =>
      (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hU j i)) 0).star
        fun ω => (hUb ω j i).trans hβR
    simpa only [Fintype.card_fin] using this
  unfold statCost
  refine c1.bind fun S₁ s1 g1 => ?_
  have c2 := bcost_mmul (R := Rb) (μ := μ) (fun x hx => s1 (hG hx)) g1 hGb eUh
    (by rw [Fintype.card_fin]; linarith [show (Nch m n₀ : ℝ) * (γ * β) = P by rw [hP]; ring])
  simp only [Fintype.card_fin] at c2
  refine c2.bind fun S₂ s2 g2 => ?_
  have c3 := bcost_mmul (R := Rb) (μ := μ) (X := U) (Y := W) (fun x hx => s2 (s1 (hU hx)))
    (fun x hx => s2 (s1 (hW hx))) hUb hWb (by rw [Fintype.card_fin]; exact hPR)
  simp only [Fintype.card_fin] at c3
  refine c3.bind fun S₃ s3 g3 => ?_
  have c4 := bcost_mmul (R := Rb) (μ := μ) g3 (fun x hx => s3 (s2 (g1 hx))) eUW eUh
    (by rw [Fintype.card_fin]; exact hQR)
  simp only [Fintype.card_fin] at c4
  refine c4.bind fun S₄ s4 g4 => ?_
  have hGU : mEnt (fun ω => G ω * (U ω)ᴴ) ⊆ S₄ := fun x hx => s4 (s3 (g2 hx))
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hb5 : ∀ p r i j, ‖extL m M (Matrix.single p r 1) i j‖ ≤ 1 := fun p r i j =>
    entry_le ((Exchange.norm_ext_le _).trans (norm_single_le' p r)) i j
  have e5 : ∀ ω i j, ‖extL m M (h ω) i j‖ ≤ (2 ^ m * 2 ^ m : ℝ) * Λ := fun ω i j => by
    have := norm_linear_apply_le (extL m M) (hhb ω) hb5 i j
    rw [hd] at this; push_cast at this; linarith
  have e6 : ∀ ω i j, ‖(∑ p : Fin (m + m) × Fin M, (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2 •
      ((ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)) i j‖ ≤ (m + m) * M * P :=
    fun ω i j => by
      have := norm_lincomb_apply_le
        (fun p : Fin (m + m) × Fin M => (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2)
        (fun p => (ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2) (fun p => eGU ω _ _)
        (fun p i j => entry_le (norm_cef_le p.1 p.2) i j) i j
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      push_cast at this; linarith
  have e7 : ∀ ω i j, ‖(∑ p : Fin (m + m) × Fin M, star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2) •
      ((ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1))) i j‖ ≤ (m + m) * M * P :=
    fun ω i j => by
      have := norm_lincomb_apply_le
        (fun p : Fin (m + m) × Fin M => star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2))
        (fun p => (ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1)) (fun p => by
          rw [norm_star]; exact eGU ω (ch0 n₀ p.1) p.2)
        (fun p i j => entry_le (norm_efc_le p.1 p.2) i j) i j
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      push_cast at this; linarith
  have e8 : ∀ ω i j, ‖(∑ p : Fin M × Fin M, (U ω * W ω * (U ω)ᴴ) p.1 p.2 •
      ((ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)) i j‖ ≤ M * M * Q :=
    fun ω i j => by
      have := norm_lincomb_apply_le (fun p : Fin M × Fin M => (U ω * W ω * (U ω)ᴴ) p.1 p.2)
        (fun p => (ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)
        (fun p => eUWU ω p.1 p.2) (fun p i j => entry_le (norm_eff_le (m := m) p.1 p.2) i j) i j
      rw [Fintype.card_prod, Fintype.card_fin] at this
      push_cast at this; linarith
  have c5 := bcost_linear (S := S₄) (R := Rb) (μ := μ) (extL m M)
    (fun i j => GMat.ext (GMat.single i j)) (fun x hx => s4 (s3 (s2 (s1 (hh hx))))) (c := Λ)
    (q := 1) hhb hb5 hR1 (by rw [hd]; push_cast; linarith)
  have c6 := bcost_lincomb (S := S₄) (R := Rb) (μ := μ) (k := 0)
    (x := fun (p : Fin (m + m) × Fin M) ω => (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2)
    (fun p => BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hGU _ _)) 0)
    (Q := fun p => (ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)
    (fun p => (GMat.ext (gmat_chO p.1)).H.mul (GMat.ef GMat.parity p.2)) (c := P) (q := 1)
    (fun p ω => eGU ω _ _) (fun p i j => entry_le (norm_cef_le p.1 p.2) i j) hR1
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; linarith)
  have c7 := bcost_lincomb (S := S₄) (R := Rb) (μ := μ) (k := 1)
    (x := fun (p : Fin (m + m) × Fin M) ω => star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2))
    (fun p => (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hGU _ _)) 0).star
      fun ω => (eGU ω _ _).trans hPR)
    (Q := fun p => (ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1))
    (fun p => (GMat.ef GMat.parity p.2).H.mul (GMat.ext (gmat_chO p.1))) (c := P) (q := 1)
    (fun p ω => by rw [norm_star]; exact eGU ω _ _)
    (fun p i j => entry_le (norm_efc_le p.1 p.2) i j) hR1
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; linarith)
  have c8 := bcost_lincomb (S := S₄) (R := Rb) (μ := μ) (k := 0)
    (x := fun (p : Fin M × Fin M) ω => (U ω * W ω * (U ω)ᴴ) p.1 p.2)
    (fun p => BComputes.of_subset (sub_single.mpr (mEnt_sub.mp g4 _ _)) 0)
    (Q := fun p => (ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)
    (fun p => (GMat.ef GMat.parity p.1).H.mul (GMat.ef GMat.parity p.2)) (c := Q) (q := 1)
    (fun p ω => eUWU ω _ _) (fun p i j => entry_le (norm_eff_le (m := m) p.1 p.2) i j) hR1
    (by rw [Fintype.card_prod, Fintype.card_fin]; push_cast; linarith)
  have c9 := bcost_madd (bcost_madd c5 (bcost_madd c6 c7 fun ω i j =>
      (norm_add_le _ _).trans (by linarith [e6 ω i j, e7 ω i j])) fun ω i j =>
        (norm_add_le _ _).trans (by
          have := norm_add_le (_ : ℂ) _ |>.trans (add_le_add (e6 ω i j) (e7 ω i j))
          simp only [Matrix.add_apply] at this ⊢
          linarith [e5 ω i j])) c8 fun ω i j => (norm_add_le _ _).trans (by
          have := norm_add_le (_ : ℂ) _ |>.trans (add_le_add (e6 ω i j) (e7 ω i j))
          have := norm_add_le (_ : ℂ) _ |>.trans (add_le_add (e5 ω i j) this)
          simp only [Matrix.add_apply] at this ⊢
          linarith [e8 ω i j])
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at c9
  have e : (fun ω => keep K (statH (h ω) (U ω) (G ω) (W ω))) = fun ω => keep K
      (extL m M (h ω) + ((∑ p : Fin (m + m) × Fin M, (G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2 •
        ((ext (Fin M) (chO m p.1))ᴴ * ef (parity (Fin m)) p.2)) +
      (∑ p : Fin (m + m) × Fin M, star ((G ω * (U ω)ᴴ) (ch0 n₀ p.1) p.2) •
        ((ef (parity (Fin m)) p.2)ᴴ * ext (Fin M) (chO m p.1)))) +
      ∑ p : Fin M × Fin M, (U ω * W ω * (U ω)ᴴ) p.1 p.2 •
        ((ef (parity (Fin m)) p.1)ᴴ * ef (parity (Fin m)) p.2)) := by
    funext ω; rw [statH_eq]; rfl
  rw [e]
  refine c9.mono subset_rfl ?_ le_rfl le_rfl
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨(i.1, j.1), rfl⟩

lemma norm_herm_entry_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} {γ : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ γ) (i j : Fin N) : ‖herm X i j‖ ≤ γ := by
  have e : herm X i j = (1 / 2 : ℝ) • (X i j + star (X j i)) := by
    simp only [herm, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := norm_add_le (X i j) (star (X j i))
  have h2 : ‖star (X j i)‖ ≤ γ := by rw [norm_star]; exact hX j i
  linarith [hX i j]

open Power GappedHam

section data
variable {Sx : Finset ℝ} {s Rn W : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)}
  {E : ℝ}

/-- **The data from the bath with bounds.** `cost_groundData` with values at most `Rb`. -/
lemma bcost_groundData {h A B : Ω → IOp m} {t : Ω → ℝ} (n₀ R : ℕ) {p : Fin M → Fin (Nch m n₀)}
    (hMN : M ≤ Nch m n₀) (r kN u : ℕ) (hE0 : 0 < E) (h0 : (0 : ℝ) ∈ Sx) (hs : 0 < s)
    (hs1 : s ≤ 1) (hq : GoodNodes Sx s Rn q) (hRn : 0 ≤ Rn)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2) (hμ1 : μ ≤ 1) (hR : 1 ≤ R) (hr : 1 ≤ r) (hu : 0 < u)
    (hb : ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ Rb)
    (hB : (q.length + 1) * ((R + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ c c', ‖ruleGram Γ q E n₀ c c'‖ ≤ γ)
    (hEm : ∀ c c', ‖ruleEmom Γ q E n₀ R c c'‖ ≤ γ)
    (hA : ‖herm ((ruleGram Γ q E n₀).submatrix p p)‖ ≤ (r : ℝ) ^ 2)
    (hNS : 2 * γ + 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN ≤ Rb) (huR : 2 * (u : ℝ) ≤ Rb) :
    BComputes Rb μ (groundIn Γ q E h A B t) (groundData Ω Γ q E n₀ R p r kN u)
      (dataCost (Nch m n₀) q.length n₀ kN) := by
  have hb' : bathIn Ω Γ q ⊆ groundIn Γ q E h A B t :=
    fun x hx => .inr (.inr (.inr (.inr (.inr (.inr hx)))))
  have hE : (fun _ => (E : ℂ)) ∈ groundIn Γ q E h A B t := .inr (.inl rfl)
  have hπ : (fun _ => (Real.pi : ℂ)) ∈ groundIn Γ q E h A B t := .inr (.inr (.inl rfl))
  have hR1 : (1 : ℝ) ≤ Rb := by
    have a1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by have : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
                                              linarith
    have a2 : (1 : ℝ) ≤ 4 ^ 3 ^ kN := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ M + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
                                    linarith
    have a4 : (1 : ℝ) ≤ (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a3 a1) a2
    linarith
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hBG : (q.length + 1) * ((1 + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb := by
    refine le_trans ?_ hB
    have : (1 : ℝ) + 1 ≤ R + 1 := by linarith
    have : (0 : ℝ) ≤ W * W + 1 := by positivity
    gcongr
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  unfold dataCost
  refine (bcost_ruleGram (n₀ := n₀) (μ := μ) hb' hE hE0 h0 hs hs1 hq hW hW0 hRE hμ hBG).bind
    fun S₁ s1 g1 => ?_
  refine ((bcost_ruleEmom (n₀ := n₀) (μ := μ) hb' hE hE0 h0 hs hs1 hq hW hW0 hRE hμ hμ1 R hR hRn
    hb hB).mono s1 subset_rfl le_rfl le_rfl).bind fun S₂ s2 g2 => ?_
  have h2γ : 2 * γ ≤ Rb := by
    have : (0 : ℝ) ≤ 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN := by positivity
    linarith
  refine (bcost_hermM g2 (fun _ => hEm) hR1 h2γ).bind fun S₃ s3 g3 => ?_
  refine (bcost_nsRows p hMN r kN hr (fun x hx => s3 (s2 (g1 hx))) hγ (fun _ => hG) (fun _ => hA)
    hNS).bind fun S₄ s4 g4 => ?_
  have hπ4 := Real.pi_le_four
  refine (BComputes.of_subset (T := mEnt (fun _ : Ω => ruleGram Γ q E n₀) ∪
    (mEnt (fun _ : Ω => ruleEmom Γ q E n₀ R) ∪ (mEnt (fun _ : Ω => herm (ruleEmom Γ q E n₀ R)) ∪
    (mEnt (fun _ : Ω => nsRows p r kN (ruleGram Γ q E n₀)))))) ?_ 0).union
    (((bcost_rat (S := S₄) (1 / u : ℚ) ?_).mono subset_rfl ?_ le_rfl le_rfl).union
    ((bcost_rat (S := S₄) (u / 2 : ℚ) ?_).bind fun S₅ s5 g5 =>
      (BComputes.op (.mul (s5 (s4 (s3 (s2 (s1 hπ))))) (sub_single.mp g5)) ?_).mono
        subset_rfl ?_ le_rfl le_rfl))
  · exact Set.union_subset (fun x hx => s4 (s3 (s2 (g1 hx)))) (Set.union_subset
      (fun x hx => s4 (s3 (g2 hx))) (Set.union_subset (fun x hx => s4 (g3 hx)) g4))
  · push_cast
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact ((div_le_one (by positivity)).mpr hu1).trans hR1
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    funext ω; push_cast; ring
  · push_cast
    rw [norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    linarith
  · intro ω
    push_cast
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    funext ω; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The program of Theorem 2 with bounds.** `cost_ground` with the power method normalized at
    each squaring, values at most `4 Rb` and divisors at least `μ`. -/
theorem bcost_ground {h A B : Ω → IOp m} {t : Ω → ℝ} {k : ℕ} (n₀ R : ℕ)
    {p : Fin M → Fin (Nch m n₀)} (hMN : M ≤ Nch m n₀) (r kN : ℕ) {u : ℕ} (hu : 0 < (u : ℝ))
    (hU : ∀ c, ∑ a, ‖nsRows p r kN (ruleGram Γ q E n₀) a c‖ ≤ u)
    (hh : ∀ ω, HasPar (parity (Fin m)) (h ω) false) (hA : ∀ ω, ‖A ω‖ ≤ 1)
    (hB : ∀ ω, ‖B ω‖ ≤ 1) (ht : ∀ ω, 0 ≤ t ω) {T : ℝ} (htT : ∀ ω, t ω ≤ T)
    (c : ℚ) (kp : ℕ) [Nonempty (Kept m M k)] {gp : ℝ} (hgp : 0 < gp)
    (hT : ∀ ω, (groundT Γ q E n₀ R p r kN k (h ω)).IsHermitian)
    (hc : ∀ ω, ‖groundT Γ q E n₀ R p r kN k (h ω)‖ + gp ≤ c) (hc0 : (0 : ℝ) ≤ c)
    (hσ : ∀ ω, (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)).PosSemidef ∧
      (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)).trace = 1)
    {g δ : ℝ} (hg : 0 ≤ g) (hT0 : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg1 : ∀ ω, ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k (ext (Fin M) (h ω)) (evolO m M n₀)
      true‖ ≤ g)
    (hg2 : ‖secGen (· = 0) (ruleG Γ q E n₀) (aP m M) k 0
      (swapO (nsRows p r kN (ruleGram Γ q E n₀)) u) false‖ ≤ g)
    (hE0 : 0 < E) (h0 : (0 : ℝ) ∈ Sx) (hs : 0 < s) (hs1 : s ≤ 1) (hq : GoodNodes Sx s Rn q)
    (hRn : 0 ≤ Rn) (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hhΛ : ∀ ω, ‖h ω‖ ≤ Λ) (hR : 1 ≤ R) (hr : 1 ≤ r)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hG : ∀ c c', ‖ruleGram Γ q E n₀ c c'‖ ≤ γ)
    (hEm : ∀ c c', ‖ruleEmom Γ q E n₀ R c c'‖ ≤ γ)
    (hAh : ‖herm ((ruleGram Γ q E n₀).submatrix p p)‖ ≤ (r : ℝ) ^ 2)
    (hUb : ∀ a c, ‖nsRows p r kN (ruleGram Γ q E n₀) a c‖ ≤ β)
    {c₀ : ℝ} (hc₁ : 1 ≤ c₀) (hc₀ : Rn + (W * W + 1) * (1 + 2 / E) ^ n₀ + Λ ≤ c₀)
    (hμ : μ ≤ E / 2) (hμ1 : μ * Fintype.card (Kept m M k) ≤ 1) (hμg : μ ≤ gp)
    (hSR : ∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ Rb)
    (hb1 : Rn + E ≤ Rb) (hb2 : ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ Rb)
    (hb3 : (q.length + 1) * ((R + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb)
    (hb4 : 2 * γ + 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ kN ≤ Rb) (hb5 : 2 * (u : ℝ) ≤ Rb)
    (hb6 : 1 + β + Nch m n₀ * (β * γ) + Nch m n₀ * (Nch m n₀ * (β * γ) * β) +
      ((2 ^ m * 2 ^ m : ℝ) * Λ + 2 * ((m + m) * M * (Nch m n₀ * (β * γ))) +
        M * M * (Nch m n₀ * (Nch m n₀ * (β * γ) * β))) ≤ Rb)
    (hb7 : (Fintype.card (Kept m M k) : ℝ) * (2 * c + 1) ≤ Rb)
    (hb8 : (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) + M +
      (Fintype.card (Kept m M k) : ℝ) * Fintype.card (Kept m M k) ≤ Rb)
    (hb9 : genBound (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) c₀ +
      evoBound (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k)) 2 g 1
        (T + Real.pi / 2 * u) 1 * (1 + 1) ≤ Rb) :
    ∃ (z : Ω → ℂ) (n : ℕ), BComputes (4 * Rb) μ (groundIn Γ q E h A B t) {z} n ∧
      (n : ℝ) ≤ dataCost (Nch m n₀) q.length n₀ kN + (statCost m M (Nch m n₀) +
        (bpowCost (Fintype.card (Kept m M k)) kp + (auxPre m M n₀ (q.length * m) k +
        4 * (qsecCost (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k))
          (2 ^ m * 2 ^ M) (q.length * m) (Nch m n₀) 2 g (T + Real.pi / 2 * u) 1 δ + 1) + 9))) ∧
      ∀ ω, ‖z ω - auxGround Γ q E k (nsRows p r kN (ruleGram Γ q E n₀)) hu hU (h ω) (hh ω)
        (fill k (powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp))) (A ω) (B ω)
        (ht ω)‖ ≤ 4 * δ := by
  set S₀ := groundIn Γ q E h A B t
  set P₁ := groundData Ω Γ q E n₀ R p r kN u
  set P₂ := mEnt fun ω => groundT Γ q E n₀ R p r kN k (h ω)
  set P₃ := mEnt fun ω => powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp)
  have i1 : ∀ x ∈ S₀, x ∈ ((S₀ ∪ P₁) ∪ P₂) ∪ P₃ := fun x hx => .inl (.inl (.inl hx))
  have i2 : ∀ x ∈ P₁, x ∈ ((S₀ ∪ P₁) ∪ P₂) ∪ P₃ := fun x hx => .inl (.inl (.inr hx))
  have hd1 : (1 : ℝ) ≤ Fintype.card (Kept m M k) := by exact_mod_cast Fintype.card_pos
  have hR1 : (1 : ℝ) ≤ Rb := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (2 ^ m * 2 ^ m : ℝ) * Λ := by positivity
    nlinarith
  have hR0 : (0 : ℝ) ≤ Rb := by linarith
  have hμ1' : μ ≤ 1 := by
    rcases le_or_gt μ 0 with h | h
    · linarith
    · nlinarith
  have c1 : BComputes Rb μ S₀ P₁ (dataCost (Nch m n₀) q.length n₀ kN) :=
    bcost_groundData (h := h) (A := A) (B := B) (t := t) (p := p) n₀ R hMN r kN u hE0 h0 hs hs1
      hq hRn hW hW0 hb1 hμ hμ1' hR hr (by exact_mod_cast hu) hb2 hb3 hγ hG hEm hAh hb4 hb5
  have hWh : ∀ c c', ‖herm (ruleEmom Γ q E n₀ R) c c'‖ ≤ γ := norm_herm_entry_le hEm
  have c2 : BComputes Rb μ (S₀ ∪ P₁) P₂ (statCost m M (Nch m n₀)) :=
    bcost_statH (S := S₀ ∪ P₁) (h := h) (U := fun _ => nsRows p r kN (ruleGram Γ q E n₀))
      (G := fun _ => ruleGram Γ q E n₀) (W := fun _ => herm (ruleEmom Γ q E n₀ R))
      (fun x hx => .inl (.inr (.inr (.inr (.inl hx)))))
      (fun x hx => .inr (.inl (.inr (.inr (.inr hx)))))
      (fun x hx => .inr (.inl (.inl hx))) (fun x hx => .inr (.inl (.inr (.inr (.inl hx))))) k
      hΛ hβ hγ (fun ω i j => entry_le (hhΛ ω) i j) (fun _ => hUb) (fun _ => hG) (fun _ => hWh)
      hb6
  have c3 : BComputes Rb μ ((S₀ ∪ P₁) ∪ P₂) P₃ (bpowCost (Fintype.card (Kept m M k)) kp) :=
    Power.bcost_powState (S := (S₀ ∪ P₁) ∪ P₂)
      (T := fun ω => groundT Γ q E n₀ R p r kN k (h ω)) (fun x hx => .inr hx) c kp hgp hT hc hc0
      hb7 (by linarith) hμg
  have b1 : ∀ x ∈ S₀ ∪ P₁, ∀ ω, ‖x ω‖ ≤ Rb := by
    rintro x (hx | hx)
    exacts [hSR x hx, c1.bound hSR x hx]
  have b2 : ∀ x ∈ (S₀ ∪ P₁) ∪ P₂, ∀ ω, ‖x ω‖ ≤ Rb := by
    rintro x (hx | hx)
    exacts [b1 x hx, c2.bound b1 x hx]
  have b3 : ∀ x ∈ ((S₀ ∪ P₁) ∪ P₂) ∪ P₃, ∀ ω, ‖x ω‖ ≤ Rb := by
    rintro x (hx | hx)
    exacts [b2 x hx, c3.bound b2 x hx]
  have hBR : (W * W + 1) * (1 + 2 / E) ^ (n₀ + 1) ≤ Rb := by
    refine le_trans ?_ hb3
    have hρ : (1 : ℝ) ≤ (1 + 2 / E) ^ (n₀ + 1) := one_le_pow₀ (by
      have : 0 < 2 / E := by positivity
      linarith)
    have : (0 : ℝ) ≤ q.length := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have a1 : (1 + 2 / E) ^ (n₀ + 1) ≤ ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 := by nlinarith
    have a2 : (0 : ℝ) ≤ W * W + 1 := by positivity
    calc (W * W + 1) * (1 + 2 / E) ^ (n₀ + 1) = 1 * (1 * (1 + 2 / E) ^ (n₀ + 1) * (W * W + 1)) :=
          by ring
      _ ≤ (q.length + 1) * ((R + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) := by
          gcongr <;> linarith
  obtain ⟨z, n, c4, c5, c6⟩ := bcost_auxGround (S := ((S₀ ∪ P₁) ∪ P₂) ∪ P₃) (k := k) (Rb := Rb)
    (μ := μ) (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
    (i1 _ (.inr (.inl rfl))) hE0 h0 hs hs1 hq hRn hW hW0 hb1 hμ hBR hu
    (i2 _ (.inr (.inl rfl))) (i2 _ (.inr (.inr rfl))) (by linarith)
    (U := fun _ => nsRows p r kN (ruleGram Γ q E n₀)) (fun _ => hU)
    (fun x hx => i2 x (.inl (.inr (.inr (.inr hx))))) hh
    (fun x hx => i1 x (.inr (.inr (.inr (.inl hx)))))
    (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inl hx))))))
    (fun x hx => i1 x (.inr (.inr (.inr (.inr (.inr (.inl hx))))))) hA hB ht (i1 _ (.inl rfl))
    htT (σ := fun ω => powState c (groundT Γ q E n₀ R p r kN k (h ω)) (2 ^ kp))
    (fun x hx => .inr hx) hσ hg hT0 hδ hδ1 hg1 (fun _ => hg2) hΛ hhΛ b3
    (by have : (0 : ℝ) ≤ Fintype.card (Kept m M k) := Nat.cast_nonneg _
        nlinarith)
    (by have : (0 : ℝ) ≤ (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) := by positivity
        nlinarith)
    (by have : (0 : ℝ) ≤ (2 ^ m * 2 ^ m : ℝ) * (Λ + 1) := by positivity
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        linarith) hc₁ hc₀ hb9
  have m4 : Rb ≤ 4 * Rb := by linarith
  refine ⟨z, _, (c1.mono subset_rfl subset_rfl le_rfl m4).bind fun S₁ s1 g1 =>
    (c2.mono (Set.union_subset s1 g1) subset_rfl le_rfl m4).bind fun S₂ s2 g2 =>
      (c3.mono (Set.union_subset (Set.union_subset s1 g1 |>.trans s2) g2) subset_rfl le_rfl
        m4).bind fun S₃ s3 g3 => c4.mono (Set.union_subset
          (Set.union_subset (Set.union_subset s1 g1 |>.trans s2) g2 |>.trans s3) g3)
            subset_rfl le_rfl le_rfl, ?_, c6⟩
  push_cast
  linarith

end data

end ImpurityComplexity.Quench
