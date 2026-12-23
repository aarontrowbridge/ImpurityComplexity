import ImpurityComplexity.ExpLemmas
import ImpurityComplexity.ThermalCorrelator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Perturbative, Dispersion, Sidon-B₆, and Star-Graph Cores (Theorems 7 and 8)

This module formalizes the remaining analytical cores of Theorems 7 and 8:
1. **Full `B_6` Sidon-set existence (Theorem 8):**
   - `exists_B6_sidon_set`: constructive greedy proof that for every `L : ℕ`, there exists
     `S : Finset ℕ` of cardinality `L` in `[1, (L + 1)^11]` such that all subsets of size `≤ 6`
     have distinct sums.
   - `b6_sidon_detuning_ge`: any two distinct subsets of size `≤ 6` scaled by `Δ > 0` are detuned
     by at least `Δ`.
2. **1D tight-binding dispersion and ballistic wavepacket bound (Theorem 7):**
   - `tight_binding_dispersion_at_pi_div_two`: `E(π/2) = 0`, group velocity `E'(π/2) = 2J`,
     and zero quadratic dispersion `E''(π/2) = 0` for `E(k) = -2J cos k`.
   - `tight_binding_cubic_dispersion_bound`: `|E(π/2 + δk) - 2J δk| ≤ (J / 3) |δk|^3`.
   - `wavepacket_dispersion_phase_error` & `wavepacket_l2_dispersion_error`: exact pointwise and
     `L²` ballistic wavepacket phase-error bounds.
3. **Exact Schrieffer–Wolff / 2nd-order RWA unitary bound and AC Stark shift (Theorems 7 & 8):**
   - `schrieffer_wolff_commutator` & `schrieffer_wolff_skew`: explicit generator
     `S_{ij} = (W_off)_{ij} / (E_i - E_j)` satisfies `H₀ S - S H₀ = W_off` and `Sᴴ = -S`.
   - `schrieffer_wolff_stark_shift_formula`: exact diagonal second-order AC Stark shift
     `(S * W_off)_{ii} = ∑_{E_k ≠ E_i} |(W_off)_{ik}|^2 / (E_i - E_k)`.
   - `rwa_schrieffer_wolff_evolution_bound`: exact Duhamel integration-by-parts bound
     `‖exp(-i t (H₀ + W_res + W_off)) - exp(-i t (H₀ + W_res))‖ ≤ 2‖S‖ + t (‖[W_res, S]‖ + ‖S W_off‖)`.
4. **Star-graph secular equation, eigenmode overlaps, and Jacobian invertibility (Theorem 8):**
   - `star_graph_secular_and_overlap`: exact dressed overlap `ψ_p = (V_p / (λ - ε_p)) ψ_loc`
     and secular equation `λ - ε₀ = ∑_p V_p^2 / (λ - ε_p)`.
   - `strict_diag_dominant_isUnit` & `star_graph_jacobian_invertible`: strict diagonal dominance
     implies exact invertibility of the star-graph Hellmann–Feynman Jacobian `J_{pq} = |ψ_p(q)|^2`.
-/

namespace ImpurityComplexity

open Matrix NormedSpace Complex
open scoped Matrix.Norms.L2Operator

/-! ### 1. Theorem 8: Constructive full `B_6` Sidon-set existence -/

section B6Sidon

/-- A finite set `S : Finset ℕ` is a `B_6` Sidon set if every two subsets of `S` of cardinality
    at most `6` with equal sums are identical. -/
def IsB6Sidon (S : Finset ℕ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card ≤ 6 → B.card ≤ 6 →
    (∑ a ∈ A, a) = (∑ b ∈ B, b) → A = B

/-- Helper: `k.choose j ≤ k ^ j` for all `k, j : ℕ`. -/
private lemma choose_le_pow (k j : ℕ) : k.choose j ≤ k ^ j := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (k + 1).choose (j + 1) * (j + 1) = (k + 1) * k.choose j := by
        have := Nat.add_one_mul_choose_eq k j
        linarith
      have h2 : (k + 1).choose (j + 1) ≤ (k + 1) * k.choose j := by
        nlinarith [Nat.succ_pos j]
      calc (k + 1).choose (j + 1)
          ≤ (k + 1) * k.choose j := h2
        _ ≤ (k + 1) * k ^ j := Nat.mul_le_mul_left _ (ih k)
        _ ≤ (k + 1) * (k + 1) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) j)
        _ = (k + 1) ^ (j + 1) := by ring

/-- Helper: `∑ j ∈ range (r + 1), k ^ j ≤ (k + 1) ^ r`. -/
private lemma sum_pow_le_succ_pow (k r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), k ^ j ≤ (k + 1) ^ r := by
  rw [add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos : 1 ≤ r.choose j := Nat.choose_pos hjr
  calc k ^ j = k ^ j * 1 * 1 := by ring
    _ ≤ k ^ j * 1 ^ (r - j) * r.choose j := by
        simp only [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ hpos

/-- Number of subsets of `S` of cardinality at most `r` is at most `(S.card + 1) ^ r`. -/
private lemma card_powerset_le (S : Finset ℕ) (r : ℕ) :
    (S.powerset.filter fun A => A.card ≤ r).card ≤ (S.card + 1) ^ r := by
  have hsub : S.powerset.filter (fun A => A.card ≤ r) =
      (Finset.range (r + 1)).biUnion (fun j => S.powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · intro ⟨hA, hcard⟩
      exact ⟨A.card, Nat.lt_succ_of_le hcard, hA, rfl⟩
    · rintro ⟨j, hj, hA, rfl⟩
      exact ⟨hA, Nat.lt_succ_iff.mp hj⟩
  rw [hsub]
  calc ((Finset.range (r + 1)).biUnion (fun j => S.powersetCard j)).card
      ≤ ∑ j ∈ Finset.range (r + 1), (S.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), S.card.choose j := by
        simp [Finset.card_powersetCard]
    _ ≤ ∑ j ∈ Finset.range (r + 1), S.card ^ j :=
        Finset.sum_le_sum fun j _ => choose_le_pow S.card j
    _ ≤ (S.card + 1) ^ r := sum_pow_le_succ_pow S.card r

/-- Forbidden next elements when extending a `B_6` Sidon set `S`. -/
def forbiddenB6 (S : Finset ℕ) : Finset ℕ :=
  let P5 := S.powerset.filter (fun A => A.card ≤ 5)
  let P6 := S.powerset.filter (fun B => B.card ≤ 6)
  S ∪ ((P5 ×ˢ P6).image fun p => (∑ b ∈ p.2, b) - (∑ a ∈ p.1, a))

private lemma card_forbiddenB6_le (S : Finset ℕ) :
    (forbiddenB6 S).card ≤ S.card + (S.card + 1) ^ 11 := by
  unfold forbiddenB6
  let P5 := S.powerset.filter (fun A => A.card ≤ 5)
  let P6 := S.powerset.filter (fun B => B.card ≤ 6)
  calc (S ∪ ((P5 ×ˢ P6).image fun p => (∑ b ∈ p.2, b) - (∑ a ∈ p.1, a))).card
      ≤ S.card + ((P5 ×ˢ P6).image fun p => (∑ b ∈ p.2, b) - (∑ a ∈ p.1, a)).card :=
        Finset.card_union_le _ _
    _ ≤ S.card + (P5 ×ˢ P6).card := Nat.add_le_add_left Finset.card_image_le _
    _ = S.card + P5.card * P6.card := by rw [Finset.card_product]
    _ ≤ S.card + (S.card + 1) ^ 5 * (S.card + 1) ^ 6 := by
        gcongr
        · exact card_powerset_le S 5
        · exact card_powerset_le S 6
    _ = S.card + (S.card + 1) ^ 11 := by ring

private lemma insert_isB6Sidon_of_not_mem_forbidden {S : Finset ℕ} (hS : IsB6Sidon S) {x : ℕ}
    (hx : x ∉ forbiddenB6 S) :
    IsB6Sidon (insert x S) := by
  have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
  have hxDiff : ∀ A' ⊆ S, ∀ B ⊆ S, A'.card ≤ 5 → B.card ≤ 6 →
      x ≠ (∑ b ∈ B, b) - (∑ a ∈ A', a) := by
    intro A' hA' B hB hAc hBc heq
    apply hx
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨(A', B), ?_, heq.symm⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA', hAc⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hBc⟩⟩
  intro A hA B hB hAc hBc hsum
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · have hA' : A.erase x ⊆ S := by
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      have hmem := hA (Finset.mem_erase.mp hy).2
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hB' : B.erase x ⊆ S := by
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      have hmem := hB (Finset.mem_erase.mp hy).2
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hsumA : ∑ a ∈ A, a = x + ∑ a ∈ A.erase x, a := by
      exact (Finset.add_sum_erase A (fun a => a) hxA).symm
    have hsumB : ∑ b ∈ B, b = x + ∑ b ∈ B.erase x, b := by
      exact (Finset.add_sum_erase B (fun b => b) hxB).symm
    have hsum' : ∑ a ∈ A.erase x, a = ∑ b ∈ B.erase x, b := by omega
    have hEq' : A.erase x = B.erase x :=
      hS _ hA' _ hB' ((Finset.card_erase_le).trans hAc) ((Finset.card_erase_le).trans hBc) hsum'
    rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hEq']
  · exfalso
    have hA' : A.erase x ⊆ S := by
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      have hmem := hA (Finset.mem_erase.mp hy).2
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hB' : B ⊆ S := by
      intro y hy
      have hne : y ≠ x := fun h => hxB (h ▸ hy)
      exact (Finset.mem_insert.mp (hB hy)).resolve_left hne
    have hA'c : (A.erase x).card ≤ 5 := by
      rw [Finset.card_erase_of_mem hxA]; omega
    have hsumA : ∑ a ∈ A, a = x + ∑ a ∈ A.erase x, a := by
      exact (Finset.add_sum_erase A (fun a => a) hxA).symm
    exact hxDiff _ hA' _ hB' hA'c hBc (by omega)
  · exfalso
    have hB' : B.erase x ⊆ S := by
      intro y hy
      have hne := (Finset.mem_erase.mp hy).1
      have hmem := hB (Finset.mem_erase.mp hy).2
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hA' : A ⊆ S := by
      intro y hy
      have hne : y ≠ x := fun h => hxA (h ▸ hy)
      exact (Finset.mem_insert.mp (hA hy)).resolve_left hne
    have hB'c : (B.erase x).card ≤ 5 := by
      rw [Finset.card_erase_of_mem hxB]; omega
    have hsumB : ∑ b ∈ B, b = x + ∑ b ∈ B.erase x, b := by
      exact (Finset.add_sum_erase B (fun b => b) hxB).symm
    exact hxDiff _ hB' _ hA' hB'c hAc (by omega)
  · have hA' : A ⊆ S := fun y hy => (Finset.mem_insert.mp (hA hy)).resolve_left (fun h => hxA (h ▸ hy))
    have hB' : B ⊆ S := fun y hy => (Finset.mem_insert.mp (hB hy)).resolve_left (fun h => hxB (h ▸ hy))
    exact hS _ hA' _ hB' hAc hBc hsum

/-- **Theorem 8 (Full `B_6` Sidon-set existence):**
    For every `L : ℕ`, there exists a `B_6` Sidon set `S : Finset ℕ` of cardinality `L`
    contained in `[1, (L + 1)^11]`, so all sums of up to `6` distinct elements are unique
    with polynomial bandwidth ratio `E_max / Δ_min ≤ (L + 1)^11`. -/
theorem exists_B6_sidon_set (L : ℕ) :
    ∃ S : Finset ℕ, S.card = L ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ (L + 1) ^ 11) ∧ IsB6Sidon S := by
  have haux : ∀ k ≤ L,
      ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ (L + 1) ^ 11) ∧ IsB6Sidon S := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅, by simp, by simp, ?_⟩
      intro A hA B hB _ _ _
      rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hB]
    | succ k ih =>
      obtain ⟨S, hcard, hrange, hSidon⟩ := ih (Nat.le_of_succ_le hk)
      let M := (L + 1) ^ 11
      have hforb_lt : (forbiddenB6 S).card < (Finset.Icc 1 M).card := by
        rw [Nat.card_Icc]
        have hfb := card_forbiddenB6_le S
        rw [hcard] at hfb
        have hkL : k + 1 ≤ L := hk
        have hpow : (k + 1) ^ 11 ≤ L ^ 11 := Nat.pow_le_pow_left hkL 11
        have hLpos : 1 ≤ L := by omega
        have hbin : L + L ^ 11 < (L + 1) ^ 11 := by
          have hexp : (L + 1) ^ 11 = L ^ 11 + 11 * L ^ 10 + 55 * L ^ 9 + 165 * L ^ 8 +
              330 * L ^ 7 + 462 * L ^ 6 + 462 * L ^ 5 + 330 * L ^ 4 + 165 * L ^ 3 +
              55 * L ^ 2 + 11 * L + 1 := by ring
          omega
        change (forbiddenB6 S).card < (L + 1) ^ 11 + 1 - 1
        omega
      have hne : ((Finset.Icc 1 M) \ forbiddenB6 S).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub =>
          (Finset.card_le_card hsub).not_gt hforb_lt
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
      obtain ⟨⟨hx1, hxM⟩, hx_not⟩ := hx
      have hxS : x ∉ S := fun h => hx_not (Finset.mem_union_left _ h)
      refine ⟨insert x S, ?_, ?_, insert_isB6Sidon_of_not_mem_forbidden hSidon hx_not⟩
      · rw [Finset.card_insert_of_notMem hxS, hcard]
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact ⟨hx1, hxM⟩
        · exact hrange y hyS
  exact haux L le_rfl

/-- **Theorem 8 (`B_6` Sidon detuning lower bound):**
    In any `B_6` Sidon set scaled by `Δ > 0`, every pair of distinct subsets `A, B ⊆ S`
    of size at most `6` is detuned by at least `Δ`. -/
theorem b6_sidon_detuning_ge {S : Finset ℕ} (hS : IsB6Sidon S)
    {A B : Finset ℕ} (hA : A ⊆ S) (hB : B ⊆ S)
    (hAc : A.card ≤ 6) (hBc : B.card ≤ 6) (hne : A ≠ B)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ ≤ |(∑ a ∈ A, (a : ℝ) * Δ) - (∑ b ∈ B, (b : ℝ) * Δ)| := by
  have hsum_ne : (∑ a ∈ A, a) ≠ (∑ b ∈ B, b) := fun h => hne (hS A hA B hB hAc hBc h)
  have hcast : (∑ a ∈ A, (a : ℝ) * Δ) - (∑ b ∈ B, (b : ℝ) * Δ) =
      (((∑ a ∈ A, a : ℕ) : ℝ) - ((∑ b ∈ B, b : ℕ) : ℝ)) * Δ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul]
    simp [Nat.cast_sum]
  rw [hcast, abs_mul, abs_of_pos hΔ]
  have hdiff : (1 : ℝ) ≤ |((∑ a ∈ A, a : ℕ) : ℝ) - ((∑ b ∈ B, b : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hsum_ne with hlt | hgt
    · have : ((∑ a ∈ A, a : ℕ) : ℝ) + 1 ≤ ((∑ b ∈ B, b : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((∑ b ∈ B, b : ℕ) : ℝ) + 1 ≤ ((∑ a ∈ A, a : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  nlinarith

end B6Sidon

/-! ### 2. Theorem 7: 1D tight-binding dispersion & ballistic wavepacket bound -/

section WavepacketDispersion

/-- Dispersion relation of the uniform 1D tight-binding clock chain `H_clk`:
    `E(k) = -2 J cos k`. -/
noncomputable def tightBindingDisp (J k : ℝ) : ℝ := -2 * J * Real.cos k

/-- **Theorem 7 (Dispersion at `k₀ = π / 2`):**
    At `k₀ = π / 2`, the 1D tight-binding band has zero energy, exact group velocity `v_g = 2 J`,
    and identically vanishing quadratic dispersion `E''(π / 2) = 0`. -/
theorem tight_binding_dispersion_at_pi_div_two (J : ℝ) :
    tightBindingDisp J (Real.pi / 2) = 0 ∧
    deriv (tightBindingDisp J) (Real.pi / 2) = 2 * J ∧
    deriv (deriv (tightBindingDisp J)) (Real.pi / 2) = 0 := by
  have hd1 : ∀ k : ℝ, HasDerivAt (tightBindingDisp J) (2 * J * Real.sin k) k := by
    intro k
    change HasDerivAt (fun x : ℝ => (-2 * J) * Real.cos x) (2 * J * Real.sin k) k
    have hc := (Real.hasDerivAt_cos k).const_mul (-2 * J)
    convert hc using 1
    ring
  have hd1_eq : deriv (tightBindingDisp J) = fun k => 2 * J * Real.sin k :=
    funext fun k => (hd1 k).deriv
  have hd2 : HasDerivAt (fun k => 2 * J * Real.sin k) (2 * J * Real.cos (Real.pi / 2)) (Real.pi / 2) := by
    exact (Real.hasDerivAt_sin (Real.pi / 2)).const_mul (2 * J)
  refine ⟨?_, ?_, ?_⟩
  · simp [tightBindingDisp, Real.cos_pi_div_two]
  · rw [hd1_eq]; dsimp only; rw [Real.sin_pi_div_two, mul_one]
  · rw [hd1_eq, hd2.deriv, Real.cos_pi_div_two, mul_zero]

/-- Elementary Taylor remainder: `|sin x - x| ≤ |x|^3 / 6` for all `x : ℝ`. -/
lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y ∧ Real.sin y ≤ y := by
    intro y hy
    constructor
    · -- f(y) = sin y - y + y^3 / 6 has f(0) = 0, f'(y) = cos y - 1 + y^2 / 2 ≥ 0
      let f : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
      have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cos t - 1 + t ^ 2 / 2) t := by
        intro t
        have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          convert ((hasDerivAt_pow 3 t).div_const 6) using 1
          ring
        exact h1.add h2
      have hmono : ∀ t ∈ Set.Icc (0 : ℝ) y, 0 ≤ deriv f t := by
        intro t ht
        rw [(hderiv t).deriv]
        -- g(t) = cos t - 1 + t^2 / 2 ≥ 0 for t ≥ 0 since g(0) = 0, g'(t) = t - sin t ≥ 0
        let g : ℝ → ℝ := fun s => Real.cos s - 1 + s ^ 2 / 2
        have hg : ∀ s : ℝ, HasDerivAt g (s - Real.sin s) s := by
          intro s
          have h1 := (Real.hasDerivAt_cos s).sub (hasDerivAt_const s (1 : ℝ))
          have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
            convert ((hasDerivAt_pow 2 s).div_const 2) using 1
            ring
          convert h1.add h2 using 1
          ring
        have hg_mono : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun s _ => (hg s).continuousAt.continuousWithinAt)
            (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hg s).deriv]
              have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
              linarith [Real.sin_le hs0])
        have h0 : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht.1 ht.1
        simpa [g] using h0
      have hf_mono : MonotoneOn f (Set.Icc 0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => hmono t (interior_subset ht))
      have h0 : f 0 ≤ f y := hf_mono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
      simp only [f, Real.sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at h0
      linarith
    · exact Real.sin_le hy
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨hlo, hhi⟩ := hnonneg x hx
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
    linarith
  · have hnx : 0 ≤ -x := by linarith
    obtain ⟨hlo, hhi⟩ := hnonneg (-x) hnx
    rw [Real.sin_neg] at hlo hhi
    rw [abs_of_nonneg (by linarith), abs_of_neg hx]
    linarith

/-- **Theorem 7 (Cubic dispersion remainder bound):**
    For `J ≥ 0` and any momentum offset `δk : ℝ`,
    `|E(π/2 + δk) - 2 J δk| ≤ (J / 3) |δk|^3`. -/
theorem tight_binding_cubic_dispersion_bound (J δk : ℝ) (hJ : 0 ≤ J) :
    |tightBindingDisp J (Real.pi / 2 + δk) - 2 * J * δk| ≤ (J / 3) * |δk| ^ 3 := by
  have hcos : Real.cos (Real.pi / 2 + δk) = -Real.sin δk := by rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hrew : tightBindingDisp J (Real.pi / 2 + δk) - 2 * J * δk =
      (2 * J) * (Real.sin δk - δk) := by
    unfold tightBindingDisp
    rw [hcos]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
  have hsin := abs_sin_sub_self_le δk
  nlinarith

/-- Helper: `‖exp (I * a) - exp (I * b)‖ ≤ |a - b|` for real `a, b`. -/
lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))‖ ≤ |a - b| := by
  have hfac : Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ)) =
      Complex.exp (I * (b : ℂ)) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (I * (b : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  -- Use FTC on g(s) = exp(I * s * (a - b)) for s ∈ [0, 1]
  let g : ℝ → ℂ := fun s => Complex.exp (I * ((s * (a - b) : ℝ) : ℂ))
  have hderiv : ∀ s : ℝ, HasDerivAt g (I * ((a - b : ℝ) : ℂ) * g s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => I * ((u * (a - b) : ℝ) : ℂ)) (I * ((a - b : ℝ) : ℂ)) s := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * ((a - b : ℝ) : ℂ)) ((a - b : ℝ) : ℂ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ((a - b : ℝ) : ℂ)
      simpa [Complex.ofReal_mul] using h1.const_mul I
    have he := hlin.cexp
    convert he using 1
    ring
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖I * ((a - b : ℝ) : ℂ) * g s‖ ≤ |a - b| := by
    intro s _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hg1 : ‖g s‖ = 1 := by
      simp only [g]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hg1, mul_one]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [g, one_mul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- **Theorem 7 (Pointwise wavepacket dispersion phase error):**
    For `J ≥ 0`, `t ≥ 0`, and momentum offset `δk`,
    `‖exp(-i E(π/2 + δk) t) - exp(-i 2 J δk t)‖ ≤ (J t / 3) |δk|^3`. -/
theorem wavepacket_dispersion_phase_error (J t δk : ℝ) (hJ : 0 ≤ J) (ht : 0 ≤ t) :
    ‖Complex.exp (-(I * ((tightBindingDisp J (Real.pi / 2 + δk) * t : ℝ) : ℂ))) -
      Complex.exp (-(I * ((2 * J * δk * t : ℝ) : ℂ)))‖ ≤ (J * t / 3) * |δk| ^ 3 := by
  have h1 : -(I * ((tightBindingDisp J (Real.pi / 2 + δk) * t : ℝ) : ℂ)) =
      I * ((-(tightBindingDisp J (Real.pi / 2 + δk) * t) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : -(I * ((2 * J * δk * t : ℝ) : ℂ)) =
      I * ((-(2 * J * δk * t) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2]
  calc ‖Complex.exp (I * ((-(tightBindingDisp J (Real.pi / 2 + δk) * t) : ℝ) : ℂ)) -
        Complex.exp (I * ((-(2 * J * δk * t) : ℝ) : ℂ))‖
      ≤ |-(tightBindingDisp J (Real.pi / 2 + δk) * t) - -(2 * J * δk * t)| :=
        norm_exp_I_sub_le _ _
    _ = |(tightBindingDisp J (Real.pi / 2 + δk) - 2 * J * δk) * t| := by
        rw [← abs_neg]; congr 1; ring
    _ = |tightBindingDisp J (Real.pi / 2 + δk) - 2 * J * δk| * t := by
        rw [abs_mul, abs_of_nonneg ht]
    _ ≤ ((J / 3) * |δk| ^ 3) * t :=
        mul_le_mul_of_nonneg_right (tight_binding_cubic_dispersion_bound J δk hJ) ht
    _ = (J * t / 3) * |δk| ^ 3 := by ring

/-- **Theorem 7 (`L²` ballistic wavepacket dispersion bound):**
    For any finite momentum grid `k : Fin N → ℝ` and normalized wavepacket amplitudes `c : Fin N → ℂ`
    (`∑ m, ‖c m‖^2 = 1`) supported within `|k m - π/2| ≤ κ` (`κ ≥ 0`), the squared `L²` error
    between exact tight-binding evolution and dispersionless ballistic shift at velocity `v_g = 2J`
    is at most `((J * t / 3) * κ^3)^2`. -/
theorem wavepacket_l2_dispersion_error {N : ℕ} (J t κ : ℝ) (hJ : 0 ≤ J) (ht : 0 ≤ t) (_hκ : 0 ≤ κ)
    (k : Fin N → ℝ) (c : Fin N → ℂ)
    (hnorm : ∑ m : Fin N, ‖c m‖ ^ 2 = 1)
    (hsupp : ∀ m : Fin N, c m ≠ 0 → |k m - Real.pi / 2| ≤ κ) :
    ∑ m : Fin N,
      ‖Complex.exp (-(I * ((tightBindingDisp J (k m) * t : ℝ) : ℂ))) * c m -
        Complex.exp (-(I * ((2 * J * (k m - Real.pi / 2) * t : ℝ) : ℂ))) * c m‖ ^ 2 ≤
      ((J * t / 3) * κ ^ 3) ^ 2 := by
  have hterm : ∀ m : Fin N,
      ‖Complex.exp (-(I * ((tightBindingDisp J (k m) * t : ℝ) : ℂ))) * c m -
        Complex.exp (-(I * ((2 * J * (k m - Real.pi / 2) * t : ℝ) : ℂ))) * c m‖ ^ 2 ≤
      ((J * t / 3) * κ ^ 3) ^ 2 * ‖c m‖ ^ 2 := by
    intro m
    by_cases hcm : c m = 0
    · simp [hcm]
    · rw [← sub_mul, norm_mul, mul_pow]
      have hkm : k m = Real.pi / 2 + (k m - Real.pi / 2) := by ring
      have hph := wavepacket_dispersion_phase_error J t (k m - Real.pi / 2) hJ ht
      rw [← hkm] at hph
      have hκ_le : (J * t / 3) * |k m - Real.pi / 2| ^ 3 ≤ (J * t / 3) * κ ^ 3 := by
        have hJt : 0 ≤ J * t / 3 := by positivity
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hsupp m hcm) 3) hJt
      have hph' : ‖Complex.exp (-(I * ((tightBindingDisp J (k m) * t : ℝ) : ℂ))) -
          Complex.exp (-(I * ((2 * J * (k m - Real.pi / 2) * t : ℝ) : ℂ)))‖ ≤
          (J * t / 3) * κ ^ 3 := hph.trans hκ_le
      have hsq : ‖Complex.exp (-(I * ((tightBindingDisp J (k m) * t : ℝ) : ℂ))) -
          Complex.exp (-(I * ((2 * J * (k m - Real.pi / 2) * t : ℝ) : ℂ)))‖ ^ 2 ≤
          ((J * t / 3) * κ ^ 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hph' 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc ∑ m : Fin N,
        ‖Complex.exp (-(I * ((tightBindingDisp J (k m) * t : ℝ) : ℂ))) * c m -
          Complex.exp (-(I * ((2 * J * (k m - Real.pi / 2) * t : ℝ) : ℂ))) * c m‖ ^ 2
      ≤ ∑ m : Fin N, ((J * t / 3) * κ ^ 3) ^ 2 * ‖c m‖ ^ 2 :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ((J * t / 3) * κ ^ 3) ^ 2 * ∑ m : Fin N, ‖c m‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = ((J * t / 3) * κ ^ 3) ^ 2 := by rw [hnorm, mul_one]

end WavepacketDispersion

/-! ### 3. Theorems 7 & 8: Exact Schrieffer–Wolff / 2nd-order RWA & AC Stark shift -/

section SchriefferWolffRWA

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit Schrieffer–Wolff anti-Hermitian generator `S_{ij} = (W_off)_{ij} / (E_i - E_j)`
    for diagonal unperturbed energies `E : n → ℝ`. -/
noncomputable def swGenerator (E : n → ℝ) (W_off : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => if E i = E j then 0 else W_off i j / ((E i - E j : ℝ) : ℂ)

/-- **Theorems 7 & 8 (Schrieffer–Wolff commutator equation):**
    If `(W_off)_{ij} = 0` whenever `E i = E j`, then `H₀ S - S H₀ = W_off` identically,
    where `H₀ = diagonal E`. -/
theorem schrieffer_wolff_commutator (E : n → ℝ) (W_off : Matrix n n ℂ)
    (hoff : ∀ i j, E i = E j → W_off i j = 0) :
    Matrix.diagonal (fun i => (E i : ℂ)) * swGenerator E W_off -
      swGenerator E W_off * Matrix.diagonal (fun i => (E i : ℂ)) = W_off := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, swGenerator]
  by_cases h : E i = E j
  · simp [h, hoff i j h]
  · simp only [h, ↓reduceIte]
    have hne : ((E i - E j : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
    have hrew : (E i : ℂ) * (W_off i j / ((E i - E j : ℝ) : ℂ)) -
        W_off i j / ((E i - E j : ℝ) : ℂ) * (E j : ℂ) =
        W_off i j * (((E i : ℂ) - (E j : ℂ)) / ((E i - E j : ℝ) : ℂ)) := by ring
    rw [hrew]
    have hsub : (E i : ℂ) - (E j : ℂ) = ((E i - E j : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, div_self hne, mul_one]

omit [Fintype n] [DecidableEq n] in
/-- If `W_off` is Hermitian, the Schrieffer–Wolff generator `S` is anti-Hermitian (`Sᴴ = -S`). -/
theorem schrieffer_wolff_skew (E : n → ℝ) (W_off : Matrix n n ℂ) (hW : W_offᴴ = W_off) :
    (swGenerator E W_off)ᴴ = -swGenerator E W_off := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, swGenerator]
  by_cases h : E i = E j
  · have h' : E j = E i := h.symm
    rw [ite_eq_left h', ite_eq_left h, star_zero, neg_zero]
  · have h' : E j ≠ E i := fun heq => h heq.symm
    rw [ite_eq_right h', ite_eq_right h]
    have hWji : star (W_off j i) = W_off i j := by
      have := congr_fun (congr_fun hW i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [star_def, map_div₀, Complex.conj_ofReal, ← star_def, hWji]
    have hneg : ((E j - E i : ℝ) : ℂ) = -((E i - E j : ℝ) : ℂ) := by push_cast; ring
    rw [hneg, div_neg]

omit [DecidableEq n] in
/-- **Theorem 7 (Exact Schrieffer–Wolff AC Stark shift formula):**
    For Hermitian `W_off`, the diagonal entry `(S * W_off)_{ii}` equals the exact real second-order
    AC Stark shift `∑_{k : E k ≠ E i} |(W_off)_{ik}|^2 / (E_i - E_k)`. -/
theorem schrieffer_wolff_stark_shift_formula (E : n → ℝ) (W_off : Matrix n n ℂ)
    (hW : W_offᴴ = W_off) (i : n) :
    (swGenerator E W_off * W_off) i i =
      ((∑ k ∈ Finset.univ.filter (fun k => E k ≠ E i),
        ‖W_off i k‖ ^ 2 / (E i - E k) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [swGenerator]
  by_cases h : E k = E i
  · have h' : E i = E k := h.symm
    rw [ite_eq_left h', ite_eq_right (not_not.mpr h), zero_mul]
  · have h' : E i ≠ E k := fun heq => h heq.symm
    simp only [h, h', ↓reduceIte, ne_eq, not_false_eq_true]
    have hWki : W_off k i = star (W_off i k) := by
      have := congr_fun (congr_fun hW k) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hWki, div_mul_eq_mul_div, star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl

/-- Helper: `HasDerivAt (fun t : ℝ => NormedSpace.exp ((-I * t) • H)) ((-I) • (H * exp((-I*t)•H))) t`
    for any matrix `H`. -/
private lemma hasDerivAt_exp_neg_I_smul (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-(I * (s : ℂ))) • H))
      (((-I) • H) * NormedSpace.exp ((-(I * (t : ℂ))) • H)) t := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-I) • H)))
      (NormedSpace.exp ((t : ℂ) • ((-I) • H)) * ((-I) • H)) (t : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-I) • H) (t : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  have hcomm2 : NormedSpace.exp ((-(I * (t : ℂ))) • H) * ((-I) • H) =
      ((-I) • H) * NormedSpace.exp ((-(I * (t : ℂ))) • H) := by
    have hcommH : Commute H ((-(I * (t : ℂ))) • H) := (Commute.refl H).smul_right _
    have hexpC : Commute H (NormedSpace.exp ((-(I * (t : ℂ))) • H)) :=
      Commute.exp_right hcommH
    calc NormedSpace.exp ((-(I * (t : ℂ))) • H) * ((-I) • H)
        = (-I) • (NormedSpace.exp ((-(I * (t : ℂ))) • H) * H) := by rw [Matrix.mul_smul]
      _ = (-I) • (H * NormedSpace.exp ((-(I * (t : ℂ))) • H)) := by rw [hexpC.eq]
      _ = ((-I) • H) * NormedSpace.exp ((-(I * (t : ℂ))) • H) := by rw [Matrix.smul_mul]
  convert h2 using 1
  · funext u
    congr 1
    rw [smul_smul]
    congr 1
    ring
  · rw [← hcomm2]
    simp [smul_smul, mul_comm]

private lemma hasDerivAt_exp_pos_I_smul (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((I * (s : ℂ)) • H))
      ((NormedSpace.exp ((I * (t : ℂ)) • H)) * (I • H)) t := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H)))
      (NormedSpace.exp ((t : ℂ) • (I • H)) * (I • H)) (t : ℂ) :=
    hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H) (t : ℂ)
  have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  convert h2 using 1
  · funext u; simp [smul_smul, mul_comm]
  · simp [smul_smul, mul_comm]

/-- Unitary matrix exponential of `I * t • H` has L2 operator norm `≤ 1` for Hermitian `H`. -/
private lemma norm_exp_pos_I_herm_le (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    ‖NormedSpace.exp ((I * (t : ℂ)) • H)‖ ≤ 1 := by
  set U := NormedSpace.exp ((I * (t : ℂ)) • H) with hU
  have hstar : Uᴴ = NormedSpace.exp ((-(I * (t : ℂ))) • H) := by
    rw [hU, ← Matrix.exp_conjTranspose, conjTranspose_smul, hH]
    simp [mul_comm]
  have hunit : Uᴴ * U = 1 := by
    rw [hstar, hU, ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H) _) _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hunit] at h2
  have h3 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    simp only [conjTranspose_one, mul_one] at h
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  nlinarith [norm_nonneg U]

private lemma norm_exp_neg_I_herm_le (H : Matrix n n ℂ) (hH : Hᴴ = H) (t : ℝ) :
    ‖NormedSpace.exp ((-(I * (t : ℂ))) • H)‖ ≤ 1 := by
  have h := norm_exp_pos_I_herm_le H hH (-t)
  have heq : (-(I * (t : ℂ))) • H = (I * ((-t : ℝ) : ℂ)) • H := by push_cast; congr 1; ring
  rw [heq]
  exact h

/-- **Theorems 7 & 8 (Exact 2nd-order RWA / Schrieffer–Wolff unitary evolution error bound):**
    Let `H₀, W_res, W_off` be finite-dimensional Hermitian matrices and `S` satisfy the exact
    Schrieffer–Wolff commutator equation `H₀ S - S H₀ = W_off`. Then for all `t ≥ 0`:
    `‖exp(-i t (H₀ + W_res + W_off)) - exp(-i t (H₀ + W_res))‖`
    `  ≤ 2 ‖S‖ + t (‖W_res S - S W_res‖ + ‖S W_off‖)`. -/
theorem rwa_schrieffer_wolff_evolution_bound
    (H0 W_res W_off S : Matrix n n ℂ)
    (hH0 : H0ᴴ = H0) (hWr : W_resᴴ = W_res) (hWo : W_offᴴ = W_off)
    (hSW : H0 * S - S * H0 = W_off)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-(I * (t : ℂ))) • (H0 + W_res + W_off)) -
      NormedSpace.exp ((-(I * (t : ℂ))) • (H0 + W_res))‖ ≤
      2 * ‖S‖ + t * (‖W_res * S - S * W_res‖ + ‖S * W_off‖) := by
  let H_eff := H0 + W_res
  let H_full := H0 + W_res + W_off
  have hHeff : H_effᴴ = H_eff := by
    simp only [H_eff, Matrix.conjTranspose_add, hH0, hWr]
  have hHfull : H_fullᴴ = H_full := by
    simp only [H_full, Matrix.conjTranspose_add, hH0, hWr, hWo]
  let U_eff : ℝ → Matrix n n ℂ := fun s => NormedSpace.exp ((-(I * (s : ℂ))) • H_eff)
  let U_eff_inv : ℝ → Matrix n n ℂ := fun s => NormedSpace.exp ((I * (s : ℂ)) • H_eff)
  let U_full : ℝ → Matrix n n ℂ := fun s => NormedSpace.exp ((-(I * (s : ℂ))) • H_full)
  let F : ℝ → Matrix n n ℂ := fun s => U_eff_inv s * ((1 + S) * U_full s)
  -- Exact derivative of F(s) = U_eff_inv(s) * (1 + S) * U_full(s)
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F (I • (U_eff_inv s * (((W_res * S - S * W_res) - S * W_off) * U_full s))) s := by
    intro s
    have h1 := hasDerivAt_exp_pos_I_smul H_eff s
    have h2 := hasDerivAt_exp_neg_I_smul H_full s
    have h2' : HasDerivAt (fun u => (1 + S) * U_full u) ((1 + S) * (((-I) • H_full) * U_full s)) s :=
      h2.const_mul (1 + S)
    have hprod := h1.mul h2'
    convert hprod using 1
    -- Algebra: H_eff (1 + S) - (1 + S) H_full = (H0 S - S H0 - W_off) + (W_res S - S W_res) - S W_off
    have halg : H_eff * (1 + S) - (1 + S) * H_full = (W_res * S - S * W_res) - S * W_off := by
      have hsub : H_eff * (1 + S) - (1 + S) * H_full =
          (H0 * S - S * H0 - W_off) + (W_res * S - S * W_res) - S * W_off := by
        simp only [H_eff, H_full]
        noncomm_ring
      rw [hsub, hSW, sub_self, zero_add]
    calc I • (U_eff_inv s * (((W_res * S - S * W_res) - S * W_off) * U_full s))
        = I • (U_eff_inv s * ((H_eff * (1 + S) - (1 + S) * H_full) * U_full s)) := by rw [halg]
      _ = U_eff_inv s * (I • H_eff) * ((1 + S) * U_full s) +
          U_eff_inv s * ((1 + S) * (((-I) • H_full) * U_full s)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_neg,
              Matrix.neg_mul, sub_mul, mul_sub, smul_sub, Matrix.mul_assoc]
            abel
  -- Bound the derivative norm uniformly on [0, t]
  have hF_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖I • (U_eff_inv s * (((W_res * S - S * W_res) - S * W_off) * U_full s))‖ ≤
        ‖W_res * S - S * W_res‖ + ‖S * W_off‖ := by
    intro s _
    rw [norm_smul, Complex.norm_I, one_mul]
    have hu1 : ‖U_eff_inv s‖ ≤ 1 := norm_exp_pos_I_herm_le H_eff hHeff s
    have hu2 : ‖U_full s‖ ≤ 1 := norm_exp_neg_I_herm_le H_full hHfull s
    have hmid : ‖(W_res * S - S * W_res) - S * W_off‖ ≤
        ‖W_res * S - S * W_res‖ + ‖S * W_off‖ := norm_sub_le _ _
    calc ‖U_eff_inv s * (((W_res * S - S * W_res) - S * W_off) * U_full s)‖
        ≤ ‖U_eff_inv s‖ * ‖((W_res * S - S * W_res) - S * W_off) * U_full s‖ := norm_mul_le _ _
      _ ≤ 1 * (‖(W_res * S - S * W_res) - S * W_off‖ * ‖U_full s‖) := by
          gcongr
          exact norm_mul_le _ _
      _ ≤ 1 * ((‖W_res * S - S * W_res‖ + ‖S * W_off‖) * 1) := by gcongr
      _ = ‖W_res * S - S * W_res‖ + ‖S * W_off‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hF_deriv s).hasDerivWithinAt) hF_bound (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm] at hmvt
  -- Relate F(t) - F(0) to U_full(t) - U_eff(t)
  have hF0 : F 0 = 1 + S := by
    simp [F, U_eff_inv, U_full]
  have hinv_eff : U_eff t * U_eff_inv t = 1 := by
    simp only [U_eff, U_eff_inv]
    rw [← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_eff) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hdecomp : U_full t - U_eff t =
      U_eff t * (F t - F 0) + U_eff t * S - S * U_full t := by
    rw [hF0]
    have hmul : U_eff t * F t = (1 + S) * U_full t := by
      simp only [F]
      rw [← Matrix.mul_assoc, hinv_eff, one_mul]
    rw [mul_sub, hmul]
    noncomm_ring
  have hu_eff : ‖U_eff t‖ ≤ 1 := norm_exp_neg_I_herm_le H_eff hHeff t
  have hu_full : ‖U_full t‖ ≤ 1 := norm_exp_neg_I_herm_le H_full hHfull t
  calc ‖U_full t - U_eff t‖
      = ‖U_eff t * (F t - F 0) + U_eff t * S - S * U_full t‖ := by rw [hdecomp]
    _ ≤ ‖U_eff t * (F t - F 0) + U_eff t * S‖ + ‖S * U_full t‖ := norm_sub_le _ _
    _ ≤ (‖U_eff t * (F t - F 0)‖ + ‖U_eff t * S‖) + ‖S * U_full t‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖U_eff t‖ * ‖F t - F 0‖ + ‖U_eff t‖ * ‖S‖) + ‖S‖ * ‖U_full t‖ := by
        gcongr <;> exact norm_mul_le _ _
    _ ≤ (1 * (t * (‖W_res * S - S * W_res‖ + ‖S * W_off‖)) + 1 * ‖S‖) + ‖S‖ * 1 := by
        gcongr
    _ = 2 * ‖S‖ + t * (‖W_res * S - S * W_res‖ + ‖S * W_off‖) := by ring

end SchriefferWolffRWA

/-! ### 4. Theorem 8: Star-graph secular equation, overlaps & Jacobian invertibility -/

section StarGraph

/-- Rank-1 star-graph single-particle Hamiltonian on `Option (Fin m)`:
    `none` is the bare impurity orbital (energy `ε₀`), `some p` is bath mode `p` (energy `ε p`,
    hybridization `V p`). -/
def starGraphMatrix {m : ℕ} (ε₀ : ℝ) (ε V : Fin m → ℝ) :
    Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  fun i j =>
    match i, j with
    | none, none => (ε₀ : ℂ)
    | none, some q => (V q : ℂ)
    | some p, none => (V p : ℂ)
    | some p, some q => if p = q then (ε p : ℂ) else 0

/-- **Theorem 8 (Exact star-graph secular equation & dressed eigenmode overlap):**
    For any eigenpair `(λ, ψ)` of `starGraphMatrix ε₀ ε V` with `λ ≠ ε p` for all `p` and
    nonzero impurity amplitude `ψ none ≠ 0`:
    1. Exact dressed overlap ratio: `ψ (some p) = (V p / (λ - ε p)) * ψ none` for all `p`.
    2. Exact secular equation: `λ - ε₀ = ∑ p, V_p^2 / (λ - ε p)`. -/
theorem star_graph_secular_and_overlap {m : ℕ} (ε₀ : ℝ) (ε V : Fin m → ℝ)
    (lam : ℂ) (ψ : Option (Fin m) → ℂ)
    (heig : starGraphMatrix ε₀ ε V *ᵥ ψ = lam • ψ)
    (hsep : ∀ p : Fin m, lam ≠ (ε p : ℂ))
    (hloc : ψ none ≠ 0) :
    (∀ p : Fin m, ψ (some p) = ((V p : ℂ) / (lam - (ε p : ℂ))) * ψ none) ∧
    lam - (ε₀ : ℂ) = ∑ p : Fin m, ((V p : ℂ) ^ 2 / (lam - (ε p : ℂ))) := by
  have hrow_bath : ∀ p : Fin m,
      (V p : ℂ) * ψ none + (ε p : ℂ) * ψ (some p) = lam * ψ (some p) := by
    intro p
    have hp := congr_fun heig (some p)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, starGraphMatrix] at hp
    have hsum : ∑ q : Fin m, (if p = q then (ε p : ℂ) else 0) * ψ (some q) =
        (ε p : ℂ) * ψ (some p) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp.symm]
      · intro hp'
        exact absurd (Finset.mem_univ p) hp'
    rw [hsum] at hp
    exact hp
  have hoverlap : ∀ p : Fin m, ψ (some p) = ((V p : ℂ) / (lam - (ε p : ℂ))) * ψ none := by
    intro p
    have hp := hrow_bath p
    have hne : lam - (ε p : ℂ) ≠ 0 := sub_ne_zero.mpr (hsep p)
    have hmul : ψ (some p) * (lam - (ε p : ℂ)) = (V p : ℂ) * ψ none := by linear_combination -hp
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    exact hmul
  refine ⟨hoverlap, ?_⟩
  have hrow0 := congr_fun heig none
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_option, starGraphMatrix] at hrow0
  have hsub : (lam - (ε₀ : ℂ)) * ψ none =
      (∑ p : Fin m, ((V p : ℂ) ^ 2 / (lam - (ε p : ℂ)))) * ψ none := by
    rw [Finset.sum_mul]
    have hsum_eq : ∑ p : Fin m, (V p : ℂ) * ψ (some p) =
        ∑ p : Fin m, ((V p : ℂ) ^ 2 / (lam - (ε p : ℂ))) * ψ none := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hoverlap p]
      ring
    rw [← hsum_eq]
    linear_combination -hrow0
  exact mul_right_cancel₀ hloc hsub

/-- **Levy–Desplanques strict diagonal dominance:**
    Any real square matrix `J` satisfying `∑_{q ≠ p} |J p q| < |J p p|` for every row `p`
    is invertible (`IsUnit J`). -/
theorem strict_diag_dominant_isUnit {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (hdom : ∀ p : Fin m, ∑ q ∈ Finset.univ.erase p, |J p q| < |J p p|) :
    IsUnit J := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hker : ∀ v : Fin m → ℝ, J *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv0
      ext p
      exact absurd (Finset.mem_univ p) (by simp [hempty])
    obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image Finset.univ (fun q => |v q|) hne
    have hvp_pos : 0 < |v p| := by
      by_contra hle
      push Not at hle
      apply hv0
      ext q
      have hq := hpmax q (Finset.mem_univ q)
      exact abs_nonpos_iff.mp (hq.trans hle)
    have hrow := congr_fun hv p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hrow
    have heq : J p p * v p = - ∑ q ∈ Finset.univ.erase p, J p q * v q := by linarith
    have habs : |J p p| * |v p| ≤ (∑ q ∈ Finset.univ.erase p, |J p q|) * |v p| := by
      calc |J p p| * |v p|
          = |J p p * v p| := (abs_mul _ _).symm
        _ = |∑ q ∈ Finset.univ.erase p, J p q * v q| := by rw [heq, abs_neg]
        _ ≤ ∑ q ∈ Finset.univ.erase p, |J p q * v q| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ Finset.univ.erase p, |J p q| * |v q| := by
            refine Finset.sum_congr rfl fun q _ => abs_mul _ _
        _ ≤ ∑ q ∈ Finset.univ.erase p, |J p q| * |v p| :=
            Finset.sum_le_sum fun q _ =>
              mul_le_mul_of_nonneg_left (hpmax q (Finset.mem_univ q)) (abs_nonneg _)
        _ = (∑ q ∈ Finset.univ.erase p, |J p q|) * |v p| := by rw [← Finset.sum_mul]
    have hlt := mul_lt_mul_of_pos_right (hdom p) hvp_pos
    linarith
  -- Injectivity of `mulVecLin` on finite-dimensional space implies `det J ≠ 0`
  have hinj : Function.Injective J.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact hker v hv
  have hdet0 : J.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hker v hv_ker)
  exact isUnit_iff_ne_zero.mpr hdet0

/-- **Theorem 8 (Star-graph Jacobian invertibility):**
    For the Hellmann–Feynman Jacobian `J_{pq} = |ψ_p(q)|^2` (`J_{pq} ≥ 0`, `∑_q J_{pq} ≤ 1`)
    of a star-graph bath whose dressed eigenstates have impurity/off-diagonal leakage
    `1 - J_{pp} < 1/2` (i.e. `J_{pp} > 1/2`, satisfied whenever `V/Δ ≪ 1`), `J` is strictly
    diagonally dominant and hence invertible (`IsUnit J`). -/
theorem star_graph_jacobian_invertible {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (hnonneg : ∀ p q, 0 ≤ J p q)
    (hrow_le : ∀ p, ∑ q : Fin m, J p q ≤ 1)
    (hdiag : ∀ p, (1 / 2 : ℝ) < J p p) :
    IsUnit J := by
  refine strict_diag_dominant_isUnit J fun p => ?_
  have hsum_eq : ∑ q ∈ Finset.univ.erase p, |J p q| = (∑ q : Fin m, J p q) - J p p := by
    have h1 : ∑ q ∈ Finset.univ.erase p, |J p q| = ∑ q ∈ Finset.univ.erase p, J p q :=
      Finset.sum_congr rfl fun q _ => abs_of_nonneg (hnonneg p q)
    rw [h1]
    have h2 := Finset.add_sum_erase Finset.univ (fun q => J p q) (Finset.mem_univ p)
    linarith
  rw [hsum_eq, abs_of_nonneg (hnonneg p p)]
  linarith [hrow_le p, hdiag p]

end StarGraph

end ImpurityComplexity
