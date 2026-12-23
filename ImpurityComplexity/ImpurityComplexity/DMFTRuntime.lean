import ImpurityComplexity.DMFTRuntimeStep

/-!
# The running time of the DMFT iteration

`dmft_runtime` is the running time of Theorem 6(b) for an impurity with a constant Hamiltonian, in
terms of the number `M` of modes that represent the iterates: `R + 1 = O(log(1/δ))` calls of the
program of `solve_step`, with accuracy `δ/4`, give the Green's function of the fixed point up to
`δ`, uniformly on the contour. What is assumed about the iterates is that the function handed to the
next step reproduces the computed Green's function up to `δ/4` and is the hybridization function of
a bath that comes with a quadrature with `M` nodes.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange Hyb Arith
open scoped Matrix.Norms.L2Operator

universe u

/-- Every pair of points of the contour belongs to an arrangement. -/
lemma exists_pt {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (q : CT (kel hT hβ) × CT (kel hT hβ)) :
    ∃ (a : Arr) (sw : Bool) (p : Pts T β a), IsPt sw p.1 (q.1.1, q.2.1) := by
  have h1 : (0 : ℝ) ≤ q.1.1 ∧ q.1.1 ≤ 2 * T + β := q.1.2
  have h2 : (0 : ℝ) ≤ q.2.1 ∧ q.2.1 ≤ 2 * T + β := q.2.2
  rcases le_or_gt q.2.1 q.1.1 with h | h
  · obtain ⟨a, ha⟩ := Arr.exists_ok h2.1 h h1.2
    exact ⟨a, false, ⟨(q.1.1, q.2.1), ha⟩, by simp [IsPt]⟩
  · obtain ⟨a, ha⟩ := Arr.exists_ok h1.1 h.le h2.2
    exact ⟨a, true, ⟨(q.2.1, q.1.1), ha⟩, by simpa [IsPt] using h⟩

/-- The number of iterations is `O(log(1/δ))`. -/
lemma iterations_le {q δ : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    (⌈Real.log (1 / (δ / 2)) / Real.log (1 / q)⌉₊ : ℝ) ≤ Real.log (2 / δ) + 1 := by
  have e : 1 / (δ / 2) = 2 / δ := by field_simp
  have h2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  rw [e]
  have hx : Real.log (2 / δ) / Real.log (1 / q) ≤ Real.log (2 / δ) ∧
      0 ≤ Real.log (2 / δ) / Real.log (1 / q) := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h]; simp [h2]
    · have h4 : 1 ≤ Real.log (1 / q) := by
        have h5 : Real.log 4 ≤ Real.log (1 / q) := Real.log_le_log (by norm_num) (by
          rw [le_div_iff₀ h]; linarith)
        have h6 : (4 : ℝ) = 2 ^ 2 := by norm_num
        have h7 := Real.log_two_gt_d9
        rw [h6, Real.log_pow] at h5
        push_cast at h5
        linarith
      exact ⟨div_le_self h2 h4, by positivity⟩
  exact (Nat.ceil_lt_add_one hx.2).le.trans (by linarith [hx.1])

/-- **The running time of Theorem 6(b).** Let `q = 4 m t² (2T + β)² ≤ 1/4`, `δ < 1/2` and `R = ⌈log
    (2/δ) / log (1/q)⌉`. For families `Ω` of impurity Hamiltonians `h`, `‖h‖ ≤ B`, and for each step
    `r ≤ R` an `ε`-quadrature with `M` nodes, `ε = δ/(64 m² (2T + β)²)`, of a discrete bath with any
    number of levels, there are programs, one for each of the twelve arrangements of two points of
    the contour and each step, with outputs `out r`, such that: every run of a program with rounding
    stays within `δ/4` of the exact one; the numbers `n r` of operations add up to at most `(log
    (2/δ) + 2) 2^m 4^(m (M + 1)) X^K` for one evaluation in every step, and `X^K` bits suffice, `X =
    4 (m + 1) L (1 + B) Q/δ`. If the iterates `Δt` start at `0`, if `Δt (r + 1) = t² Gt r` for a
    function `Gt r` that agrees with the computed values `out r` up to `δ/4` at all pairs of points
    of the contour, and if `Δt r` is the hybridization function of the bath of step `r`, then the
    iterates stay in the ball `m ‖Δ‖₁ ≤ 1/8`, and the values `out R` computed in the last step are
    within `δ` of the Green's function of the unique fixed point `Δs` in this ball, at all pairs of
    points of the contour, the imaginary leg included. `K` is a universal constant. -/
theorem dmft_runtime : ∃ K : ℕ, ∀ (m M : ℕ) (T β L δ Q B t : ℝ) (hT : 0 < T) (hβ : 0 ≤ β), 1 ≤ L →
    2 * T + β ≤ L → 0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B →
    4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4 → ∀ (R : ℕ), R = ⌈Real.log (1 / (δ / 2)) /
      Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊ → ∀ (Ω : Type u)
      (h : Ω → IOp m) (hh : ∀ ω, (h ω).IsHermitian) (H : ∀ ω, pp m * h ω = h ω * pp m)
      (α₀ : Fin m) (z : ℕ → Ω → Fin M → ℂ) (W : ℕ → Ω → Fin M → Matrix (Fin m) (Fin m) ℂ)
      (k : ℕ → Ω → ℕ) (e : ∀ r ω, Fin (k r ω) → ℝ) (v : ∀ r ω, Fin (k r ω) → ℂ),
      (∀ ω, ‖h ω‖ ≤ B) → (∀ r ≤ R, NodeData₀ 0 T L Q (fun _ : Ω => β) (z r) (W r)) →
      (∀ r ≤ R, ∀ ω, Fam.Close (physFam (chD (h ω) (e r ω) (v r ω)))
        (nodeFam (z r ω) (W r ω)) β T (δ / (64 * m ^ 2 * (2 * T + β) ^ 2))) →
      ∃ (out : ℕ → ∀ a : Arr, Bool → Ω × Pts T β a → ℂ) (n b : ℕ → Arr → Bool → ℕ),
        (∀ r ≤ R, ∀ a sw,
          LevelBits (stepInputs h H α₀ sw T β a (z r) (W r)) {out r a sw} (n r a sw) (b r a sw)
            (δ / 4) ∧ (b r a sw : ℝ) ≤ (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K) ∧
        (∀ (a : ℕ → Arr) (sw : ℕ → Bool), ∑ r ∈ Finset.range (R + 1), (n r (a r) (sw r) : ℝ) ≤
          (Real.log (2 / δ) + 2) *
            (2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K)) ∧
        ∀ (ω : Ω) (Δt : ℕ → L1C (kel hT hβ)) (Gt : ℕ → BM (CT (kel hT hβ))), Δt 0 = 0 →
          (∀ r ≤ R, ker (kel hT hβ) (Δt r) =ᵐ[cm2 (kel hT hβ)]
            Hyb.bathK (kel hT hβ) (e r ω) (v r ω)) →
          (∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r)) →
          (∀ r < R, ∀ (q : CT (kel hT hβ) × CT (kel hT hβ)) (a : Arr) (sw : Bool)
            (p : Pts T β a), IsPt sw p.1 (q.1.1, q.2.1) →
              ‖(Gt r).1 q - out r a sw (ω, p)‖ ≤ δ / 4) →
          let G := eqG hT hβ (h ω) (hh ω) (H ω) α₀
          ∃! Δs : L1C (kel hT hβ), (m * ‖Δs‖ ≤ 1 / 8 ∧ t ^ 2 • inc (kel hT hβ) (G Δs) = Δs) ∧
            (∀ r ≤ R, m * ‖Δt r‖ ≤ 1 / 8) ∧ ‖G (Δt R) - G Δs‖ ≤ δ / 2 ∧
            ∀ (q : CT (kel hT hβ) × CT (kel hT hβ)) (a : Arr) (sw : Bool) (p : Pts T β a),
              IsPt sw p.1 (q.1.1, q.2.1) → ‖out R a sw (ω, p) - (G Δs).1 q‖ ≤ δ := by
  obtain ⟨K, hK⟩ := solve_step.{u}
  refine ⟨K, fun m M T β L δ Q B t hT hβ hL hTL hδ hδ2 hQ hM hB hq R hR Ω h hh H α₀ z W k e v hhB A
    hc => ?_⟩
  set C : ℝ := 2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K with hCdef
  have hC0 : 0 ≤ C := by
    have : 0 ≤ 4 * ((m : ℝ) + 1) * L * (1 + B) * Q / δ := by positivity
    positivity
  have h1 : ∀ (r : ℕ) (a : Arr) (sw : Bool), ∃ (out : Ω × Pts T β a → ℂ) (n b : ℕ), r ≤ R →
      LevelBits (stepInputs h H α₀ sw T β a (z r) (W r)) {out} n b (δ / 4) ∧ (n : ℝ) ≤ C ∧
        (b : ℝ) ≤ (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        ∀ (y : Ω × Pts T β a) (Δ : L1C (kel hT hβ)), ker (kel hT hβ) Δ =ᵐ[cm2 (kel hT hβ)]
          Hyb.bathK (kel hT hβ) (e r y.1) (v r y.1) →
          ∀ q : CT (kel hT hβ) × CT (kel hT hβ), IsPt sw y.2.1 (q.1.1, q.2.1) →
            ‖out y - (eqG hT hβ (h y.1) (hh y.1) (H y.1) α₀ Δ).1 q‖ ≤ δ / 4 := by
    intro r a sw
    by_cases hr : r ≤ R
    · obtain ⟨out, n, b, r1, -, r3, r4, r5⟩ := hK m M T β L δ Q B hT hβ hL hTL hδ hδ2 hQ hM hB Ω h
        hh H α₀ (z r) (W r) (k r) (e r) (v r) hhB (A r hr) (hc r hr) a sw
      exact ⟨out, n, b, fun _ => ⟨r1, r3, r4, r5⟩⟩
    · exact ⟨fun _ => 0, 0, 0, fun h => absurd h hr⟩
  choose out n b hout using h1
  refine ⟨out, n, b, fun r hr a sw => ⟨(hout r a sw hr).1, (hout r a sw hr).2.2.1⟩,
    fun a sw => ?_, fun ω Δt Gt h0 hker hΔt hGt => ?_⟩
  · have hq0 : 0 ≤ 4 * m * t ^ 2 * (2 * T + β) ^ 2 := by positivity
    have hR' := iterations_le hq0 hq hδ hδ2
    rw [← hR] at hR'
    calc _ ≤ ∑ _r ∈ Finset.range (R + 1), C := Finset.sum_le_sum fun r hr =>
          (hout r _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).2.1
      _ = ((R : ℝ) + 1) * C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC0
  · intro G
    have hsolve : ∀ r ≤ R, ∀ (q : CT (kel hT hβ) × CT (kel hT hβ)) (a : Arr) (sw : Bool)
        (p : Pts T β a), IsPt sw p.1 (q.1.1, q.2.1) →
          ‖out r a sw (ω, p) - (G (Δt r)).1 q‖ ≤ δ / 4 := fun r hr q a sw p hp =>
      (hout r a sw hr).2.2.2 (ω, p) (Δt r) (hker r hr) q hp
    have hG : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ δ / 2 := fun r hr => by
      refine lp.norm_le_of_forall_le (by positivity) fun q => ?_
      obtain ⟨a, sw, p, hp⟩ := exists_pt hT hβ q
      have a1 := hGt r hr q a sw p hp
      have a2 := hsolve r hr.le q a sw p hp
      refine (norm_sub_le_norm_sub_add_norm_sub ((Gt r).1 q) (out r a sw (ω, p)) _).trans ?_
      linarith
    let S : Imp hT hβ m := fockSys (kel hT hβ) (h ω) (hh ω) (H ω)
    let hs : S.Nil := fockSys_nil (kel hT hβ) (h ω) (hh ω) (H ω)
    obtain ⟨Δs, ⟨hb, hf⟩, huniq⟩ := (dmft_driven_fixed (Drive.static S) hs α₀ (t := t)
      (hq.trans (by norm_num))).2.2
    have hconv := dmft_driven_converges (Drive.static S) hs α₀ (t := t) (δ := δ / 2) (η := δ / 2)
      hq (by positivity) (by linarith) (by nlinarith) hb hf hR h0 hG hΔt
    refine ⟨Δs, ⟨⟨hb, hf⟩, hconv.1, hconv.2, fun q a sw p hp => ?_⟩, fun Δ' h' => huniq Δ' h'.1⟩
    have a1 := hsolve R le_rfl q a sw p hp
    have a2 : ‖(G (Δt R)).1 q - (G Δs).1 q‖ ≤ δ / 2 :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (G (Δt R) - G Δs).1 q).trans hconv.2
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((G (Δt R)).1 q) _).trans ?_
    linarith

/-- **Quasipolynomial time.** If the iterates have quadratures with `M ≤ κ log² X` nodes, the bound
    of `dmft_runtime` on the total number of operations is at most `exp((K + 1 + m (2 κ + 3)) log²
    X)`, `X = 4 (m + 1) L (1 + B) Q/δ`. -/
theorem runtime_exp {m M K : ℕ} (hm : 0 < m) {L B Q δ κ : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hQ : 1 ≤ Q)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hM : (M : ℝ) ≤ κ * Real.log (4 * (m + 1) * L * (1 + B) * Q / δ) ^ 2) :
    (Real.log (2 / δ) + 2) *
        (2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K) ≤
      Real.exp ((K + 1 + m * (2 * κ + 3)) *
        Real.log (4 * (m + 1) * L * (1 + B) * Q / δ) ^ 2) := by
  set X := 4 * ((m : ℝ) + 1) * L * (1 + B) * Q / δ with hX
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hXδ : 8 / δ ≤ X := by
    rw [hX]
    gcongr
    calc (8 : ℝ) = 4 * (1 + 1) * 1 * (1 + 0) * 1 := by norm_num
      _ ≤ _ := by gcongr
  have h2 : 2 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have h8 : 8 / δ = 8 * (1 / δ) := by ring
  have hX16 : 16 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set l := Real.log X with hl
  have hl1 : 1 ≤ l := by
    have h5 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) (by linarith)
    have h6 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h7 := Real.log_two_gt_d9
    rw [h6, Real.log_pow] at h5
    push_cast at h5
    linarith
  have hll : l ≤ l ^ 2 := by nlinarith
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have a1 : Real.log (2 / δ) + 2 ≤ Real.exp l := by
    rw [hl, Real.exp_log hX0]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 / δ by positivity)
    have h4 : 2 / δ = 2 * (1 / δ) := by ring
    linarith
  have a2 : (2 : ℝ) ^ m * 4 ^ (m * (M + 1)) ≤ Real.exp (m * (2 * M + 3)) := by
    have h3 : (4 : ℝ) ^ (m * (M + 1)) = 2 ^ (2 * (m * (M + 1))) := by
      rw [pow_mul (2 : ℝ) 2 (m * (M + 1))]; norm_num
    rw [h3, ← pow_add]
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ (m + 2 * (m * (M + 1))) ≤ Real.exp 1 ^ (m + 2 * (m * (M + 1))) := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1; push_cast; ring
  have a3 : X ^ K = Real.exp (K * l) := by rw [Real.exp_natCast_mul, hl, Real.exp_log hX0]
  have h0 : 0 ≤ Real.log (2 / δ) + 2 := by
    have := Real.log_nonneg (show 1 ≤ 2 / δ by rw [le_div_iff₀ hδ]; linarith)
    linarith
  calc _ ≤ Real.exp l * (Real.exp (m * (2 * M + 3)) * Real.exp (K * l)) := by
        rw [a3]; gcongr
    _ = Real.exp (l + (m * (2 * M + 3) + K * l)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.mpr ?_
      have b1 : (m : ℝ) * (2 * M + 3) ≤ m * (2 * (κ * l ^ 2) + 3 * l ^ 2) := by gcongr; linarith
      have b2 : (K : ℝ) * l ≤ K * l ^ 2 := by gcongr
      nlinarith

end ImpurityComplexity.Folds
