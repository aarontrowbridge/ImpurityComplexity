import ImpurityComplexity.GroundClose

/-!
# Theorem 2: the ground state of an impurity in a gapped continuous bath

`theorem_two`: for a sectorial density `Γ ≥ 0` in the band `Δ ≤ |ω| ≤ E`, `Δ > 0`, the ground-state
correlator of every discrete bath close enough to `Γ` is given to error `δ` by one auxiliary model.
The model depends only on `Γ`, `Λ`, `h`, `T`, `g` and `δ`; its sizes are `O(log X)`, `O(log² X)` or
powers of `X = (2 + T + 1/g)/δ`.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Exchange DiscreteModel GappedHam Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- **Theorem 2.** Let `Γ ≥ 0` be sectorial and zero outside the band `Δ ≤ |ω| ≤ E`, `Δ > 0`. There is
    a constant `K` such that for all `T ≥ 0`, gaps `g > 0`, `δ < 1/2` and impurity Hamiltonians
    `0 ≤ h ≤ Λ` with a zero mode, with `X = (2 + T + 1/g)/δ`: there are `n₀ ≤ K log X` powers of
    `ξ`, `M` ancilla modes with rows `U` of column sums at most `u ≤ X^K`, a cutoff `k ≤ K log X`, a
    rule `q` with at most `K log² X` nodes and a state `σ` of impurity and ancillas, such that the
    invariant sector has dimension at most `X^K` and the auxiliary correlator `auxGround` has error
    at most `δ` for the ground state of every discrete bath close enough to `Γ` with many-body gap
    `g`, all `‖A‖, ‖B‖ ≤ 1` and `0 ≤ t ≤ T`. -/
theorem theorem_two {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
        (∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op h χ = 0) →
        ∃ (n₀ M k : ℕ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (hu : 0 < u)
          (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (q : List (ℂ × ℂ))
          (σ : Matrix (Kept m M k) (Kept m M k) ℂ),
          (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
          (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
          (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
          u ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
            ((2 + T + 1 / g) / δ) ^ K ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧
          ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
            ∀ P₀ e₀, IsGround (op D.Ham) P₀ e₀ g → P₀ ≠ 0 →
            ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
              ‖corr D.Ham (imp A) (imp B) P₀ t -
                auxGround Γ q E k U hu hU h hh (fill k σ) A B ht‖ ≤ δ := by
  have hi := integrable_sectorial G
  have hE0 : 0 < E := hΔ.trans_le hE
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hv0 : 0 ≤ vΓ Γ := zero_le_one.trans hv1
  obtain ⟨Kq, hKq, hrule⟩ := quench_rule G
  obtain ⟨K, hK, hsize⟩ := size_params (m := m) hΔ hE hΛ hv0 hKq.le
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 h hh h1 h2 ⟨χ, hχ, hχ0⟩ => ?_⟩
  have hd : Dom T g δ := ⟨hT, hg, hδ, hδ2⟩
  obtain ⟨hℓ4, hs0, hs1, hq0, hq1, hW, hεq⟩ := small_params (m := m) hΔ hE hΛ hv0 hd
  obtain ⟨hn, hk, hqlen, huX, hcard⟩ := hsize T g δ hd
  set v := vΓ Γ
  set n₀ := n0P Δ E Λ v T g δ
  set k := kP Δ E Λ v T g δ
  set ℓ := ellP Δ E Λ v T g δ
  set s := sP m Δ E Λ v T g δ
  set εq := eqP m Δ E Λ v T g δ
  set u := uP m Δ E Λ v T g δ
  obtain ⟨q, hql, -, hq⟩ := hrule εq hq0 hq1
  obtain ⟨M, U, hMN, hO⟩ := exists_orbData (gramΓ_posSemidef hi hp h0 hΔ hE (n₀ := n₀))
    (ϑ := s ^ 2) (by positivity)
  have hk0 : 0 < k := by
    have := one_le_cutoffConst hΔ hE hΛ hv0
    have := one_le_div_log hℓ4
    exact Nat.ceil_pos.mpr (by positivity)
  have hTm : (keep k (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))).IsHermitian :=
    (statH_herm h1.1 _ (emomΓ_isHermitian hi hp h0 hΔ hE)).submatrix _
  have : Nonempty (Kept m M k) := ⟨⟨(∅, ∅), by simpa using hk0⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hTm g
  have hu0 : 0 < u := by show 0 < 2 * ((Nch m n₀ : ℝ) + 1) / s; positivity
  have hMN' : (M : ℝ) ≤ Nch m n₀ := by exact_mod_cast hMN
  have hU : ∀ c, ∑ a, ‖U a c‖ ≤ u := fun c => by
    calc ∑ a, ‖U a c‖ ≤ ∑ _a : Fin M, 1 / s := Finset.sum_le_sum fun a _ => by
          have := hO.bound a c; rwa [Real.sqrt_sq hs0.le] at this
      _ = M / s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((Nch m n₀ : ℝ) + 1) / s := by gcongr; linarith
  have hu2 : 2 * Nch m n₀ / s ≤ u := by
    show _ ≤ 2 * ((Nch m n₀ : ℝ) + 1) / s; gcongr; linarith
  have htr := spectral_trace_ne_zero hg hl hP
  obtain ⟨-, hσ, hσ1⟩ := spectral_state hP htr
  have hX : 0 < (2 + T + 1 / g) / δ := by positivity
  have hpow : ∀ y : ℝ, y ≤ Real.exp (K * lxg T g δ) → y ≤ ((2 + T + 1 / g) / δ) ^ K :=
    fun y hy => by rw [Real.rpow_def_of_pos hX, mul_comm]; exact hy
  refine ⟨n₀, M, k, U, u, hu0, hU, q, Ph.trace⁻¹ • Ph, hn, hMN, hk, hql.trans hqlen, hpow _ huX,
    ?_, hσ, hσ1, ?_⟩
  · refine hpow _ (le_trans ?_ (hcard M q.length hMN hql))
    have h3 := card_sec_le (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k
    have h4 : Fintype.card (Occ m M) = 2 ^ m * 2 ^ M := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, Fintype.card_fin,
        Fintype.card_fin]
    have h5 : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
      rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [h4, h5] at h3
    exact_mod_cast h3
  · exact ground_close hi hp h0 hΔ hE hΛ hT hg hδ hδ2 hs0 hs1 hO hu0 hU hu2 hℓ4 (Nat.le_ceil _) hk0
      hW hh h1 h2 hχ hχ0 hl hP hq0.le (fun L D ε' hD => (hq (Nch m n₀) gch (gφ E) (gφ' E)).2 Δ E _ _
        T ε' hΔ (by positivity) (by positivity) (fun c => mult_gφ hΔ hE0 c) L D hD) hεq

end ImpurityComplexity.Quench
