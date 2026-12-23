import ImpurityComplexity.GroundClusterClose
import ImpurityComplexity.GroundLimit

/-!
# Theorem 2 for clusters of low energies

`theorem_two_cluster`: Theorem 2 for every discrete bath close enough to `Γ` and every cluster of
energies with gap `g` whose width is at most `c min(1, g) δ / log X`, `X = (2 + T + 1/g)/δ`, for
all impurity Hamiltonians `0 ≤ h ≤ Λ` and all times `|t| ≤ T`. `theorem_two_cluster_limit`: the
correlators converge as the baths approach `Γ` and the widths shrink to zero.
`IsClusterCorr.unique`: the limit depends neither on the baths and clusters nor on the gap.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open ContinuousLinearMap Exchange DiscreteModel GappedHam Sectorial MeasureTheory ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

/-! ## Negative times -/

lemma tr_star {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [CompleteSpace V] (X : V →L[ℂ] V) : tr (star X) = conj (tr X) := by
  rw [tr_eq_sum, tr_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_eq_adjoint, adjoint_inner_right, inner_conj_symm]

lemma evol_mul_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H P : V →L[ℂ] V} (hc : H * P = P * H) (t : ℝ) : evol H t * P = P * evol H t :=
  (commute_exp ((show Commute H P from hc).symm.smul_right _)).symm.eq

/-- `C_{AB}(-t)` is the conjugate of `C_{B†A†}(t)` in a state that commutes with `H`. -/
lemma corr_neg {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (A B : Matrix n n ℂ) {P : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (hP : star P = P)
    (hc : op H * P = P * op H) (t : ℝ) : corr H A B P (-t) = conj (corr H Bᴴ Aᴴ P t) := by
  have hs : star (op H) = op H := by rw [op_star, hH.eq]
  rw [corr, corr, map_div₀, ← tr_star, ← tr_star, hP]
  congr 1
  rw [star_mul, star_mul, star_mul, star_mul, star_evol hs, star_evol hs, neg_neg, hP, op_star,
    op_star, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [tr_mul_comm (op A)]
  simp only [mul_assoc]
  rw [← mul_assoc (evol (op H) (-t)), tr_mul_comm (evol (op H) (-t) * op B)]
  simp only [← mul_assoc]
  rw [evol_mul_comm hc t]

variable {m M n₀ : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

lemma imp_conjTranspose {L : ℕ} (A : IOp m) : (imp A : Matrix (Occ m L) (Occ m L) ℂ)ᴴ = imp Aᴴ := by
  rw [imp, imp, conjTranspose_kronecker, conjTranspose_one]

/-- The auxiliary ground-state correlator for times of either sign: `auxGround` for `t ≥ 0`, and the
    conjugate of `auxGround` with `B†`, `A†` at the time `-t` for `t < 0`. -/
noncomputable def auxGroundR (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (E : ℝ) (k : ℕ)
    (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) {u : ℝ} (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u)
    (h : IOp m) (hh : HasPar (parity (Fin m)) h false) (σ : Matrix (Occ m M) (Occ m M) ℂ)
    (A B : IOp m) (t : ℝ) : ℂ :=
  if ht : 0 ≤ t then auxGround Γ q E k U hu hU h hh σ A B ht
  else conj (auxGround Γ q E k U hu hU h hh σ Bᴴ Aᴴ (t := -t) (by linarith))

/-- A bound for times in `[0, T]` and all contractions extends to `[-T, T]`. -/
lemma auxGroundR_close {L k : ℕ} {D : DiscreteModel m L} (hH : D.Ham.IsHermitian)
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ w g : ℝ}
    (hC : IsCluster (op D.Ham) P₀ e₀ w g) {q : List (ℂ × ℂ)}
    {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {u : ℝ} {hu : 0 < u} {hU : ∀ c, ∑ a, ‖U a c‖ ≤ u}
    {h : IOp m} {hh : HasPar (parity (Fin m)) h false} {σ : Matrix (Occ m M) (Occ m M) ℂ} {T δ : ℝ}
    (H : ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ (t : ℝ) (ht : 0 ≤ t), t ≤ T →
      ‖corr D.Ham (imp A) (imp B) P₀ t - auxGround Γ q E k U hu hU h hh σ A B ht‖ ≤ δ)
    {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {t : ℝ} (ht : |t| ≤ T) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - auxGroundR Γ q E k U hu hU h hh σ A B t‖ ≤ δ := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [auxGroundR]
  split_ifs with h0
  · exact H A B hA hB t h0 h2
  · have hA' : ‖Aᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose A).trans_le hA
    have hB' : ‖Bᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose B).trans_le hB
    have h3 := H Bᴴ Aᴴ hB' hA' (-t) (by linarith) (by linarith)
    have e : corr D.Ham (imp A) (imp B) P₀ t =
        conj (corr D.Ham (imp Bᴴ) (imp Aᴴ) P₀ (-t)) := by
      have h4 := corr_neg hH (imp A) (imp B) hC.sa hC.comm (-t)
      rwa [neg_neg, imp_conjTranspose, imp_conjTranspose] at h4
    rw [e, ← map_sub, Complex.norm_conj]
    exact h3

lemma ham_herm {L : ℕ} {D : DiscreteModel m L} {Λ v : ℝ} (hD : D.Bounds Δ E Λ v) :
    D.Ham.IsHermitian := by
  have h1 := HQ_herm hD
  have e : D.Ham = HQ D + ((D.eb : ℝ) : ℂ) • 1 := by rw [HQ, sub_add_cancel]
  rw [e]
  refine h1.add ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-! ## How narrow a cluster must be -/

/-- The constant in the bound of the width. -/
noncomputable def widthC (Δ E Λ₀ Λ v K : ℝ) : ℝ :=
  min 1 Δ / (384 * (1 + wC Δ Λ₀ v) * (1 + (Λ + E * K + v)))

lemma widthC_pos {Λ₀ Λ v K : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v) (hK : 0 ≤ K) :
    0 < widthC Δ E Λ₀ Λ v K := by
  have := wC_nonneg (Λ₀ := Λ₀) hΔ hv
  have : 0 < min 1 Δ := lt_min one_pos hΔ
  rw [widthC]; positivity

/-- A width of at most `widthC · min(1, g) δ / x` is narrow for the cutoff `k ≤ K x`, `x ≥ 1`. -/
lemma narrow_of {Λ₀ Λ v K g δ x w k : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hv : 0 ≤ v)
    (hK : 0 ≤ K) (hg : 0 < g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 1 ≤ x) (hk : k ≤ K * x)
    (hw0 : 0 ≤ w) (hw : w ≤ widthC Δ E Λ₀ Λ v K * min 1 g * δ / x) :
    Narrow Δ Λ₀ v (Λ + E * k + v) g δ w := by
  have hC := wC_nonneg (Λ₀ := Λ₀) hΔ hv
  set C := wC Δ Λ₀ v
  set a := Λ + E * K + v with ha
  have ha0 : 0 ≤ a := by positivity
  have hm0 : 0 < min 1 Δ := lt_min one_pos hΔ
  have hg0 : 0 < min 1 g := lt_min one_pos hg
  have hx0 : 0 < x := by linarith
  have h1 : w * x * (384 * (1 + C) * (1 + a)) ≤ min 1 Δ * (min 1 g * δ) := by
    rw [widthC, le_div_iff₀ hx0] at hw
    have h2 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 384 * (1 + C) * (1 + a))
    have e : min 1 Δ / (384 * (1 + C) * (1 + a)) * min 1 g * δ * (384 * (1 + C) * (1 + a)) =
        min 1 Δ * (min 1 g * δ) := by field_simp
    rwa [e] at h2
  have hwx : 0 ≤ w * x := by positivity
  have hwx1 : w ≤ w * x := le_mul_of_one_le_right hw0 hx
  have h3 : 384 * (w * x) * ((1 + C) * (1 + a)) ≤ min 1 Δ * (min 1 g * δ) := by linarith
  have h4 : 384 * (w * x) ≤ min 1 Δ * (min 1 g * δ) := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) h3
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h5 : min 1 g * δ ≤ 1 := by
    calc min 1 g * δ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hδ1 hδ.le zero_le_one
      _ = 1 := one_mul 1
  have h6 : min 1 Δ * (min 1 g * δ) ≤ min 1 Δ := mul_le_of_le_one_right hm0.le h5
  have h7 : min 1 Δ * (min 1 g * δ) ≤ g * δ := by
    calc min 1 Δ * (min 1 g * δ) ≤ 1 * (g * δ) := mul_le_mul (min_le_left _ _)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le) (by positivity) zero_le_one
      _ = g * δ := one_mul _
  refine ⟨by linarith [min_le_left 1 Δ], by linarith [min_le_right 1 Δ], ?_⟩
  have h8 : min 1 Δ * (min 1 g * δ) ≤ δ := by
    calc min 1 Δ * (min 1 g * δ) ≤ 1 * (1 * δ) := mul_le_mul (min_le_left _ _)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le) (by positivity) zero_le_one
      _ = δ := by ring
  have h9 : 384 * (w * x) * C ≤ min 1 Δ * (min 1 g * δ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
    calc C ≤ (1 + C) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h10 : 384 * (w * x) * (a * C) ≤ min 1 Δ * (min 1 g * δ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
    nlinarith
  have k1 : g * C * w ≤ g * δ / 384 := by
    have : C * w ≤ δ / 384 := by
      have : C * w ≤ C * (w * x) := mul_le_mul_of_nonneg_left hwx1 hC
      linarith
    calc g * C * w = g * (C * w) := by ring
      _ ≤ g * (δ / 384) := mul_le_mul_of_nonneg_left this hg.le
      _ = _ := by ring
  have k2 : (Λ + E * k + v) * C * w ≤ g * δ / 384 := by
    have h11 : Λ + E * k + v ≤ a * x := by
      have e1 : E * k ≤ E * K * x := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk hE
      have e2 : Λ + v ≤ (Λ + v) * x := le_mul_of_one_le_right (by positivity) hx
      rw [ha]; linarith
    have h12 : (Λ + E * k + v) * C * w ≤ a * x * C * w := by gcongr
    linarith [show a * x * C * w = w * x * (a * C) by ring]
  have k3 : w ≤ g * δ / 384 := by linarith
  linarith

/-! ## The theorem -/

/-- **Theorem 2 for clusters.** Let `Γ ≥ 0` be sectorial and zero outside the band `Δ ≤ |ω| ≤ E`,
    `Δ > 0`. There are constants `K, c > 0` such that for all `T ≥ 0`, `g > 0`, `δ < 1/2` and
    impurity Hamiltonians `0 ≤ h ≤ Λ`, with `X = (2 + T + 1/g)/δ`, one auxiliary model with the
    sizes of `theorem_two` has error at most `δ` for every discrete bath close enough to `Γ` and
    every projection `P₀ ≠ 0` onto a cluster of energies with gap `g` (`IsCluster`) of width at
    most `c min(1, g) δ / log X`: its correlator in the state `P₀ / tr P₀` is `auxGroundR` up to
    `δ`, for all `‖A‖, ‖B‖ ≤ 1` and `|t| ≤ T`. -/
theorem theorem_two_cluster {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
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
            ∀ P₀ e₀ w, IsCluster (op D.Ham) P₀ e₀ w g →
              w ≤ c * min 1 g * δ / Real.log ((2 + T + 1 / g) / δ) → P₀ ≠ 0 →
            ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
              ‖corr D.Ham (imp A) (imp B) P₀ t -
                auxGroundR Γ q E k U hu hU h hh (fill k σ) A B t‖ ≤ δ := by
  have hi := integrable_sectorial G
  have hE0 : 0 < E := hΔ.trans_le hE
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hv0 : 0 ≤ vΓ Γ := zero_le_one.trans hv1
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ + (Λ + 1) * (E / Δ) = Λ' := ⟨_, rfl⟩
  have hΛ'0 : 0 ≤ Λ' := by rw [← hΛ']; positivity
  obtain ⟨Kq, hKq, hrule⟩ := quench_rule G
  obtain ⟨K, hK, hsize⟩ := size_params (m := m) hΔ hE hΛ'0 hv0 hKq.le
  refine ⟨K, widthC Δ E Λ Λ' (vΓ Γ) K, hK, widthC_pos hΔ hE0.le hΛ'0 hv0 hK.le,
    fun T g δ hT hg hδ hδ2 h hh h1 h2 => ?_⟩
  have hd : Dom T g δ := ⟨hT, hg, hδ, hδ2⟩
  obtain ⟨hℓ4, hs0, hs1, hq0, hq1, hW, hεq⟩ := small_params (m := m) hΔ hE hΛ'0 hv0 hd
  obtain ⟨hn, hk, hqlen, huX, hcard⟩ := hsize T g δ hd
  set v := vΓ Γ
  set n₀ := n0P Δ E Λ' v T g δ
  set k := kP Δ E Λ' v T g δ
  set ℓ := ellP Δ E Λ' v T g δ
  set s := sP m Δ E Λ' v T g δ
  set εq := eqP m Δ E Λ' v T g δ
  set u := uP m Δ E Λ' v T g δ
  obtain ⟨q, hql, -, hq⟩ := hrule εq hq0 hq1
  obtain ⟨M, U, hMN, hO⟩ := exists_orbData (gramΓ_posSemidef hi hp h0 hΔ hE (n₀ := n₀))
    (ϑ := s ^ 2) (by positivity)
  have hk0 : 0 < k := by
    have := one_le_cutoffConst hΔ hE hΛ'0 hv0
    have := one_le_div_log hℓ4
    exact Nat.ceil_pos.mpr (by positivity)
  have hTm : (keep k (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))).IsHermitian :=
    (statH_herm h1.1 _ (emomΓ_isHermitian hi hp h0 hΔ hE)).submatrix _
  have : Nonempty (Kept m M k) := ⟨⟨(∅, ∅), by simpa using hk0⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hTm g
  have hu0 : 0 < u := by show 0 < 2 * ((Nch m n₀ : ℝ) + 1) / s; positivity
  have hMN' : (M : ℝ) ≤ Nch m n₀ := by exact_mod_cast hMN
  have hss : 1 / √(s ^ 2) = 1 / s := by rw [Real.sqrt_sq hs0.le]
  have hU : ∀ c, ∑ a, ‖U a c‖ ≤ u := fun c => by
    calc ∑ a, ‖U a c‖ ≤ ∑ _a : Fin M, 1 / s := Finset.sum_le_sum fun a _ => by
          have := hO.bound a c; rwa [hss] at this
      _ = M / s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((Nch m n₀ : ℝ) + 1) / s := by gcongr; linarith
  have hu2 : 2 * Nch m n₀ * (1 / √(s ^ 2)) ≤ u := by
    rw [hss, mul_one_div]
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
  obtain ⟨ε, hε, H⟩ := cluster_close (K := k) (σ' := Ph.trace⁻¹ • Ph)
    (Tm := keep k (statH h U (gramΓ Γ E n₀) (emomΓ Γ E n₀))) hi hp h0 hΔ hE hΛ hΛ'.le hT hg hδ hδ2
    hs0 hs1
    (by rw [hss]; exact one_le_one_div hs0 hs1) hO hu0 hu2 hU le_rfl
    (fun a c => by rw [sub_self, norm_zero]) hℓ4 (Nat.le_ceil _) hk0
    hW hh h1 h2 (ζT := 0) (by rw [sub_self, norm_zero]) (by positivity) hl hP hσ hσ1 le_rfl
    (fun _ X => by rw [sub_self, Matrix.zero_mul, trace_zero, norm_zero, zero_mul]) hq0.le
    (fun L D ε' hD => (hq (Nch m n₀) gch (gφ E) (gφ' E)).2 Δ E _ _
      T ε' hΔ (by positivity) (by positivity) (fun c => mult_gφ hΔ hE0 c) L D hD) hεq
  refine ⟨min ε 1, lt_min hε one_pos, fun L D hD hA P₀ e₀ w hC hw hP0 A B hA1 hB1 t ht => ?_⟩
  have hB' : D.Bounds Δ E Λ (vΓ Γ) := bounds_of hA (min_le_right _ _) hΔ hE
    (by rw [hD]; exact h1) (by rw [hD]; exact h2)
  refine auxGroundR_close (ham_herm hB') hC (fun A B hA2 hB2 t ht0 htT => ?_) hA1 hB1 ht
  have h3 := H L D hD (hA.mono (min_le_left _ _)) P₀ e₀ w hC (narrow_of hΔ hE0.le hΛ'0 hv0 hK.le hg
    hδ (by linarith) hd.one_le hk hC.w_nonneg hw) hP0 A B hA2 hB2 t ht0 htT
  simpa using h3

/-! ## The limit -/

/-- The correlators in the states `P₀ / tr P₀` of the clusters with gap `g` and width at most `ε`,
    for the discrete baths within `ε` of `Γ` with impurity `h`. -/
def clusterVals (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) (A B : IOp m)
    (t ε : ℝ) : Set ℂ :=
  {z | ∃ (L : ℕ) (D : DiscreteModel m L)
      (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
      D.Himp = h ∧ Approx D Γ Δ E ε ∧ IsCluster (op D.Ham) P₀ e₀ ε g ∧ P₀ ≠ 0 ∧
      z = corr D.Ham (imp A) (imp B) P₀ t}

/-- `c` is the ground-state correlator of the impurity `h` in the bath with density `Γ`: the limit
    of the correlators of clusters with gap `g`, as the discrete baths approach `Γ` and the widths
    of the clusters shrink to zero. -/
def IsClusterCorr (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) (A B : IOp m)
    (t : ℝ) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ z ∈ clusterVals Γ Δ E h g A B t ε, ‖z - c‖ ≤ κ

/-- **The gap of the continuous model**, stated for discrete baths: for every `g' < g`, discrete
    baths arbitrarily close to `Γ` have clusters with gap `g'` of arbitrarily small width. If the
    lowest point of the spectrum of the continuous Hamiltonian is separated from the rest by at
    least `g`, norm resolvent convergence gives such clusters for every sequence of discrete baths
    that approaches `Γ`. -/
def HasGap (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) : Prop :=
  ∀ g' < g, ∀ ε > 0, ∃ (L : ℕ) (D : DiscreteModel m L)
    (P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)) (e₀ : ℝ),
    D.Himp = h ∧ Approx D Γ Δ E ε ∧ IsCluster (op D.Ham) P₀ e₀ ε g' ∧ P₀ ≠ 0

lemma clusterVals_mono {h : IOp m} {g : ℝ} {A B : IOp m} {t : ℝ} :
    ∀ ε ε', ε ≤ ε' → clusterVals Γ Δ E h g A B t ε ⊆ clusterVals Γ Δ E h g A B t ε' :=
  fun _ _ hε _ ⟨L, D, P₀, e₀, h1, h2, h3, h4, h5⟩ =>
    ⟨L, D, P₀, e₀, h1, h2.mono hε, h3.mono hε le_rfl, h4, h5⟩

lemma HasGap.mono {h : IOp m} {g g' : ℝ} (H : HasGap Γ Δ E h g) (hg : g' ≤ g) :
    HasGap Γ Δ E h g' := fun g₁ hg₁ => H g₁ (hg₁.trans_le hg)

/-- A limit for clusters with gap `g'` is a limit for clusters with any gap `g ≥ g'`. -/
lemma IsClusterCorr.mono {h : IOp m} {g g' : ℝ} {A B : IOp m} {t : ℝ} {c : ℂ}
    (H : IsClusterCorr Γ Δ E h g' A B t c) (hg : g' ≤ g) : IsClusterCorr Γ Δ E h g A B t c :=
  fun κ hκ => by
    obtain ⟨ε, hε, H'⟩ := H κ hκ
    exact ⟨ε, hε, fun z ⟨L, D, P₀, e₀, h1, h2, h3, h4, h5⟩ =>
      H' z ⟨L, D, P₀, e₀, h1, h2, h3.mono le_rfl hg, h4, h5⟩⟩

/-- **The limit is unique** when the continuous model has a gap `g`, for every `g' < g`. -/
theorem IsClusterCorr.unique {h : IOp m} {g g' : ℝ} {A B : IOp m} {t : ℝ} {c c' : ℂ}
    (hA : HasGap Γ Δ E h g) (hg : g' < g) (hc : IsClusterCorr Γ Δ E h g' A B t c)
    (hc' : IsClusterCorr Γ Δ E h g' A B t c') : c = c' :=
  lim_unique clusterVals_mono
    (fun ε hε => by
      obtain ⟨L, D, P₀, e₀, h1, h2, h3, h4⟩ := hA g' hg ε hε
      exact ⟨_, L, D, P₀, e₀, h1, h2, h3, h4, rfl⟩) hc hc'

/-- **Theorem 2 for the continuous bath, with clusters.** Under the hypotheses of
    `theorem_two_cluster`, with the same sizes, the limit of the correlators of the clusters exists
    for all `‖A‖, ‖B‖ ≤ 1` and `|t| ≤ T`, and the auxiliary model gives it to error `δ`. -/
theorem theorem_two_cluster_limit {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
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
          ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
            ∃ c : ℂ, IsClusterCorr Γ Δ E h g A B t c ∧
              ‖c - auxGroundR Γ q E k U hu hU h hh (fill k σ) A B t‖ ≤ δ := by
  obtain ⟨K, c₁, hK, hc₁, H⟩ := theorem_two_cluster G hp h0 hΔ hE hΛ
  have key : ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      0 < c₁ * min 1 g * δ / Real.log ((2 + T + 1 / g) / δ) := fun T g δ hT hg hδ hδ2 => by
    have hd : Dom T g δ := ⟨hT, hg, hδ, hδ2⟩
    have h1 : 1 ≤ Real.log ((2 + T + 1 / g) / δ) := hd.one_le
    have h2 : 0 < min 1 g := lt_min one_pos hg
    positivity
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 h hh h1 h2 => ?_⟩
  obtain ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8, ε₀, hε₀, hc⟩ :=
    H T g δ hT hg hδ hδ2 h hh h1 h2
  refine ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8,
    fun A B hA hB t ht => ?_⟩
  refine exists_lim_of_mono clusterVals_mono (fun κ hκ => ?_) hδ.le
    (lt_min hε₀ (key T g δ hT hg hδ hδ2)) ?_
  · have hκ' : 0 < min κ (1 / 4) := lt_min hκ (by norm_num)
    have hκ2 : min κ (1 / 4) < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨n₁, M₁, k₁, U₁, u₁, hu₁, hU₁, q₁, σ₁, -, -, -, -, -, -, -, -, ε, hε, hc'⟩ :=
      H T g (min κ (1 / 4)) hT hg hκ' hκ2 h hh h1 h2
    refine ⟨auxGroundR Γ q₁ E k₁ U₁ hu₁ hU₁ h hh (fill k₁ σ₁) A B t, _,
      lt_min hε (key T g _ hT hg hκ' hκ2), fun z ⟨L, D, P₀, e₀, d1, d2, d3, d4, d5⟩ => ?_⟩
    rw [d5]
    exact (hc' L D d1 (d2.mono (min_le_left _ _)) P₀ e₀ _ d3 (min_le_right _ _) d4 A B hA hB t
      ht).trans (min_le_left _ _)
  · rintro z ⟨L, D, P₀, e₀, d1, d2, d3, d4, d5⟩
    rw [d5]
    exact hc L D d1 (d2.mono (min_le_left _ _)) P₀ e₀ _ d3 (min_le_right _ _) d4 A B hA hB t ht

end ImpurityComplexity.Quench
