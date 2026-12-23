import ImpurityComplexity.BathIntegration
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Unconditional Theorem 6 in continuous time

This module discharges both hypotheses (`IntegratesOut` and `hstab`) of Theorem 6(a) in continuous
time by combining continuous-time bath integration (`bath_integration`) with Kronecker factorization
on `impurity ⊗ bath` (`ctr_kronecker`) and almost-everywhere dominance stability
(`hyb_stability_ae`).

For any impurity `(Himp, d, P)` with Hermitian parity-even `Himp`, fermionic annihilator `d`
(`‖d‖ ≤ 1`, `d² = 0`, `d d† + d† d = 1`, `P d = -d P`), and any closed contour `Cl`, we construct
the continuous-time impurity solver `G_imp Δ` directly from the hybridization functional `hyb` on
the normed space `BM (Set.Icc Cl.a Cl.b)` of bounded measurable contour kernels, and prove:
- `hyb_bath_eq`: integrating out a discrete bath equals the coupled contour-ordered trace divided
  by the bath partition function;
- `integratesOut_hyb`: at every discrete bath kernel `Δ`, `G_imp Δ` equals `contourGreen` of the
  coupled impurity+bath Hamiltonian;
- `hyb_solver_stability`: around every discrete bath kernel `Δ`, if
  `c * ‖Δ' - Δ‖ ≤ 1/4` (with `c = (Cl.M * (Cl.b - Cl.a))²`), then
  `‖G_imp Δ' - G_imp Δ‖ ≤ 4 * c * ‖Δ' - Δ‖`;
- `dmft_unconditional`: Theorem 6(a) in continuous time with no assumption on `IntegratesOut` or
  `hstab`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Almost-everywhere dominance variants of `norm_hyb_add_sub_le` and `hyb_stability` -/

/-- **Shifting a kernel under a.e. dominance.** Same bound as `norm_hyb_add_sub_le`, requiring the
    dominance bound `‖N_K[X ∏ d†d(u)]‖ ≤ B` only for `pm μ a`-almost every `u`. -/
theorem norm_hyb_add_sub_le_ae (C : Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {K δ : ℝ × ℝ → ℂ}
    (hK : Integrable K (μ.prod μ)) (hδ : Integrable δ (μ.prod μ)) (hdd : d * d = 0)
    {B : ℝ}
    (hB : ∀ a : ℕ, ∀ᵐ u ∂pm μ a, ‖hyb C μ H d K (X ++ pairs d u)‖ ≤ B) :
    ‖hyb C μ H d (K + δ) X - hyb C μ H d K X‖ ≤ B * (Real.exp (knorm μ δ) - 1) := by
  set c : ℕ → ℂ := fun a => (a.factorial : ℂ)⁻¹ *
    ∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a
  have hc : ∀ a, ‖c a‖ ≤ B * (knorm μ δ ^ a / a.factorial) := by
    intro a
    simp only [c]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h : ‖∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a‖ ≤
        B * knorm μ δ ^ a := by
      rw [← integral_prod_norm μ δ a, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_prod_norm μ hδ a).const_mul _) ?_
      filter_upwards [hB a] with u hu
      rw [norm_mul, norm_prod, mul_comm]
      exact mul_le_mul_of_nonneg_right hu (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc (a.factorial : ℝ)⁻¹ * ‖∫ u, (∏ j, δ (u j)) * hyb C μ H d K (X ++ pairs d u) ∂pm μ a‖
        ≤ (a.factorial : ℝ)⁻¹ * (B * knorm μ δ ^ a) := by gcongr
      _ = _ := by ring
  have hs : Summable c := Summable.of_norm_bounded ((hasSum_exp' _).mul_left B) hc
  have h0 : c 0 = hyb C μ H d K X := by
    simp only [c, integral_pm_zero, pairs_zero, Finset.univ_eq_empty, Finset.prod_empty,
      List.append_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  have hexp : HasSum (fun a => B * (knorm μ δ ^ (a + 1) / (a + 1).factorial))
      (B * (Real.exp (knorm μ δ) - 1)) := by
    refine HasSum.mul_left B ?_
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_exp (knorm μ δ))
    simpa using this
  rw [hyb_add C μ hH hd hX hK hδ hdd, hs.tsum_eq_zero_add, h0, add_sub_cancel_left]
  exact tsum_of_norm_bounded hexp fun a => hc (a + 1)

/-- **Stability of the normalized functional under a.e. dominance.** -/
theorem hyb_stability_ae (C : Contour) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} (hH : H.IsHermitian) (hd : ‖d‖ ≤ 1)
    {X : List (Ins n)} {K K' : ℝ × ℝ → ℂ} (hK : Integrable K (μ.prod μ))
    (hK' : Integrable K' (μ.prod μ)) (hdd : d * d = 0) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {Z : ℝ}
    (hZ : 0 < Z) (hZK : hyb C μ H d K [] = Z) (hX0 : ‖hyb C μ H d K X‖ ≤ Z)
    (hdom : ∀ a : ℕ, ∀ᵐ u ∂pm μ a,
      ‖hyb C μ H d K (X ++ pairs d u)‖ ≤ Z ∧ ‖hyb C μ H d K ([] ++ pairs d u)‖ ≤ Z)
    (hε : knorm μ (K' - K) ≤ 1 / 4) :
    hyb C μ H d K' [] ≠ 0 ∧
      ‖hyb C μ H d K' X / hyb C μ H d K' [] - hyb C μ H d K X / (Z : ℂ)‖ ≤
        4 * knorm μ (K' - K) := by
  have hK'' : K' = K + (K' - K) := by abel
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have hN := norm_hyb_add_sub_le_ae C μ hH hd hX hK (hK'.sub hK) hdd
    (fun a => (hdom a).mono fun _ hu => hu.1)
  have hD := norm_hyb_add_sub_le_ae C μ hH hd (X := []) (by simp) hK (hK'.sub hK) hdd
    (fun a => (hdom a).mono fun _ hu => hu.2)
  rw [← hK''] at hN hD
  rw [hZK] at hD
  have hG : ‖hyb C μ H d K X / (Z : ℂ)‖ ≤ 1 := by
    rw [norm_div, hZn, div_le_one hZ]; exact hX0
  have hN' : ‖hyb C μ H d K' X - hyb C μ H d K X‖ / Z ≤ Real.exp (knorm μ (K' - K)) - 1 := by
    rw [div_le_iff₀ hZ, mul_comm]; exact hN
  have hD' : ‖hyb C μ H d K' [] - (Z : ℂ)‖ / Z ≤ Real.exp (knorm μ (K' - K)) - 1 := by
    rw [div_le_iff₀ hZ, mul_comm]; exact hD
  exact ratio_stability hZ (knorm_nonneg μ _) hε hG hN' hD'

/-! ### Kronecker factorization on `impurity ⊗ bath` -/

section Kronecker

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- Lift an impurity insertion list to `n × b` by tensoring each operator with `1_b`. -/
def liftIns (L : List (Ins n)) : List (Ins (n × b)) :=
  L.map fun x => ⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩

private lemma liftIns_append (L₁ L₂ : List (Ins n)) :
    liftIns (b := b) (L₁ ++ L₂) = liftIns L₁ ++ liftIns L₂ :=
  List.map_append

private lemma liftIns_pairs (d : Matrix n n ℂ) {m : ℕ} (u : Fin m → ℝ × ℝ) :
    liftIns (b := b) (pairs d u) = pairs (d ⊗ₖ (1 : Matrix b b ℂ)) u := by
  simp only [liftIns, pairs, List.map_flatMap]
  congr 1; ext q
  simp [pblock, conjTranspose_kronecker, conjTranspose_one]

private lemma ins_le_iff_of_ne {x y : Ins n} (h : x.t ≠ y.t) :
    x.le y ↔ y.t < x.t := by
  unfold Ins.le
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact hlt
    · exact absurd heq.symm h
  · exact Or.inl

private lemma orderedInsert_liftIns (x : Ins n) : ∀ s : List (Ins n),
    (∀ y ∈ s, x.t ≠ y.t) →
    (liftIns (b := b) s).orderedInsert Ins.le ⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ =
      liftIns (b := b) (s.orderedInsert Ins.le x)
  | [], _ => rfl
  | y :: s, h => by
    have hxy : x.t ≠ y.t := h y (by simp)
    have hle1 : Ins.le x y ↔ y.t < x.t := ins_le_iff_of_ne hxy
    have hle2 : Ins.le (⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ : Ins (n × b))
        ⟨y.t, y.op ⊗ₖ (1 : Matrix b b ℂ), y.odd⟩ ↔ y.t < x.t := ins_le_iff_of_ne hxy
    simp only [liftIns, List.map_cons, List.orderedInsert_cons]
    by_cases hlt : y.t < x.t
    · rw [ite_eq_left (hle2.mpr hlt), ite_eq_left (hle1.mpr hlt)]; rfl
    · rw [ite_eq_right (fun hc => hlt (hle2.mp hc)), ite_eq_right (fun hc => hlt (hle1.mp hc))]
      simp only [List.map_cons]
      congr 1
      exact orderedInsert_liftIns x s fun w hw => h w (by simp [hw])

private lemma tsort_liftIns : ∀ L : List (Ins n),
    L.Pairwise (fun x y => x.t ≠ y.t) →
    tsort (liftIns (b := b) L) = liftIns (b := b) (tsort L)
  | [], _ => rfl
  | x :: s, hp => by
    rw [List.pairwise_cons] at hp
    simp only [tsort, liftIns, List.map_cons, List.insertionSort_cons]
    rw [show (s.map fun x => (⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ : Ins (n × b))).insertionSort
        Ins.le = liftIns (b := b) (tsort s) from tsort_liftIns s hp.2]
    have hmem : ∀ y ∈ tsort s, x.t ≠ y.t := by
      intro y hy
      have hy' : y ∈ s := (List.perm_insertionSort Ins.le s).subset hy
      exact hp.1 y hy'
    exact orderedInsert_liftIns x (tsort s) hmem

private lemma inv_liftIns : ∀ L : List (Ins n),
    L.Pairwise (fun x y => x.t ≠ y.t) →
    inv (liftIns (b := b) L) = inv L
  | [], _ => rfl
  | x :: s, hp => by
    rw [List.pairwise_cons] at hp
    simp only [inv, liftIns, List.map_cons, List.countP_map]
    rw [show inv (s.map fun x => (⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ : Ins (n × b))) =
      inv (liftIns (b := b) s) from rfl, inv_liftIns s hp.2]
    congr 1
    refine List.countP_congr fun y hy => ?_
    have hxy : x.t ≠ y.t := hp.1 y hy
    have h1 : decide (Ins.le (⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ : Ins (n × b))
        ⟨y.t, y.op ⊗ₖ (1 : Matrix b b ℂ), y.odd⟩) = decide (Ins.le x y) := by
      have ha : Ins.le (⟨x.t, x.op ⊗ₖ (1 : Matrix b b ℂ), x.odd⟩ : Ins (n × b))
          ⟨y.t, y.op ⊗ₖ (1 : Matrix b b ℂ), y.odd⟩ ↔ y.t < x.t := ins_le_iff_of_ne hxy
      have hb : Ins.le x y ↔ y.t < x.t := ins_le_iff_of_ne hxy
      simp [ha, hb]
    simp [Function.comp_apply, h1]

private lemma heat_kron_sum (A : Matrix n n ℂ) (B : Matrix b b ℂ) (z : ℂ) :
    heat (A ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ B) z = heat A z ⊗ₖ heat B z := by
  have he : z • -(A ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ B) =
      (z • -A) ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ (z • -B) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, kroneckerMap_apply,
      smul_eq_mul]
    ring
  have hcomm : Commute ((z • -A) ⊗ₖ (1 : Matrix b b ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ (z • -B)) := by
    unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have hexp_l : NormedSpace.exp (z • -A) ⊗ₖ (1 : Matrix b b ℂ) =
      NormedSpace.exp ((z • -A) ⊗ₖ (1 : Matrix b b ℂ)) := by
    let φ : Matrix n n ℂ →ₐ[ℂ] Matrix (n × b) (n × b) ℂ :=
      { toFun := fun M => M ⊗ₖ (1 : Matrix b b ℂ)
        map_one' := one_kronecker_one
        map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.mul_one]
        map_zero' := zero_kronecker _
        map_add' := fun X Y => add_kronecker X Y 1
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one] }
    have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
    exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ hcont (z • -A)
      (by simp [NormedSpace.expSeries_radius_eq_top])
  have hexp_r : (1 : Matrix n n ℂ) ⊗ₖ NormedSpace.exp (z • -B) =
      NormedSpace.exp ((1 : Matrix n n ℂ) ⊗ₖ (z • -B)) := by
    let ψ : Matrix b b ℂ →ₐ[ℂ] Matrix (n × b) (n × b) ℂ :=
      { toFun := fun M => (1 : Matrix n n ℂ) ⊗ₖ M
        map_one' := one_kronecker_one
        map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.mul_one]
        map_zero' := kronecker_zero _
        map_add' := fun X Y => kronecker_add 1 X Y
        commutes' := fun c => by
          simp only [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one] }
    have hcont : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ.toLinearMap
    exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) ψ hcont (z • -B)
      (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [heat, heat, heat, he, Matrix.exp_add_of_commute _ _ hcomm, ← hexp_l, ← hexp_r,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma heis_kron_sum (A : Matrix n n ℂ) (B : Matrix b b ℂ) (z : ℂ) (X : Matrix n n ℂ) :
    heis (A ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ B) z (X ⊗ₖ (1 : Matrix b b ℂ)) =
      heis A z X ⊗ₖ (1 : Matrix b b ℂ) := by
  simp only [heis, heat_kron_sum, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  rw [← heat_add, neg_add_cancel, heat_zero]

private lemma list_prod_kron_one : ∀ l : List (Matrix n n ℂ),
    (l.map fun M => M ⊗ₖ (1 : Matrix b b ℂ)).prod = l.prod ⊗ₖ (1 : Matrix b b ℂ)
  | [] => one_kronecker_one.symm
  | M :: l => by
    simp only [List.map_cons, List.prod_cons, list_prod_kron_one l, ← mul_kronecker_mul,
      Matrix.mul_one]

/-- **Kronecker factorization of `ctr`.** For an insertion list with pairwise distinct times,
    lifting the insertions to `n × b` under a decoupled Hamiltonian `Himp ⊗ 1 + 1 ⊗ Hbath`
    factors out `Tr e^{-β Hbath}`. -/
theorem ctr_kronecker (C : Contour) (Himp : Matrix n n ℂ) (Hbath : Matrix b b ℂ)
    (L : List (Ins n)) (hnd : L.Pairwise fun x y => x.t ≠ y.t) :
    ctr C (Himp ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hbath) (liftIns (b := b) L) =
      (heat Hbath C.β).trace * ctr C Himp L := by
  rw [ctr, ctr, inv_liftIns L hnd, tsort_liftIns L hnd, heat_kron_sum]
  have hmap : ((liftIns (b := b) (tsort L)).map fun x =>
      heis (Himp ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ Hbath) (C.z x.t) x.op) =
      ((tsort L).map fun x => heis Himp (C.z x.t) x.op).map fun M => M ⊗ₖ (1 : Matrix b b ℂ) := by
    simp only [liftIns, List.map_map]
    congr 1; funext x
    exact heis_kron_sum Himp Hbath (C.z x.t) x.op
  rw [hmap, list_prod_kron_one, ← mul_kronecker_mul, Matrix.mul_one, trace_kronecker]
  ring

end Kronecker

/-! ### Pairwise-distinct times almost everywhere under `pm (cm Cl) m` -/

private lemma ae_pairwise_ne_pairs (Cl : Closed) (d : Matrix n n ℂ) (L : List (Ins n))
    (hnd : L.Pairwise fun x y => x.t ≠ y.t) :
    ∀ m : ℕ, ∀ᵐ u ∂pm (cm Cl) m, (L ++ pairs d u).Pairwise fun x y => x.t ≠ y.t := by
  have hdiag : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.1 ≠ q.2 := by
    have h1 : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), q.1 ≠ q.2 := by
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [ae_iff]
      have hsub : {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} := by ext; simp
      rw [hsub, Measure.prod_apply hmeas]
      have h0 : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := by
        intro x
        have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
        rw [this, Real.volume_singleton]
      simp
    rw [cm, Measure.prod_restrict]
    exact ae_restrict_of_ae h1
  have hnot_t : ∀ t : ℝ, ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.1 ≠ t ∧ q.2 ≠ t := by
    intro t
    have ht0 : cm Cl {t} = 0 := by
      rw [cm, Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    have ha : ((cm Cl).prod (cm Cl)) {q : ℝ × ℝ | q.1 = t} = 0 := by
      rw [show {q : ℝ × ℝ | q.1 = t} = {t} ×ˢ Set.univ by ext; simp, Measure.prod_prod, ht0, zero_mul]
    have hb : ((cm Cl).prod (cm Cl)) {q : ℝ × ℝ | q.2 = t} = 0 := by
      rw [show {q : ℝ × ℝ | q.2 = t} = Set.univ ×ˢ {t} by ext; simp, Measure.prod_prod, ht0, mul_zero]
    exact (by rw [ae_iff]; simp [ha] : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.1 ≠ t).and
      (by rw [ae_iff]; simp [hb] : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.2 ≠ t)
  -- Helper: for any measurable f, g with f = fst/snd on coord i and g = fst/snd on coord j (i ≠ j),
  -- `u i` and `u j` are independent under `pm`, so `f (u i) ≠ g (u j)` a.e.
  have htwo_fg : ∀ (m : ℕ) (i j : Fin m), i ≠ j →
      ∀ (f g : ℝ × ℝ → ℝ), Measurable f → Measurable g →
        (∀ t : ℝ, ((cm Cl).prod (cm Cl)) {q | g q = t} = 0) →
        ∀ᵐ u ∂pm (cm Cl) m, f (u i) ≠ g (u j) := by
    intro m i j hij f g hf hg hg0
    -- Use the measurable equivalence Fin m ≃ Fin 1 ⊕ {k // k ≠ j} ... even simpler:
    -- `MeasurePreserving (fun u => (u i, u j))`? No, cm Cl is finite, not prob!
    -- Instead, compute measure directly via `e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m` sending inl 0 to j!
    -- Use `MeasurableEquiv.piFinSuccAbove`!
    -- For `m = 0`, `i : Fin 0` is impossible. For `m = k + 1`, `measurePreserving_piFinSuccAbove`!
    cases m with
    | zero => exact Fin.elim0 i
    | succ k =>
      let ν := (cm Cl).prod (cm Cl)
      have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) j)
          (pm (cm Cl) (k + 1)) (ν.prod (pm (cm Cl) k)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) j
      obtain ⟨i', rfl⟩ : ∃ i' : Fin k, j.succAbove i' = i :=
        Fin.exists_succAbove_eq hij
      have hS_meas : MeasurableSet {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) | g p.1 = f (p.2 i')} :=
        measurableSet_eq_fun (hg.comp measurable_fst) (hf.comp ((measurable_pi_apply i').comp measurable_snd))
      have hS_zero : (ν.prod (pm (cm Cl) k)) {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) | g p.1 = f (p.2 i')} = 0 := by
        rw [Measure.prod_apply_symm hS_meas]
        simp_rw [show ∀ y : Fin k → ℝ × ℝ,
            ν ((fun x => (x, y)) ⁻¹' {p | g p.1 = f (p.2 i')}) = 0 from fun y => hg0 (f (y i'))]
        simp
      have hpre := hmp.measure_preimage hS_meas.nullMeasurableSet
      rw [hS_zero] at hpre
      rw [ae_iff]
      have hsub : {u : Fin (k + 1) → ℝ × ℝ | ¬f (u (j.succAbove i')) ≠ g (u j)} =
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ × ℝ) j ⁻¹'
            {p : (ℝ × ℝ) × (Fin k → ℝ × ℝ) | g p.1 = f (p.2 i')} := by
        ext u; simp [Fin.removeNth, eq_comm]
      rwa [hsub]
  intro m
  have hcoord : ∀ (j : Fin m) (P : ℝ × ℝ → Prop),
      (∀ᵐ q ∂((cm Cl).prod (cm Cl)), P q) → ∀ᵐ u ∂pm (cm Cl) m, P (u j) := by
    intro j P hP
    rw [ae_iff] at hP ⊢
    have hset : {u : Fin m → ℝ × ℝ | ¬P (u j)} =
        Set.univ.pi (Function.update (fun _ : Fin m => (Set.univ : Set (ℝ × ℝ))) j {q | ¬P q}) := by
      ext u; simp [Set.mem_pi, Function.update_apply]
    rw [hset, pm, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hP])
  have hfst0 : ∀ t : ℝ, ((cm Cl).prod (cm Cl)) {q | q.1 = t} = 0 := fun t => by
    have h : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.1 ≠ t := (hnot_t t).mono fun _ hq => hq.1
    rw [ae_iff] at h; simpa using h
  have hsnd0 : ∀ t : ℝ, ((cm Cl).prod (cm Cl)) {q | q.2 = t} = 0 := fun t => by
    have h : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q.2 ≠ t := (hnot_t t).mono fun _ hq => hq.2
    rw [ae_iff] at h; simpa using h
  have h1 : ∀ᵐ u ∂pm (cm Cl) m, ∀ j : Fin m, (u j).1 ≠ (u j).2 :=
    ae_all_iff.mpr fun j => hcoord j _ hdiag
  have h2 : ∀ᵐ u ∂pm (cm Cl) m, ∀ x ∈ L, ∀ j : Fin m, (u j).1 ≠ x.t ∧ (u j).2 ≠ x.t := by
    have hall : ∀ᵐ u ∂pm (cm Cl) m, ∀ i : Fin L.length, ∀ j : Fin m,
        (u j).1 ≠ (L.get i).t ∧ (u j).2 ≠ (L.get i).t :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hcoord j _ (hnot_t (L.get i).t)
    filter_upwards [hall] with u hu x hx j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact hu i j
  have h3 : ∀ᵐ u ∂pm (cm Cl) m, ∀ i j : Fin m, i ≠ j →
      (u i).1 ≠ (u j).1 ∧ (u i).1 ≠ (u j).2 ∧ (u i).2 ≠ (u j).1 ∧ (u i).2 ≠ (u j).2 := by
    have : ∀ p : {p : Fin m × Fin m // p.1 ≠ p.2}, ∀ᵐ u ∂pm (cm Cl) m,
        (u p.1.1).1 ≠ (u p.1.2).1 ∧ (u p.1.1).1 ≠ (u p.1.2).2 ∧
        (u p.1.1).2 ≠ (u p.1.2).1 ∧ (u p.1.1).2 ≠ (u p.1.2).2 := fun p =>
      (htwo_fg m p.1.1 p.1.2 p.2 Prod.fst Prod.fst measurable_fst measurable_fst hfst0).and
      ((htwo_fg m p.1.1 p.1.2 p.2 Prod.fst Prod.snd measurable_fst measurable_snd hsnd0).and
      ((htwo_fg m p.1.1 p.1.2 p.2 Prod.snd Prod.fst measurable_snd measurable_fst hfst0).and
       (htwo_fg m p.1.1 p.1.2 p.2 Prod.snd Prod.snd measurable_snd measurable_snd hsnd0)))
    filter_upwards [ae_all_iff.mpr this] with u hu i j hij
    exact hu ⟨(i, j), hij⟩
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · have hp_fin : ∀ (l : List (Fin m)), l.Nodup →
        (l.flatMap fun j => pblock d (u j)).Pairwise fun x y => x.t ≠ y.t := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons i l ih =>
        intro hnd_l
        rw [List.nodup_cons] at hnd_l
        simp only [List.flatMap_cons, pblock, List.cons_append, List.nil_append,
          List.pairwise_cons, List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
        refine ⟨⟨hu1 i, ?_⟩, ⟨?_, ih hnd_l.2⟩⟩
        · rintro y ⟨j, hj, hy⟩
          have hij : i ≠ j := fun heq => hnd_l.1 (heq ▸ hj)
          simp only [List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact (hu3 i j hij).1
          · exact (hu3 i j hij).2.1
        · rintro y ⟨j, hj, hy⟩
          have hij : i ≠ j := fun heq => hnd_l.1 (heq ▸ hj)
          simp only [List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact (hu3 i j hij).2.2.1
          · exact (hu3 i j hij).2.2.2
    have heq : pairs d u = (List.finRange m).flatMap fun j => pblock d (u j) := by
      simp [pairs, List.ofFn_eq_map, List.flatMap_map]
    rw [heq]
    exact hp_fin (List.finRange m) (List.nodup_finRange m)
  · intro x hx y hy
    simp only [pairs, pblock, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with ⟨q, ⟨j, rfl⟩, rfl | rfl⟩
    · exact (hu2 x hx j).1.symm
    · exact (hu2 x hx j).2.symm

/-! ### Constructing a discrete bath and integrating it out -/

/-- The impurity data needed for continuous-time DMFT: a Hermitian parity-even impurity Hamiltonian
    `Himp`, a fermionic annihilator `d`, and a Hermitian involution `P` (fermion parity) commuting
    with `Himp` and anticommuting with `d`. -/
structure ImpurityData (n : Type*) [Fintype n] [DecidableEq n] where
  Himp : Matrix n n ℂ
  d : Matrix n n ℂ
  P : Matrix n n ℂ
  hHimp : Himp.IsHermitian
  hd_norm : ‖d‖ ≤ 1
  hd_sq : d * d = 0
  hd_car : d * dᴴ + dᴴ * d = 1
  hP_herm : P.IsHermitian
  hP_sq : P * P = 1
  hP_Himp : P * Himp = Himp * P
  hP_d : P * d = -(d * P)

/-- Given a discrete bath `(ω, Γ)` with `Γ p ≥ 0`, build the coupled impurity+bath Hamiltonian on
    `n × Finset (Fin k)`. -/
def coupledBathOp (I : ImpurityData n) {k : ℕ} (p : Fin k) :
    Matrix (n × Finset (Fin k)) (n × Finset (Fin k)) ℂ :=
  I.P ⊗ₖ jw p

def coupledBathH {k : ℕ} (ω : Fin k → ℝ) :
    Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ :=
  ∑ p : Fin k, (ω p : ℂ) • ((jw p)ᴴ * jw p)

def coupledFullH (I : ImpurityData n) {k : ℕ} (ω Γ : Fin k → ℝ) :
    Matrix (n × Finset (Fin k)) (n × Finset (Fin k)) ℂ :=
  bathH (I.Himp ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ))
    (coupledBathOp I) ω +
  hybB (I.d ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ))
    (coupledBathOp I) (fun p => (Real.sqrt (Γ p) : ℂ))

private lemma coupled_isBathOf (I : ImpurityData n) (k : ℕ) :
    IsBathOf (I.Himp ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ))
      (I.d ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ)) (coupledBathOp I) where
  herm := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, I.hHimp.eq, conjTranspose_one]
  car p q := by
    simp only [coupledBathOp, conjTranspose_kronecker, I.hP_herm.eq, ← mul_kronecker_mul,
      I.hP_sq, ← kronecker_add]
    rw [add_comm, jw_car q p]
    split_ifs <;> simp_all [eq_comm]
  cc p q := by
    simp only [coupledBathOp, ← mul_kronecker_mul, I.hP_sq, ← kronecker_add]
    have h : jw p * jw q + jw q * jw p = 0 := by rw [jw_anticomm p q]; abel
    rw [h, kronecker_zero]
  dc p := by
    simp only [coupledBathOp, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have h : I.d * I.P = -(I.P * I.d) := by
      have := congrArg Neg.neg I.hP_d; simpa using this.symm
    rw [h]; ext; simp
  dcH p := by
    simp only [coupledBathOp, conjTranspose_kronecker, I.hP_herm.eq, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    have h : I.d * I.P = -(I.P * I.d) := by
      have := congrArg Neg.neg I.hP_d; simpa using this.symm
    rw [h]; ext; simp
  hs p := by
    simp only [coupledBathOp, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, I.hP_Himp]

private lemma coupled_bathH_eq (I : ImpurityData n) {k : ℕ} (ω : Fin k → ℝ) :
    bathH (I.Himp ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ))
      (coupledBathOp I) ω =
      I.Himp ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ coupledBathH ω := by
  unfold bathH coupledBathH coupledBathOp
  congr 1
  have h1 : ∀ p : Fin k, (ω p : ℂ) • ((I.P ⊗ₖ jw p)ᴴ * (I.P ⊗ₖ jw p)) =
      (1 : Matrix n n ℂ) ⊗ₖ ((ω p : ℂ) • ((jw p)ᴴ * jw p)) := fun p => by
    rw [conjTranspose_kronecker, I.hP_herm.eq, ← mul_kronecker_mul, I.hP_sq, kronecker_smul]
  simp_rw [h1]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private lemma coupledBathH_herm {k : ℕ} (ω : Fin k → ℝ) :
    (coupledBathH ω).IsHermitian := by
  rw [coupledBathH, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_mul,
    conjTranspose_conjTranspose]

private lemma coupledFullH_herm (I : ImpurityData n) {k : ℕ} (ω Γ : Fin k → ℝ) :
    (coupledFullH I ω Γ).IsHermitian := by
  rw [coupledFullH, Matrix.IsHermitian, conjTranspose_add,
    (bathH_herm (coupled_isBathOf I k) ω).eq, (hybB_herm _ _ _).eq]

private lemma trace_heat_pos_re {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < (heat H (β : ℂ)).trace.re ∧ (heat H (β : ℂ)).trace.im = 0 := by
  obtain ⟨V, h1, -, hV⟩ := heat_spectral hH
  rw [hV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal]
  have h : ∑ i, Complex.exp (-(β : ℂ) * hH.eigenvalues i) =
      ((∑ i, Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty, rfl⟩

/-- **Factorization of the bath-integrated functional.** For any impurity list `L` with pairwise
    distinct times in `[Cl.a, Cl.b]`, `‖op‖ ≤ 1`, even parity, and `P`-graded operators:
    `hyb Himp d (bathK ω √Γ) L = ctr Hfull (lift L) / Tr e^{-β Hbath}`. -/
private lemma norm_kron_one_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) :
    ‖A ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hmulv : ∀ i j, ((A ⊗ₖ (1 : Matrix β β ℂ)).mulVec x) (i, j) =
      (A.mulVec fun i' => x (i', j)) i := by
    intro i j
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hsq : ∑ j : β, ∑ i : α, ‖((A ⊗ₖ (1 : Matrix β β ℂ)).mulVec x) (i, j)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ j : β, ∑ i : α, ‖x (i, j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let xj : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => x (i, j))
    have hj : ‖Matrix.toEuclideanLin A xj‖ ≤ ‖A‖ * ‖xj‖ := Matrix.l2_opNorm_mulVec A xj
    have hsq_j : ‖Matrix.toEuclideanLin A xj‖ ^ 2 ≤ (‖A‖ * ‖xj‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hj 2
    simp only [EuclideanSpace.norm_sq_eq, mul_pow] at hsq_j
    simpa only [hmulv, xj, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsq_j
  have hsq' : ‖(Matrix.toEuclideanLin (A ⊗ₖ (1 : Matrix β β ℂ))).toContinuousLinearMap x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    simp only [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_pow]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => ‖x (i, j)‖ ^ 2)]
    exact hsq
  exact le_of_sq_le_sq hsq' (mul_nonneg (norm_nonneg A) (norm_nonneg x))

theorem hyb_bath_eq [Nonempty n] (Cl : Closed) (I : ImpurityData n) {k : ℕ}
    (ω Γ : Fin k → ℝ) (L : List (Ins n)) (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1)
    (hLt : ∀ x ∈ L, x.t ∈ Set.Icc Cl.a Cl.b) (hnd : L.Pairwise fun x y => x.t ≠ y.t)
    (hpar : Even (nodd L))
    (hP : ∀ y ∈ L, I.P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * I.P)) :
    hyb Cl.toContour (cm Cl) I.Himp I.d (bathK Cl ω (fun p => (Real.sqrt (Γ p) : ℂ))) L =
      ctr Cl.toContour (coupledFullH I ω Γ) (liftIns (b := Finset (Fin k)) L) /
        (heat (coupledBathH ω) Cl.β).trace := by
  let b := Finset (Fin k)
  let V : Fin k → ℂ := fun p => (Real.sqrt (Γ p) : ℂ)
  let K := bathK Cl ω V
  let H₀ := bathH (I.Himp ⊗ₖ (1 : Matrix b b ℂ)) (coupledBathOp I) ω
  have hH₀_eq : H₀ = I.Himp ⊗ₖ (1 : Matrix b b ℂ) + (1 : Matrix n n ℂ) ⊗ₖ coupledBathH ω :=
    coupled_bathH_eq I ω
  have hd_kron : ‖I.d ⊗ₖ (1 : Matrix b b ℂ)‖ ≤ 1 := by
    exact (norm_kron_one_le I.d).trans I.hd_norm
  have hdd_kron : (I.d ⊗ₖ (1 : Matrix b b ℂ)) * (I.d ⊗ₖ (1 : Matrix b b ℂ)) = 0 := by
    rw [← mul_kronecker_mul, I.hd_sq, zero_kronecker]
  have hY_norm : ∀ x ∈ liftIns (b := b) L, ‖x.op‖ ≤ 1 := by
    intro x hx
    simp only [liftIns, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact (norm_kron_one_le y.op).trans (hL y hy)
  have hY_t : ∀ x ∈ liftIns (b := b) L, x.t ∈ Set.Icc Cl.a Cl.b := by
    intro x hx
    simp only [liftIns, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hLt y hy
  have hY_par : Even (nodd (liftIns (b := b) L)) := by
    have : nodd (liftIns (b := b) L) = nodd L := by
      simp [nodd, liftIns, List.countP_map, Function.comp_def]
    rwa [this]
  have hY_gr : ∀ y ∈ liftIns (b := b) L, ∀ p : Fin k,
      coupledBathOp I p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * coupledBathOp I p) ∧
      (coupledBathOp I p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (coupledBathOp I p)ᴴ) := by
    intro y hy p
    simp only [liftIns, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [coupledBathOp, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        hP x hx, smul_kronecker]
    · simp only [coupledBathOp, conjTranspose_kronecker, I.hP_herm.eq, ← mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, hP x hx, smul_kronecker]
  -- Apply continuous-time bath integration on n × b
  have hbi := bath_integration Cl (I.Himp ⊗ₖ (1 : Matrix b b ℂ)) (I.d ⊗ₖ (1 : Matrix b b ℂ))
    (coupledBathOp I) ω V (coupled_isBathOf I k) hd_kron hdd_kron
    (liftIns (b := b) L) hY_norm hY_t hY_par hY_gr
  -- Factor each term of hyb on n × b via ctr_kronecker a.e.
  have hterm_eq : ∀ m : ℕ,
      term Cl.toContour (cm Cl) H₀ (I.d ⊗ₖ (1 : Matrix b b ℂ)) K (liftIns (b := b) L) m =
        (heat (coupledBathH ω) Cl.β).trace * term Cl.toContour (cm Cl) I.Himp I.d K L m := by
    intro m
    simp only [term]
    have hcongr : ∫ u, (∏ j, K (u j)) *
          ctr Cl.toContour H₀ (liftIns (b := b) L ++ pairs (I.d ⊗ₖ (1 : Matrix b b ℂ)) u)
          ∂pm (cm Cl) m =
        (heat (coupledBathH ω) Cl.β).trace *
          ∫ u, (∏ j, K (u j)) * ctr Cl.toContour I.Himp (L ++ pairs I.d u) ∂pm (cm Cl) m := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_pairwise_ne_pairs Cl I.d L hnd m] with u hu
      rw [← liftIns_pairs, ← liftIns_append, hH₀_eq, ctr_kronecker Cl.toContour I.Himp
        (coupledBathH ω) (L ++ pairs I.d u) hu]
      ring
    rw [hcongr]; ring
  have hhyb_eq : hyb Cl.toContour (cm Cl) H₀ (I.d ⊗ₖ (1 : Matrix b b ℂ)) K (liftIns (b := b) L) =
      (heat (coupledBathH ω) Cl.β).trace * hyb Cl.toContour (cm Cl) I.Himp I.d K L := by
    rw [hyb, hyb, ← tsum_mul_left]
    congr 1; ext m; exact hterm_eq m
  have hZb_ne : (heat (coupledBathH ω) Cl.β).trace ≠ 0 := by
    have hpos := (trace_heat_pos_re (coupledBathH_herm ω) Cl.β).1
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  change hyb Cl.toContour (cm Cl) I.Himp I.d K L =
    ctr Cl.toContour (coupledFullH I ω Γ) (liftIns (b := b) L) /
      (heat (coupledBathH ω) Cl.β).trace
  rw [eq_div_iff hZb_ne, mul_comm, ← hhyb_eq, ← hbi]
  rfl

/-! ### The continuous-time impurity solver and unconditional Theorem 6(a) -/

/-- Bounded measurable complex-valued functions on `T × T`, as a real normed space
    (a submodule of `lp (fun _ : T × T => ℂ) ∞`). -/
def BM (T : Type*) [MeasurableSpace T] : Submodule ℝ (lp (fun _ : T × T => ℂ) ∞) where
  carrier := { f | Measurable (f : T × T → ℂ) }
  add_mem' {f g} hf hg := by
    change Measurable fun q => f q + g q
    exact hf.add hg
  zero_mem' := by
    change Measurable fun _ : T × T => (0 : ℂ)
    exact measurable_const
  smul_mem' c {f} hf := by
    change Measurable fun q => c • f q
    have : (fun q => c • f q) = fun q => (c : ℂ) * f q := by
      ext q; exact Complex.real_smul
    rw [this]; exact measurable_const.mul hf

/-- Pointwise evaluation `BM T →ₗ[ℝ] T → T → ℂ`. -/
def bmEv (T : Type*) [MeasurableSpace T] : BM T →ₗ[ℝ] T → T → ℂ where
  toFun f s s' := f.1 (s, s')
  map_add' _ _ := rfl
  map_smul' c f := by ext s s'; simp [Complex.real_smul]

/-- The contour time domain `[Cl.a, Cl.b]` as a linearly ordered measurable space. -/
abbrev CT (Cl : Closed) := Set.Icc Cl.a Cl.b

/-- Convert `Δ : BM (CT Cl)` to the weighted hybridization kernel `-ż(σ) ż(σ') Δ(σ, σ')` on `ℝ × ℝ`
    (extended by `0` outside `[Cl.a, Cl.b]²`). -/
def kerOf (Cl : Closed) (Δ : BM (CT Cl)) (q : ℝ × ℝ) : ℂ :=
  if h : q.1 ∈ Set.Icc Cl.a Cl.b ∧ q.2 ∈ Set.Icc Cl.a Cl.b then
    -(Cl.dz q.1 * Cl.dz q.2) * Δ.1 (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)
  else 0

private lemma kerOf_sub (Cl : Closed) (Δ' Δ : BM (CT Cl)) :
    kerOf Cl (Δ' - Δ) = kerOf Cl Δ' - kerOf Cl Δ := by
  ext q
  simp only [kerOf, Pi.sub_apply]
  split_ifs with h
  · change -(Cl.dz q.1 * Cl.dz q.2) * (Δ'.1 _ - Δ.1 _) = _
    ring
  · ring

private lemma measurable_kerOf (Cl : Closed) (Δ : BM (CT Cl)) :
    Measurable (kerOf Cl Δ) := by
  let S : Set (ℝ × ℝ) := Set.Icc Cl.a Cl.b ×ˢ Set.Icc Cl.a Cl.b
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let p0 : CT Cl × CT Cl := (⟨Cl.a, le_rfl, Cl.hab.le⟩, ⟨Cl.a, le_rfl, Cl.hab.le⟩)
  let proj : ℝ × ℝ → CT Cl × CT Cl := fun q =>
    if h : q.1 ∈ Set.Icc Cl.a Cl.b ∧ q.2 ∈ Set.Icc Cl.a Cl.b then
      (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)
    else p0
  have hproj : Measurable proj := by
    let fS : S → CT Cl × CT Cl := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
    have hfS : Measurable fS :=
      Measurable.prod (measurable_fst.comp measurable_subtypeVal).subtype_mk
        (measurable_snd.comp measurable_subtypeVal).subtype_mk
    have hite : Measurable fun q : ℝ × ℝ => if h : q ∈ S then fS ⟨q, h⟩ else p0 :=
      Measurable.dite hfS measurable_const hS
    exact hite
  have heq : kerOf Cl Δ = Set.indicator S (fun q => -(Cl.dz q.1 * Cl.dz q.2) * Δ.1 (proj q)) := by
    ext q
    simp only [kerOf, Set.indicator, S, Set.mem_prod, proj]
    split_ifs <;> rfl
  rw [heq]
  refine Measurable.indicator ?_ hS
  exact ((Cl.dz_meas.comp measurable_fst).mul (Cl.dz_meas.comp measurable_snd)).neg.mul
    (Δ.2.comp hproj)

private lemma integrable_kerOf (Cl : Closed) (Δ : BM (CT Cl)) :
    Integrable (kerOf Cl Δ) ((cm Cl).prod (cm Cl)) := by
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  refine Integrable.mono' (integrable_const (Cl.M * Cl.M * ‖Δ‖))
    (measurable_kerOf Cl Δ).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  unfold kerOf
  split_ifs with h
  · rw [norm_mul, norm_neg, norm_mul]
    have hdz : ‖Cl.dz q.1‖ * ‖Cl.dz q.2‖ ≤ Cl.M * Cl.M :=
      mul_le_mul (Cl.dz_le q.1) (Cl.dz_le q.2) (norm_nonneg _) hM
    have hΔ : ‖Δ.1 (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)‖ ≤ ‖Δ‖ :=
      lp.norm_apply_le_norm ENNReal.top_ne_zero Δ.1 _
    exact mul_le_mul hdz hΔ (norm_nonneg _) (mul_nonneg hM hM)
  · rw [norm_zero]; exact mul_nonneg (mul_nonneg hM hM) (norm_nonneg _)

/-- The contour constant `c = (Cl.M * (Cl.b - Cl.a))²`. -/
def contourConst (Cl : Closed) : ℝ := (Cl.M * (Cl.b - Cl.a)) ^ 2

private lemma contourConst_nonneg (Cl : Closed) : 0 ≤ contourConst Cl := sq_nonneg _

private lemma knorm_kerOf_le (Cl : Closed) (Δ : BM (CT Cl)) :
    knorm (cm Cl) (kerOf Cl Δ) ≤ contourConst Cl * ‖Δ‖ := by
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  have hba : 0 ≤ Cl.b - Cl.a := sub_nonneg.mpr Cl.hab.le
  have hbound : ∀ q : ℝ × ℝ, ‖kerOf Cl Δ q‖ ≤ Cl.M * Cl.M * ‖Δ‖ := by
    intro q; unfold kerOf
    split_ifs with h
    · rw [norm_mul, norm_neg, norm_mul]
      exact mul_le_mul (mul_le_mul (Cl.dz_le q.1) (Cl.dz_le q.2) (norm_nonneg _) hM)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero Δ.1 _) (norm_nonneg _) (mul_nonneg hM hM)
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg hM hM) (norm_nonneg _)
  have h1 : ∫ q, ‖kerOf Cl Δ q‖ ∂((cm Cl).prod (cm Cl)) ≤
      ∫ _q, (Cl.M * Cl.M * ‖Δ‖) ∂((cm Cl).prod (cm Cl)) :=
    integral_mono (integrable_kerOf Cl Δ).norm (integrable_const _) hbound
  have hvol : ((cm Cl).prod (cm Cl)).real Set.univ = (Cl.b - Cl.a) ^ 2 := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, cm,
      Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal hba, sq]
  rw [knorm]
  refine h1.trans_eq ?_
  rw [integral_const, smul_eq_mul, hvol, contourConst]
  ring

/-- The two-point insertion list for the Green's function `⟨T_C d(s) d†(s')⟩`, with an even
    single-insertion encoding on the diagonal `s = s'` so all times are always pairwise distinct. -/
def greenIns (d : Matrix n n ℂ) (s s' : ℝ) : List (Ins n) :=
  if s = s' then [⟨s, d * dᴴ, false⟩] else [⟨s, d, true⟩, ⟨s', dᴴ, true⟩]

private lemma greenIns_norm (I : ImpurityData n) (s s' : ℝ) :
    ∀ x ∈ greenIns I.d s s', ‖x.op‖ ≤ 1 := by
  intro x hx; unfold greenIns at hx
  split_ifs at hx
  · simp only [List.mem_singleton] at hx; subst hx
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      rw [Matrix.l2_opNorm_conjTranspose]; nlinarith [I.hd_norm, norm_nonneg I.d])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact I.hd_norm
    · rw [Matrix.l2_opNorm_conjTranspose]; exact I.hd_norm

private lemma greenIns_pairwise (d : Matrix n n ℂ) (s s' : ℝ) :
    (greenIns d s s').Pairwise fun x y => x.t ≠ y.t := by
  unfold greenIns
  split_ifs with h
  · simp
  · simp [h]

private lemma greenIns_even (d : Matrix n n ℂ) (s s' : ℝ) :
    Even (nodd (greenIns d s s')) := by
  unfold greenIns
  split_ifs
  · exact ⟨0, by simp [nodd]⟩
  · exact ⟨1, by simp [nodd]⟩

private lemma greenIns_P (I : ImpurityData n) (s s' : ℝ) :
    ∀ y ∈ greenIns I.d s s',
      I.P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * I.P) := by
  intro y hy; unfold greenIns at hy
  split_ifs at hy
  · simp only [List.mem_singleton] at hy; subst hy
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    have hdH : I.P * I.dᴴ = -(I.dᴴ * I.P) := by
      have h := congrArg conjTranspose I.hP_d
      simp only [conjTranspose_mul, I.hP_herm.eq, conjTranspose_neg] at h
      have h' := congrArg Neg.neg h
      simpa using h'.symm
    calc I.P * (I.d * I.dᴴ) = (I.P * I.d) * I.dᴴ := by rw [Matrix.mul_assoc]
      _ = -(I.d * I.P) * I.dᴴ := by rw [I.hP_d]
      _ = -(I.d * (I.P * I.dᴴ)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = -(I.d * (-(I.dᴴ * I.P))) := by rw [hdH]
      _ = I.d * I.dᴴ * I.P := by simp [Matrix.mul_assoc]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simpa using I.hP_d
    · have hdH : I.P * I.dᴴ = -(I.dᴴ * I.P) := by
        have h := congrArg conjTranspose I.hP_d
        simp only [conjTranspose_mul, I.hP_herm.eq, conjTranspose_neg] at h
        have h' := congrArg Neg.neg h
        simpa using h'.symm
      simpa using hdH

private lemma ctr_greenIns_div_eq [Nonempty n] (C : Contour) {H d : Matrix n n ℂ}
    (_hH : H.IsHermitian) (s s' : ℝ) :
    ctr C H (greenIns d s s') / ctr C H [] = contourGreen H C.β d C.z s s' := by
  have hctr0 : ctr C H [] = (heat H C.β).trace := by simp [ctr, inv, tsort]
  rw [hctr0]
  unfold greenIns contourGreen thermalAvg
  by_cases heq : s = s'
  · subst heq
    have hmul : heis H (C.z s) (d * dᴴ) = heis H (C.z s) d * heis H (C.z s) dᴴ := by
      simp only [heis, Matrix.mul_assoc]
      have h1 : heat H (I * C.z s) * (heat H (-(I * C.z s)) * (dᴴ * heat H (I * C.z s))) =
          dᴴ * heat H (I * C.z s) := by
        rw [← Matrix.mul_assoc, ← heat_add, add_neg_cancel, heat_zero, Matrix.one_mul]
      rw [h1]
    simp only [↓reduceIte, le_refl, ctr, inv, tsort, List.insertionSort_cons, List.insertionSort_nil,
      List.orderedInsert_nil, List.countP_nil, add_zero, pow_zero, one_mul, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one, hmul]
  · simp only [heq, ↓reduceIte]
    by_cases hle : s' ≤ s
    · have hlt : s' < s := lt_of_le_of_ne hle (Ne.symm heq)
      have hle_ins : Ins.le (⟨s, d, true⟩ : Ins n) ⟨s', dᴴ, true⟩ := Or.inl hlt
      simp only [hle, ↓reduceIte, ctr, tsort, List.insertionSort_cons, List.insertionSort_nil,
        List.orderedInsert_nil, List.orderedInsert_cons, hle_ins, inv, List.countP_cons,
        List.countP_nil, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        add_zero, pow_zero, one_mul, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Matrix.mul_one]
    · have hlt : s < s' := lt_of_not_ge hle
      have hnot : ¬Ins.le (⟨s, d, true⟩ : Ins n) ⟨s', dᴴ, true⟩ := by
        rintro (h | ⟨h, _⟩)
        · exact lt_asymm h hlt
        · exact heq h.symm
      simp only [hle, ↓reduceIte, ctr, tsort, List.insertionSort_cons, List.insertionSort_nil,
        List.orderedInsert_nil, List.orderedInsert_cons, hnot, inv, List.countP_cons,
        List.countP_nil, decide_false, Bool.not_false, Bool.and_true, zero_add, add_zero,
        pow_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_one, neg_one_mul, neg_div]

private lemma measurable_hyb_greenIns (Cl : Closed) (I : ImpurityData n) (Δ : BM (CT Cl)) :
    Measurable fun q : CT Cl × CT Cl =>
      hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1) := by
  have hdiag : MeasurableSet {q : CT Cl × CT Cl | q.1.1 = q.2.1} :=
    measurableSet_eq_fun (measurable_subtypeVal.comp measurable_fst)
      (measurable_subtypeVal.comp measurable_snd)
  have hterm_meas : ∀ m : ℕ, Measurable fun q : CT Cl × CT Cl =>
      term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1) m := by
    intro m
    -- Split into diagonal and off-diagonal
    have h1 : Measurable fun q : CT Cl × CT Cl =>
        term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) [⟨q.1.1, I.d * I.dᴴ, false⟩] m := by
      let T : List (((CT Cl × CT Cl) × (Fin m → ℝ × ℝ) → ℝ) × Matrix n n ℂ × Bool) :=
        [(fun p => p.1.1.1, I.d * I.dᴴ, false)] ++
        (List.finRange m).flatMap fun j =>
          [(fun p => (p.2 j).1, I.dᴴ, true), (fun p => (p.2 j).2, I.d, true)]
      have hT : ∀ e ∈ T, Measurable e.1 := by
        intro e he
        simp only [T, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | ⟨j, rfl | rfl⟩
        · exact measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
        · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
        · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
      have hctr_m : Measurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          ctr Cl.toContour I.Himp ([⟨p.1.1.1, I.d * I.dᴴ, false⟩] ++ pairs I.d p.2) := by
        have h := measurable_ctr Cl.toContour I.Himp T hT
        have heq : (fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
            ctr Cl.toContour I.Himp (T.map fun e => (⟨e.1 p, e.2.1, e.2.2⟩ : Ins n))) =
            (fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
              ctr Cl.toContour I.Himp ([⟨p.1.1.1, I.d * I.dᴴ, false⟩] ++ pairs I.d p.2)) := by
          funext p; congr 1
          simp [T, pairs, pblock, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
        rwa [← heq]
      have hprod_m : Measurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          ∏ j : Fin m, kerOf Cl Δ (p.2 j) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (measurable_kerOf Cl Δ).comp ((measurable_pi_apply j).comp measurable_snd)
      have hsm : StronglyMeasurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          (∏ j : Fin m, kerOf Cl Δ (p.2 j)) *
            ctr Cl.toContour I.Himp ([⟨p.1.1.1, I.d * I.dᴴ, false⟩] ++ pairs I.d p.2) :=
        (hprod_m.mul hctr_m).stronglyMeasurable
      exact measurable_const.mul hsm.integral_prod_right'.measurable
    have h2 : Measurable fun q : CT Cl × CT Cl =>
        term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ)
          [⟨q.1.1, I.d, true⟩, ⟨q.2.1, I.dᴴ, true⟩] m := by
      let T : List (((CT Cl × CT Cl) × (Fin m → ℝ × ℝ) → ℝ) × Matrix n n ℂ × Bool) :=
        [(fun p => p.1.1.1, I.d, true), (fun p => p.1.2.1, I.dᴴ, true)] ++
        (List.finRange m).flatMap fun j =>
          [(fun p => (p.2 j).1, I.dᴴ, true), (fun p => (p.2 j).2, I.d, true)]
      have hT : ∀ e ∈ T, Measurable e.1 := by
        intro e he
        simp only [T, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
          List.mem_finRange, true_and] at he
        rcases he with (rfl | rfl) | ⟨j, rfl | rfl⟩
        · exact measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)
        · exact measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
        · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
        · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
      have hctr_m : Measurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          ctr Cl.toContour I.Himp ([⟨p.1.1.1, I.d, true⟩, ⟨p.1.2.1, I.dᴴ, true⟩] ++ pairs I.d p.2) := by
        have h := measurable_ctr Cl.toContour I.Himp T hT
        have heq : (fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
            ctr Cl.toContour I.Himp (T.map fun e => (⟨e.1 p, e.2.1, e.2.2⟩ : Ins n))) =
            (fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
              ctr Cl.toContour I.Himp ([⟨p.1.1.1, I.d, true⟩, ⟨p.1.2.1, I.dᴴ, true⟩] ++ pairs I.d p.2)) := by
          funext p; congr 1
          simp [T, pairs, pblock, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
        rwa [← heq]
      have hprod_m : Measurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          ∏ j : Fin m, kerOf Cl Δ (p.2 j) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (measurable_kerOf Cl Δ).comp ((measurable_pi_apply j).comp measurable_snd)
      have hsm : StronglyMeasurable fun p : (CT Cl × CT Cl) × (Fin m → ℝ × ℝ) =>
          (∏ j : Fin m, kerOf Cl Δ (p.2 j)) *
            ctr Cl.toContour I.Himp
              ([⟨p.1.1.1, I.d, true⟩, ⟨p.1.2.1, I.dᴴ, true⟩] ++ pairs I.d p.2) :=
        (hprod_m.mul hctr_m).stronglyMeasurable
      exact measurable_const.mul hsm.integral_prod_right'.measurable
    have heq : (fun q : CT Cl × CT Cl =>
        term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1) m) =
        fun q => if q.1.1 = q.2.1 then
          term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) [⟨q.1.1, I.d * I.dᴴ, false⟩] m
        else
          term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ)
            [⟨q.1.1, I.d, true⟩, ⟨q.2.1, I.dᴴ, true⟩] m := by
      ext q; unfold greenIns; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hdiag h1 h2
  -- Limit of partial sums
  have hlim : ∀ q : CT Cl × CT Cl,
      Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
        term Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1) m)
        Filter.atTop
        (nhds (hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1))) := by
    intro q
    exact (summable_term Cl.toContour (cm Cl) I.hHimp I.hd_norm (integrable_kerOf Cl Δ)
      (greenIns_norm I q.1.1 q.2.1)).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum (Finset.range N) fun m _ => hterm_meas m)
    (tendsto_pi_nhds.mpr hlim)

/-- **The continuous-time impurity solver `G_imp Δ`**, defined directly via the hybridization
    functional `hyb[greenIns d s s'] / hyb[[]]` on `BM (CT Cl)`. -/
def hybSolver (Cl : Closed) (I : ImpurityData n) (Δ : BM (CT Cl)) : BM (CT Cl) :=
  let g : CT Cl × CT Cl → ℂ := fun q =>
    hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1) /
      hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) []
  have hmeas : Measurable g := (measurable_hyb_greenIns Cl I Δ).div measurable_const
  have hbdd : Memℓp g ∞ := by
    let B : ℝ := (heat I.Himp Cl.β).trace.re * Real.exp (knorm (cm Cl) (kerOf Cl Δ)) /
      ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) []‖
    refine memℓp_infty ⟨B, ?_⟩
    rintro _ ⟨q, rfl⟩
    simp only [g, norm_div]
    have hnum := norm_hyb_le Cl.toContour (cm Cl) I.hHimp I.hd_norm (integrable_kerOf Cl Δ)
      (greenIns_norm I q.1.1 q.2.1)
    by_cases h0 : ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) []‖ = 0
    · simp [B, h0]
    · exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  ⟨⟨g, hbdd⟩, hmeas⟩

/-- Static discrete bath kernels in `BM (CT Cl)`: those whose evaluation is `IsBath` on `CT Cl`. -/
def staticBathKernels (Cl : Closed) : Set (BM (CT Cl)) :=
  { Δ | ∃ W : ℝ, IsBath Cl.β W (fun t : CT Cl => Cl.z t.1) (bmEv (CT Cl) Δ) }

private lemma kerOf_eq_ae_bathK (Cl : Closed) {k : ℕ} (ω Γ : Fin k → ℝ) (hΓ : ∀ p, 0 ≤ Γ p)
    (Δ : BM (CT Cl)) (hΔ : bmEv (CT Cl) Δ = bathKernel Cl.β ω Γ (fun t : CT Cl => Cl.z t.1)) :
    kerOf Cl Δ =ᵐ[(cm Cl).prod (cm Cl)] bathK Cl ω (fun p => (Real.sqrt (Γ p) : ℂ)) := by
  have hmem : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q ∈ Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b := by
    rw [cm, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hmem] with q hq
  have hq1 : q.1 ∈ Set.Icc Cl.a Cl.b := Set.Ioc_subset_Icc_self hq.1
  have hq2 : q.2 ∈ Set.Icc Cl.a Cl.b := Set.Ioc_subset_Icc_self hq.2
  simp only [kerOf, hq1, hq2, and_self, ↓reduceDIte]
  have hev : Δ.1 (⟨q.1, hq1⟩, ⟨q.2, hq2⟩) =
      bathKernel Cl.β ω Γ (fun t : CT Cl => Cl.z t.1) ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ :=
    congrFun (congrFun hΔ ⟨q.1, hq1⟩) ⟨q.2, hq2⟩
  rw [hev, bathKernel, bathK]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsq : ‖(Real.sqrt (Γ p) : ℂ)‖ ^ 2 = Γ p := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hΓ p)]
  rw [hsq]; rfl

private lemma hyb_congr_ae {C : Contour} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {H d : Matrix n n ℂ} {K₁ K₂ : ℝ × ℝ → ℂ} (hK : K₁ =ᵐ[μ.prod μ] K₂) (X : List (Ins n)) :
    hyb C μ H d K₁ X = hyb C μ H d K₂ X := by
  rw [hyb, hyb]; congr 1; ext m
  simp only [term]; congr 1
  have hae : ∀ᵐ u ∂pm μ m, ∀ j : Fin m, K₁ (u j) = K₂ (u j) := by
    refine ae_all_iff.mpr fun j => ?_
    change ∀ᵐ q ∂(μ.prod μ), K₁ q = K₂ q at hK
    rw [ae_iff] at hK ⊢
    have hset : {u : Fin m → ℝ × ℝ | ¬K₁ (u j) = K₂ (u j)} =
        Set.univ.pi (Function.update (fun _ : Fin m => (Set.univ : Set (ℝ × ℝ))) j
          {q | ¬K₁ q = K₂ q}) := by
      ext u; simp [Set.mem_pi, Function.update_apply]
    rw [hset, pm, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hK])
  refine integral_congr_ae ?_
  filter_upwards [hae] with u hu
  congr 1
  exact Finset.prod_congr rfl fun j _ => hu j

/-- **Discharging `IntegratesOut` unconditionally.** At every discrete bath kernel `Δ`,
    `hybSolver Cl I Δ` equals the contour Green's function of the coupled impurity+bath system. -/
theorem integratesOut_hyb [Nonempty n] (Cl : Closed) (I : ImpurityData n) :
    ∀ Δ ∈ staticBathKernels Cl,
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Nonempty N)
        (H d : Matrix N N ℂ), H.IsHermitian ∧ d * dᴴ + dᴴ * d = 1 ∧
        bmEv (CT Cl) (hybSolver Cl I Δ) = contourGreen H Cl.β d (fun t : CT Cl => Cl.z t.1) := by
  rintro Δ ⟨W, k, ω, Γ, hΓ, -, hΔ⟩
  let e := (Fintype.equivFin (n × Finset (Fin k))).symm
  -- Work directly on `n × Finset (Fin k)` reindexed to `Fin (Fintype.card (n × Finset (Fin k)))`
  -- so `N : Type` lives in universe 0!
  let N := Fin (Fintype.card (n × Finset (Fin k)))
  let H₀ := coupledFullH I ω Γ
  let d₀ := I.d ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ)
  let H : Matrix N N ℂ := Matrix.reindex e.symm e.symm H₀
  let d : Matrix N N ℂ := Matrix.reindex e.symm e.symm d₀
  have hH₀ : H₀.IsHermitian := coupledFullH_herm I ω Γ
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hH₀.eq]
  have hd₀_car : d₀ * d₀ᴴ + d₀ᴴ * d₀ = 1 := by
    simp only [d₀, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      ← add_kronecker, I.hd_car, one_kronecker_one]
  let φ : Matrix (n × Finset (Fin k)) (n × Finset (Fin k)) ℂ →ₐ[ℂ] Matrix N N ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hd_car : d * dᴴ + dᴴ * d = 1 := by
    have hd_eq : d = φ d₀ := rfl
    have hdH_eq : dᴴ = φ d₀ᴴ := Matrix.conjTranspose_reindex e.symm e.symm d₀
    rw [hdH_eq, hd_eq, ← map_mul, ← map_mul, ← map_add, hd₀_car, map_one]
  refine ⟨N, inferInstance, inferInstance, ⟨e.symm (Classical.arbitrary n, ∅)⟩, H, d, hH, hd_car, ?_⟩
  funext s s'
  have hKae := kerOf_eq_ae_bathK Cl ω Γ hΓ Δ hΔ
  have hnum := hyb_bath_eq Cl I ω Γ (greenIns I.d s.1 s'.1) (greenIns_norm I s.1 s'.1)
    (fun x hx => by
      unfold greenIns at hx; split_ifs at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact s.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact s.2; exact s'.2])
    (greenIns_pairwise I.d s.1 s'.1) (greenIns_even I.d s.1 s'.1) (greenIns_P I s.1 s'.1)
  have hden := hyb_bath_eq Cl I ω Γ [] (by simp) (by simp) (by simp) ⟨0, by simp [nodd]⟩ (by simp)
  have hZb_ne : (heat (coupledBathH ω) Cl.β).trace ≠ 0 := by
    have hpos := (trace_heat_pos_re (coupledBathH_herm ω) Cl.β).1
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hlift_g : liftIns (b := Finset (Fin k)) (greenIns I.d s.1 s'.1) = greenIns d₀ s.1 s'.1 := by
    unfold greenIns liftIns d₀
    split_ifs
    · simp [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul]
    · simp [conjTranspose_kronecker, conjTranspose_one]
  have hval0 : bmEv (CT Cl) (hybSolver Cl I Δ) s s' =
      contourGreen H₀ Cl.β d₀ (fun t : CT Cl => Cl.z t.1) s s' := by
    change hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d s.1 s'.1) /
      hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) [] = _
    rw [hyb_congr_ae hKae, hyb_congr_ae hKae, hnum, hden, div_div_div_cancel_right₀ hZb_ne,
      hlift_g, show liftIns (b := Finset (Fin k)) ([] : List (Ins n)) = [] from rfl]
    exact ctr_greenIns_div_eq Cl.toContour hH₀ s.1 s'.1
  -- Reindexing preserves contourGreen
  have hreidx : contourGreen H Cl.β d (fun t : CT Cl => Cl.z t.1) s s' =
      contourGreen H₀ Cl.β d₀ (fun t : CT Cl => Cl.z t.1) s s' := by
    have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
    have hheat : ∀ z : ℂ, heat H z = φ (heat H₀ z) := fun z => by
      change NormedSpace.exp (z • -(φ H₀)) = φ (NormedSpace.exp (z • -H₀))
      rw [← map_neg, ← map_smul]
      exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) φ hcont (z • -H₀)
        (by simp [NormedSpace.expSeries_radius_eq_top])).symm
    have hheis : ∀ z A, heis H z (φ A) = φ (heis H₀ z A) := fun z A => by
      simp only [heis, hheat, map_mul]
    have htr : ∀ A, (φ A).trace = A.trace := fun A => by
      simp only [φ, Matrix.trace, Matrix.diag]
      exact e.sum_comp (fun x => A x x)
    have hd_eq : d = φ d₀ := rfl
    have hdH_eq : dᴴ = φ d₀ᴴ := Matrix.conjTranspose_reindex e.symm e.symm d₀
    unfold contourGreen thermalAvg
    by_cases hle : s' ≤ s
    · simp only [hle, ↓reduceIte]
      rw [hdH_eq, hd_eq, hheis, hheis, hheat, ← map_mul, ← map_mul, htr, htr]
    · simp only [hle, ↓reduceIte]
      rw [hdH_eq, hd_eq, hheis, hheis, hheat, ← map_mul, ← map_mul, htr, htr]
  rw [hval0, hreidx]

/-- **Discharging `hstab` unconditionally.** Around every discrete bath kernel `Δ`, if
    `contourConst Cl * ‖Δ' - Δ‖ ≤ 1/4`, then
    `‖hybSolver Cl I Δ' - hybSolver Cl I Δ‖ ≤ 4 * contourConst Cl * ‖Δ' - Δ‖`. -/
theorem hyb_solver_stability [Nonempty n] (Cl : Closed) (I : ImpurityData n) :
    ∀ Δ ∈ staticBathKernels Cl, ∀ Δ' : BM (CT Cl),
      contourConst Cl * ‖Δ' - Δ‖ ≤ 1 / 4 →
      ‖hybSolver Cl I Δ' - hybSolver Cl I Δ‖ ≤ 4 * contourConst Cl * ‖Δ' - Δ‖ := by
  rintro Δ ⟨W, k, ω, Γ, hΓ, -, hΔ⟩ Δ' hε_guard
  have hKae := kerOf_eq_ae_bathK Cl ω Γ hΓ Δ hΔ
  let H₀ := coupledFullH I ω Γ
  let Hb := coupledBathH ω
  have hH₀ : H₀.IsHermitian := coupledFullH_herm I ω Γ
  have hHb : Hb.IsHermitian := coupledBathH_herm ω
  have hZf_pos := trace_heat_pos_re hH₀ Cl.β
  have hZb_pos := trace_heat_pos_re hHb Cl.β
  let Z : ℝ := (heat H₀ Cl.β).trace.re / (heat Hb Cl.β).trace.re
  have hZ : 0 < Z := div_pos hZf_pos.1 hZb_pos.1
  have hZf_eq : (heat H₀ Cl.β).trace = ((heat H₀ Cl.β).trace.re : ℂ) :=
    Complex.ext rfl hZf_pos.2
  have hZb_eq : (heat Hb Cl.β).trace = ((heat Hb Cl.β).trace.re : ℂ) :=
    Complex.ext rfl hZb_pos.2
  have hZK : hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) [] = (Z : ℂ) := by
    rw [hyb_congr_ae hKae, hyb_bath_eq Cl I ω Γ [] (by simp) (by simp) (by simp)
      ⟨0, by simp [nodd]⟩ (by simp)]
    simp only [liftIns, List.map_nil, ctr, inv, tsort, List.insertionSort_nil,
      List.prod_nil, Matrix.mul_one, pow_zero, one_mul]
    change (heat H₀ Cl.β).trace / (heat Hb Cl.β).trace = (Z : ℂ)
    rw [hZf_eq, hZb_eq, Complex.ofReal_div]
  have hε : knorm (cm Cl) (kerOf Cl Δ' - kerOf Cl Δ) ≤ 1 / 4 := by
    rw [← kerOf_sub]
    exact (knorm_kerOf_le Cl (Δ' - Δ)).trans hε_guard
  -- Pointwise bound on every q : CT Cl × CT Cl
  have hpt : ∀ q : CT Cl × CT Cl,
      ‖(hybSolver Cl I Δ' - hybSolver Cl I Δ).1 q‖ ≤ 4 * contourConst Cl * ‖Δ' - Δ‖ := by
    intro q
    -- Dominance for any X ∈ {greenIns, []} + pairs d u (for a.e. u)
    have hdom_gen : ∀ (X : List (Ins n)),
        (∀ x ∈ X, ‖x.op‖ ≤ 1) → (∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) →
        (X.Pairwise fun x y => x.t ≠ y.t) → Even (nodd X) →
        (∀ y ∈ X, I.P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * I.P)) →
        ∀ a : ℕ, ∀ᵐ u ∂pm (cm Cl) a,
          ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (X ++ pairs I.d u)‖ ≤ Z := by
      intro X hXn hXt hXnd hXpar hXP a
      have hae_t : ∀ᵐ u ∂pm (cm Cl) a, ∀ j : Fin a,
          (u j).1 ∈ Set.Icc Cl.a Cl.b ∧ (u j).2 ∈ Set.Icc Cl.a Cl.b := by
        let S : Set (ℝ × ℝ) := Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b
        have hSc : ((cm Cl).prod (cm Cl)) Sᶜ = 0 := by
          have hmem : ∀ᵐ q ∂((cm Cl).prod (cm Cl)), q ∈ S := by
            rw [cm, Measure.prod_restrict]
            exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
          rwa [ae_iff] at hmem
        have h1 : ∀ j : Fin a, ∀ᵐ u ∂pm (cm Cl) a, u j ∈ S := by
          intro j; rw [ae_iff]
          have hset : {u : Fin a → ℝ × ℝ | ¬u j ∈ S} =
              Set.univ.pi (Function.update (fun _ : Fin a => (Set.univ : Set (ℝ × ℝ))) j Sᶜ) := by
            ext u; simp [Set.mem_pi, Function.update_apply]
          rw [hset, pm, Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hSc])
        filter_upwards [ae_all_iff.mpr h1] with u hu j
        exact ⟨Set.Ioc_subset_Icc_self (hu j).1, Set.Ioc_subset_Icc_self (hu j).2⟩
      filter_upwards [ae_pairwise_ne_pairs Cl I.d X hXnd a, hae_t] with u hu_nd hu_t
      have hLn : ∀ x ∈ X ++ pairs I.d u, ‖x.op‖ ≤ 1 := norm_op_le_of_mem I.hd_norm hXn u
      have hLt : ∀ x ∈ X ++ pairs I.d u, x.t ∈ Set.Icc Cl.a Cl.b := by
        intro x hx
        rcases List.mem_append.mp hx with hxX | hxp
        · exact hXt x hxX
        · simp only [pairs, pblock, List.mem_flatMap, List.mem_ofFn, List.mem_cons,
            List.not_mem_nil, or_false] at hxp
          rcases hxp with ⟨_, ⟨j, rfl⟩, rfl | rfl⟩
          · exact (hu_t j).1
          · exact (hu_t j).2
      have hLpar : Even (nodd (X ++ pairs I.d u)) := by
        rw [show nodd (X ++ pairs I.d u) = nodd X + nodd (pairs I.d u) by
          simp [nodd, List.countP_append]]
        refine hXpar.add ?_
        have hlen : ∀ l : List (ℝ × ℝ), Even (nodd (l.flatMap (pblock I.d))) := by
          intro l; induction l with
          | nil => exact ⟨0, by simp [nodd]⟩
          | cons _ l ih =>
            rcases ih with ⟨r, hr⟩
            refine ⟨r + 1, ?_⟩
            simp only [List.flatMap_cons, pblock, nodd, List.countP_append, List.countP_cons,
              List.countP_nil, ↓reduceIte] at hr ⊢
            rw [hr]; ring
        exact hlen (List.ofFn u)
      have hLP : ∀ y ∈ X ++ pairs I.d u,
          I.P * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * I.P) := by
        intro y hy
        rcases List.mem_append.mp hy with hyX | hyp
        · exact hXP y hyX
        · simp only [pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at hyp
          rcases hyp with ⟨_, -, rfl | rfl⟩
          · have hdH : I.P * I.dᴴ = -(I.dᴴ * I.P) := by
              have h := congrArg conjTranspose I.hP_d
              simp only [conjTranspose_mul, I.hP_herm.eq, conjTranspose_neg] at h
              have h' := congrArg Neg.neg h
              simpa using h'.symm
            simpa using hdH
          · simpa using I.hP_d
      rw [hyb_congr_ae hKae, hyb_bath_eq Cl I ω Γ (X ++ pairs I.d u) hLn hLt hu_nd hLpar hLP,
        norm_div, hZb_eq, Complex.norm_real, Real.norm_of_nonneg hZb_pos.1.le]
      have hctr_le : ‖ctr Cl.toContour H₀ (liftIns (b := Finset (Fin k)) (X ++ pairs I.d u))‖ ≤
          (heat H₀ Cl.β).trace.re :=
        norm_ctr_le Cl.toContour hH₀ _ (fun x hx => by
          simp only [liftIns, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          exact (norm_kron_one_le y.op).trans (hLn y hy))
      exact div_le_div_of_nonneg_right hctr_le hZb_pos.1.le
    have hX_t : ∀ x ∈ greenIns I.d q.1.1 q.2.1, x.t ∈ Set.Icc Cl.a Cl.b := by
      intro x hx; unfold greenIns at hx; split_ifs at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact q.1.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact q.1.2; exact q.2.2]
    have hX0 : ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1)‖ ≤ Z := by
      rw [hyb_congr_ae hKae, hyb_bath_eq Cl I ω Γ (greenIns I.d q.1.1 q.2.1)
        (greenIns_norm I q.1.1 q.2.1) hX_t (greenIns_pairwise I.d q.1.1 q.2.1)
        (greenIns_even I.d q.1.1 q.2.1) (greenIns_P I q.1.1 q.2.1),
        norm_div, hZb_eq, Complex.norm_real, Real.norm_of_nonneg hZb_pos.1.le]
      have hctr_le : ‖ctr Cl.toContour H₀
          (liftIns (b := Finset (Fin k)) (greenIns I.d q.1.1 q.2.1))‖ ≤
          (heat H₀ Cl.β).trace.re :=
        norm_ctr_le Cl.toContour hH₀ _ (fun x hx => by
          simp only [liftIns, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          exact (norm_kron_one_le y.op).trans (greenIns_norm I q.1.1 q.2.1 y hy))
      exact div_le_div_of_nonneg_right hctr_le hZb_pos.1.le
    have hdom : ∀ a : ℕ, ∀ᵐ u ∂pm (cm Cl) a,
        ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) (greenIns I.d q.1.1 q.2.1 ++ pairs I.d u)‖ ≤ Z ∧
        ‖hyb Cl.toContour (cm Cl) I.Himp I.d (kerOf Cl Δ) ([] ++ pairs I.d u)‖ ≤ Z := fun a =>
      (hdom_gen (greenIns I.d q.1.1 q.2.1) (greenIns_norm I q.1.1 q.2.1) hX_t
        (greenIns_pairwise I.d q.1.1 q.2.1) (greenIns_even I.d q.1.1 q.2.1)
        (greenIns_P I q.1.1 q.2.1) a).and
      (hdom_gen [] (by simp) (by simp) (by simp) ⟨0, by simp [nodd]⟩ (by simp) a)
    have hst := (hyb_stability_ae Cl.toContour (cm Cl) I.hHimp I.hd_norm
      (integrable_kerOf Cl Δ) (integrable_kerOf Cl Δ') I.hd_sq
      (greenIns_norm I q.1.1 q.2.1) hZ hZK hX0 hdom hε).2
    rw [← hZK] at hst
    refine hst.trans ?_
    rw [← kerOf_sub]
    have hkn := knorm_kerOf_le Cl (Δ' - Δ)
    linarith
  exact lp.norm_le_of_forall_le (by
    have hc := contourConst_nonneg Cl
    exact mul_nonneg (mul_nonneg (by norm_num) hc) (norm_nonneg _)) hpt

/-- **Theorem 6(a) in continuous time, unconditionally.** For any impurity `I : ImpurityData n` and
    closed contour `Cl`, with the continuous-time impurity solver `G = hybSolver Cl I` on
    `BM (CT Cl)` (`J = id`, `L = 1`, `c = (Cl.M * (Cl.b - Cl.a))²`, guard `g = 1/4`), if the exact
    DMFT iteration starts at a discrete bath kernel `Δ 0 ∈ staticBathKernels Cl`, then every exact
    iterate `Δ r` is a discrete bath kernel and the error propagation bound holds with no
    unverified hypothesis. -/
theorem dmft_unconditional [Nonempty n] (Cl : Closed) (I : ImpurityData n)
    {t η : ℝ} {R : ℕ} {Δ Δt Gt : ℕ → BM (CT Cl)}
    (h0 : Δ 0 ∈ staticBathKernels Cl)
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap LinearMap.id t (hybSolver Cl I) (Δ r))
    (hGt : ∀ r < R, ‖Gt r - hybSolver Cl I (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = (t ^ 2 : ℝ) • (LinearMap.id : BM (CT Cl) →ₗ[ℝ] BM (CT Cl)) (Gt r))
    (he0 : contourConst Cl * ‖Δt 0 - Δ 0‖ ≤ 1 / 4)
    (hR : contourConst Cl * dmftError (contourConst Cl) t 1 ‖Δt 0 - Δ 0‖ η (R - 1) ≤ 1 / 4) :
    (∀ r ≤ R, Δ r ∈ staticBathKernels Cl) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError (contourConst Cl) t 1 ‖Δt 0 - Δ 0‖ η r) ∧
      (contourConst Cl * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖hybSolver Cl I (Δt R) - hybSolver Cl I (Δ R)‖ ≤
          4 * contourConst Cl * ‖Δt R - Δ R‖) := by
  have hstep : ∀ d ∈ staticBathKernels Cl,
      dmftMap LinearMap.id t (hybSolver Cl I) d ∈ staticBathKernels Cl := by
    intro d hd
    obtain ⟨N, _, _, _, H, op, hH, hop_car, hev⟩ := integratesOut_hyb Cl I d hd
    obtain ⟨k, ω, Γ, hΓ, hW, hbath⟩ :=
      iterate_isBath (T := CT Cl) hH Cl.β hop_car t
    refine ⟨t ^ 2, k, ω, Γ, hΓ, hW, ?_⟩
    rw [dmftMap, LinearMap.id_apply, map_smul, hev]
    funext s s'
    have h1 := congrFun (congrFun (hbath (fun u : CT Cl => Cl.z u.1)) s) s'
    simpa [Complex.real_smul] using h1
  have hP : ∀ r ≤ R, Δ r ∈ staticBathKernels Cl := by
    intro r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      exact hstep (Δ r) (ih (by omega))
  have hJ : ∀ f : BM (CT Cl), ‖(LinearMap.id : BM (CT Cl) →ₗ[ℝ] BM (CT Cl)) f‖ ≤ 1 ^ 2 * ‖f‖ :=
    fun f => by simp
  exact ⟨hP, dmft_error_propagation_guard hJ (contourConst_nonneg Cl)
    (hyb_solver_stability Cl I) hP hΔ hGt hΔt he0 hR⟩

end

end ImpurityComplexity.Hyb
