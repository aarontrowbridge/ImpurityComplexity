import ImpurityComplexity.Drive

/-!
# Theorem 1 for one fold, smooth drives
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Sectorial ComplexConjugate MeasureTheory Set
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

/-- The total weight of an orbital in terms of the kernels. -/
lemma vsq_eq (D : DiscreteModel m L) (β : ℝ) (α : Fin m) :
    ((D.vsq α : ℝ) : ℂ) = (physFam D).K β α α 0 0 + (physFam D).K β α α 0 β := by
  rw [Fam.K, Fam.K, ← Finset.sum_add_distrib, vsq]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : gu β 0 (D.ε p) + gu β β (D.ε p) = 1 := by
    have h := one_add_ne β (D.ε p)
    rw [gu, gu, ← add_div]
    rw [show Complex.exp ((0 : ℝ) * (D.ε p : ℂ)) = 1 by simp]; exact div_self h
  have e : ((‖D.V α p‖ : ℝ) : ℂ) ^ 2 = D.V α p * conj (D.V α p) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [e]
  show _ = D.V α p * conj (D.V α p) * (gu β 0 (D.ε p) * Complex.exp (-Complex.I * D.ε p * (0 : ℝ))) +
    D.V α p * conj (D.V α p) * (gu β β (D.ε p) * Complex.exp (-Complex.I * D.ε p * (0 : ℝ)))
  rw [← mul_add, ← add_mul, h]; simp

/-- Discrete baths that approximate `Γ` have bounded hybridization. -/
lemma v_le {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x) {β T ε : ℝ}
    (hβ : 0 ≤ β) (hT : 0 ≤ T) {D : DiscreteModel m L} (hD : Approximates D Γ β T ε) (hε : ε ≤ 1) :
    D.v ≤ m * √(4 * (∫ x : ℝ, ‖Γ x‖) + 2) := by
  have hK : ∀ u, 0 ≤ u → u ≤ β → ‖KΓ Γ β 0 u‖ ≤ 2 * ∫ x : ℝ, ‖Γ x‖ := by
    intro u h1 h2
    rw [KΓ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_FF_le h1 h2 x) (norm_nonneg _)
  have key : ∀ α, D.vsq α ≤ 4 * (∫ x : ℝ, ‖Γ x‖) + 2 := by
    intro α
    have h1 : ∀ u, 0 ≤ u → u ≤ β → ‖(physFam D).K β α α 0 u‖ ≤ 2 * (∫ x : ℝ, ‖Γ x‖) + 1 := by
      intro u h1 h2
      have a1 := (hD α α 0 u le_rfl hT h1 h2).trans hε
      have a2 := (norm_apply_le_l2_opNorm (KΓ Γ β 0 u) α α).trans (hK u h1 h2)
      calc _ = ‖((physFam D).K β α α 0 u - KΓ Γ β 0 u α α) + KΓ Γ β 0 u α α‖ := by
            rw [sub_add_cancel]
        _ ≤ 1 + 2 * (∫ x : ℝ, ‖Γ x‖) := norm_add_le_of_le a1 a2
        _ = _ := by ring
    have h0 : 0 ≤ D.vsq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : D.vsq α = ‖((D.vsq α : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
    rw [h2, vsq_eq D β]
    refine (norm_add_le_of_le (h1 0 le_rfl hβ) (h1 β hβ le_rfl)).trans_eq (by ring)
  rw [DiscreteModel.v]
  refine (Finset.sum_le_sum fun α _ => Real.sqrt_le_sqrt (key α)).trans_eq ?_
  simp

/-- `c` is the correlator of the continuous bath `Γ` for the driven legs `l`: the limit over discrete
    baths that approximate `Γ` of the correlators given by Schrödinger's equation. -/
def IsDrivenCorr (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T : ℝ) (h₀ : IOp m) (l : List (Leg m))
    (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
    ∀ Y, Driven D (heat (HW D h₀ fun _ => 1) β) l Y →
      ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - c‖ ≤ κ

/-- The driven state exists for every discrete bath. -/
lemma exists_driven (D : DiscreteModel m L) (ρ : Matrix (Occ m L) (Occ m L) ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ l : List (Leg m), (∀ g ∈ l, g.Good ℓ) → ∃ Y, Driven D ρ l Y
  | [], _ => ⟨ρ, rfl⟩
  | g :: l, h => by
    obtain ⟨Y', hY'⟩ := exists_driven D ρ hℓ l fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hv : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hl := legH_lip D (h g List.mem_cons_self) hℓ (le_refl D.v)
    have hc : ContinuousOn (legH D g) (Icc 0 g.t) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := (ℓ * (1 + D.v)).toNNReal) fun s hs s' hs' => ?_).continuousOn
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hl s hs s' hs'
    obtain ⟨U, hU⟩ := exists_isProp g.t_nonneg hc
    exact ⟨_, U, Y', hU, hY', rfl⟩

/-- Constant steps approximate the driven correlator. -/
lemma driven_sub_le (D : DiscreteModel m L) {β ℓ b T : ℝ} (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b)
    {N : ℕ} (hN : N ≠ 0) {h₀ : IOp m} (hh : h₀.IsHermitian) {l : List (Leg m)}
    (hl : ∀ g ∈ l, g.Good ℓ) (hT : (l.map Leg.t).sum ≤ T) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (hY : Driven D (heat (HW D h₀ fun _ => 1) β) l Y) :
    ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - corr D β h₀ (l.flatMap (Leg.refine N))‖ ≤
      2 * (ℓ * (1 + b) * T ^ 2 / N) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hH := herm_HW D hh fun _ => 1
  obtain ⟨hpos, him⟩ := partition_pos hH hβ
  have h0 : 0 ≤ (l.map Leg.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have h1 := (near_refine D hℓ hb hN _ l Y hl hY).trace_le hH hβ
  rw [corr, ← sub_div, norm_div, div_le_iff₀ (by rw [him, Complex.norm_real]; exact abs_pos.mpr hpos.ne')]
  have h2 : ‖(heat (HW D h₀ fun _ => 1) β).trace‖ = (heat (HW D h₀ fun _ => 1) β).trace.re := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  rw [h2]
  refine h1.trans ?_
  have := N.cast_nonneg (α := ℝ)
  gcongr

lemma steps_mem {g : Leg m} {ℓ : ℝ} (hg : g.Good ℓ) (τ : ℝ) (hτ : 0 ≤ τ) : ∀ k : ℕ,
    (∀ s ∈ g.steps τ hτ k, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((g.steps τ hτ k).map Step.t).sum = k * τ
  | 0 => by simp [Leg.steps]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := steps_mem hg τ hτ k
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hg.1 _, norm_one_matrix_le⟩
      · exact h1 s hs
    · rw [Leg.steps, List.map_cons, List.sum_cons, h2]; push_cast; ring

lemma refine_ok {ℓ : ℝ} {N : ℕ} (hN : N ≠ 0) : ∀ l : List (Leg m), (∀ g ∈ l, g.Good ℓ) →
    (∀ s ∈ l.flatMap (Leg.refine N), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((l.flatMap (Leg.refine N)).map Step.t).sum = (l.map Leg.t).sum
  | [], _ => by simp
  | g :: l, h => by
    have hg := h g List.mem_cons_self
    obtain ⟨h1, h2⟩ := refine_ok hN l fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨h3, h4⟩ := steps_mem hg (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) N
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [List.flatMap_cons] at hs
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨hg.1 _, hg.2.1⟩
        · exact h3 s hs
      · exact h1 s hs
    · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      rw [List.flatMap_cons, List.map_append, List.sum_append, h2, Leg.refine, List.map_cons,
        List.sum_cons, h4, List.map_cons, List.sum_cons]
      show 0 + _ + _ = _
      field_simp; ring

/-- A quantity attached to discrete baths that is determined to any precision by closeness to `Γ`
    has a limit. -/
lemma exists_limit {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {β T : ℝ} (P : ∀ L, DiscreteModel m L → ℂ → Prop)
    (hP : ∀ L D, ∃ x, P L D x)
    (h : ∀ κ > 0, ∃ z : ℂ, ∃ ε > 0, ∀ L D, Approximates D Γ β T ε → ∀ x, P L D x → ‖x - z‖ ≤ κ) :
    ∃ c : ℂ, ∀ κ > 0, ∃ ε > 0, ∀ L D, Approximates D Γ β T ε → ∀ x, P L D x → ‖x - c‖ ≤ κ := by
  choose! z ε hε hz using h
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hcauchy : CauchySeq fun n : ℕ => z (1 / (n + 1)) := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n k N hn' hk'
      obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
        (lt_min (hε _ (hn n)) (hε _ (hn k)))
      obtain ⟨x, hx⟩ := hP L D
      have a1 := hz _ (hn n) L D (hD.mono (min_le_left _ _)) x hx
      have a2 := hz _ (hn k) L D (hD.mono (min_le_right _ _)) x hx
      have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 1) ≤ 1 / (N + 1) := fun j hj => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [dist_eq_norm]
      calc _ = ‖(x - z (1 / (k + 1))) - (x - z (1 / (n + 1)))‖ := by congr 1; ring
        _ ≤ 1 / (N + 1) + 1 / (N + 1) := norm_sub_le_of_le (a2.trans (b k hk')) (a1.trans (b n hn'))
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun κ hκ => ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
  set n := max N N' with hndef
  refine ⟨_, hε _ (hn n), fun L D hD x hx => ?_⟩
  have a1 := hz _ (hn n) L D hD x hx
  have a2 := (hN n (le_max_left _ _)).le
  rw [dist_eq_norm] at a2
  have a3 : (1 : ℝ) / (n + 1) ≤ κ / 2 := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
    have : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right N N'
    linarith
  calc ‖x - c‖ = ‖(x - z (1 / (n + 1))) + (z (1 / (n + 1)) - c)‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_add_le_of_le (a1.trans a3) a2
    _ = κ := by ring

/-- **Theorem 1 for one fold, with drives.** Let the spectral density `Γ` be sectorial and positive on
    the real axis. For a Lipschitz drive of the impurity and of the couplings the correlator of the
    continuous bath exists. With at most `K log²(W/δ)` quadrature nodes in the lower half plane,
    `W = 4m(T + β) ≥ 1`, and `N ≥ K ℓ T²/δ` constant steps for each leg, the correlator of the
    impurity with `2m` damped modes per node equals it up to `δ < 1/2`. `K` depends only on `Γ`. -/
theorem theorem_one_driven {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ β T δ : ℝ, 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (T + β) →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (4 * m * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (h₀ : IOp m) (l : List (Leg m)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.Good ℓ) → (l.map Leg.t).sum ≤ T →
          ∃ c, IsDrivenCorr Γ β T h₀ l c ∧ auxVal (ruleFam Γ q) β h₀ [] ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorr (ruleFam Γ q) β h₀ (l.flatMap (Leg.refine N)) - c‖ ≤ δ := by
  have hi : Integrable fun x : ℝ => Γ x := by
    obtain ⟨_, -, hq⟩ := quadrature G
    obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
    have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
    simpa using this
  obtain ⟨K, hK, hmain⟩ := continuous_one_fold G
  set b : ℝ := m * √(4 * (∫ x : ℝ, ‖Γ x‖) + 2) with hbdef
  have hb0 : 0 ≤ b := by positivity
  refine ⟨4 * K + 4 * (1 + b), by positivity, fun β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hW0 : (0 : ℝ) < 4 * m * (T + β) := by linarith
  set W : ℝ := 4 * m * (T + β) with hWdef
  obtain ⟨q, h1, h2, h3⟩ := hmain β T (δ / 2) hβ hT (by positivity) (by linarith) hW
  refine ⟨q, ?_, h2, fun h₀ l ℓ H hh hℓ hl hlT => ?_⟩
  · refine h1.trans ?_
    have hx : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
    have e1 : W / (δ / 2) = 2 * (W / δ) := by field_simp
    have hlog : Real.log (W / (δ / 2)) ≤ 2 * Real.log (W / δ) := by
      rw [e1, two_mul (Real.log _), ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by gcongr)
    have h0 : 0 ≤ Real.log (W / (δ / 2)) := Real.log_nonneg (by rw [e1]; linarith)
    calc K * Real.log (W / (δ / 2)) ^ 2 ≤ K * (2 * Real.log (W / δ)) ^ 2 := by gcongr
      _ = 4 * K * Real.log (W / δ) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  -- error of the constant steps, uniformly in the bath
  have hstep : ∀ (L : ℕ) (D : DiscreteModel m L) (N : ℕ), N ≠ 0 → Approximates D Γ β T 1 →
      ∀ Y, Driven D (heat (HW D h₀ fun _ => 1) β) l Y →
        ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - corr D β h₀ (l.flatMap (Leg.refine N))‖ ≤
          2 * (ℓ * (1 + b) * T ^ 2 / N) := fun L D N hN hD Y hY =>
    driven_sub_le D hβ.le hℓ (v_le hi hβ.le hT hD le_rfl) hN hh hl hlT hY
  -- the limit exists
  obtain ⟨c, hc⟩ := exists_limit hi hp (β := β) (T := T)
    (fun L D x => ∃ Y, Driven D (heat (HW D h₀ fun _ => 1) β) l Y ∧
      x = Y.trace / (heat (HW D h₀ fun _ => 1) β).trace)
    (fun L D => by obtain ⟨Y, hY⟩ := exists_driven D _ hℓ l hl; exact ⟨_, Y, hY, rfl⟩)
    (by
      intro κ hκ
      set κ' : ℝ := min (κ / 2) (1 / 4) with hκ'
      have hκ0 : 0 < κ' := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (ℓ * (1 + b) * T ^ 2) / κ')
      have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      have hNne : N ≠ 0 := by rintro rfl; simp at hN0
      obtain ⟨q', -, -, h⟩ := hmain β T κ' hβ hT hκ0
        ((min_le_right _ _).trans_lt (by norm_num)) hW
      obtain ⟨r1, r2⟩ := refine_ok hNne l hl
      refine ⟨auxCorr (ruleFam Γ q') β h₀ (l.flatMap (Leg.refine N)), _,
        lt_min one_pos (show 0 < κ' / (8 * W ^ 2) by positivity), ?_⟩
      rintro L D hD _ ⟨Y, hY, rfl⟩
      have a1 := hstep L D N hNne (hD.mono (min_le_left _ _)) Y hY
      have a2 := (h L D h₀ _ (hD.mono (min_le_right _ _)) H hh r1 (r2.trans_le hlT)).2
      have a3 : 2 * (ℓ * (1 + b) * T ^ 2 / N) ≤ κ' := by
        rw [div_lt_iff₀ hκ0] at hN
        rw [mul_div_assoc', div_le_iff₀ hN0]; linarith
      rw [norm_sub_rev] at a2
      calc _ ≤ κ' + κ' := norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
            (add_le_add (a1.trans a3) a2)
        _ ≤ κ := by linarith [min_le_left (κ / 2) (1 / 4 : ℝ)])
  have hcorr : IsDrivenCorr Γ β T h₀ l c := fun κ hκ => by
    obtain ⟨ε, hε, h⟩ := hc κ hκ
    exact ⟨ε, hε, fun L D hD Y hY => h L D hD _ ⟨Y, hY, rfl⟩⟩
  refine ⟨c, hcorr, ?_, fun N hN hNle => ?_⟩
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (show 0 < δ / 2 / (8 * W ^ 2) by positivity)
    exact (h3 L D h₀ [] hD H hh (by simp) (by simpa using hT)).1
  · obtain ⟨r1, r2⟩ := refine_ok hN l hl
    have hN0 : (0 : ℝ) < N := by positivity
    refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨ε', hε', h⟩ := hcorr κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min hε' (lt_min one_pos (show 0 < δ / 2 / (8 * W ^ 2) by positivity)))
    obtain ⟨Y, hY⟩ := exists_driven D (heat (HW D h₀ fun _ => 1) β) hℓ l hl
    have a1 := (h3 L D h₀ _ (hD.mono ((min_le_right _ _).trans (min_le_right _ _))) H hh r1
      (r2.trans_le hlT)).2
    have a2 := h L D (hD.mono (min_le_left _ _)) Y hY
    have a3 := hstep L D N hN (hD.mono ((min_le_right _ _).trans (min_le_left _ _))) Y hY
    have a4 : 2 * (ℓ * (1 + b) * T ^ 2 / N) ≤ δ / 2 := by
      rw [div_le_iff₀ hδ] at hNle
      rw [mul_div_assoc', div_le_iff₀ hN0]
      have : 0 ≤ K * ℓ * T ^ 2 := by positivity
      nlinarith
    rw [norm_sub_rev] at a3
    calc _ ≤ δ / 2 + (δ / 2 + κ) := norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
          (add_le_add a1 (norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
            (add_le_add (a3.trans a4) a2)))
      _ = δ + κ := by ring

end ImpurityComplexity.Exchange
