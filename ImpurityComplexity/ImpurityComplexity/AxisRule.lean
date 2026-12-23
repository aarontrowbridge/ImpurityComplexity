import ImpurityComplexity.ComponentRules
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The quadrature lemma

`quadrature`: `O(log² (1/ε))` nodes for all admissible factors at once.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric CircleRule MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

/-- Error of one component. -/
noncomputable def cerr (σ C r a h R : ℝ) (J N : ℕ) : ℝ := 2 * err σ C r h J N + errTail σ C a R

lemma approx_Ioi (G : IsSectorial Γ S σ C r a) {s h R : ℝ} (hs : s ∈ S) (hS : ∀ x ∈ S, x ≤ s)
    (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R) (hsR : |s| ≤ R) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    Approx Γ S σ (Set.Ioi s) (J * N) (err σ C r h J N + errTail σ C a R) (J * C) (3 * R) := by
  obtain ⟨l, a1, a2, a3, a4⟩ := half_line G (s := s) (Or.inl rfl) hs
    (fun x hx => by simpa using hS x hx) hh h1 hR hN J hJ
  refine ⟨l, a1.le, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans (by linarith)⟩, a3,
    fun F hF => ?_⟩
  obtain ⟨b1, b2⟩ := a4 F hF
  have mp := measurePreserving_add_left volume s
  have me := measurableEmbedding_addLeft s
  have hpre : (fun x => s + x) ⁻¹' (Set.Ioi s) = Set.Ioi 0 := by ext x; simp
  have e : (fun ρ : ℝ => F ((s + 1 * ρ : ℝ) : ℂ) • Γ ((s + 1 * ρ : ℝ) : ℂ)) =
      (fun x : ℝ => F x • Γ x) ∘ fun x => s + x := by funext x; simp
  constructor
  · rw [← mp.integrableOn_comp_preimage me, hpre, ← e]; exact b1
  · rw [← mp.setIntegral_preimage_emb me, hpre]
    simpa using b2

lemma approx_Iic (G : IsSectorial Γ S σ C r a) {s h R : ℝ} (hs : s ∈ S) (hS : ∀ x ∈ S, s ≤ x)
    (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R) (hsR : |s| ≤ R) {N : ℕ} (hN : N ≠ 0) (J : ℕ)
    (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    Approx Γ S σ (Set.Iic s) (J * N) (err σ C r h J N + errTail σ C a R) (J * C) (3 * R) := by
  obtain ⟨l, a1, a2, a3, a4⟩ := half_line G (s := s) (Or.inr rfl) hs
    (fun x hx => by simpa using hS x hx) hh h1 hR hN J hJ
  refine ⟨l, a1.le, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans (by linarith)⟩, a3,
    fun F hF => ?_⟩
  obtain ⟨b1, b2⟩ := a4 F hF
  have mp := Measure.measurePreserving_sub_left volume s
  have me := (MeasurableEquiv.subLeft s).measurableEmbedding
  have hpre : (fun x => s - x) ⁻¹' (Set.Iio s) = Set.Ioi 0 := by ext x; simp
  have e : (fun ρ : ℝ => F ((s + -1 * ρ : ℝ) : ℂ) • Γ ((s + -1 * ρ : ℝ) : ℂ)) =
      (fun x : ℝ => F x • Γ x) ∘ fun x => s - x := by
    funext x; simp only [neg_one_mul, ← sub_eq_add_neg, Function.comp]
  have h2 : ∫ ρ in Set.Ioi (0 : ℝ), F ((s + -1 * ρ : ℝ) : ℂ) • Γ ((s + -1 * ρ : ℝ) : ℂ) =
      ∫ x in Set.Iio s, F (x : ℂ) • Γ x := by
    have := mp.setIntegral_preimage_emb me (fun x : ℝ => F x • Γ x) (Set.Iio s)
    rw [hpre] at this
    rw [← this, e]; rfl
  constructor
  · rw [integrableOn_Iic_iff_integrableOn_Iio, ← mp.integrableOn_comp_preimage me, hpre, ← e]
    exact b1
  · rw [integral_Iic_eq_integral_Iio, ← h2]; exact b2

/-- The whole axis. -/
theorem approx_univ (G : IsSectorial Γ S σ C r a) {h R : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hR : 1 < R) (hSR : ∀ x ∈ S, |x| ≤ R) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ (y - x) / 2)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : R ≤ h * (1 + σ / 48) ^ J) (hC : 0 ≤ C) :
    Approx Γ S σ Set.univ ((#S + 1) * (2 * (J * N))) ((#S + 1 : ℕ) * cerr σ C r a h R J N)
      ((#S + 1 : ℕ) * (2 * (J * C))) (3 * R) := by
  have hσ := G.σ_pos
  have hr := G.r_pos
  have ha := G.a_pos
  have e0 : 0 ≤ err σ C r h J N := by unfold err; positivity
  have e1 : 0 ≤ errTail σ C a R := by unfold errTail; positivity
  have key : ∀ n, ∀ b ∈ S, #(S.filter (· ≤ b)) = n →
      Approx Γ S σ (Set.Iic b) (n * (2 * (J * N))) (n * cerr σ C r a h R J N)
        (n * (2 * (J * C))) (3 * R) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb hn
      by_cases hp : (S.filter (· < b)).Nonempty
      · set c := (S.filter (· < b)).max' hp with hc
        obtain ⟨hcS, hcb⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hp)
        have hnb : ∀ s ∈ S, s ≤ c ∨ b ≤ s := fun s hs => by
          rcases lt_or_ge s b with h2 | h2
          · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hs, h2⟩))
          · exact Or.inr h2
        have hlt : #(S.filter (· ≤ c)) < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨b, ?_, ?_⟩)
          · intro x hx
            obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨h2, h3.trans hcb.le⟩
          · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
          · simp only [Finset.mem_filter, not_and, not_le]; exact fun _ => hcb
        have i1 := ih _ hlt c hcS rfl
        have hbR := abs_le.mp (hSR b hb)
        have hcR := abs_le.mp (hSR c hcS)
        have i2 := approx_Ioc G hcS hb hcb hnb hh h1 (hgap c hcS b hb hcb) hN J
          (le_trans (by linarith) hJ) (R := 3 * R)
          (by linarith [hSR c hcS]) (by linarith [hSR b hb])
        have i3 := i1.union i2 (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_lt.mpr hx))
          measurableSet_Ioc
        rw [Set.Iic_union_Ioc_eq_Iic hcb.le] at i3
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h2 : #(S.filter (· ≤ c)) ≤ m := by omega
        have h2' : (#(S.filter (· ≤ c)) : ℝ) ≤ m := by exact_mod_cast h2
        have h3 : 0 ≤ cerr σ C r a h R J N := by unfold cerr; positivity
        refine i3.mono ?_ ?_ ?_ le_rfl
        · have := Nat.mul_le_mul_right (2 * (J * N)) h2
          rw [add_mul]; omega
        · have := mul_le_mul_of_nonneg_right h2' h3
          push_cast; unfold cerr at this ⊢; linarith
        · have := mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ 2 * ((J : ℝ) * C))
          push_cast; linarith
      · have hmin : ∀ x ∈ S, b ≤ x := fun x hx => by
          by_contra h2
          exact hp ⟨x, Finset.mem_filter.mpr ⟨hx, not_le.mp h2⟩⟩
        have hn1 : 1 ≤ n := by
          rw [← hn]; exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, le_rfl⟩⟩
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have h3 : 0 ≤ cerr σ C r a h R J N := by unfold cerr; positivity
        refine (approx_Iic G hb hmin hh h1 hR (hSR b hb) hN J hJ).mono ?_ ?_ ?_ le_rfl
        · have := Nat.mul_le_mul_right (2 * (J * N)) hn1; omega
        · have := mul_le_mul_of_nonneg_right hn1' h3
          unfold cerr at this ⊢; linarith
        · have h4 : 0 ≤ (J : ℝ) * C := by positivity
          have := mul_le_mul_of_nonneg_right hn1' (by positivity : 0 ≤ 2 * ((J : ℝ) * C))
          linarith
  have hne : S.Nonempty := ⟨0, G.zero_mem⟩
  set b := S.max' hne
  have hbS := S.max'_mem hne
  have hbm : ∀ x ∈ S, x ≤ b := fun x hx => S.le_max' x hx
  have hf : S.filter (· ≤ b) = S := Finset.filter_true_of_mem hbm
  have i1 := key _ b hbS rfl
  rw [hf] at i1
  have i2 := (approx_Ioi G hbS hbm hh h1 hR (hSR b hbS) hN J hJ)
  have i3 := i1.union i2 (Set.Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi
  rw [Set.Iic_union_Ioi] at i3
  have h4 : 0 ≤ (J : ℝ) * C := by positivity
  refine i3.mono ?_ ?_ ?_ le_rfl
  · rw [add_mul]; omega
  · push_cast; unfold cerr; linarith
  · push_cast; linarith

omit [CompleteSpace E] in
lemma C_nonneg' (G : IsSectorial Γ S σ C r a) : 0 ≤ C := by
  have hne : S.Nonempty := ⟨0, G.zero_mem⟩
  have h1 := dS_outside (S := S) (s := S.max' hne) (e := 1) (ρ := 1) (Or.inl rfl)
    (S.max'_mem hne) (fun x hx => by simpa using S.le_max' x hx) zero_le_one
  exact G.C_nonneg (z := ((S.max' hne + 1 * 1 : ℝ) : ℂ)) (by
    simpa using vert_mem (y := 0) G.σ_pos one_pos h1 le_rfl (by have := G.σ_pos; positivity))

/-- **Lemma 3, quadrature.** One rule with `O(log² (1/ε))` nodes serves every admissible factor,
    in particular all `g_u(ω) e^{-iωs}` (`adm_kernel`). -/
theorem quadrature (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ l : List (ℂ × ℂ), (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) l ∧ mass Γ l ≤ K * Real.log (1 / ε) ∧
      ∀ F, Adm F → Integrable (fun x : ℝ => F x • Γ x) ∧
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε := by
  have hσ := G.σ_pos
  have hr := G.r_pos
  have ha := G.a_pos
  have hC := C_nonneg' G
  set m : ℝ := ((#S + 1 : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  set A := m * (2 * (2 * C / r + σ * C)) with hA
  set B := m * (σ * C + 2 * C / a) with hB
  set D := m * (2 * C) with hD
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  -- the short scale
  obtain ⟨h0, hh0, hh1, hgap, hAh⟩ : ∃ h0 : ℝ, 0 < h0 ∧ h0 ≤ 1 ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → h0 ≤ (y - x) / 2) ∧ A * h0 ^ r ≤ 1 / 4 := by
    have t1 : Tendsto (fun x : ℝ => A * x ^ r) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const hr.le).tendsto 0).const_mul A
      rw [Real.zero_rpow hr.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ u ∈ S, ∀ v ∈ S, u < v → x ≤ (v - u) / 2 := by
      rw [Filter.eventually_all_finset]; intro u _
      rw [Filter.eventually_all_finset]; intro v _
      by_cases huv : u < v
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (v - u) / 2 by linarith))]
          with x hx _ using le_of_lt hx
      · exact Filter.Eventually.of_forall fun x h => absurd h huv
    have t3 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    have t4 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨x, h1, h2, h3, h4⟩ := ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (t2.and (t3.and t4))).exists
    exact ⟨x, h4, h3.le, h2, h1⟩
  -- the long scale
  obtain ⟨R0, hR1, hRS, hBR⟩ : ∃ R0 : ℝ, 1 < R0 ∧ (∀ x ∈ S, |x| ≤ R0) ∧ B * R0 ^ (-a) ≤ 1 / 4 := by
    have t1 : Tendsto (fun x : ℝ => B * x ^ (-a)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop ha).const_mul B
      rwa [mul_zero] at this
    have t2 : ∀ᶠ x : ℝ in atTop, ∀ u ∈ S, |u| ≤ x := by
      rw [Filter.eventually_all_finset]; exact fun u _ => eventually_ge_atTop _
    obtain ⟨x, h1, h2, h3⟩ := ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (t2.and (eventually_gt_atTop 1))).exists
    exact ⟨x, h3, h2, h1⟩
  have hR00 : 0 < R0 := by linarith
  set lq := Real.log (1 + σ / 48) with hlq
  have hlq0 : 0 < lq := Real.log_pos (by linarith)
  set X0 := Real.log (R0 / h0) with hX0
  have hX00 : 0 ≤ X0 := Real.log_nonneg ((one_le_div hh0).mpr (by linarith))
  set c1 := 2 * (X0 / lq) + (1 / a + 1 / r) / lq + 2 with hc1
  have hc10 : 0 < c1 := by positivity
  set T := 4 * D * c1 with hT
  have hT0 : 0 ≤ T := by positivity
  set c2 := 8 + 4 * T with hc2
  have hl3 : 0 ≤ Real.log (3 * R0) := Real.log_nonneg (by linarith)
  refine ⟨2 * m * c1 * c2 + 2 * m * C * c1 + (1 / a + 2 * Real.log (3 * R0)) + 1, by positivity,
    fun ε hε hε2 => ?_⟩
  set K := 2 * m * c1 * c2 + 2 * m * C * c1 + (1 / a + 2 * Real.log (3 * R0)) + 1 with hK
  set L := Real.log (1 / ε) with hL
  have hL1 : 1 ≤ 2 * L := by
    have h1 : Real.log 2 ≤ L := Real.log_le_log two_pos (by
      rw [le_div_iff₀ hε]; linarith)
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < L := by linarith
  have hεL : ε = Real.exp (-L) := by
    rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set h := h0 * Real.exp (-L / r) with hh
  set R := R0 * Real.exp (L / a) with hR
  have hhp : 0 < h := by positivity
  have hhh0 : h ≤ h0 := mul_le_of_le_one_right hh0.le (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le))
  have hRR0 : R0 ≤ R := le_mul_of_one_le_right hR00.le (Real.one_le_exp (by positivity))
  have ehr : h ^ r = h0 ^ r * ε := by
    rw [hh, Real.mul_rpow hh0.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hr.ne', hεL]
  have eRa : R ^ (-a) = R0 ^ (-a) * ε := by
    rw [hR, Real.mul_rpow hR00.le (Real.exp_pos _).le, ← Real.exp_mul, hεL]
    congr 2; field_simp
  set X := (X0 + L * (1 / a + 1 / r)) / lq with hX
  have hX1 : 0 ≤ X := by positivity
  set J := ⌈X⌉₊ with hJ
  have hJc : (J : ℝ) ≤ c1 * L := by
    have h1 : (J : ℝ) < X + 1 := Nat.ceil_lt_add_one hX1
    have h2 : X0 / lq ≤ X0 / lq * (2 * L) := le_mul_of_one_le_right (by positivity) hL1
    have h3 : X = X0 / lq + L * ((1 / a + 1 / r) / lq) := by rw [hX, add_div, mul_div_assoc]
    rw [hc1]; linarith
  have hJq : R ≤ h * (1 + σ / 48) ^ J := by
    have h1 : X * lq ≤ J * lq := by gcongr; exact Nat.le_ceil X
    rw [hX, div_mul_cancel₀ _ hlq0.ne'] at h1
    have h2 : (1 + σ / 48) ^ J = Real.exp (J * lq) := by
      rw [mul_comm, Real.exp_mul, hlq, Real.exp_log (by linarith), Real.rpow_natCast]
    have h3 : R = h * Real.exp (X0 + L * (1 / a + 1 / r)) := by
      rw [hh, hR, Real.exp_add, hX0, Real.exp_log (by positivity)]
      have : Real.exp (L * (1 / a + 1 / r)) = Real.exp (L / a) * Real.exp (L / r) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : Real.exp (-L / r) * Real.exp (L / r) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      rw [this]
      calc R0 * Real.exp (L / a) = R0 * Real.exp (L / a) *
            (Real.exp (-L / r) * Real.exp (L / r)) := by rw [h5, mul_one]
        _ = _ := by field_simp
    rw [h2, h3]
    gcongr
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  set Y := (2 * L + T) / Real.log 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  set N := ⌈Y⌉₊ + 1 with hN
  have hNc : (N : ℝ) ≤ c2 * L := by
    have h1 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0
    have h2 : Y ≤ 2 * (2 * L + T) := by
      rw [hY, div_le_iff₀ hl2']; nlinarith
    have h3 : T ≤ T * (2 * L) := le_mul_of_one_le_right hT0 hL1
    rw [hN, hc2]; push_cast; linarith
  have hNe : (1 / 2 : ℝ) ^ N ≤ ε * ε * Real.exp (-T) := by
    have h1 : Y * Real.log 2 ≤ N * Real.log 2 := by
      gcongr; exact (Nat.le_ceil Y).trans (by rw [hN]; push_cast; linarith)
    rw [hY, div_mul_cancel₀ _ hl2'.ne'] at h1
    have h2 : (1 / 2 : ℝ) ^ N = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast, one_div,
        inv_pow]
    rw [h2, hεL, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨l, a1, a2, a3, a4⟩ := approx_univ G hhp (hhh0.trans hh1) (hR1.trans_le hRR0)
    (fun x hx => (hRS x hx).trans hRR0) (fun x hx y hy hxy => hhh0.trans (hgap x hx y hy hxy))
    (N := N) (by omega) J hJq hC
  have hKL : 0 ≤ K * L := by positivity
  refine ⟨l, ?_, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans ?_⟩, ?_, fun F hF => ?_⟩
  · have h1 : (l.length : ℝ) ≤ m * (2 * (J * N)) := by rw [hm]; exact_mod_cast a1
    have h2 : (J : ℝ) * N ≤ c1 * L * (c2 * L) := by gcongr
    calc (l.length : ℝ) ≤ m * (2 * (c1 * L * (c2 * L))) := h1.trans (by gcongr)
      _ = 2 * m * c1 * c2 * L ^ 2 := by ring
      _ ≤ K * L ^ 2 := by
          gcongr; rw [hK]
          have : 0 ≤ 2 * m * C * c1 + (1 / a + 2 * Real.log (3 * R0)) + 1 := by positivity
          linarith
  · have h1 : 3 * R = Real.exp (Real.log (3 * R0) + L / a) := by
      rw [Real.exp_add, Real.exp_log (by positivity), hR]; ring
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have h2 : Real.log (3 * R0) ≤ Real.log (3 * R0) * (2 * L) := le_mul_of_one_le_right hl3 hL1
    have h3 : 0 ≤ (2 * m * c1 * c2 + 2 * m * C * c1 + 1) * L := by positivity
    calc _ ≤ (1 / a + 2 * Real.log (3 * R0)) * L := by
          rw [add_mul, one_div_mul_eq_div]; linarith
      _ ≤ K * L := by rw [hK]; linarith
  · refine a3.trans ?_
    rw [← hm]
    calc m * (2 * (J * C)) ≤ m * (2 * (c1 * L * C)) := by gcongr
      _ = 2 * m * C * c1 * L := by ring
      _ ≤ K * L := by
          gcongr; rw [hK]
          have : 0 ≤ 2 * m * c1 * c2 + (1 / a + 2 * Real.log (3 * R0)) + 1 := by positivity
          linarith
  · obtain ⟨b1, b2⟩ := a4 F hF
    rw [integrableOn_univ] at b1
    rw [setIntegral_univ] at b2
    refine ⟨b1, b2.trans ?_⟩
    rw [← hm]
    have h1 : m * cerr σ C r a h R J N = A * h ^ r + D * J * (1 / 2) ^ N + B * R ^ (-a) := by
      rw [cerr, err, errTail, hA, hB, hD]; ring
    have h2 : D * J * (1 / 2) ^ N ≤ ε / 4 := by
      have h3 : L * ε ≤ 1 := by
        have : L * ε ≤ Real.exp L * ε := by gcongr; linarith [Real.add_one_le_exp L]
        rwa [hεL, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hεL] at this
      have h4 : T * Real.exp (-T) ≤ 1 := by
        have : T * Real.exp (-T) ≤ Real.exp T * Real.exp (-T) := by
          gcongr; linarith [Real.add_one_le_exp T]
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      calc D * J * (1 / 2) ^ N ≤ D * (c1 * L) * (ε * ε * Real.exp (-T)) := by gcongr
        _ = (T * Real.exp (-T)) * (L * ε) * (ε / 4) := by rw [hT]; ring
        _ ≤ 1 * 1 * (ε / 4) := by gcongr
        _ = ε / 4 := by ring
    have h5 : A * h ^ r ≤ ε / 4 := by
      rw [ehr, ← mul_assoc]
      calc _ ≤ 1 / 4 * ε := by gcongr
        _ = _ := by ring
    have h6 : B * R ^ (-a) ≤ ε / 4 := by
      rw [eRa, ← mul_assoc]
      calc _ ≤ 1 / 4 * ε := by gcongr
        _ = _ := by ring
    rw [h1]; linarith

end ImpurityComplexity.Sectorial
