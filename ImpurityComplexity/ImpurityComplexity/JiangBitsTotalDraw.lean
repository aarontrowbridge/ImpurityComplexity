import ImpurityComplexity.JiangBits
import ImpurityComplexity.JiangCostTotal

/-!
# Size of the programs for the weights and for the sampling

The programs of `cost_weight` and `cost_cumulative` in the calculus `SC` (`sc_weight`,
`sc_cumulative`). The weights divide by `π` and by `e^{-πt/b} - e^{-2iϑ}`, whose modulus is at least
`sin ϑ` (`phase_gap`). The cumulative weights need the square roots `r_j` of the nonzero squared
couplings only (`sc_rb`). `SC.comap` restricts a program to a subfamily of instances when its inputs
are bounded on the whole family, and `SC.bits_acc` is `SC.bits` with the resolution `2^{-b} ≤ ε`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

variable {Ω Ω' : Type*} {S T : Set (Ω → ℂ)} {μ : ℝ}

/-- **The number of bits of a program of bounded size**, as `SC.bits`, with `2^{-b} ≤ ε`. -/
theorem SC.bits_acc {Z : ℕ} [hZ : Fact (2 ≤ Z)] {c : ℕ} {X ε : ℝ} (h : SC Z μ S T c) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hX : 2 ≤ X) (hX' : μ⁻¹ ≤ X) (hS : ∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεX : 1 / ε ≤ X) : ∃ b : ℕ, BitComputesRt S T (Z ^ c) b ε ∧
      (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ 2 ^ b) ∧ (2 : ℝ)⁻¹ ^ b ≤ ε ∧
        (b : ℝ) ≤ 40 * (Z : ℝ) ^ (2 * c) * Real.log X + 1 := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have hX1 : 1 ≤ X := by linarith
  set g := Z ^ c with hg
  have hg1 : 1 ≤ g := one_le_pow_size Z c
  set R := X ^ g with hR
  have hXR : X ≤ R := le_self_pow₀ hX1 (by omega)
  have hR1 : 1 ≤ R := hX1.trans hXR
  obtain ⟨b1, b2⟩ := bits_spec g hR1 hμ hμ1 hε hε1
  have b2 := b2 (by omega)
  set b := Arith.bits g R μ ε
  set ρ := (2 : ℝ)⁻¹ ^ b with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hG : 1 ≤ 5 * R / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hl := h4 X hX hX' hS
  refine ⟨b, ⟨μ, hμ, l, h1, h2, h3, fun z hz ω => (hl z hz ω).trans b2,
    fun P L hP hL hrun => ?_⟩, fun s hs ω => (hS s hs ω).trans (hXR.trans b2), ?_, ?_⟩
  · have hlen : L.length ≤ g := by rw [← List.length_map (f := Prod.fst), hL]; exact h1
    have hsm : ρ * (5 * R / μ ^ 2) ^ L.length ≤ μ * ε / 2 := le_trans (by gcongr) b1
    have := RRunsRt.err hR1 hμ hμ1 hρ0 hrun le_rfl (fun a ha ω =>
      ⟨(hS a.1 (hP a ha).1 ω).trans hXR, (hP a ha).2 ω⟩)
      (fun a ha ω => hl a.1 (hL ▸ List.mem_map_of_mem ha) ω) (hsm.trans (by nlinarith))
    exact fun a ha ω => (this a ha ω).trans (hsm.trans (by nlinarith))
  · have h5 : ρ ≤ ρ * (5 * R / μ ^ 2) ^ g := le_mul_of_one_le_right hρ0 (one_le_pow₀ hG)
    exact h5.trans (b1.trans (by nlinarith))
  · have hlX : 1 / 2 ≤ Real.log X := by
      have h5 := Real.log_two_gt_d9
      have := Real.log_le_log (by norm_num) hX
      linarith
    have k1 : Real.log (5 * R / μ ^ 2) ≤ (g + 5) * Real.log X := by
      have : 5 * R / μ ^ 2 ≤ X ^ (g + 5) := by
        have h5 : (5 : ℝ) ≤ X ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hX 3]
        calc 5 * R / μ ^ 2 = 5 * R * μ⁻¹ ^ 2 := by rw [inv_pow]; rfl
          _ ≤ X ^ 3 * R * X ^ 2 := by gcongr
          _ = X ^ (g + 5) := by rw [hR]; ring
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_pow]; push_cast; rfl
    have k2 : Real.log (2 / (μ * ε)) ≤ 3 * Real.log X := by
      have : 2 / (μ * ε) ≤ X ^ 3 := by
        calc 2 / (μ * ε) = 2 * μ⁻¹ * (1 / ε) := by field_simp
          _ ≤ X * X * X := by gcongr
          _ = X ^ 3 := by ring
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_pow]; push_cast; rfl
    refine (bits_le g hR1 hμ hμ1 hε hε1).trans ?_
    have e : (Z : ℝ) ^ (2 * c) = (g : ℝ) ^ 2 := by rw [hg]; push_cast; ring
    rw [e]
    have hg1' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    have k3 : (g : ℝ) * Real.log (5 * R / μ ^ 2) ≤ g * ((g + 5) * Real.log X) := by gcongr
    have hgl : (0 : ℝ) ≤ g * Real.log X := mul_nonneg (by linarith) (by linarith)
    have k4 : (g : ℝ) * ((g + 5) * Real.log X) ≤ 6 * (g : ℝ) ^ 2 * Real.log X := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hg1') hgl]
    have k5 : Real.log X ≤ (g : ℝ) ^ 2 * Real.log X :=
      le_mul_of_one_le_left (by linarith) (one_le_pow₀ hg1')
    linarith

/-! ## Subfamilies -/

lemma BRunsRt.comap (f : Ω' → Ω) : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, BRunsRt μ S l →
    BRunsRt μ (pull f S) (l.map fun z ω => z (f ω))
  | [], _, _ => trivial
  | z :: l, S, ⟨h1, h2⟩ => by
    refine ⟨?_, by rw [← pull_insert]; exact h2.comap f⟩
    cases h1 with
    | arith h => cases h with
      | const p q => exact .arith (.const p q)
      | add ha hb => exact .arith (.add (mem_pull f ha) (mem_pull f hb))
      | sub ha hb => exact .arith (.sub (mem_pull f ha) (mem_pull f hb))
      | mul ha hb => exact .arith (.mul (mem_pull f ha) (mem_pull f hb))
      | div ha hb h0 => exact .arith (.div (mem_pull f ha) (mem_pull f hb) fun ω => h0 (f ω))
      | conj ha => exact .arith (.conj (mem_pull f ha))
    | sqrt hx h0 => exact .sqrt (mem_pull f hx) fun ω => h0 (f ω)

/-- **Subfamilies.** If the inputs are at most `1/μ` for all instances, a program is one for the
    instances `f ω`, of the same size. -/
theorem SC.comap {Z c : ℕ} (f : Ω' → Ω) (h : SC Z μ S T c) (h2 : 2 ≤ μ⁻¹)
    (hS : ∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ μ⁻¹) : SC Z μ (pull f S) (pull f T) c := by
  obtain ⟨l, h1, h3, h4, h5⟩ := h
  refine ⟨_, by rwa [List.length_map], h3.comap f, pull_sub_of_sub f h4,
    fun X _ hX' _ z hz ω => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact (h5 μ⁻¹ h2 le_rfl hS y hy (f ω)).trans (pow_le_pow_left₀ (by linarith) hX' _)

/-! ## The weights of the continuation -/

variable {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < μ)] {e : ℕ}

/-- The first powers of a number. -/
lemma sc_powers {x : Ω → ℂ} (hx : x ∈ S) {N : ℕ} (hN : N ≤ Z ^ e) :
    SC Z μ S {z | ∃ n ≤ N, z = fun ω => x ω ^ n} (2 * e + 3) := by
  refine (sc_one.bind (c' := e + e + 2) fun S₁ s1 g1 => ?_).le (by omega)
  refine SC.loop (S := S₁) (T := fun j => {z | ∃ n ≤ j, z = fun ω => x ω ^ n}) (b := e) hN ?_
    (fun j hj X hX _ hSX t ht ω => ?_) fun j _ S' hS' hT => ?_
  · rintro _ ⟨n, hn, rfl⟩
    obtain rfl : n = 0 := by omega
    simpa using sub_single.mp g1
  · obtain ⟨n, hn, rfl⟩ := ht
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hSX _ (s1 hx) ω) n).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  · refine ((sc_mul (hT ⟨j, le_rfl, rfl⟩) (hS' (s1 hx))).union
      (SC.of_subset (T := {z | ∃ n ≤ j, z = fun ω => x ω ^ n}) hT 0)).sub subset_rfl ?_
    rintro _ ⟨n, hn, rfl⟩
    rcases Nat.lt_or_ge j n with h | h
    · obtain rfl : n = j + 1 := by omega
      exact .inl (by simp [pow_succ])
    · exact .inr ⟨n, h, rfl⟩

lemma norm_inv_nat_le (n : ℕ) : ‖(((1 / n : ℚ)) : ℂ)‖ ≤ 2 := by
  push_cast
  rw [norm_div, norm_one, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith)]; linarith

/-- The coefficients of the powers of the strip map are bounded by powers of those of the map. -/
lemma norm_powCoef_le {b ϑ X : ℝ} (hX : 2 ≤ X) {N : ℕ} (h : ∀ n ≤ N, ‖stripCoef b ϑ n‖ ≤ X) :
    ∀ k, ∀ n ≤ N, ‖powCoef b ϑ k n‖ ≤ X ^ ((N + 2) * k)
  | 0, n, _ => by rw [powCoef]; split_ifs <;> simp
  | k + 1, n, hn => by
    rw [powCoef]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖powCoef b ϑ k i * stripCoef b ϑ (n - i)‖
        ≤ ∑ _i ∈ Finset.range (n + 1), X ^ ((N + 2) * k) * X := Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [norm_mul]
          exact mul_le_mul (norm_powCoef_le hX h k i (by omega)) (h _ (by omega)) (norm_nonneg _)
            (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * X * X ^ ((N + 2) * k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ X ^ (N + 2) * X ^ ((N + 2) * k) := by
          gcongr
          rw [show N + 2 = N + 1 + 1 by omega, pow_succ]
          gcongr
          exact nat_le_pow hX (by omega)
      _ = _ := by rw [← pow_add]; congr 1; ring

/-- `e^{-2iϑ}` stays away from the positive half line. -/
lemma phase_gap {r ϑ : ℝ} (hr : 0 ≤ r) (h0 : 0 < ϑ) (h1 : ϑ ≤ Real.pi / 2) :
    Real.sin ϑ ≤ ‖(r : ℂ) - Complex.exp (-(2 * ϑ : ℝ) * Complex.I)‖ := by
  have hs : 0 ≤ Real.sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos])
  have h8 : (Complex.exp (-(2 * ϑ : ℝ) * Complex.I)).re = 1 - 2 * Real.sin ϑ ^ 2 := by
    rw [Complex.exp_re]; simp [Real.cos_two_mul, Real.cos_sq']; ring
  have h9 : (Complex.exp (-(2 * ϑ : ℝ) * Complex.I)).im = -(2 * Real.sin ϑ * Real.cos ϑ) := by
    rw [Complex.exp_im]; simp [Real.sin_two_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, h8, h9,
    Complex.ofReal_re, Complex.ofReal_im]
  have hc := Real.sin_sq_add_cos_sq ϑ
  set s := Real.sin ϑ
  set c := Real.cos ϑ
  have hc' : c ^ 2 = 1 - s ^ 2 := by linarith
  have e1 : (r - (1 - 2 * s ^ 2)) * (r - (1 - 2 * s ^ 2)) +
      (0 - -(2 * s * c)) * (0 - -(2 * s * c)) =
      (r - (1 - 2 * s ^ 2)) ^ 2 + 4 * s ^ 2 * (1 - s ^ 2) := by rw [← hc']; ring
  rw [e1]
  rcases le_total (1 - 2 * s ^ 2) 0 with h | h
  · nlinarith [mul_nonneg hr (neg_nonneg.mpr h), sq_nonneg r, sq_nonneg c]
  · nlinarith [sq_nonneg (r - (1 - 2 * s ^ 2)), mul_nonneg (sq_nonneg s) h]

/-- **Size of the program for the weights of the continuation.** -/
theorem sc_weight {b ϑ t : Ω → ℝ} {N : ℕ} (hNZ : N + 1 ≤ Z) (hμ1 : μ ≤ 1)
    (hden : ∀ ω, μ ≤ ‖((Real.exp (-(Real.pi * t ω / b ω)) : ℝ) : ℂ) -
      Complex.exp (-(2 * ϑ ω : ℝ) * Complex.I)‖) (hbS : (fun ω => (b ω : ℂ)) ∈ S)
    (hπ : (fun _ => (Real.pi : ℂ)) ∈ S)
    (hq : (fun ω => Complex.exp (-(2 * ϑ ω : ℝ) * Complex.I)) ∈ S)
    (hr : (fun ω => ((Real.exp (-(Real.pi * t ω / b ω)) : ℝ) : ℂ)) ∈ S) :
    SC Z μ S {z | ∃ k ≤ N, z = fun ω => weight (b ω) (ϑ ω) (t ω) N k} 80 := by
  have hN1 : N + 1 ≤ Z ^ 1 := by rwa [pow_one]
  have hN0 : N ≤ Z ^ 1 := by omega
  have hcard : (Finset.range (N + 1)).card ≤ Z ^ 1 := by rwa [Finset.card_range]
  have c1 : SC Z μ S {fun ω => (b ω : ℂ) / (Real.pi * Complex.I)} 4 :=
    (sc_gauss (S := S) I_mem_gauss (by simp)).bind fun S₁ s1 g1 =>
      (sc_mul (s1 hπ) (sub_single.mp g1)).bind fun S₂ s2 g2 =>
        sc_div (s2 (s1 hbS)) (sub_single.mp g2) fun _ => by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
          linarith [Real.pi_gt_three]
  refine (c1.bind (c' := 70) fun S₁ s1 g1 => ?_).le (by norm_num)
  refine ((sc_powers (e := 1) (s1 hq) hN0).bind (c' := 60) fun S₂ s2 g2 => ?_).le (by norm_num)
  have c3 : SC Z μ S₂ (⋃ n ∈ Finset.range (N + 1), {fun ω => stripCoef (b ω) (ϑ ω) n}) 11 := by
    refine (SC.biUnion (S := S₂) (e := 1) (c := 9) (Finset.range (N + 1))
      (T := fun n => {fun ω => stripCoef (b ω) (ϑ ω) n}) hcard fun n hn => ?_).le (by norm_num)
    have h3 := g2 ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩
    exact ((SC.mem (s2 (sub_single.mp g1))).mul (((sc_one (S := S₂)).sub' (SC.mem h3)).mul
      (sc_rat (1 / n : ℚ) (norm_inv_nat_le n)))).le (by norm_num)
  refine (c3.bind (c' := 45) fun S₃ s3 g3 => ?_).le (by norm_num)
  have hsc : ∀ n ≤ N, (fun ω => stripCoef (b ω) (ϑ ω) n) ∈ S₃ := fun n hn =>
    g3 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl)
  have c4 := SC.biUnion (S := S₃) (μ := μ) (e := 1) (c := 0) (Finset.range (N + 1))
    (T := fun n => {fun ω => powCoef (b ω) (ϑ ω) 0 n}) hcard fun n _ => by
      by_cases h : n = 0
      · simpa [powCoef, h] using sc_one (S := S₃)
      · simpa [powCoef, h] using sc_zero (S := S₃)
  refine (c4.bind (c' := 42) fun S₄ s4 g4 => ?_).le (by norm_num)
  have c5 : SC Z μ S₄ {z | ∃ k ≤ N, ∃ n ≤ N, z = fun ω => powCoef (b ω) (ϑ ω) k n} (1 + 3 + 8) := by
    refine SC.loop (S := S₄) (c := 8) (b := 3)
      (T := fun j => {z | ∃ k ≤ j, ∃ n ≤ N, z = fun ω => powCoef (b ω) (ϑ ω) k n}) (n := N) hN0
      ?_ (fun j hj X hX _ hSX t ht ω => ?_) fun j _ S' hS' hT => ?_
    · rintro _ ⟨k, hk, n, hn, rfl⟩
      obtain rfl : k = 0 := by omega
      exact g4 (Set.mem_biUnion
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl)
    · obtain ⟨k, hk, n, hn, rfl⟩ := ht
      refine (norm_powCoef_le hX (fun n hn => hSX _ (s4 (hsc n hn)) ω) k n hn).trans
        (pow_le_pow_right₀ (by linarith) (mul_size (c := 2) (c' := 1)
          (add_size (c := 1) (c' := 1) hN0 (two_size Z) (by norm_num) (by norm_num)) (by omega)
            (by norm_num)))
    · have h2 := SC.biUnion (S := S') (μ := μ) (e := 1) (c := 5) (Finset.range (N + 1))
        (T := fun n => {fun ω => powCoef (b ω) (ϑ ω) (j + 1) n}) hcard fun n hn => by
          have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          exact sc_sum (S := S') (c := 1) (e := 1) (Finset.range (n + 1))
            (f := fun i ω => powCoef (b ω) (ϑ ω) j i * stripCoef (b ω) (ϑ ω) (n - i))
            (by rw [Finset.card_range]; omega) fun i hi =>
              sc_mul (hT ⟨j, le_rfl, i, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn',
                rfl⟩) (hS' (s4 (hsc (n - i) ((Nat.sub_le _ _).trans hn'))))
      refine (h2.union (SC.of_subset
        (T := {z | ∃ k ≤ j, ∃ n ≤ N, z = fun ω => powCoef (b ω) (ϑ ω) k n}) hT 0)).mono
          subset_rfl ?_ (by norm_num)
      rintro _ ⟨k, hk, n, hn, rfl⟩
      rcases Nat.lt_or_ge j k with h | h
      · obtain rfl : k = j + 1 := by omega
        exact .inl (Set.mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) rfl)
      · exact .inr ⟨k, h, n, hn, rfl⟩
  refine (c5.bind (c' := 28) fun S₅ s5 g5 => ?_).le (by norm_num)
  have s05 : S ⊆ S₅ := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have c6 : SC Z μ S₅ {fun ω => point (b ω) (ϑ ω) (t ω)} 9 := by
    refine ((((SC.mem (s05 hr)).sub' sc_one).union (sc_sub (s05 hr) (s05 hq))).bind
      fun S' s' g' => sc_div (g' (.inl rfl)) (g' (.inr rfl)) hden).le (by norm_num)
  refine (c6.bind (c' := 17) fun S₆ s6 g6 => ?_).le (by norm_num)
  refine ((sc_powers (e := 1) (sub_single.mp g6) hN0).bind (c' := 6) fun S₇ s7 g7 => ?_).le
    (by norm_num)
  refine (SC.biUnion (S := S₇) (e := 1) (c := 5) (Finset.range (N + 1))
    (T := fun k => {fun ω => weight (b ω) (ϑ ω) (t ω) N k}) hcard fun k hk => ?_).sub subset_rfl ?_
  · simp only [weight_eq]
    exact sc_sum (S := S₇) (c := 1) (e := 1) (Finset.range (N + 1))
      (f := fun n ω => powCoef (b ω) (ϑ ω) k n * point (b ω) (ϑ ω) (t ω) ^ n) hcard fun n hn =>
        sc_mul (s7 (s6 (g5 ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), n,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩)))
          (g7 ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), rfl⟩)
  · rintro _ ⟨k, hk, rfl⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) rfl

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD CTQMC Quench Exchange

section Family

variable {m L : ℕ} {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ}
  [hμ : Fact (0 < μ)] (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ) (τ : DType m L)
  (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (β : Ω → ℝ) {K : ℕ} (hLZ : L + 1 ≤ Z) (hmZ : m ≤ Z)
  (hKZ : K ≤ Z) (hμ1 : μ ≤ 1)

include hLZ in
/-- **Size of the strengths** `r_j` of the dark couplings: a square root for the nonzero ones. -/
lemma sc_rb (hR : ∀ ω (j : Fin τ.a), τ.zr j ≠ true → μ ≤ ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2) (hM : maIn D τ ⊆ S) :
    SC Z μ S (Set.range fun (j : Fin τ.a) ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) 11 := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have ha : Fintype.card (Fin τ.a) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have hLa : Fintype.card (Fin (L - τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  refine (SC.range (c := 10) ha fun j => ?_).le (by norm_num)
  by_cases hz : τ.zr j = true
  · have e : (fun ω => (((τ.form (hτ ω)).rb j : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
      funext ω; rw [show (τ.form (hτ ω)).rb j = 0 from ((hτ ω).zr j).mpr hz]; simp
    rw [e]; exact sc_zero.le (by norm_num)
  set x : Ω → ℝ := fun ω => ∑ k : Fin (L - τ.a),
    ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2
  have e : (fun ω => (x ω : ℂ)) = fun ω => ∑ k : Fin (L - τ.a),
      star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
        bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k) := by
    funext ω
    simp only [x, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have h1 := sc_sum (S := S) (μ := μ) (e := 1) Finset.univ (f := fun (k : Fin (L - τ.a)) ω =>
    star (bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) *
        bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)) (by rwa [Finset.card_univ])
      fun k _ => (SC.mem (hb (lo τ.le j) (hi τ.a k))).star.mul
          (SC.mem (hb (lo τ.le j) (hi τ.a k)))
  rw [← e] at h1
  exact (h1.bind fun S' _ g => sc_sqrt (sub_single.mp g) fun ω => hR ω j hz).le (by norm_num)

include hLZ hmZ hKZ hμ1 in
/-- **Size of the program for the cumulative weights.** -/
theorem sc_cumulative (hG : ∀ ω k, μ ≤ ‖τ.gsw (D ω) k‖ ^ 2)
    (hR : ∀ ω (j : Fin τ.a), τ.zr j ≠ true → μ ≤ ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2)
    (hS : modelIn D A B ⊆ S) (hβ : (fun ω => (β ω : ℂ)) ∈ S) :
    SC Z μ S (cumIn D fr τ hτ β K) 200 := by
  have haL : τ.a ≤ L := τ.le
  have ha2 : τ.a * 2 ≤ Z ^ 2 :=
    mul_size (c := 1) (by rw [pow_one]; omega) (two_size Z) (by norm_num)
  have hK2 : (Finset.range (K + 1)).card ≤ Z ^ 2 := by
    rw [Finset.card_range]
    exact add_size (c := 1) (by rwa [pow_one]) (one_le_pow_size Z 0) (by norm_num) (by norm_num)
  refine ((sc_basis D A B fr τ hτ hLZ hμ1 hG hS).bind (c' := 135) fun S₁ s1 g1 => ?_).le
    (by norm_num)
  refine ((sc_mats D A B τ hLZ hmZ (hS.trans s1) g1).bind (c' := 90) fun S₂ s2 g2 => ?_).le
    (by norm_num)
  refine ((sc_rb D fr τ hτ hLZ hR g2).bind (c' := 75) fun S₃ s3 g3 => ?_).le (by norm_num)
  have hβ3 := s3 (s2 (s1 hβ))
  have c4 : SC Z μ S₃ {z | ∃ i < τ.a * 2, z = fun ω => ((indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)}
      2 := by
    have h1 := SC.range (S := S₃) (μ := μ) (e := 2) (c := 0)
      (f := fun (b : Fin (τ.a * 2)) ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ))
      (by rwa [Fintype.card_fin]) fun b => by
        by_cases hb : (finProdFinEquiv.symm b).1 ∈ τ.sh
        · have e : (fun ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ)) =
              fun ω => (((τ.form (hτ ω)).rb (finProdFinEquiv.symm b).1 : ℝ) : ℂ) := by
            funext ω
            exact congrArg _ ((τ.form (hτ ω)).abs_vw_of_mem (b := b) hb)
          rw [e]
          exact SC.mem (g3 ⟨_, rfl⟩)
        · have e : (fun ω => ((|famW D fr τ hτ ω b| : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
            funext ω
            exact (congrArg _ ((τ.form (hτ ω)).abs_vw_of_notMem (b := b) hb)).trans
              Complex.ofReal_zero
          rw [e]
          exact sc_zero
    refine h1.sub subset_rfl ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [indWt, hi]⟩
  refine (c4.bind (c' := 70) fun S₄ s4 g4 => ?_).le (by norm_num)
  have hsum : ∀ n ≤ τ.a * 2, SC Z μ S₄ {fun ω =>
      ((∑ i ∈ Finset.range n, indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)} 3 := fun n hn => by
    have h1 := sc_sum' (S := S₄) (μ := μ) (e := 2) (Finset.range n)
      (f := fun i ω => ((indWt (famW D fr τ hτ ω) i : ℝ) : ℂ))
      (by rw [Finset.card_range]; exact hn.trans ha2) fun i hi =>
        g4 ⟨i, (Finset.mem_range.mp hi).trans_le hn, rfl⟩
    simp only [Complex.ofReal_sum]
    exact h1
  have hW : ∀ ω, totalWeight (famW D fr τ hτ ω) =
      ∑ i ∈ Finset.range (τ.a * 2), indWt (famW D fr τ hτ ω) i := fun ω => by
    rw [Finset.sum_range, totalWeight]
    exact Finset.sum_congr rfl fun b _ => by simp [indWt]
  have c5 : SC Z μ S₄ {fun ω => ((totalWeight (famW D fr τ hτ ω) : ℝ) : ℂ)} 3 := by
    simp only [hW]; exact hsum _ le_rfl
  refine (c5.bind (c' := 60) fun S₅ s5 g5 => ?_).le (by norm_num)
  have c6 : SC Z μ S₅ {z | ∃ b < τ.a * 2, z = fun ω =>
      ((∑ i ∈ Finset.range (b + 1), indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)} 5 := by
    refine (SC.biUnion (S := S₅) (e := 2) (c := 3) (Finset.range (τ.a * 2))
      (T := fun b => {fun ω => ((∑ i ∈ Finset.range (b + 1), indWt (famW D fr τ hτ ω) i : ℝ) : ℂ)})
      (by rwa [Finset.card_range]) fun b hb =>
        (hsum (b + 1) (Finset.mem_range.mp hb)).sub s5 subset_rfl).sub subset_rfl ?_
    rintro _ ⟨b, hb, rfl⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hb)) rfl
  refine (c6.bind (c' := 50) fun S₆ s6 g6 => ?_).le (by norm_num)
  refine ((sc_mul (s6 (s5 (s4 hβ3))) (s6 (sub_single.mp g5))).bind (c' := 40)
    fun S₇ s7 g7 => ?_).le (by norm_num)
  refine ((sc_powers (e := 1) (N := K) (sub_single.mp g7) (by rwa [pow_one])).bind (c' := 30)
    fun S₈ s8 g8 => ?_).le (by norm_num)
  have c9 := SC.biUnion (S := S₈) (μ := μ) (e := 2) (c := 3) (Finset.range (K + 1))
    (T := fun i => {fun ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)}) hK2 fun i hi => by
      have e : (fun ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)) = fun ω =>
          ((β ω : ℂ) * ((totalWeight (famW D fr τ hτ ω) : ℝ) : ℂ)) ^ i *
            ((1 / (i.factorial : ℚ) : ℚ) : ℂ) := by
        funext ω; rw [ordWt]; push_cast; ring
      rw [e]
      exact (SC.mem (g8 ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)).mul
        (sc_rat (1 / (i.factorial : ℚ)) (norm_inv_nat_le i.factorial))
  refine (c9.bind (c' := 10) fun S₉ s9 g9 => ?_).le (by norm_num)
  have c10 := SC.biUnion (S := S₉) (μ := μ) (e := 2) (c := 3) (Finset.range (K + 1))
    (T := fun r => {fun ω =>
      ((∑ i ∈ Finset.range (r + 1), ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)}) hK2 fun r hr => by
      have h1 := sc_sum' (S := S₉) (μ := μ) (e := 2) (Finset.range (r + 1))
        (f := fun i ω => ((ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ))
        (le_trans (by simp only [Finset.card_range]; have := Finset.mem_range.mp hr; omega) hK2)
        fun i hi => g9 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr
            ((Finset.mem_range.mp hi).trans_le (Finset.mem_range.mp hr)))) rfl)
      simp only [Complex.ofReal_sum]
      exact h1
  refine (c10.bind (c' := 0) fun S₁₀ s10 g10 => .of_subset ?_ 0).le (by norm_num)
  have hord : ∀ r ≤ K, (fun ω => ((∑ i ∈ Finset.range (r + 1),
      ordWt (β ω) (famW D fr τ hτ ω) i : ℝ) : ℂ)) ∈ S₁₀ := fun r hr =>
    g10 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) rfl)
  have s610 : S₆ ⊆ S₁₀ := s7.trans (s8.trans (s9.trans s10))
  rintro z (((hz | hz) | ⟨r, hr, rfl⟩) | hz)
  · rw [Set.mem_singleton_iff.mp hz]; exact s610 (s6 (sub_single.mp g5))
  · rw [Set.mem_singleton_iff.mp hz]; exact hord K le_rfl
  · exact hord r hr
  · exact s610 (g6 hz)

include hLZ hmZ in
/-- **Size of `v`** `= ∑_α ‖V_α‖`: a square root for each orbital with `V_α ≠ 0`. -/
lemma sc_v (z : Fin m → Bool) (hz : ∀ ω α, z α = true → (D ω).vsq α = 0)
    (hv : ∀ ω α, z α ≠ true → μ ≤ (D ω).vsq α) (hS : modelIn D A B ⊆ S) :
    SC Z μ S {fun ω => (((D ω).v : ℝ) : ℂ)} 15 := by
  have hL : (Finset.univ : Finset (Fin L)).card ≤ Z ^ 1 := by
    rw [Finset.card_univ, Fintype.card_fin, pow_one]; omega
  have h1 := SC.range (S := S) (μ := μ) (c := 9) (e := 1)
    (f := fun (α : Fin m) ω => ((√((D ω).vsq α) : ℝ) : ℂ)) (by simpa using hmZ) fun α => by
      by_cases h0 : z α = true
      · have e : (fun ω => ((√((D ω).vsq α) : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext ω; rw [hz ω α h0]; simp
        rw [e]; exact sc_zero.le (by norm_num)
      have e : (fun ω => (((D ω).vsq α : ℝ) : ℂ)) =
          fun ω => ∑ p, star ((D ω).V α p) * (D ω).V α p := by
        funext ω
        rw [DiscreteModel.vsq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h2 := sc_sum (S := S) (μ := μ) (e := 1) Finset.univ
        (f := fun p ω => star ((D ω).V α p) * (D ω).V α p) hL fun p _ =>
          (SC.mem (hS (V_mem D A B α p))).star.mul (SC.mem (hS (V_mem D A B α p)))
      rw [← e] at h2
      exact (h2.bind fun S' _ g => sc_sqrt (sub_single.mp g) fun ω => hv ω α h0).le (by norm_num)
  refine (h1.bind (c' := 2) fun S' _ g => ?_).le (by norm_num)
  simp only [DiscreteModel.v, Complex.ofReal_sum]
  exact sc_sum' (S := S') (e := 1) Finset.univ
    (f := fun (α : Fin m) ω => ((√((D ω).vsq α) : ℝ) : ℂ)) (by simpa using hmZ)
    fun α _ => g ⟨α, rfl⟩

end Family

end ImpurityComplexity.Jiang
