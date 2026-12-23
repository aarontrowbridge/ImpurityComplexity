import ImpurityComplexity.BitOne

/-!
# Weights and values of `Γ` at the nodes

`quadrature_bits`: Lemma 3 with weights and values of `Γ` at most `(1/ε)^K` and nodes at distance at
least `ε^K` from `S`. The rule is that of `quadrature` for `aug Γ`, which adds the sectorial
components `1/(z - i)²` and `(-i(z - s))^{r'-1}/(z - i)²`, `s ∈ S`, without its nodes closer than
`ε^K` to `S`. `theorem_one_bits'`, `theorem_three_bits'`: `theorem_one_bits` and
`theorem_three_bits` for this rule, with `log W ≤ K log Y` in place of the hypothesis on `W`.
-/

namespace ImpurityComplexity.Sectorial

open Complex Metric MeasureTheory

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

/-- `1/(z - i)²`. -/
noncomputable def gI (z : ℂ) : ℂ := ((z - I) ^ 2)⁻¹

/-- `(-i(z - s))^p/(z - i)²`, of modulus `|z - s|^p/|z - i|²`. -/
noncomputable def gS (p s : ℝ) (z : ℂ) : ℂ := (-I * (z - s)) ^ (p : ℂ) * gI z

/-- `Γ` with the two auxiliary components `gI` and `gS p s`, `s ∈ S`. -/
noncomputable def aug (Γ : ℂ → E) (S : Finset ℝ) (p : ℝ) (z : ℂ) : E × ℂ × (S → ℂ) :=
  (Γ z, gI z, fun s => gS p s z)

lemma norm_gI (z : ℂ) : ‖gI z‖ = (‖z - I‖ ^ 2)⁻¹ := by simp [gI]

lemma norm_gS (p s : ℝ) (z : ℂ) : ‖gS p s z‖ = ‖z - s‖ ^ p * ‖gI z‖ := by
  rw [gS, norm_mul, norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul]

lemma norm_aug_le {p c : ℝ} {z : ℂ} (h1 : ‖Γ z‖ ≤ c) (h2 : ‖gI z‖ ≤ c)
    (h3 : ∀ s : S, ‖gS p s z‖ ≤ c) : ‖aug Γ S p z‖ ≤ c :=
  norm_prod_le_iff.mpr ⟨h1, norm_prod_le_iff.mpr
    ⟨h2, (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)).mpr h3⟩⟩

lemma norm_le_aug (p : ℝ) (z : ℂ) : ‖Γ z‖ ≤ ‖aug Γ S p z‖ ∧ ‖gI z‖ ≤ ‖aug Γ S p z‖ ∧
    ∀ s : S, ‖gS p s z‖ ≤ ‖aug Γ S p z‖ :=
  ⟨norm_fst_le _, (norm_fst_le _).trans (norm_snd_le _), fun s =>
    (norm_le_pi_norm (fun s : S => gS p s z) s).trans ((norm_snd_le _).trans (norm_snd_le _))⟩

lemma dS_le_sub {s : ℝ} (hs : s ∈ S) (x : ℝ) : dS S x ≤ |x - s| := by
  have := infDist_le_dist_of_mem (x := x) (show s ∈ (S : Set ℝ) from hs)
  rwa [Real.dist_eq] at this

lemma dS_eq_zero {s : ℝ} (hs : s ∈ S) : dS S s = 0 :=
  infDist_zero_of_mem (show s ∈ (S : Set ℝ) from hs)

/-- On the sectors `|z - i| ≥ 1/2` and `|z - i| ≥ d(Re z)`. -/
lemma norm_sub_I (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) {z : ℂ} (hz : z ∈ dom S σ) :
    1 / 2 ≤ ‖z - I‖ ∧ dS S z.re ≤ ‖z - I‖ := by
  have h1 := dom_sub h0 hσ hσ1 hz
  have h2 : |z.re| ≤ ‖z - I‖ := by simpa using abs_re_le_norm (z - I)
  have h3 : |z.im - 1| ≤ ‖z - I‖ := by simpa using abs_im_le_norm (z - I)
  refine ⟨?_, (dS_le_abs h0 _).trans h2⟩
  rcases le_or_gt (1 / 2) |z.re| with h | h
  · linarith
  · have h4 := (abs_lt.mp (h1.trans h)).2
    have h5 : 1 / 2 < |z.im - 1| := lt_abs.mpr (Or.inr (by linarith))
    linarith

lemma re_ne_of_dom (hσ : 0 < σ) {z : ℂ} (hz : z ∈ dom S σ) {s : ℝ} (hs : s ∈ S) : z.re ≠ s := by
  intro h
  have := dS_pos_of_dom hσ hz
  rw [h, dS_eq_zero hs] at this
  exact lt_irrefl _ this

namespace IsSectorial
variable (G : IsSectorial Γ S σ C r a)
include G

lemma norm_gI_le {z : ℂ} (hz : z ∈ dom S σ) : ‖gI z‖ ≤ 4 ∧ ‖gI z‖ ≤ (dS S z.re ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := norm_sub_I G.zero_mem G.σ_pos G.σ_le hz
  have hd := dS_pos_of_dom G.σ_pos hz
  rw [norm_gI]
  constructor
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le h2 2)

lemma diff_aug (p : ℝ) : DifferentiableOn ℂ (aug Γ S p) (dom S σ) := by
  have hI : DifferentiableOn ℂ gI (dom S σ) := by
    refine ((differentiableOn_id.sub_const I).pow 2).inv fun z hz => pow_ne_zero _ ?_
    have := (norm_sub_I G.zero_mem G.σ_pos G.σ_le hz).1
    have hne : z - I ≠ 0 := fun h => by rw [h, norm_zero] at this; norm_num at this
    exact hne
  refine G.diff.prodMk (hI.prodMk (differentiableOn_pi.mpr fun s => ?_))
  refine DifferentiableOn.mul ?_ hI
  have hf : DifferentiableOn ℂ (fun z : ℂ => -I * (z - ((s : ℝ) : ℂ))) (dom S σ) := by fun_prop
  refine hf.cpow_const fun z hz => mem_slitPlane_iff.mpr (Or.inr ?_)
  have := re_ne_of_dom G.σ_pos hz s.2
  simpa [sub_eq_zero] using this.symm

/-- **`aug Γ` is sectorial.** -/
theorem aug_sectorial :
    IsSectorial (aug Γ S (min r 1 / 2 - 1)) S σ (C + 4) (min r 1 / 2) (min a 1) where
  zero_mem := G.zero_mem
  σ_pos := G.σ_pos
  σ_le := G.σ_le
  r_pos := half_pos (lt_min G.r_pos one_pos)
  a_pos := lt_min G.a_pos one_pos
  diff := G.diff_aug _
  near := fun z hz hd1 => by
    have hd := dS_pos_of_dom G.σ_pos hz
    have hC := G.C_nonneg hz
    have hr := G.r_pos
    have hr1 : min r 1 / 2 ≤ r := by have := min_le_left r 1; linarith
    have hr2 : min r 1 / 2 ≤ 1 := by have := min_le_right r 1; linarith
    have e1 : 1 ≤ dS S z.re ^ (min r 1 / 2 - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
    obtain ⟨g1, -⟩ := G.norm_gI_le hz
    refine norm_aug_le ?_ ?_ fun s => ?_
    · calc ‖Γ z‖ ≤ C * dS S z.re ^ (r - 1) := G.near z hz hd1
        _ ≤ C * dS S z.re ^ (min r 1 / 2 - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)) hC
        _ ≤ _ := by gcongr; linarith
    · nlinarith
    · rw [norm_gS]
      have h1 : dS S z.re ≤ ‖z - (s : ℝ)‖ := by
        have := dS_le_sub (S := S) s.2 z.re
        exact this.trans (by simpa using abs_re_le_norm (z - (s : ℝ)))
      have h2 : ‖z - (s : ℝ)‖ ^ (min r 1 / 2 - 1) ≤ dS S z.re ^ (min r 1 / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hd h1 (by linarith)
      have h3 : 0 ≤ ‖z - (s : ℝ)‖ ^ (min r 1 / 2 - 1) := by positivity
      calc _ ≤ dS S z.re ^ (min r 1 / 2 - 1) * 4 := mul_le_mul h2 g1 (norm_nonneg _) (by linarith)
        _ ≤ _ := by nlinarith
  far := fun z hz hd1 => by
    have hd := dS_pos_of_dom G.σ_pos hz
    have hC := G.C_nonneg hz
    have ha := G.a_pos
    have ha1 : min a 1 ≤ a := min_le_left a 1
    have ha2 : min a 1 ≤ 1 := min_le_right a 1
    obtain ⟨-, g2⟩ := G.norm_gI_le hz
    have e2 : (dS S z.re ^ 2)⁻¹ ≤ dS S z.re ^ (-1 - min a 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hd.le]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast; linarith)
    have e3 : 0 ≤ dS S z.re ^ (-1 - min a 1) := by positivity
    refine norm_aug_le ?_ ?_ fun s => ?_
    · calc ‖Γ z‖ ≤ C * dS S z.re ^ (-1 - a) := G.far z hz hd1
        _ ≤ C * dS S z.re ^ (-1 - min a 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)) hC
        _ ≤ _ := by nlinarith
    · nlinarith
    · rw [norm_gS]
      have h1 : dS S z.re ≤ ‖z - (s : ℝ)‖ := by
        have := dS_le_sub (S := S) s.2 z.re
        exact this.trans (by simpa using abs_re_le_norm (z - (s : ℝ)))
      have h2 : ‖z - (s : ℝ)‖ ^ (min r 1 / 2 - 1) ≤ 1 := by
        have : min r 1 / 2 ≤ 1 := by have := min_le_right r 1; linarith
        exact Real.rpow_le_one_of_one_le_of_nonpos (hd1.trans h1) (by linarith)
      calc _ ≤ 1 * (dS S z.re ^ 2)⁻¹ := mul_le_mul h2 g2 (norm_nonneg _) zero_le_one
        _ ≤ _ := by nlinarith

end IsSectorial

/-! ## Rules -/

lemma ruleSum_cons (p : ℂ × ℂ) (l : List (ℂ × ℂ)) (f : ℂ → E) :
    ruleSum (p :: l) f = p.2 • f p.1 + ruleSum l f := by simp [ruleSum]

lemma ruleSum_fst {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (l : List (ℂ × ℂ))
    (f : ℂ → E × E') : (ruleSum l f).1 = ruleSum l (fun z => (f z).1) := by
  induction l with
  | nil => simp [ruleSum]
  | cons p l ih => rw [ruleSum_cons, ruleSum_cons, Prod.fst_add, Prod.smul_fst, ih]

lemma sum_map_le {l : List (ℂ × ℂ)} {f g : ℂ × ℂ → ℝ} (h : ∀ p ∈ l, f p ≤ g p) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma le_mass {l : List (ℂ × ℂ)} {p : ℂ × ℂ} (hp : p ∈ l) : ‖p.2‖ * ‖Γ p.1‖ ≤ mass Γ l := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    have h0 : 0 ≤ mass Γ l := List.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; positivity
    simp only [mass, List.map_cons, List.sum_cons] at ih h0 ⊢
    rcases List.mem_cons.mp hp with rfl | h
    · linarith
    · have := ih h; nlinarith [norm_nonneg q.2, norm_nonneg (Γ q.1)]

lemma mass_le_mass {E' : Type*} [NormedAddCommGroup E'] {Γ' : ℂ → E'} {l : List (ℂ × ℂ)}
    (h : ∀ z, ‖Γ z‖ ≤ ‖Γ' z‖) : mass Γ l ≤ mass Γ' l :=
  sum_map_le fun p _ => mul_le_mul_of_nonneg_left (h p.1) (norm_nonneg _)

lemma mass_filter_le (l : List (ℂ × ℂ)) (P : ℂ × ℂ → Bool) : mass Γ (l.filter P) ≤ mass Γ l := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.filter_cons]
    have h0 : 0 ≤ ‖q.2‖ * ‖Γ q.1‖ := by positivity
    split_ifs
    · simp only [mass, List.map_cons, List.sum_cons] at ih ⊢; linarith
    · simp only [mass, List.map_cons, List.sum_cons] at ih ⊢; linarith

lemma norm_ruleSum_filter (l : List (ℂ × ℂ)) (f : ℂ → E) (P : ℂ × ℂ → Bool) :
    ‖ruleSum l f - ruleSum (l.filter P) f‖ ≤
      (l.map fun p => if P p then 0 else ‖p.2‖ * ‖f p.1‖).sum := by
  induction l with
  | nil => simp [ruleSum]
  | cons q l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : P q
    · simp only [h, ↓reduceIte]
      rw [ruleSum_cons, ruleSum_cons, add_sub_add_left_eq_sub, zero_add]
      exact ih
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      rw [ruleSum_cons, add_sub_assoc, ← norm_smul]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

variable [CompleteSpace E]

set_option maxHeartbeats 400000 in
/-- **The quadrature lemma with bounds on the weights and on `Γ` at the nodes.** The rule of
    `quadrature`, applied to `aug Γ`, without its nodes closer than `ε^K` to `S`: weights and values
    of `Γ` at most `(1/ε)^K`, distance to `S` at least `ε^K`. -/
theorem quadrature_bits (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε →
    ε < 1 / 2 → ∃ l : List (ℂ × ℂ), (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      GoodNodes S σ (Real.exp (K * Real.log (1 / ε))) l ∧ mass Γ l ≤ K * Real.log (1 / ε) ∧
      (∀ p ∈ l, ‖p.2‖ ≤ Real.exp (K * Real.log (1 / ε)) ∧
        Real.exp (-(K * Real.log (1 / ε))) ≤ dS S p.1.re ∧
        ‖Γ p.1‖ ≤ Real.exp (K * Real.log (1 / ε))) ∧
      ∀ F, Adm F → Integrable (fun x : ℝ => F x • Γ x) ∧
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε := by
  have hr := G.r_pos
  have hC := C_nonneg' G
  set r₀ := min r 1 / 2 with hr₀
  have hr₀0 : 0 < r₀ := half_pos (lt_min hr one_pos)
  have hr₀r : r₀ ≤ r / 2 := by have := min_le_left r 1; rw [hr₀]; linarith
  have hr₀1 : r₀ ≤ 1 := by have := min_le_right r 1; rw [hr₀]; linarith
  obtain ⟨K₃, hK₃, hq⟩ := quadrature G.aug_sectorial
  set M := 2 * (16 * C * K₃ + 2 * K₃ + 2) / r with hM
  have hM0 : 0 ≤ M := by positivity
  have hMr : M * (r / 2) = 16 * C * K₃ + 2 * K₃ + 2 := by rw [hM]; field_simp
  refine ⟨16 * K₃ + 2 * C + 2 * M + 2, by positivity, fun ε hε hε2 => ?_⟩
  set K := 16 * K₃ + 2 * C + 2 * M + 2 with hK
  set L := Real.log (1 / ε) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by rw [le_div_iff₀ hε]; linarith)
  have hL1 : 1 ≤ 2 * L := by linarith [Real.log_two_gt_d9]
  set ε₀ := ε / 2 with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set L₀ := Real.log (1 / ε₀) with hL₀
  have hL₀L : L₀ = Real.log 2 + L := by
    rw [hL₀, hL, hε₀, ← Real.log_mul two_ne_zero (by positivity)]; congr 1; field_simp
  have hL₀2 : L₀ ≤ 2 * L := by linarith
  have hL₀1 : 1 ≤ L₀ := by
    have h1 : Real.exp 1 ≤ 1 / ε₀ := by
      have := Real.exp_one_lt_d9
      rw [le_div_iff₀ hε₀0]
      calc Real.exp 1 * ε₀ ≤ 3 * (1 / 4) :=
            mul_le_mul (by linarith) (by linarith) hε₀0.le (by norm_num)
        _ ≤ 1 := by norm_num
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L₀ := Real.log_le_log (Real.exp_pos 1) h1
  have hε₀e : ε₀ = Real.exp (-L₀) := by
    rw [hL₀, one_div, Real.log_inv, neg_neg, Real.exp_log hε₀0]
  obtain ⟨l, h1, h2, h3, h4⟩ := hq ε₀ hε₀0 (by linarith)
  set R₀ := Real.exp (K₃ * L₀) with hR₀
  have hR₀1 : 1 ≤ R₀ := Real.one_le_exp (by positivity)
  set η := Real.exp (-(M * L₀)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM0 (by linarith)))
  set l' := l.filter (fun p => decide (η ≤ dS S p.1.re)) with hl'
  have hsub : ∀ p ∈ l', p ∈ l ∧ η ≤ dS S p.1.re := fun p hp => by
    rw [hl', List.mem_filter] at hp; exact ⟨hp.1, by simpa using hp.2⟩
  set Γ' := aug Γ S (r₀ - 1) with hΓ'
  have hgI : ∀ p ∈ l, (R₀ + 1)⁻¹ ^ 2 ≤ ‖gI p.1‖ := by
    intro p hp
    rw [norm_gI, ← inv_pow]
    have h5 : ‖p.1 - I‖ ≤ R₀ + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_I]; linarith [(h2 p hp).2.2])
    have h6 := (norm_sub_I G.zero_mem G.σ_pos G.σ_le (h2 p hp).1).1
    gcongr
  have hw : ∀ p ∈ l, ‖p.2‖ ≤ K₃ * L₀ * (R₀ + 1) ^ 2 := by
    intro p hp
    have a1 := (le_mass (Γ := Γ') hp).trans h3
    have a2 := (hgI p hp).trans (norm_le_aug (S := S) (Γ := Γ) (r₀ - 1) p.1).2.1
    have a3 : ‖p.2‖ * (R₀ + 1)⁻¹ ^ 2 ≤ K₃ * L₀ :=
      (mul_le_mul_of_nonneg_left a2 (norm_nonneg _)).trans a1
    rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at a3
  have hrem : ∀ p ∈ l, dS S p.1.re < η →
      2 * ‖Γ p.1‖ ≤ 4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 * ‖Γ' p.1‖ := by
    intro p hp hd
    obtain ⟨hz, -, -⟩ := h2 p hp
    have hd0 : 0 < dS S p.1.re := dS_pos_of_dom G.σ_pos hz
    have hd1 : dS S p.1.re ≤ 1 := hd.le.trans hη1
    obtain ⟨s, hs, hsd⟩ := (S.finite_toSet.isCompact).exists_infDist_eq_dist
      ⟨0, G.zero_mem⟩ p.1.re
    have hsd' : |p.1.re - s| = dS S p.1.re := by rw [← Real.dist_eq, ← hsd]; rfl
    have hzs : ‖p.1 - (s : ℂ)‖ ≤ 2 * dS S p.1.re := by
      have h5 := norm_le_abs_re_add_abs_im (p.1 - s)
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h5
      have him : |p.1.im| < σ * dS S p.1.re := hz
      have := mul_le_of_le_one_left hd0.le G.σ_le
      linarith
    have hzs0 : 0 < ‖p.1 - (s : ℂ)‖ := by
      have h5 := abs_re_le_norm (p.1 - s)
      simp only [sub_re, ofReal_re] at h5
      linarith
    have g1 : (2 * dS S p.1.re) ^ (r₀ - 1) * (R₀ + 1)⁻¹ ^ 2 ≤ ‖Γ' p.1‖ := by
      have := (norm_le_aug (S := S) (Γ := Γ) (r₀ - 1) p.1).2.2 ⟨s, hs⟩
      rw [norm_gS] at this
      refine le_trans ?_ this
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hzs0 hzs (by linarith)) (hgI p hp)
        (by positivity) (by positivity)
    have g2 : dS S p.1.re ^ (r₀ - 1) / 2 ≤ (2 * dS S p.1.re) ^ (r₀ - 1) := by
      rw [Real.mul_rpow zero_le_two hd0.le]
      have h5 : (1 / 2 : ℝ) ≤ 2 ^ (r₀ - 1) := by
        have := Real.rpow_le_rpow_of_exponent_le one_le_two (show (-1 : ℝ) ≤ r₀ - 1 by linarith)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h6 : 0 ≤ dS S p.1.re ^ (r₀ - 1) := by positivity
      calc dS S p.1.re ^ (r₀ - 1) / 2 = 1 / 2 * dS S p.1.re ^ (r₀ - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 h6
    have g3 : ‖Γ p.1‖ ≤ C * η ^ (r / 2) * dS S p.1.re ^ (r₀ - 1) := by
      have e : dS S p.1.re ^ (r - 1) = dS S p.1.re ^ (r - r₀) * dS S p.1.re ^ (r₀ - 1) := by
        rw [← Real.rpow_add hd0]; ring_nf
      have e2 : dS S p.1.re ^ (r - r₀) ≤ η ^ (r / 2) :=
        calc dS S p.1.re ^ (r - r₀) ≤ η ^ (r - r₀) := Real.rpow_le_rpow hd0.le hd.le (by linarith)
          _ ≤ η ^ (r / 2) := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (by linarith)
      calc ‖Γ p.1‖ ≤ C * dS S p.1.re ^ (r - 1) := G.near p.1 hz hd1
        _ = C * dS S p.1.re ^ (r - r₀) * dS S p.1.re ^ (r₀ - 1) := by rw [e]; ring
        _ ≤ C * η ^ (r / 2) * dS S p.1.re ^ (r₀ - 1) := by gcongr
    have g4 : dS S p.1.re ^ (r₀ - 1) ≤ 2 * (R₀ + 1) ^ 2 * ‖Γ' p.1‖ := by
      have h5 : dS S p.1.re ^ (r₀ - 1) / 2 * (R₀ + 1)⁻¹ ^ 2 ≤ ‖Γ' p.1‖ :=
        le_trans (mul_le_mul_of_nonneg_right g2 (by positivity)) g1
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h5
      linarith
    have h7 : 0 ≤ C * η ^ (r / 2) := by positivity
    calc 2 * ‖Γ p.1‖ ≤ 2 * (C * η ^ (r / 2) * dS S p.1.re ^ (r₀ - 1)) := by linarith
      _ ≤ 2 * (C * η ^ (r / 2) * (2 * (R₀ + 1) ^ 2 * ‖Γ' p.1‖)) := by gcongr
      _ = _ := by ring
  have hB : 4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 * (K₃ * L₀) ≤ ε₀ := by
    have e1 : η ^ (r / 2) = Real.exp (-(M * L₀) * (r / 2)) := (Real.exp_mul _ _).symm
    have e2 : (R₀ + 1) ^ 2 ≤ 4 * Real.exp (2 * K₃ * L₀) := by
      have : Real.exp (2 * K₃ * L₀) = R₀ ^ 2 := by rw [hR₀, ← Real.exp_natCast_mul]; ring_nf
      rw [this]
      calc (R₀ + 1) ^ 2 ≤ (2 * R₀) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 4 * R₀ ^ 2 := by ring
    have e3 : 16 * C * K₃ ≤ Real.exp (16 * C * K₃ * L₀) := by
      have h5 := Real.add_one_le_exp (16 * C * K₃)
      have h6 : Real.exp (16 * C * K₃) ≤ Real.exp (16 * C * K₃ * L₀) :=
        Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) hL₀1)
      linarith
    have e4 : L₀ ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
    have hL₀0 : 0 ≤ L₀ := by linarith
    calc 4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 * (K₃ * L₀)
        ≤ 4 * C * Real.exp (-(M * L₀) * (r / 2)) * (4 * Real.exp (2 * K₃ * L₀)) * (K₃ * L₀) := by
          rw [e1]; gcongr
      _ = (16 * C * K₃) * L₀ * (Real.exp (-(M * L₀) * (r / 2)) * Real.exp (2 * K₃ * L₀)) := by
          ring
      _ ≤ Real.exp (16 * C * K₃ * L₀) * Real.exp L₀ *
            (Real.exp (-(M * L₀) * (r / 2)) * Real.exp (2 * K₃ * L₀)) := by gcongr
      _ = Real.exp (16 * C * K₃ * L₀ + L₀ + (-(M * L₀) * (r / 2) + 2 * K₃ * L₀)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ = Real.exp (-L₀) := by
          congr 1
          have : -(M * L₀) * (r / 2) = -((16 * C * K₃ + 2 * K₃ + 2) * L₀) := by
            rw [← hMr]; ring
          rw [this]; ring
      _ = ε₀ := hε₀e.symm
  have hexp : ∀ c : ℝ, 0 ≤ c → c ≤ Real.exp (2 * c * L) := fun c hc => by
    have h5 := Real.add_one_le_exp c
    have h6 : Real.exp c ≤ Real.exp (2 * c * L) :=
      Real.exp_le_exp.mpr (by have := le_mul_of_one_le_right hc hL1; linarith)
    linarith
  have hKL : ∀ c : ℝ, c ≤ K → Real.exp (c * L) ≤ Real.exp (K * L) := fun c hc =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  have hL0 : 0 ≤ L := by linarith
  have hmL : ∀ c : ℝ, 0 ≤ c → c * L₀ ≤ 2 * c * L := fun c hc => by
    have := mul_le_mul_of_nonneg_left hL₀2 hc; linarith
  refine ⟨l', ?_, fun p hp => ?_, ?_, fun p hp => ?_, fun F hF => ?_⟩
  · have hL₀0 : 0 ≤ L₀ := by linarith
    calc (l'.length : ℝ) ≤ l.length := by exact_mod_cast List.length_filter_le _ _
      _ ≤ K₃ * L₀ ^ 2 := h1
      _ ≤ K₃ * (2 * L) ^ 2 := by gcongr
      _ = (4 * K₃) * L ^ 2 := by ring
      _ ≤ K * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
  · obtain ⟨a1, a2, a3⟩ := h2 p (hsub p hp).1
    exact ⟨a1, a2, a3.trans (le_trans (Real.exp_le_exp.mpr (hmL K₃ hK₃.le))
      (hKL (2 * K₃) (by linarith)))⟩
  · calc mass Γ l' ≤ mass Γ l := mass_filter_le l _
      _ ≤ mass Γ' l := mass_le_mass fun z => (norm_le_aug (S := S) (Γ := Γ) (r₀ - 1) z).1
      _ ≤ K₃ * L₀ := h3
      _ ≤ 2 * K₃ * L := hmL K₃ hK₃.le
      _ ≤ K * L := mul_le_mul_of_nonneg_right (by linarith) hL0
  · obtain ⟨hpl, hpη⟩ := hsub p hp
    have hz := (h2 p hpl).1
    refine ⟨?_, ?_, ?_⟩
    · refine (hw p hpl).trans ?_
      have a1 : 4 * K₃ ≤ Real.exp (8 * K₃ * L) := by
        have := hexp (4 * K₃) (by positivity); ring_nf at this ⊢; linarith
      have a2 : L₀ ≤ Real.exp (2 * L) :=
        (by linarith [Real.add_one_le_exp L₀] : L₀ ≤ Real.exp L₀).trans (Real.exp_le_exp.mpr hL₀2)
      have a3 : Real.exp (2 * K₃ * L₀) ≤ Real.exp (4 * K₃ * L) :=
        Real.exp_le_exp.mpr (by have := hmL (2 * K₃) (by positivity); linarith)
      have a4 : (R₀ + 1) ^ 2 ≤ 4 * Real.exp (2 * K₃ * L₀) := by
        have : Real.exp (2 * K₃ * L₀) = R₀ ^ 2 := by rw [hR₀, ← Real.exp_natCast_mul]; ring_nf
        rw [this]
        calc (R₀ + 1) ^ 2 ≤ (2 * R₀) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ = 4 * R₀ ^ 2 := by ring
      calc K₃ * L₀ * (R₀ + 1) ^ 2 ≤ K₃ * L₀ * (4 * Real.exp (2 * K₃ * L₀)) := by gcongr
        _ = (4 * K₃) * L₀ * Real.exp (2 * K₃ * L₀) := by ring
        _ ≤ Real.exp (8 * K₃ * L) * Real.exp (2 * L) * Real.exp (4 * K₃ * L) := by gcongr
        _ = Real.exp ((12 * K₃ + 2) * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ _ := hKL _ (by linarith)
    · refine le_trans (Real.exp_le_exp.mpr ?_) hpη
      have := hmL M hM0
      have : 2 * M * L ≤ K * L := mul_le_mul_of_nonneg_right (by linarith) hL0
      linarith
    · have hd0 := dS_pos_of_dom G.σ_pos hz
      have a1 : ‖Γ p.1‖ * η ≤ C := (mul_le_mul_of_nonneg_left hpη (norm_nonneg _)).trans
        (G.norm_mul_le hz)
      have a2 : ‖Γ p.1‖ ≤ C * Real.exp (M * L₀) := by
        have := (le_div_iff₀ hη0).mpr a1
        rwa [hη, Real.exp_neg, div_inv_eq_mul] at this
      have a3 : Real.exp (M * L₀) ≤ Real.exp (2 * M * L) := Real.exp_le_exp.mpr (hmL M hM0)
      calc ‖Γ p.1‖ ≤ Real.exp (2 * C * L) * Real.exp (2 * M * L) := by
            refine a2.trans ?_; gcongr; exact hexp C hC
        _ = Real.exp ((2 * C + 2 * M) * L) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := hKL _ (by linarith)
  · obtain ⟨hi, he⟩ := h4 F hF
    have hi' : Integrable (fun x : ℝ => F x • Γ x) := hi.fst
    refine ⟨hi', ?_⟩
    have e1 : ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε₀ := by
      have e2 : (∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z) =
          ((∫ x : ℝ, F x • Γ' x) - ruleSum l (fun z => F z • Γ' z)).1 := by
        rw [Prod.fst_sub, fst_integral hi, ruleSum_fst]; rfl
      rw [e2]; exact (norm_fst_le _).trans he
    have e3 : ‖ruleSum l (fun z => F z • Γ z) - ruleSum l' (fun z => F z • Γ z)‖ ≤ ε₀ := by
      refine (norm_ruleSum_filter l _ _).trans ?_
      refine le_trans (sum_map_le (g := fun p => 4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 *
        (‖p.2‖ * ‖Γ' p.1‖)) fun p hp => ?_) ?_
      · have h0 : 0 ≤ 4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 * (‖p.2‖ * ‖Γ' p.1‖) := by positivity
        split_ifs with hd
        · exact h0
        · have hd' : dS S p.1.re < η := by simpa using hd
          obtain ⟨hz, hzi, -⟩ := h2 p hp
          have hF2 : ‖F p.1‖ ≤ 2 :=
            hF.bound _ (dom_sub G.zero_mem G.σ_pos G.σ_le hz).le hzi.le
          have := hrem p hp hd'
          rw [norm_smul]
          calc ‖p.2‖ * (‖F p.1‖ * ‖Γ p.1‖) ≤ ‖p.2‖ * (2 * ‖Γ p.1‖) := by gcongr
            _ ≤ ‖p.2‖ * (4 * C * η ^ (r / 2) * (R₀ + 1) ^ 2 * ‖Γ' p.1‖) := by gcongr
            _ = _ := by ring
      · rw [List.sum_map_mul_left]
        exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hB
    calc _ ≤ ‖(∫ x : ℝ, F x • Γ x) - ruleSum l (fun z => F z • Γ z)‖ +
          ‖ruleSum l (fun z => F z • Γ z) - ruleSum l' (fun z => F z • Γ z)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε₀ + ε₀ := add_le_add e1 e3
      _ = ε := by rw [hε₀]; ring

end ImpurityComplexity.Sectorial

/-! ## Theorem 1 -/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-- `rule_folds` for the rule of `quadrature_bits`: the weights and `Γ` at the nodes are at most
    `Y^K`, `Y = 4m(P + 1)(T + β)/δ`. -/
theorem rule_folds_bits {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∧
          ‖p.1‖ ≤ Real.exp (K * Real.log (4 * m * (P + 1) * (T + β) / δ))) ∧
        mass Γ q ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        (∀ p ∈ q, ‖p.2‖ ≤ Real.exp (K * Real.log (4 * m * (P + 1) * (T + β) / δ)) ∧
          ‖Γ p.1‖ ≤ Real.exp (K * Real.log (4 * m * (P + 1) * (T + β) / δ))) ∧
        ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
          ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ ∧
            Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ ∧
            ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
              2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ := by
  have hi : Integrable fun x : ℝ => Γ x := by
    obtain ⟨_, -, hq⟩ := quadrature G
    obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
    have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
    simpa using this
  obtain ⟨_, -, hex⟩ := theorem_one_folds G hp
  obtain ⟨K, hK, hq⟩ := quadrature_bits G
  refine ⟨25 * K, by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hW0 : 0 < W := by linarith
  set ε : ℝ := δ / (8 * W ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    rw [hε, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨q, h1, h2, h3, h5, h4⟩ := hq ε hε0 hε1
  have hx : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  have hx0 : 0 < W / δ := by positivity
  have hlog : Real.log (1 / ε) ≤ 5 * Real.log (W / δ) := by
    have e : (5 : ℝ) * Real.log (W / δ) = Real.log ((W / δ) ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have e2 : 1 / ε = 8 * W ^ 2 / δ := by rw [hε, one_div_div]
    have e4 : (8 : ℝ) ≤ (W / δ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    have e5 : W ^ 2 / δ ≤ (W / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff_of_pos_left (by positivity) hδ (by positivity)]
      nlinarith
    calc 1 / ε = 8 * (W ^ 2 / δ) := by rw [e2]; ring
      _ ≤ (W / δ) ^ 3 * (W / δ) ^ 2 := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hl0 : 0 ≤ Real.log (W / δ) := Real.log_nonneg (by linarith)
  have hK5 : K * Real.log (1 / ε) ≤ 25 * K * Real.log (W / δ) := by
    calc _ ≤ K * (5 * Real.log (W / δ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK.le hl0]
  refine ⟨q, ?_, fun p hp => ⟨(dom_sub G.zero_mem G.σ_pos G.σ_le (h2 p hp).1).le,
    (h2 p hp).2.2.trans (Real.exp_le_exp.mpr hK5)⟩, h3.trans hK5, fun p hp =>
    ⟨(h5 p hp).1.trans (Real.exp_le_exp.mpr hK5), (h5 p hp).2.2.trans (Real.exp_le_exp.mpr hK5)⟩,
    fun h₀ l H hh hl hlT => ?_⟩
  · refine h1.trans ?_
    calc K * Real.log (1 / ε) ^ 2 ≤ K * (5 * Real.log (W / δ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hη : (0 : ℝ) ≤ 2 * ε := by positivity
  have hval : 2 * ε * W ^ 2 = δ / 4 := by rw [hε]; field_simp; norm_num
  have hc : ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
      Fam.Close (physFam D) (ruleFam Γ q) β T (2 * ε) := by
    intro L D hD α α' s u hs hsT hu huβ
    have a1 := hD α α' s u hs hsT hu huβ
    obtain ⟨-, a2⟩ := h4 _ (adm_kernel hu huβ hs)
    have a3 : ‖KΓ Γ β s u α α' - (ruleFam Γ q).K β α α' s u‖ ≤ ε := by
      rw [ruleFam_K, ← Matrix.sub_apply]
      exact (norm_apply_le_l2_opNorm _ α α').trans a2
    calc _ = ‖((ruleFam Γ q).K β α α' s u - KΓ Γ β s u α α') +
          (KΓ Γ β s u α α' - (physFam D).K β α α' s u)‖ := by congr 1; ring
      _ ≤ ε + ε := norm_add_le_of_le (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
      _ = _ := by ring
  have hsm : 2 * ε * W ^ 2 ≤ 1 / 4 := by rw [hval]; linarith
  obtain ⟨_, -, -, hex⟩ := hex P β T δ hβ hT hδ hδ2 hW
  obtain ⟨c, hcorr, -, -⟩ := hex h₀ l H hh hl hlT
  refine ⟨c, hcorr, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨ε', hε', h⟩ := hcorr κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min hε' hε0)
    have a1 := (folds (ruleFam Γ q) D H hh hβ l hl hlT hη (hc L D (hD.mono (min_le_right _ _)))
      hsm).2
    rw [← hWdef, hval] at a1
    have a2 := h L D (hD.mono (min_le_left _ _))
    calc _ = ‖(auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l) + (corrF D β h₀ l - c)‖ := by
          congr 1; ring
      _ ≤ 4 * (δ / 4) + κ := norm_add_le_of_le a1 a2
      _ = _ := by ring
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) hε0
    exact auxValF_bounds D (ruleFam Γ q) H hh hβ l hl hlT hη (hc L D hD) hsm


section main
variable {m : ℕ}

set_option maxHeartbeats 400000 in
/-- **Theorem 1 with rounding, without the bound `W`.** `theorem_one_bits` for the rule of
    `rule_folds_bits`: its weights and the entries of `Γ` at its nodes are at most `Y^K`,
    `Y = W'/δ = 4m(P + 1)(T + β)/δ`, so `log W ≤ K log Y` and `b ≤ N³ X^K (1 + K log Y)`,
    `X = (J + 1)(P + 1)(1 + B) Y`, `N = 4^((P + 1) m (M + 1))`. -/
theorem theorem_one_bits' {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, ‖p.2‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ (4 * m * (P + 1) * (T + β) / δ) ^ K) ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k b : ℕ),
            BitComputes (inputs Γ q β h₀ l) {z} k b δ ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            (b : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K *
                (1 + K * Real.log (4 * m * (P + 1) * (T + β) / δ)) ∧
            (∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, hmain⟩ := rule_folds_bits G hp
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  obtain ⟨k₁, hk₁⟩ := Par.Bb_poly (m := m) hK₀ k₀
  refine ⟨max ⌈K₀⌉₊ (max k₀ k₁), fun P β T δ hβ hT hδ hδ1 hWY => ?_⟩
  obtain ⟨q, q1, q2, q3, q5, q4⟩ := hmain P β T δ hβ hT hδ hδ1 hWY
  have hY1 : 1 ≤ 4 * m * (P + 1) * (T + β) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hlY : 0 ≤ Real.log (4 * m * (P + 1) * (T + β) / δ) := Real.log_nonneg hY1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (4 * m * (P + 1) * (T + β) / δ) ^ ⌈K₀⌉₊ := ⟨_, rfl⟩
  have hW : 1 ≤ W := hWdef ▸ one_le_pow₀ hY1
  have hWK : W ≤ (4 * m * (P + 1) * (T + β) / δ) ^ (max ⌈K₀⌉₊ (max k₀ k₁)) :=
    hWdef ▸ pow_le_pow_right₀ hY1 (le_max_left _ _)
  have hEW : Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)) ≤ W := by
    rw [hWdef, ← Real.exp_log (by linarith : (0 : ℝ) < 4 * m * (P + 1) * (T + β) / δ),
      ← Real.exp_natCast_mul, Real.log_exp]
    gcongr; exact Nat.le_ceil K₀
  have hWq : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W := fun p hp =>
    ⟨(q5 p hp).1.trans hEW, fun α α' =>
      (norm_apply_le_l2_opNorm _ α α').trans ((q5 p hp).2.trans hEW)⟩
  have hlogW : Real.log W ≤ ((max ⌈K₀⌉₊ (max k₀ k₁) : ℕ) : ℝ) *
      Real.log (4 * m * (P + 1) * (T + β) / δ) := by
    rw [hWdef, Real.log_pow]
    gcongr
    exact_mod_cast le_max_left _ _
  refine ⟨q, q1.trans ?_, fun p hp => ⟨(hWq p hp).1.trans hWK, fun α α' =>
    ((hWq p hp).2 α α').trans hWK⟩, fun Ω B h₀ l hB ⟨hk, H0, H1, H2⟩ => ?_⟩
  · have : K₀ ≤ (max ⌈K₀⌉₊ (max k₀ k₁) : ℕ) :=
      (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left _ _)
    gcongr
  let θ : Par m K₀ := ⟨l.length, P, q.length, β, T, δ, B, hβ, hT, hδ, hδ1, hWY, hB, q1⟩
  have hin : ruleIn Ω Γ q β ⊆ inputs Γ q β h₀ l := fun x hx => .inr (.inl hx)
  have gen : ∀ (re : Bool) (h : IOp m) (lam : Fin m → ℂ), ‖h‖ ≤ B → (∀ α, ‖lam α‖ ≤ 1) →
      ‖auxGenF (ruleFam Γ q) P β re h lam‖ ≤ θ.g := fun re h lam hh hlam => by
    refine (norm_gen_le _ β re h hlam (norm_fz_le (fun p hp => (q2 p hp).2) re) norm_ampX_le
      (norm_ampY_le q3 hβ.le (fun p hp => (q2 p hp).1) re) (card_mode m P _) rfl).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl
  have hg0 : 0 ≤ θ.g := θ.g_nonneg hK₀
  obtain ⟨g, hgdef⟩ : ∃ g, g = θ.g := ⟨_, rfl⟩
  rw [← hgdef] at gen hg0
  obtain ⟨Yk, hYk⟩ : ∃ Yk, Yk = Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)) :=
    ⟨_, rfl⟩
  have hYk0 : 0 ≤ Yk := hYk ▸ (Real.exp_pos _).le
  have hnode : ∀ p ∈ q, ‖p.1‖ ≤ Yk := fun p hp => hYk ▸ (q2 p hp).2
  have hW2 : 1 ≤ W * W := by nlinarith
  have hWW : W ≤ W * W := le_mul_of_one_le_right (by linarith) hW
  obtain ⟨V, hV⟩ : ∃ V, V = Yk + W * W := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by rw [hV]; linarith
  have hTβ : 0 ≤ T + β := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 4 ^ ((P + 1) * m * (q.length + 1)) := ⟨_, rfl⟩
  obtain ⟨d1, d2, d3, d4⟩ := dims_le m P q.length
  rw [← hN] at d1 d2 d3 d4
  obtain ⟨R, hR⟩ : ∃ R, R = genB (2 ^ m) ((P + 1) * (2 * (q.length * m))) ((P + 1) * (4 * m)) P
      B V + evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) + (B + (T + β) + 2 * V + 3) :=
    ⟨_, rfl⟩
  have hG0 := genB_nonneg (d := 2 ^ m) (κ := (P + 1) * (2 * (q.length * m)))
    (C := (P + 1) * (4 * m)) (P := P) hB (by linarith : 0 ≤ V)
  have hE1 := (evoBound_spec (N := N) (J := l.length + 1) hg0 le_rfl hTβ zero_le_one).1
  have hextra : B + (T + β) + 2 * V + 3 ≤ R := by rw [hR]; linarith
  have h1R : 1 ≤ R := by linarith
  have hvR : genB (2 ^ m) ((P + 1) * (2 * (q.length * m))) ((P + 1) * (4 * m)) P B V +
      evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) ≤ R := by rw [hR]; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.exp (-β * B) / 4 := ⟨_, rfl⟩
  have hgu0 : ∀ p ∈ q, ‖gu β 0 p.1‖ ≤ 2 := fun p hp => norm_gu_le le_rfl hβ.le (q2 p hp).1
  have hgu1 : ∀ p ∈ q, ‖gu β β p.1‖ ≤ 2 := fun p hp => norm_gu_le hβ.le le_rfl (q2 p hp).1
  have hbW : ∀ α (i : Lex (Fin q.length × Fin m)), ‖(ruleFam Γ q).b α i‖ ≤ W * W := by
    intro α i
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hWq _ (node_mem _)).1 ((hWq _ (node_mem _)).2 _ _) (norm_nonneg _)
      (by linarith)
  have Kn : BKnown (ruleFam Γ q) (inputs Γ q β h₀ l) β V R μ :=
    { w := fun i => hin ⟨_, node_mem (ofLex i).1, .inl rfl⟩
      a := fun _ _ => g_ite gauss.one_mem gauss.zero_mem
      b := fun α i => bcost_mul (hin ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩)
        (hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨(ofLex i).2, α, rfl⟩)))⟩)
        fun _ => (hbW α i).trans (by linarith)
      g0 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩
      g1 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩
      nw := fun i => (hnode _ (node_mem _)).trans (by linarith)
      na := fun _ _ => by
        show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> simp
      nb := fun α i => (hbW α i).trans (by linarith)
      ng0 := fun i => hgu0 _ (node_mem _)
      ng1 := fun i => hgu1 _ (node_mem _)
      one_le := hV1
      le := by linarith }
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hμz : μ = z₀ / 2 := by rw [hμ, hz₀]; ring
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := bcost_values Kn hβ.le (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inl hx))) (l := l)
    (fun s hs => ⟨fun x hx => .inr (.inr (.inr ⟨s, hs, hx⟩)), hk s hs⟩)
    ((card_auxF m P q.length).trans hN.symm)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_mode m P _) rfl hg0 hT
    (δ := z₀ * δ / 8) (by positivity) (by nlinarith)
    (fun ω => gen _ _ _ (H0 ω).2.2 fun _ => by simp)
    (fun ω s hs => ⟨gen _ _ _ (H1 ω s hs).2.1 (s ω).lam_le, (H1 ω s hs).2.2⟩) H2 hB
    (fun ω i j => Quench.entry_le (H0 ω).2.2 i j)
    (fun s hs ω i j => Quench.entry_le (H1 ω s hs).2.1 i j) hvR
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const l hk
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF (l.map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧ ∃ c, IsCorrF Γ β T (h₀ ω)
      (l.map fun s => s ω) c ∧ ‖c₀ * (za ω / zb ω) - c‖ ≤ 2 * δ := fun ω => by
    obtain ⟨c, c1, c2, c3, c4⟩ := q4 (h₀ ω) (l.map fun s => s ω) (H0 ω).1 (H0 ω).2.1
      (fun s hs => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact ⟨(H1 ω s' hs').1, (H1 ω s' hs').2.2⟩) (by rw [List.map_map]; exact H2 ω)
    have hz2 : z₀ ≤ ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ c3
      rw [hz₀]
      have := (H0 ω).2.2
      gcongr ?_ / 2
      exact Real.exp_le_exp.mpr (by nlinarith)
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 hz2 c4 (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := hz.trans_le hz2
    have hab : ‖auxValF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) /
        auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact c4
    have hzb : μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : z₀ * δ / 8 ≤ z₀ / 2 := by nlinarith
      rw [hμz]; linarith
    refine ⟨hzb, ?_, c, c1, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (ruleFam Γ q) β (h₀ ω)
        (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (ruleFam Γ q) β (h₀ ω)
          (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) +
          (auxCorrF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e, two_mul]
      refine norm_add_le_of_le ?_ c2
      rw [norm_mul]
      exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul δ).le
  have h3R : (3 : ℝ) ≤ R := by linarith
  have hprog : BComputes R μ (inputs Γ q β h₀ l) {fun ω => c₀ * (za ω / zb ω)} (k + 3) :=
    hc.bind fun S₁ _ g1 => (bcost_gauss hc₀ (hs1.trans h1R)).mul
      (k' := 1) (BComputes.op (.div (g1 (.inl rfl)) (g1 (.inr rfl)) fun ω => (key ω).1)
        fun ω => (key ω).2.1.trans h3R) fun ω => by
          rw [norm_mul]
          exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
            (by linarith)
  have ht : ∀ ω, ∀ s ∈ l, (s ω).t ≤ T := fun ω s hs => by
    refine le_trans ?_ (H2 ω)
    exact List.single_le_sum (fun x hx => by
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; exact (s' ω).t_nonneg) _
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hinR : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ R := by
    have hb : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ B + (T + β) + 2 * V + 3 := by
      rintro x (hx | ⟨p, hp, hx | hx | hx | hx | ⟨α, α', hx⟩⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨s, hs, hx⟩) ω
      · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
        linarith
      · subst hx; exact (hnode p hp).trans (by linarith)
      · subst hx; exact (hWq p hp).1.trans (by linarith)
      · subst hx; exact (hgu0 p hp).trans (by linarith)
      · subst hx; exact (hgu1 p hp).trans (by linarith)
      · subst hx; exact ((hWq p hp).2 α α').trans (by linarith)
      · exact (Quench.entry_le (H0 ω).2.2 i j).trans (by linarith)
      · rcases hx with hx | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨α, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx]
          show ‖((s ω).t : ℂ)‖ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (s ω).t_nonneg]
          linarith [ht ω s hs]
        · exact (Quench.entry_le (H1 ω s hs).2.1 i j).trans (by linarith)
        · exact (Quench.entry_le (H1 ω s hs).2.2 i j).trans (by linarith)
        · exact ((s ω).lam_le α).trans (by linarith)
    exact fun x hx ω => (hb x hx ω).trans hextra
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by rw [hμz]; linarith
  have hBit := hprog.bitComputes (ε := δ) hinR h1R hμ0 hμ1 hδ (by linarith)
  obtain ⟨-, hpow⟩ := bits_spec (k + 3) h1R hμ0 hμ1 hδ (by linarith)
  rw [hgdef] at hkle
  have hst := steps_le hK₀ θ d4 (by rw [hN]; exact stageCost_dim m P q.length) hkle
  have hX1 : 1 ≤ θ.X := by linarith [θ.X_ge]
  have hXK : ∀ j : ℕ, j ≤ max ⌈K₀⌉₊ (max k₀ k₁) →
      θ.X ^ j ≤ θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) := fun j hj => pow_le_pow_right₀ hX1 hj
  have hn : ((k + 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 * θ.X ^ k₀ := by
    push_cast
    exact hst.trans (mul_le_mul_of_nonneg_left (hk₀ θ) (by positivity))
  have hRb : 5 * R ≤ (N : ℝ) ^ 3 * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β)) := by
    have := rb_le (N := N) (d := 2 ^ m) (κ := (P + 1) * (2 * (q.length * m)))
      (C := (P + 1) * (4 * m)) (P := P) (J := l.length) (B := B) (Yk := Yk) (W := W) (g := g)
      (Tβ := T + β) d1 d2 d3 d4 hB hYk0 hW hg0 hTβ
    rw [← hV, ← hR, hYk, hgdef] at this
    exact this
  have eN : (N : ℝ) = (4 : ℝ) ^ ((P + 1) * m * (q.length + 1)) := by rw [hN]; push_cast; ring
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, bits (k + 3) R μ δ, hBit, ?_, ?_,
    fun x hx ω => (hinR x hx ω).trans (hpow (by omega)), fun ω => (key ω).2.2⟩
  · calc ((k + 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 * θ.X ^ k₀ := hn
      _ ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) :=
        mul_le_mul_of_nonneg_left (hXK k₀ (by omega)) (by positivity)
      _ = _ := by rw [eN]; rfl
  · rw [hN] at hn hRb
    have hb := Par.bits_bound θ hK₀ (n := k + 3) (k := k₀) hW hn hRb h1R
    rw [← hN] at hb
    have hBX : θ.Bb k₀ ≤ θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) := (hk₁ θ).trans (hXK k₁ (by omega))
    have hl : 0 ≤ 1 + Real.log W := by linarith [Real.log_nonneg hW]
    calc (bits (k + 3) R μ δ : ℝ) ≤ (N : ℝ) ^ 3 * θ.Bb k₀ * (1 + Real.log W) := by
          rw [hμ]; exact hb
      _ ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) * (1 + Real.log W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (by positivity)) hl
      _ ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) * (1 + ((max ⌈K₀⌉₊ (max k₀ k₁) : ℕ) : ℝ) *
          Real.log (4 * m * (P + 1) * (T + β) / δ)) := by
        have : 0 ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) := by
          have := θ.X_ge; positivity
        gcongr
      _ = _ := by rw [eN]; rfl

end main

end ImpurityComplexity.Folds

/-! ## Theorem 3 -/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Sectorial MeasureTheory Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- `rule_size` for the rule of `quadrature_bits`: weights and `Γ` at the nodes at most
    `e^{O(x)}`. -/
lemma rule_size_bits {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {s C r a : ℝ}
    (G : IsSectorial Γ S s C r a) {n : ℝ} (hn : 0 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      GoodNodes S s (Real.exp (K * lx T δ)) q ∧ mass Γ q ≤ K * lx T δ ∧
      (∀ p ∈ q, ‖p.2‖ ≤ Real.exp (K * lx T δ) ∧ ‖Γ p.1‖ ≤ Real.exp (K * lx T δ)) ∧
      (q.length : ℝ) ≤ K * lx T δ ^ 2 ∧ ∀ F, Adm F →
        ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ epsQ n T δ := by
  obtain ⟨Kq, hKq, hq⟩ := quadrature_bits G
  set c₁ := Real.log (64 * (1 + 4 * n) ^ 2) + 2 with hc₁
  have hc₁0 : 2 ≤ c₁ := by
    have : 0 ≤ Real.log (64 * (1 + 4 * n) ^ 2) := Real.log_nonneg (by nlinarith)
    linarith
  have hle : Kq * c₁ ≤ Kq * c₁ ^ 2 := by gcongr; nlinarith
  refine ⟨Kq * c₁ ^ 2, by positivity, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨q, hq1, hq2, hq3, hq5, hq4⟩ := hq _ (epsQ_pos hδ) (epsQ_lt (n := n) (T := T) hδ2)
  have hlog := log_epsQ hn hT hδ hδ2
  rw [← hc₁] at hlog
  have hx1 := one_le_lx hT hδ hδ2
  have hlog0 : 0 ≤ Real.log (1 / epsQ n T δ) :=
    Real.log_nonneg ((one_le_div (epsQ_pos hδ)).mpr (by linarith [epsQ_lt (n := n) (T := T) hδ2]))
  have h1 : Kq * Real.log (1 / epsQ n T δ) ≤ Kq * c₁ ^ 2 * lx T δ :=
    calc _ ≤ Kq * (c₁ * lx T δ) := by gcongr
      _ = Kq * c₁ * lx T δ := by ring
      _ ≤ _ := by gcongr
  refine ⟨q, fun p hp => ⟨(hq2 p hp).1, (hq2 p hp).2.1, (hq2 p hp).2.2.trans
    (Real.exp_le_exp.mpr h1)⟩, hq3.trans h1, fun p hp => ⟨(hq5 p hp).1.trans
    (Real.exp_le_exp.mpr h1), (hq5 p hp).2.2.trans (Real.exp_le_exp.mpr h1)⟩, hq1.trans ?_,
    fun F hF => (hq4 F hF).2⟩
  calc _ ≤ Kq * (c₁ * lx T δ) ^ 2 := by gcongr
    _ = _ := by ring

/-- `theorem_three` for the rule of `rule_size_bits`: its weights and `Γ` at its nodes are at most
    `((2+T)/δ)^K`. -/
theorem theorem_three_weights {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ (q : List (ℂ × ℂ)) (k : ℕ),
      GoodNodes S s (((2 + T) / δ) ^ K) q ∧
      (q.length : ℝ) ≤ K * Real.log ((2 + T) / δ) ^ 2 ∧
      (Fintype.card (SmallIx m q k) : ℝ) ≤ ((2 + T) / δ) ^ K ∧
      (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T) / δ) ^ K ∧ ‖Γ p.1‖ ≤ ((2 + T) / δ) ^ K) ∧
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef →
        ‖smallGen Γ q k h‖ ≤ ((2 + T) / δ) ^ K ∧
        ∀ σ A B : IOp m, σ.PosSemidef → σ.trace = 1 → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
          ∀ (t t' : ℝ) (ht : 0 ≤ t') (htt : t' ≤ t), t ≤ T →
            ∃ c, IsQuench Γ Δ E h σ A B t t' c ∧
              ‖auxQuench Γ q k h hh σ A B (sub_nonneg.mpr htt) ht - c‖ ≤ δ := by
  have hn0 : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨K₀, hK₀, hrule⟩ := rule_size_bits G hn0
  have hv1 : 1 ≤ vΓ Γ := one_le_vΓ
  have hb1 : 1 ≤ 5 + Real.log (4 * vΓ Γ) := by
    have := Real.log_nonneg (show 1 ≤ 4 * vΓ Γ by linarith); linarith
  have hC1 : 1 ≤ quenchConst Δ E Λ (vΓ Γ) := by
    have h1 : 1 ≤ (E / Δ) ^ 2 := one_le_pow₀ ((one_le_div hΔ).mpr hE)
    have h2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (vΓ Γ / Δ) * (E / Δ) ^ 2 := by positivity
    have h3 : 0 ≤ 4 * (|Λ| / Δ) * (E / Δ) := by have := hΔ.trans_le hE; positivity
    rw [quenchConst]; linarith
  have ha₁ : 0 ≤ (m : ℝ) * K₀ := by positivity
  obtain ⟨K₁, hK₁, hcount⟩ :=
    poly_count (Fintype.card (Finset (Fin m))) Fintype.card_pos ha₁ hC1 hb1
  obtain ⟨K₂, hK₂, hgen⟩ := gen_count hΛ ha₁ hK₀.le hK₀.le hn0
  refine ⟨K₁ + K₂ + K₀, by positivity, fun T δ hT hδ hδ2 => ?_⟩
  have hX : 0 < (2 + T) / δ := by positivity
  have hx1 := one_le_lx hT hδ hδ2
  have hpow : ∀ κ : ℝ, κ ≤ K₁ + K₂ + K₀ →
      Real.exp (κ * lx T δ) ≤ ((2 + T) / δ) ^ (K₁ + K₂ + K₀) := by
    intro κ hκ
    rw [Real.rpow_def_of_pos hX, mul_comm (Real.log _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (by linarith))
  obtain ⟨hl4, hl1, hlb⟩ := cut_size hv1 hT hδ hδ2
  obtain ⟨q, hq2, hq3, hq5, hq1, hq4⟩ := hrule T δ hT hδ hδ2
  have hJ : ((q.length * m : ℕ) : ℝ) ≤ m * K₀ * lx T δ ^ 2 := by
    push_cast
    calc (q.length : ℝ) * m ≤ K₀ * lx T δ ^ 2 * m := by gcongr
      _ = _ := by ring
  have hlog := one_le_log_of hl4
  have hk0 : 0 < ⌈quenchConst Δ E Λ (vΓ Γ) *
      (ellQ (vΓ Γ) T (δ / 4) / Real.log (ellQ (vΓ Γ) T (δ / 4)))⌉₊ :=
    Nat.ceil_pos.mpr (by positivity)
  refine ⟨q, ⌈quenchConst Δ E Λ (vΓ Γ) *
      (ellQ (vΓ Γ) T (δ / 4) / Real.log (ellQ (vΓ Γ) T (δ / 4)))⌉₊, fun p hp' =>
    ⟨(hq2 p hp').1, (hq2 p hp').2.1, (hq2 p hp').2.2.trans (hpow _ (by linarith))⟩, ?_, ?_,
    fun p hp' => ⟨(hq5 p hp').1.trans (hpow _ (by linarith)),
      (hq5 p hp').2.trans (hpow _ (by linarith))⟩, fun h hh h1 h2 => ⟨?_, ?_⟩⟩
  · refine hq1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · refine le_trans ?_ ((hcount _ _ hx1 hl4 hl1 hlb _ hJ).trans (hpow _ (by linarith)))
    exact_mod_cast card_small_le q _
  · refine (norm_smallGen_le fun p hp' => (hq2 p hp').2.2).trans ?_
    refine le_trans ?_ ((hgen _ hx1).trans (hpow _ (by linarith)))
    have h3 := norm_of_psd h1 h2
    have h4 : 0 ≤ mass Γ q := by
      refine List.sum_nonneg ?_
      intro y hy; obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; positivity
    have h5 : (0 : ℝ) ≤ Real.exp (K₀ * lx T δ) := (Real.exp_pos _).le
    gcongr
  · intro σ A B hσ hσ1 hA hB t t' ht htt htT
    exact small_error G hp h0 hΔ hE hδ hδ2 hq4 hk0 (Nat.le_ceil _) hh h1 h2 hσ hσ1 hA hB ht htt htT

set_option maxHeartbeats 400000 in
/-- **Theorem 3 with rounding, without the bound `W`.** `theorem_three_bits` for the rule of
    `theorem_three_weights`: its weights and the entries of `Γ` at its nodes are at most
    `W = ((2+T)/δ)^K`, so `b ≤ ((2+T)/δ)^K (1 + K log((2+T)/δ))`. -/
theorem theorem_three_bits' {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T δ : ℝ, 0 ≤ T → 0 < δ → δ < 1 / 2 → ∃ (q : List (ℂ × ℂ)) (k : ℕ),
      GoodNodes S s (((2 + T) / δ) ^ K) q ∧
      (q.length : ℝ) ≤ K * Real.log ((2 + T) / δ) ^ 2 ∧
      (Fintype.card (SmallIx m q k) : ℝ) ≤ ((2 + T) / δ) ^ K ∧
      (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T) / δ) ^ K ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T) / δ) ^ K) ∧
      ∀ (Ω : Type u) (h σ A B : Ω → IOp m) (t t' : Ω → ℝ), QFam Λ T h σ A B t t' →
        ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (quenchIn Γ q h σ A B t t') {z} n b δ ∧
          (n : ℝ) ≤ ((2 + T) / δ) ^ K ∧
          (b : ℝ) ≤ ((2 + T) / δ) ^ K * (1 + K * Real.log ((2 + T) / δ)) ∧
          (∀ x ∈ quenchIn Γ q h σ A B t t', ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          ∀ ω, ∃ c, IsQuench Γ Δ E (h ω) (σ ω) (A ω) (B ω) (t ω) (t' ω) c ∧
            ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, H3⟩ := theorem_three_weights (m := m) G hp h0 hΔ hE hΛ
  obtain ⟨k₁, hk₁⟩ := count_poly (m := m) hK₀
  obtain ⟨k₂, hk₂⟩ := bits_poly (m := m) hK₀ hΛ k₁
  refine ⟨max K₀ (max (k₁ : ℝ) k₂), lt_max_of_lt_left hK₀, fun T δ hT hδ hδ2 => ?_⟩
  obtain ⟨q, k, g1, g2, g3, g5, g4⟩ := H3 T δ hT hδ hδ2
  have hX : 1 ≤ (2 + T) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hmono : ((2 + T) / δ) ^ K₀ ≤ ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)
  have hnat : ∀ j : ℕ, (j : ℝ) ≤ max K₀ (max (k₁ : ℝ) k₂) → ((2 + T) / δ) ^ j ≤
      ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) := fun j hj => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX hj
  have hlog := sq_nonneg (Real.log ((2 + T) / δ))
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = ((2 + T) / δ) ^ K₀ := ⟨_, rfl⟩
  have hW : 1 ≤ W := hWdef ▸ Real.one_le_rpow hX hK₀.le
  have hWq : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W := fun p hp =>
    ⟨hWdef ▸ (g5 p hp).1, fun α α' => (norm_apply_le_l2_opNorm _ α α').trans (hWdef ▸ (g5 p hp).2)⟩
  have hlogW : Real.log W ≤ max K₀ (max (k₁ : ℝ) k₂) * Real.log ((2 + T) / δ) := by
    rw [hWdef, Real.log_rpow (by linarith)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hX)
  refine ⟨q, k, fun p hp => ⟨(g1 p hp).1, (g1 p hp).2.1, (g1 p hp).2.2.trans hmono⟩,
    g2.trans (by gcongr; exact le_max_left _ _), g3.trans hmono,
    fun p hp => ⟨(hWq p hp).1.trans (hWdef ▸ hmono), fun α α' =>
      ((hWq p hp).2 α α').trans (hWdef ▸ hmono)⟩, fun Ω h σ A B t t' H => ?_⟩
  have hg : ∀ ω, ‖smallGen Γ q k (h ω)‖ ≤ ((2 + T) / δ) ^ K₀ := fun ω =>
    (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).1
  have hg0 : 0 ≤ ((2 + T) / δ) ^ K₀ := by positivity
  have hg1 : 1 ≤ ((2 + T) / δ) ^ K₀ := Real.one_le_rpow hX hK₀.le
  have hnode : ∀ p ∈ q, ‖p.1‖ ≤ ((2 + T) / δ) ^ K₀ := fun p hp => (g1 p hp).2.2
  obtain ⟨g, hgdef⟩ : ∃ g, g = ((2 + T) / δ) ^ K₀ := ⟨_, rfl⟩
  rw [← hgdef] at hg hg0 hg1 hnode
  have hW2 : 1 ≤ W * W := by nlinarith
  have hΛg : 1 ≤ (1 + Λ) * (1 + g) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (1 + Λ) * (1 + g) * (W * W) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c₀ := hc₀ ▸ one_le_mul_of_one_le_of_one_le hΛg hW2
  have hgc : g ≤ c₀ := by
    calc g ≤ 1 * (1 + g) * 1 := by linarith
      _ ≤ c₀ := by rw [hc₀]; gcongr; linarith
  have hWc : W * W ≤ c₀ := by
    calc W * W = 1 * (W * W) := (one_mul _).symm
      _ ≤ c₀ := by rw [hc₀]; gcongr
  have hΛc : Λ ≤ c₀ := by
    calc Λ ≤ (1 + Λ) * 1 * 1 := by linarith
      _ ≤ c₀ := by rw [hc₀]; gcongr; linarith
  have hWc' : W ≤ c₀ := by nlinarith
  have hd : Fintype.card (Finset (Fin m)) = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨Rp, hRp⟩ : ∃ Rp, Rp = genBound (Fintype.card (Finset (Fin m)))
      (Fintype.card (Lex (Fin q.length × Fin m))) (m + m) c₀ +
        evoBound (Fintype.card (SmallIx m q k)) 2 g 1 T 1 * (1 + 1) := ⟨_, rfl⟩
  obtain ⟨-, r0, -⟩ := genBound_spec (d := Fintype.card (Finset (Fin m)))
    (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m) hc1
  obtain ⟨e1, eT, -, -, -⟩ := evoBound_spec (N := Fintype.card (SmallIx m q k)) (J := 2) hg0
    le_rfl hT zero_le_one
  have hc0R : c₀ ≤ Rp := by rw [hRp]; nlinarith
  have h1R : 1 ≤ Rp := by linarith
  have hTR : T ≤ Rp := by rw [hRp]; nlinarith
  have hdR : (2 : ℝ) ^ m * 2 ^ m ≤ Rp := by
    have h1 := sq_le_genBound (d := Fintype.card (Finset (Fin m)))
      (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m) (by linarith : 0 ≤ c₀)
    have e : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by rw [hd]; push_cast; ring
    rw [e] at h1
    rw [hRp]; nlinarith
  have hin : ∀ x ∈ quenchIn Γ q h σ A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx | hx | hx | hx | hx | hx) ω
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [H.time ω])]
      linarith [H.time ω]
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (H.time ω).1]
      linarith [H.time ω]
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (norm_of_psd (H.pos ω) (H.le ω)) p r).trans (hΛc.trans hc0R)
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (norm_entry_le (H.dens ω).1 (H.dens ω).2 p r).trans h1R
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (H.op ω).1 p r).trans h1R
    · obtain ⟨⟨p, r⟩, rfl⟩ := hx
      exact (entry_le (H.op ω).2 p r).trans h1R
    · obtain ⟨p, hp, hx | hx | ⟨α, α', hx⟩⟩ := hx <;> rw [hx]
      · exact (hnode p hp).trans (hgc.trans hc0R)
      · exact (hWq p hp).1.trans (hWc'.trans hc0R)
      · exact ((hWq p hp).2 α α').trans (hWc'.trans hc0R)
  have hpre : ∀ x ∈ preIn Γ q A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx | hx | hx | hx) ω
    · rcases hx with ⟨j, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (ruleQ_w_le hnode j).trans (hgc.trans hc0R)
      · exact (ruleQ_a_le p.1 p.2).trans h1R
      · exact (norm_ruleQ_b_le hWq p.1 p.2).trans (hWc.trans hc0R)
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [H.time ω])]
      linarith [H.time ω]
    · obtain ⟨o, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_part_le (H.op ω).1 o) p r).trans h1R
    · obtain ⟨o, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_part_le (H.op ω).2 o) p r).trans h1R
    · obtain ⟨c, ⟨p, r⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (entry_le (norm_chO_le c) p r).trans h1R
  have hS₁ : ∀ x ∈ quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t', ∀ ω, ‖x ω‖ ≤ Rp := by
    rintro x (hx | hx)
    exacts [hin x hx, hpre x hx]
  have parts := fun o o' => bcost_part H (Rb := Rp) (μ := 1) hg0 hg hT (δ := δ / 4)
    (by positivity) (by linarith) (S₁ := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t')
    subset_rfl hc1 (fun p hp => (hnode p hp).trans hgc) hWq hWc hΛc hRp.ge o o'
  choose zz nn c1 c2 c3 using parts
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = qsecCost (Fintype.card (SmallIx m q k)) (2 ^ m) (q.length * m)
      (m + m) 2 g T 1 (δ / 4) := ⟨_, rfl⟩
  rw [← hQ] at c2
  have c4 := bcost_sum4 (S := quenchIn Γ q h σ A B t t' ∪ preIn Γ q A B t t') (Rb := 4 * Rp)
    (μ := 1) (k := ⌈Q⌉₊) (fun o o' => ((c1 o o').le (Nat.cast_le.mp ((c2 o o').trans
      (Nat.le_ceil Q)))).mono subset_rfl subset_rfl le_rfl (by linarith))
    (fun o o' ω => (c1 o o').norm_le hS₁ ω) le_rfl
  obtain ⟨n, hn⟩ : ∃ n, n = preCost m (q.length * m) + (4 * ⌈Q⌉₊ + 9) := ⟨_, rfl⟩
  have cB : BComputes (4 * Rp) 1 (quenchIn Γ q h σ A B t t') {fun ω => ∑ o, ∑ o', zz o o' ω} n :=
    hn ▸ ((bcost_pre (h := h) (σ := σ) (μ := 1) H.time H.op
      (fun p hp => (hnode p hp).trans (hgc.trans hc0R)) hWq (hWc.trans hc0R) h1R hTR
        hdR).mono subset_rfl subset_rfl le_rfl (by linarith)).bind
      fun S' h1 h2 => c4.mono (Set.union_subset h1 h2) subset_rfl le_rfl le_rfl
  have hR4 : 1 ≤ 4 * Rp := by linarith
  have hBit := cB.bitComputes (ε := δ) (fun x hx ω => (hin x hx ω).trans (by linarith)) hR4
    one_pos le_rfl hδ (by linarith)
  have hn0 : n ≠ 0 := by omega
  obtain ⟨-, hpow⟩ := bits_spec n hR4 one_pos le_rfl hδ (by linarith)
  obtain ⟨θ, eT, eδ, eN, eg, eD⟩ : ∃ θ : CPar m K₀, θ.T = T ∧ θ.δ = δ ∧
      θ.N = Fintype.card (SmallIx m q k) ∧ θ.g = g ∧ θ.D = q.length * m :=
    ⟨⟨T, δ, Fintype.card (SmallIx m q k), g, q.length * m, hT, hδ, hδ2, g3, hg0, hgdef.le,
      by push_cast; nlinarith [g2]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have eX : θ.X = (2 + T) / δ := by unfold CPar.X; rw [eT, eδ]
  have hF : (n : ℝ) ≤ θ.F := by
    have := Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans (c2 true true))
    unfold CPar.F
    rw [eD, eN, eg, eT, eδ, ← hQ, hn]
    push_cast
    linarith
  have hnX : (n : ℝ) ≤ ((2 + T) / δ) ^ k₁ := eX ▸ hF.trans (hk₁ θ)
  refine ⟨fun ω => ∑ o, ∑ o', zz o o' ω, n, _, hBit, hnX.trans (hnat k₁ ((le_max_left _ _).trans
    (le_max_right _ _))), ?_, fun x hx ω => (hin x hx ω).trans ((by linarith : Rp ≤ 4 * Rp).trans
      (hpow hn0)), fun ω => ?_⟩
  · have hb := bits_le n hR4 one_pos le_rfl hδ (by linarith)
    have hL := log_qBound (d := Fintype.card (Finset (Fin m)))
      (D := Fintype.card (Lex (Fin q.length × Fin m))) (n := m + m)
      (N := Fintype.card (SmallIx m q k)) hΛ hg0 hT hW
    have eP : ((Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) + 1) *
        (Fintype.card (Lex (Fin q.length × Fin m)) + 1) * (((m + m : ℕ) : ℝ) + 1) =
        ((2 : ℝ) ^ m * 2 ^ m + 1) * (((q.length * m : ℕ) : ℝ) + 1) * (2 * m + 1) := by
      rw [hd, hD]; push_cast; ring
    rw [eP, ← hc₀, ← hRp] at hL
    obtain ⟨P, hP⟩ : ∃ P, P = 20 * (64 * (((2 : ℝ) ^ m * 2 ^ m + 1) *
        (((q.length * m : ℕ) : ℝ) + 1) * (2 * m + 1)) * (1 + Λ) * (1 + g) +
          12 * ((Fintype.card (SmallIx m q k) : ℝ) + 1) ^ 3 * (1 + T) * (1 + g)) := ⟨_, rfl⟩
    rw [← hP] at hL
    have hP0 : 0 ≤ P + g * T := by rw [hP]; positivity
    have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
    have hl0 : 0 ≤ Real.log (5 * (4 * Rp) / 1 ^ 2) := Real.log_nonneg (by
      rw [one_pow, div_one]; linarith)
    have hlogδ : Real.log (2 / (1 * δ)) ≤ 2 * ((2 + T) / δ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / (1 * δ) by positivity)
      have h2 : 2 / (1 * δ) ≤ 2 * ((2 + T) / δ) := by
        rw [one_mul, mul_div_assoc']; gcongr; linarith
      linarith
    have hXk : 0 ≤ ((2 + T) / δ) ^ k₁ := by positivity
    have s1 : (n : ℝ) * Real.log (5 * (4 * Rp) / 1 ^ 2) ≤
        ((2 + T) / δ) ^ k₁ * (P + g * T + 2 * Real.log W) := mul_le_mul hnX hL hl0 hXk
    have eB : θ.B Λ k₁ = 2 * ((2 + T) / δ) ^ k₁ * (P + g * T) + 4 * ((2 + T) / δ) + 1 +
        4 * ((2 + T) / δ) ^ k₁ := by
      unfold CPar.B; rw [eX, eD, eN, eg, eT, hP]
    have hB : θ.B Λ k₁ ≤ ((2 + T) / δ) ^ k₂ := eX ▸ hk₂ θ
    have s0 : 0 ≤ 2 * ((2 + T) / δ) ^ k₁ * (P + g * T) := mul_nonneg (by positivity) hP0
    have s2 : 4 * ((2 + T) / δ) ^ k₁ * Real.log W ≤ θ.B Λ k₁ * Real.log W :=
      mul_le_mul_of_nonneg_right (by rw [eB]; linarith) hlW
    have s3 : θ.B Λ k₁ * (1 + Real.log W) ≤ ((2 + T) / δ) ^ k₂ * (1 + Real.log W) :=
      mul_le_mul_of_nonneg_right hB (by linarith)
    have s4 : ((2 + T) / δ) ^ k₂ * (1 + Real.log W) ≤
        ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) * (1 + Real.log W) :=
      mul_le_mul_of_nonneg_right (hnat k₂ ((le_max_right _ _).trans (le_max_right _ _)))
        (by linarith)
    have s5 : (bits n (4 * Rp) 1 δ : ℝ) ≤ θ.B Λ k₁ * (1 + Real.log W) := by
      rw [mul_add, mul_one]
      linarith [hb, s1, hlogδ, eB, s2, hXk]
    have s6 : ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) * (1 + Real.log W) ≤
        ((2 + T) / δ) ^ max K₀ (max (k₁ : ℝ) k₂) *
          (1 + max K₀ (max (k₁ : ℝ) k₂) * Real.log ((2 + T) / δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · obtain ⟨c, hc1, hc2⟩ := (g4 (h ω) (H.even ω) (H.pos ω) (H.le ω)).2 (σ ω) (A ω) (B ω)
      (H.dens ω).1 (H.dens ω).2 (H.op ω).1 (H.op ω).2 (t ω) (t' ω) (H.time ω).1 (H.time ω).2.1
      (H.time ω).2.2
    refine ⟨c, hc1, ?_⟩
    have h1 := sum_parts fun o o' => c3 o o' ω
    have e : ∑ o, ∑ o', qsec (· = 0) (ruleQ Γ q) (σ ω ⊗ₖ zeroK k) (twoS (h ω) (H.even ω) (A ω)
        (B ω) o o' (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1) =
        auxQuench Γ q k (h ω) (H.even ω) (σ ω) (A ω) (B ω) (sub_nonneg.mpr (H.time ω).2.1)
          (H.time ω).1 := rfl
    rw [e] at h1
    calc _ ≤ ‖(∑ o, ∑ o', zz o o' ω) - auxQuench Γ q k (h ω) (H.even ω) (σ ω) (A ω) (B ω)
          (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1‖ + ‖auxQuench Γ q k (h ω) (H.even ω) (σ ω)
            (A ω) (B ω) (sub_nonneg.mpr (H.time ω).2.1) (H.time ω).1 - c‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * (δ / 4) + δ := add_le_add h1 hc2
      _ = 2 * δ := by ring

end ImpurityComplexity.Quench
