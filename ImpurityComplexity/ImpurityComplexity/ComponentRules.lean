import ImpurityComplexity.ContourDeformation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One quadrature for the whole axis

The components of `ℝ ∖ S` are treated one by one and added.
-/

namespace ImpurityComplexity.Sectorial

open Complex Finset Metric CircleRule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Γ : ℂ → E} {S : Finset ℝ} {σ C r a : ℝ}

/-- `X` admits a rule with `n` nodes, error `ε`, mass `W` and nodes of modulus at most `R`. -/
def Approx (Γ : ℂ → E) (S : Finset ℝ) (σ : ℝ) (X : Set ℝ) (n : ℕ) (ε W R : ℝ) : Prop :=
  ∃ l : List (ℂ × ℂ), l.length ≤ n ∧ GoodNodes S σ R l ∧ mass Γ l ≤ W ∧ ∀ F, Adm F →
    IntegrableOn (fun x : ℝ => F x • Γ x) X ∧
      ‖(∫ x in X, F (x : ℂ) • Γ x) - ruleSum l (fun z => F z • Γ z)‖ ≤ ε

lemma Approx.union {X Y : Set ℝ} {n n' : ℕ} {ε ε' W W' R : ℝ} (h : Approx Γ S σ X n ε W R)
    (h' : Approx Γ S σ Y n' ε' W' R) (hd : Disjoint X Y) (hY : MeasurableSet Y) :
    Approx Γ S σ (X ∪ Y) (n + n') (ε + ε') (W + W') R := by
  obtain ⟨l, a1, a2, a3, a4⟩ := h
  obtain ⟨l', b1, b2, b3, b4⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, a2.append b2, by rw [mass_append]; linarith,
    fun F hF => ?_⟩
  obtain ⟨c1, c2⟩ := a4 F hF
  obtain ⟨d1, d2⟩ := b4 F hF
  refine ⟨c1.union d1, ?_⟩
  rw [setIntegral_union hd hY c1 d1, ruleSum_append]
  refine le_trans (le_of_eq ?_) (norm_add_le_of_le c2 d2)
  congr 1; abel

lemma Approx.mono {X : Set ℝ} {n n' : ℕ} {ε ε' W W' R R' : ℝ} (h : Approx Γ S σ X n ε W R)
    (hn : n ≤ n') (hε : ε ≤ ε') (hW : W ≤ W') (hR : R ≤ R') : Approx Γ S σ X n' ε' W' R' := by
  obtain ⟨l, a1, a2, a3, a4⟩ := h
  exact ⟨l, a1.trans hn, fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans hR⟩,
    a3.trans hW, fun F hF => ⟨(a4 F hF).1, (a4 F hF).2.trans hε⟩⟩

/-- Open half planes. -/
def hp (α β c : ℝ) : Set ℂ := {z | α * z.re + β * z.im < c}

lemma hp_open (α β c : ℝ) : IsOpen (hp α β c) := isOpen_lt (by fun_prop) continuous_const

lemma hp_convex (α β c : ℝ) : Convex ℝ (hp α β c) :=
  convex_halfSpace_lt (f := fun z : ℂ => α * z.re + β * z.im)
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ c

/-- Distance to `S` between two neighbouring singular points. -/
lemma dS_between {x y t : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : ∀ s ∈ S, s ≤ x ∨ y ≤ s)
    (h1 : x ≤ t) (h2 : t ≤ y) : dS S t = min (t - x) (y - t) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have := infDist_le_dist_of_mem (x := t) (show x ∈ (S : Set ℝ) from hx)
      rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at this
    · have := infDist_le_dist_of_mem (x := t) (show y ∈ (S : Set ℝ) from hy)
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at this
  · refine (le_infDist ⟨x, hx⟩).mpr fun s hs => ?_
    rw [Real.dist_eq]
    rcases h s hs with h3 | h3
    · exact (min_le_left _ _).trans ((by linarith : t - x ≤ t - s).trans (le_abs_self _))
    · exact (min_le_right _ _).trans ((by linarith : y - t ≤ -(t - s)).trans (neg_le_abs _))

/-- Distance to `S` outside its extreme points. -/
lemma dS_outside {s e ρ : ℝ} (he : e = 1 ∨ e = -1) (hs : s ∈ S) (h : ∀ x ∈ S, e * x ≤ e * s)
    (hρ : 0 ≤ ρ) : dS S (s + e * ρ) = ρ := by
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  apply le_antisymm
  · have := infDist_le_dist_of_mem (x := s + e * ρ) (show s ∈ (S : Set ℝ) from hs)
    rwa [Real.dist_eq, add_sub_cancel_left, abs_mul, he1, one_mul, abs_of_nonneg hρ] at this
  · refine (le_infDist ⟨s, hs⟩).mpr fun x hx => ?_
    rw [Real.dist_eq]
    have h1 := h x hx
    have h2 : ρ ≤ e * (s + e * ρ - x) := by rcases he with rfl | rfl <;> linarith
    refine h2.trans ((le_abs_self _).trans ?_)
    rw [abs_mul, he1, one_mul]

variable [CompleteSpace E]

/-- Error of one half component. -/
noncomputable def err (σ C r h : ℝ) (J N : ℕ) : ℝ :=
  2 * C / r * h ^ r + σ * C * h ^ r + J * (C * (1 / 2) ^ N)

/-- A bounded component. -/
theorem approx_Ioc (G : IsSectorial Γ S σ C r a) {x y h : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (hS : ∀ s ∈ S, s ≤ x ∨ y ≤ s) (hh : 0 < h) (h1 : h ≤ 1) (hhl : h ≤ (y - x) / 2)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : (y - x) / 2 ≤ h * (1 + σ / 48) ^ J) {R : ℝ}
    (hRx : |x| + (y - x) ≤ R) (hRy : |y| + (y - x) ≤ R) :
    Approx Γ S σ (Set.Ioc x y) (2 * (J * N)) (2 * err σ C r h J N) (2 * (J * C)) R := by
  have hσ := G.σ_pos
  have hσ1 := G.σ_le
  set ℓ := (y - x) / 2 with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have d1 : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (x + 1 * ρ) = ρ := fun ρ hρ => by
    rw [dS_between hx hy hS (by linarith [hρ.1]) (by linarith [hρ.2]), one_mul,
      add_sub_cancel_left, min_eq_left (by linarith [hρ.2])]
  have d2 : ∀ ρ ∈ Set.Icc 0 ℓ, dS S (y + -1 * ρ) = ρ := fun ρ hρ => by
    rw [dS_between hx hy hS (by linarith [hρ.2]) (by linarith [hρ.1]),
      min_eq_right (by linarith [hρ.2])]; ring
  obtain ⟨l, a1, a2, a3, a4⟩ := half_rule G (Or.inl rfl) hh h1 hhl d1 hN J hJ
  obtain ⟨l', b1, b2, b3, b4⟩ := half_rule G (Or.inr rfl) hh h1 hhl d2 hN J hJ
  refine Approx.mono (R := R) (n := 2 * (J * N)) ⟨l ++ l', ?_, ?_, ?_, fun F hF => ?_⟩
    le_rfl le_rfl le_rfl le_rfl
  · rw [List.length_append, a1, b1]; omega
  · exact GoodNodes.append (fun p hp => ⟨(a2 p hp).1, (a2 p hp).2.1, (a2 p hp).2.2.trans
      (by linarith)⟩) (fun p hp => ⟨(b2 p hp).1, (b2 p hp).2.1, (b2 p hp).2.2.trans (by linarith)⟩)
  · rw [mass_append]; linarith
  let U : Set ℂ := hp (-σ) 1 (-σ * x) ∩ hp (-σ) (-1) (-σ * x) ∩ (hp σ 1 (σ * y) ∩ hp σ (-1) (σ * y))
  have hUo : IsOpen U := ((hp_open _ _ _).inter (hp_open _ _ _)).inter
    ((hp_open _ _ _).inter (hp_open _ _ _))
  have hUc : Convex ℝ U := ((hp_convex _ _ _).inter (hp_convex _ _ _)).inter
    ((hp_convex _ _ _).inter (hp_convex _ _ _))
  have hUm : ∀ z : ℂ, z ∈ U ↔ |z.im| < σ * (z.re - x) ∧ |z.im| < σ * (y - z.re) := by
    intro z
    simp only [U, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hUd : U ⊆ dom S σ := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hUm z).mp hz
    have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ.le
    have h4 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h2) hσ.le
    show |z.im| < σ * dS S z.re
    rw [dS_between hx hy hS (by linarith) (by linarith)]
    rcases min_choice (z.re - x) (y - z.re) with h5 | h5 <;> rw [h5] <;> assumption
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hUo ((G.diff_smul hF).mono hUd)
  have c1 := a4 F hF U Φ hΦ (fun ρ hρ t h1 h2 => by
    have h3 := hρ.1
    have h4 := hρ.2
    have h5 : 0 < σ * ρ := by positivity
    have h6 : σ * ρ ≤ σ * ℓ := by gcongr
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1]
    constructor <;> nlinarith)
  have c2 := b4 F hF U Φ hΦ (fun ρ hρ t h1 h2 => by
    have h3 := hρ.1
    have h4 := hρ.2
    have h5 : 0 < σ * ρ := by positivity
    have h6 : σ * ρ ≤ σ * ℓ := by gcongr
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1]
    constructor <;> nlinarith)
  have i1 := integrableOn_near G hF hℓ d1
  have i2 := integrableOn_near G hF hℓ d2
  set f : ℝ → E := fun t => F (t : ℂ) • Γ t with hf
  have j1 : IntervalIntegrable f volume x (x + ℓ) := by
    have := (i1.comp_sub_left (0 : ℝ)).comp_sub_left 0
    have h2 := i1.comp_add_left (-x)
    simpa [hf, add_comm] using h2
  have j2 : IntervalIntegrable f volume (x + ℓ) y := by
    have h2 := i2.comp_sub_left y
    have h3 : y - ℓ = x + ℓ := by rw [hℓdef]; ring
    have := h2.symm
    simpa [hf, h3] using this
  have k1 : ∫ ρ in (0 : ℝ)..ℓ, F ((x + 1 * ρ : ℝ) : ℂ) • Γ ((x + 1 * ρ : ℝ) : ℂ) =
      ∫ t in x..(x + ℓ), f t := by
    simp only [one_mul]
    rw [intervalIntegral.integral_comp_add_left (fun t => f t) x, add_zero]
  have k2 : ∫ ρ in (0 : ℝ)..ℓ, F ((y + -1 * ρ : ℝ) : ℂ) • Γ ((y + -1 * ρ : ℝ) : ℂ) =
      ∫ t in (x + ℓ)..y, f t := by
    have h3 : y - ℓ = x + ℓ := by rw [hℓdef]; ring
    simp only [neg_one_mul, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t => f t) y, sub_zero, h3]
  have j := j1.trans j2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp j, ?_⟩
  rw [← intervalIntegral.integral_of_le hxy.le,
    ← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← k1, ← k2, ruleSum_append]
  have m1 : ((y + -1 * ℓ : ℝ) : ℂ) = ((x + 1 * ℓ : ℝ) : ℂ) := by
    congr 1; rw [hℓdef]; ring
  have m2 : ray y (-1) σ ℓ = ray x 1 σ ℓ := by
    apply Complex.ext
    · rw [ray_re, ray_re, hℓdef]; ring
    · rw [ray_im, ray_im]
  rw [m1, m2] at c2
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le c1 c2).trans_eq (by rw [err]; ring))
  congr 1
  push_cast
  simp only [neg_smul, one_smul]
  abel

/-- Error of an unbounded component. -/
noncomputable def errTail (σ C a R : ℝ) : ℝ := σ * C * R ^ (-a) + 2 * C / a * R ^ (-a)

/-- An unbounded component, as an integral over the distance to its end. -/
theorem half_line (G : IsSectorial Γ S σ C r a) {s e h R : ℝ} (he : e = 1 ∨ e = -1) (hs : s ∈ S)
    (hS : ∀ x ∈ S, e * x ≤ e * s) (hh : 0 < h) (h1 : h ≤ 1) (hR : 1 < R)
    {N : ℕ} (hN : N ≠ 0) (J : ℕ) (hJ : R ≤ h * (1 + σ / 48) ^ J) :
    ∃ l : List (ℂ × ℂ), l.length = J * N ∧ GoodNodes S σ (|s| + 2 * R) l ∧ mass Γ l ≤ J * C ∧
      ∀ F, Adm F → IntegrableOn (fun ρ : ℝ => F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ))
        (Set.Ioi 0) ∧
        ‖(∫ ρ in Set.Ioi (0 : ℝ), F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ)) -
          ruleSum l (fun z => F z • Γ z)‖ ≤ err σ C r h J N + errTail σ C a R := by
  have hσ := G.σ_pos
  have ha := G.a_pos
  have hR0 : 0 < R := by linarith
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hd : ∀ ρ, 0 ≤ ρ → dS S (s + e * ρ) = ρ := fun ρ hρ => dS_outside he hs hS hρ
  obtain ⟨l, a1, a2, a3, a4⟩ := half_rule G he hh h1 (h1.trans hR.le) (fun ρ hρ => hd ρ hρ.1) hN J hJ
  refine ⟨l, a1, a2, a3, fun F hF => ?_⟩
  let U : Set ℂ := hp (-σ * e) 1 (-σ * e * s) ∩ hp (-σ * e) (-1) (-σ * e * s)
  have hUo : IsOpen U := (hp_open _ _ _).inter (hp_open _ _ _)
  have hUc : Convex ℝ U := (hp_convex _ _ _).inter (hp_convex _ _ _)
  have hUm : ∀ z : ℂ, z ∈ U ↔ |z.im| < σ * (e * (z.re - s)) := by
    intro z
    simp only [U, hp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hUd : U ⊆ dom S σ := by
    intro z hz
    have h1 := (hUm z).mp hz
    have h3 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h1) hσ.le
    show |z.im| < σ * dS S z.re
    have h4 := hd (e * (z.re - s)) h3.le
    rw [← mul_assoc, hee, one_mul, add_sub_cancel] at h4
    rwa [h4]
  have hUv : ∀ ρ, 0 < ρ → ∀ t, 0 ≤ t → t ≤ σ / 2 * ρ → (((s + e * ρ : ℝ) : ℂ) - t * I) ∈ U := by
    intro ρ hρ t h1 h2
    have h5 : 0 < σ * ρ := by positivity
    rw [hUm]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, sub_re, mul_re, mul_one, mul_zero,
      add_zero, zero_sub, sub_zero, abs_neg, abs_of_nonneg h1, add_sub_cancel_left]
    have h6 : σ * (e * (e * ρ)) = σ * ρ := by rw [← mul_assoc e, hee, one_mul]
    rw [h6]; linarith
  obtain ⟨Φ, hΦ⟩ := exists_primitive hUc hUo ((G.diff_smul hF).mono hUd)
  have c1 := a4 F hF U Φ hΦ fun ρ hρ => hUv ρ hρ.1
  have c2 := vertical_edge G hF hΦ hR0 (hd R hR0.le) (hUv R hR0)
  have hdom : ∀ ρ, 0 < ρ → ((s + e * ρ : ℝ) : ℂ) ∈ dom S σ := fun ρ hρ => by
    have := hUd (hUv ρ hρ 0 le_rfl (by positivity))
    simpa using this
  have hC := G.C_nonneg (hdom R hR0)
  set f : ℝ → E := fun ρ => F ((s + e * ρ : ℝ) : ℂ) • Γ ((s + e * ρ : ℝ) : ℂ) with hf
  have hmaj : ∀ ρ, R < ρ → ‖f ρ‖ ≤ 2 * C * ρ ^ (-1 - a) := by
    intro ρ hρ
    have h3 := G.norm_smul_le hF (hdom ρ (hR0.trans hρ)) (by simp)
    rw [ofReal_re, hd ρ (hR0.trans hρ).le, maj, ite_eq_right (by linarith)] at h3
    linarith
  have hti : IntegrableOn (fun ρ : ℝ => 2 * C * ρ ^ (-1 - a)) (Set.Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hR0).const_mul _
  have i1 : IntegrableOn f (Set.Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).mp
      (integrableOn_near G hF hR0 fun ρ hρ => hd ρ hρ.1)
  have i2 : IntegrableOn f (Set.Ioi R) := by
    refine Integrable.mono' hti ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (G.diff_smul hF).continuousOn.comp (by fun_prop) fun ρ hρ => hdom ρ (hR0.trans hρ)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hmaj)
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 R ∪ Set.Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR0.le).symm
  rw [hun]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    ← intervalIntegral.integral_of_le hR0.le]
  have c3 : ‖∫ ρ in Set.Ioi R, f ρ‖ ≤ 2 * C / a * R ^ (-a) := by
    refine (norm_integral_le_of_norm_le hti
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hmaj))).trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR0,
      show -1 - a + 1 = -a by ring]
    field_simp
  have c4 : σ * R * maj C r a R = σ * C * R ^ (-a) := by
    rw [maj, ite_eq_right (by linarith), show σ * R * (C * R ^ (-1 - a)) =
      σ * C * (R ^ (-1 - a) * R) by ring, ← Real.rpow_add_one hR0.ne']
    ring_nf
  rw [c4] at c2
  have hen : ‖(e : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, he1]
  have c5 : ‖(e : ℂ) • (Φ ((s + e * R : ℝ) : ℂ) - Φ (ray s e σ R))‖ ≤ σ * C * R ^ (-a) := by
    rw [norm_smul, hen, one_mul]; exact c2
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le c1 (norm_add_le_of_le c5 c3)).trans_eq
    (by rw [err, errTail]))
  congr 1; abel

end ImpurityComplexity.Sectorial
