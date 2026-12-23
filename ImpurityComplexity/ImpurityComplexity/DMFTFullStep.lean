import ImpurityComplexity.DMFTFullSecond

/-!
# One more copy, integrated over the contour

`couple_step`: coupling `S` to a system `A` without anomalous correlators, with strength `g`,
changes every correlator of `S` by `(g / 2m)² ∫ K_A(y) ⟨X a†a(y)⟩ dy` up to `O(g³)`, after division
by the partition function of `A`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator

open private heat_kron_sum from ImpurityComplexity.DMFTUnconditional

variable {Cl : Closed} {m : ℕ}

/-- An integral over labels as an iterated integral over the parameters. -/
lemma integral_lab {f : Lab m → ℂ} (hf : Measurable f) {c : ℝ} (hc : ∀ y, ‖f y‖ ≤ c) :
    ∫ y, f y ∂nu2 Cl m =
      ∫ τ, ∫ τ', ∑ α, ∑ α', f ((τ, α), (τ', α')) ∂cm Cl ∂cm Cl := by
  have hi : ∀ {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {g : T → ℂ}
      {c : ℝ}, Measurable g → (∀ y, ‖g y‖ ≤ c) → Integrable g μ := fun {T} _ {μ} _ {g c} hg h =>
    Integrable.mono' (integrable_const c) hg.aestronglyMeasurable (Filter.Eventually.of_forall h)
  -- the inner integral
  have h1 : ∀ x : ℝ × Fin m, ∫ x', f (x, x') ∂nu1 Cl m = ∫ τ', ∑ α', f (x, (τ', α')) ∂cm Cl := by
    intro x
    have hs : Measurable fun x' : ℝ × Fin m => f (x, x') := hf.comp measurable_prodMk_left
    rw [integral_prod _ (hi hs fun y => hc (x, y))]
    simp only [integral_count]
  have hm2 : Measurable fun p : (ℝ × Fin m) × ℝ => ∑ α', f (p.1, (p.2, α')) :=
    Finset.measurable_sum _ fun α' _ =>
      hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hb2 : ∀ p : (ℝ × Fin m) × ℝ, ‖∑ α', f (p.1, (p.2, α'))‖ ≤ m * c := fun p => by
    refine (norm_sum_le_of_le _ fun α' _ => hc _).trans ?_
    simp
  have hm3 : Measurable fun x : ℝ × Fin m => ∫ τ', ∑ α', f (x, (τ', α')) ∂cm Cl :=
    hm2.stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_prod _ (hi hf hc)]
  simp only [h1]
  rw [integral_prod _ (hi hm3 fun x => norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun τ' => hb2 (x, τ')))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [integral_count]
  rw [← integral_finsetSum]
  exact fun α _ => hi (hm2.comp (measurable_const.prodMk measurable_id)) fun τ' => hb2 ((τ, α), τ')

namespace Sys

variable {k : Kicks Cl} (S A : Sys k m)

lemma cor_norm {L : List (Ins S.N)} (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1) : ‖S.cor L‖ ≤ S.Z :=
  S.norm_ctr fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (S.E_ok x hx).1
    · exact hL x hx

lemma measurable_cor_blk (X : List (Ins S.N)) :
    Measurable fun y : Lab m => S.cor (X ++ S.blk y) := by
  have h := measurable_gblk1 Cl.toContour S.H (S.E ++ X) (fun α => (S.a α)ᴴ) S.a
  refine (congrArg Measurable (funext fun y => ?_)).mp h
  rw [cor, ← List.append_assoc]
  rfl

/-- `ż(σ) ż(σ')` times the product of the correlators. -/
def wF (X : List (Ins S.N)) (y : Lab m) : ℂ := Cl.dz y.1.1 * Cl.dz y.2.1 * F2s S A X y

lemma measurable_wF (X : List (Ins S.N)) : Measurable (wF S A X) := by
  have h1 : Measurable fun y : Lab m => Cl.dz y.1.1 :=
    Cl.dz_meas.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun y : Lab m => Cl.dz y.2.1 :=
    Cl.dz_meas.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable (F2s S A X) :=
    (measurable_cor_blk S X).mul (measurable_gblk1 Cl.toContour A.H A.E A.a fun α => (A.a α)ᴴ)
  exact (h1.mul h2).mul h3

lemma norm_wF {X : List (Ins S.N)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) (y : Lab m) :
    ‖wF S A X y‖ ≤ Cl.M * Cl.M * (S.Z * A.Z) := by
  have h1 : ‖S.cor (X ++ S.blk y)‖ ≤ S.Z := S.cor_norm fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hX x hx
    · exact S.blk_norm y x hx
  have h2 : ‖A.cor (gblk A.a (fun α => (A.a α)ᴴ) y)‖ ≤ A.Z := A.cor_norm fun x hx => by
    simp only [gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact A.a_norm _
    · exact A.norm_aH _
  rw [wF, F2s, norm_mul, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (Cl.dz_le _) (Cl.dz_le _) (norm_nonneg _) (M_nonneg Cl))
    (mul_le_mul h1 h2 (norm_nonneg _) S.Z_pos.le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (M_nonneg Cl) (M_nonneg Cl))

lemma ae_new (X : List (Ins S.N)) : ∀ᵐ τ ∂cm Cl, (∀ x ∈ S.E ++ X, x.t ≠ τ) ∧
    ∀ᵐ τ' ∂cm Cl, (∀ x ∈ S.E ++ X, x.t ≠ τ') ∧ τ ≠ τ' := by
  have h1 : ∀ᵐ τ ∂cm Cl, ∀ x ∈ S.E ++ X, x.t ≠ τ := ae_restrict_of_ae (ae_not_time _)
  filter_upwards [h1] with τ hτ
  refine ⟨hτ, ?_⟩
  have h2 : ∀ᵐ τ' ∂cm Cl, τ ≠ τ' := by
    rw [cm]
    exact ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [h1, h2] with τ' a b
  exact ⟨a, b⟩

/-- **The second derivative in the coupling at zero coupling.** -/
lemma ddctr_eq (hA : NoAnom A) {X : List (Ins S.N)} (hX : ∀ x ∈ X, Graded S.P x)
    (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hd : Dis (S.E ++ X)) :
    ddctr Cl (cH S A) (cB S A) (cE S A ++ X.map (up S A)) =
      2 * (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 * (A.Z * ∫ y, A.K y * S.cor (X ++ S.blk y) ∂nu2 Cl m) := by
  set c := (((2 * m : ℝ)⁻¹ : ℝ) : ℂ)
  have hH : Hl (cH S A) (cB S A) 0 = cH S A := by simp [Hl]
  have hswap : ∫ y, wF S A X y.swap ∂nu2 Cl m = ∫ y, wF S A X y ∂nu2 Cl m :=
    integral_prod_swap (wF S A X)
  have hm := measurable_wF S A X
  have hb := norm_wF S A hX1
  have hi : Integrable (wF S A X) (nu2 Cl m) := Integrable.mono' (integrable_const _)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hi' : Integrable (fun y => wF S A X y.swap) (nu2 Cl m) := Integrable.mono'
    (integrable_const _)
    (hm.comp measurable_swap).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hb _)
  have hsum : ∫ y, (wF S A X y + wF S A X y.swap) ∂nu2 Cl m = 2 * ∫ y, wF S A X y ∂nu2 Cl m := by
    rw [integral_add hi hi', hswap]; ring
  have hlab := integral_lab (Cl := Cl) (hm.add (hm.comp measurable_swap)) (fun y =>
    (norm_add_le _ _).trans (add_le_add (hb y) (hb y.swap)))
  have hdd : ddctr Cl (cH S A) (cB S A) (cE S A ++ X.map (up S A)) =
      -(c ^ 2 * ∫ y, (wF S A X y + wF S A X y.swap) ∂nu2 Cl m) := by
    change _ = -(c ^ 2 * ∫ y, (wF S A X + wF S A X ∘ Prod.swap) y ∂nu2 Cl m)
    rw [hlab, ddctr, intervalIntegral.integral_of_le Cl.hab.le, ← integral_const_mul, ← neg_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_new S X] with τ ⟨h1, h2⟩
    rw [dctr, hH, intervalIntegral.integral_of_le Cl.hab.le]
    have he : ∫ τ' in Set.Ioc Cl.a Cl.b, Cl.dz τ' * ctr Cl.toContour (cH S A)
        (cE S A ++ X.map (up S A) ++ [⟨τ, cB S A, false⟩] ++ [⟨τ', cB S A, false⟩]) =
        ∫ τ' in Set.Ioc Cl.a Cl.b, c ^ 2 * (Cl.dz τ' * ∑ α, ∑ α',
          (F2s S A X ((τ, α), (τ', α')) + F2s S A X ((τ', α'), (τ, α)))) := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with τ' ⟨h3, h4⟩
      have h := ctr_cH_BB S A hA hX hd (⟨h1, h3, h4⟩ : New S X τ τ')
      rw [gBB] at h
      rw [h]; ring
    have he2 : ∫ τ', ∑ α, ∑ α', (wF S A X + wF S A X ∘ Prod.swap) ((τ, α), (τ', α')) ∂cm Cl =
        Cl.dz τ * ∫ τ' in Set.Ioc Cl.a Cl.b, (Cl.dz τ' * ∑ α, ∑ α',
          (F2s S A X ((τ, α), (τ', α')) + F2s S A X ((τ', α'), (τ, α)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ' => ?_)
      simp only [Finset.mul_sum, Pi.add_apply, Function.comp_apply, Prod.swap_prod_mk, wF]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
      ring
    rw [he, integral_const_mul, he2]
    linear_combination (Cl.dz τ * c ^ 2 * ∫ τ' in Set.Ioc Cl.a Cl.b, (Cl.dz τ' * ∑ α, ∑ α',
          (F2s S A X ((τ, α), (τ', α')) + F2s S A X ((τ', α'), (τ, α))))) * I_sq
  have hK : (A.Z : ℂ) * ∫ y, A.K y * S.cor (X ++ S.blk y) ∂nu2 Cl m =
      -∫ y, wF S A X y ∂nu2 Cl m := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hZ : (A.Z : ℂ) ≠ 0 := by exact_mod_cast A.Z_pos.ne'
    simp only [K, wF, F2s]
    field_simp
  rw [hdd, hsum, hK]
  ring

lemma zf_couple : zf Cl (cH S A) (cB S A) 0 = S.Z * A.Z := by
  have h := ctr_cH_zero S A [] (by simpa using S.E_dis)
  have h2 := (couple S A 0).ctr_E
  rw [couple_E] at h2
  have hH : (couple S A 0).H = cH S A := by simp [couple, Hl]
  have h3 : ctr Cl.toContour (cH S A) (cE S A) = ((couple S A 0).Z : ℂ) := by
    rw [← h2]; congr 1; exact hH.symm
  simp only [List.map_nil, List.append_nil] at h
  have h4 : S.cor [] = S.Z := by rw [cor, List.append_nil]; exact S.ctr_E
  rw [h3, h4, ← Complex.ofReal_mul] at h
  have h5 : (couple S A 0).Z = A.Z * S.Z := by exact_mod_cast h
  rw [mul_comm, ← h5]
  rfl

/-- **Coupling to one more copy.** For insertions `X` of graded contractions at distinct points of
    the contour, away from the kicks, the correlator of the system coupled to `A` with strength `g`,
    divided by the partition function of `A`, is
    `⟨X⟩ + (g/2m)² ∫ K_A(y) ⟨X a†a(y)⟩ dy + O(g³)`. -/
theorem couple_step (hA : NoAnom A) {X : List (Ins S.N)} (hX : ∀ x ∈ X, Graded S.P x)
    (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hXt : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) (hd : Dis (S.E ++ X))
    {g : ℝ} (hg : 0 ≤ g) :
    ‖(couple S A g).cor (X.map (up S A)) / A.Z - S.cor X -
        ((g * (2 * m : ℝ)⁻¹) ^ 2 : ℝ) * ∫ y, A.K y * S.cor (X ++ S.blk y) ∂nu2 Cl m‖ ≤
      len Cl ^ 3 * Real.exp (len Cl * g) * g ^ 3 * S.Z := by
  have hZ := A.Z_pos
  have hZ' : (A.Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hok : Ok Cl (cE S A ++ X.map (up S A)) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [← couple_E S A 0] at hx; exact (couple S A 0).E_ok x hx
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ⟨(norm_kron_one _).trans (hX1 w hw), hXt w hw⟩
  have h := ctr_taylor (cH_herm S A) (cB_herm S A) (norm_cB S A) hok hg
  have hH : Hl (cH S A) (cB S A) 0 = cH S A := by simp [Hl]
  have h1 : dctr Cl (cH S A) (cB S A) 0 (cE S A ++ X.map (up S A)) = 0 := by
    rw [dctr, hH, intervalIntegral.integral_of_le Cl.hab.le, integral_eq_zero_of_ae, mul_zero]
    filter_upwards [ae_new S X] with τ hτ
    rw [ctr_cH_one S A X hd hτ.1, mul_zero]
    rfl
  have hcor : (couple S A g).cor (X.map (up S A)) =
      ctr Cl.toContour (Hl (cH S A) (cB S A) g) (cE S A ++ X.map (up S A)) := by
    rw [cor, couple_E]; rfl
  rw [h1, mul_zero, sub_zero, hH, ctr_cH_zero S A X hd, ddctr_eq S A hA hX hX1 hd, zf_couple,
    ← hcor] at h
  have he : (couple S A g).cor (X.map (up S A)) / A.Z - S.cor X -
        ((g * (2 * m : ℝ)⁻¹) ^ 2 : ℝ) * ∫ y, A.K y * S.cor (X ++ S.blk y) ∂nu2 Cl m =
      ((couple S A g).cor (X.map (up S A)) - A.Z * S.cor X - (g : ℂ) ^ 2 / 2 *
        (2 * (((2 * m : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 *
          (A.Z * ∫ y, A.K y * S.cor (X ++ S.blk y) ∂nu2 Cl m))) / A.Z := by
    rw [sub_div, sub_div]
    push_cast
    field_simp
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
  exact h.trans_eq (by ring)

end Sys

end

end ImpurityComplexity.Hyb
