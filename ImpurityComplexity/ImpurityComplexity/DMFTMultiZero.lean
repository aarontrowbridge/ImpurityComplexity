import ImpurityComplexity.DMFTMultiAttach

/-!
# Driven couplings at every temperature

`DB.couple_all`: for every `β ≥ 0` the kernel `λ_α Δ_αα' λ̄_α'` of a driven bath with driven
couplings is the kernel of a driven bath. For `β > 0` this is `DB.couple`; at `β = 0` the clock is
replaced by a register at infinite temperature (`DB.couple_zero`). `DB.couple_lim` extends it to
couplings that are limits almost everywhere of continuous ones, such as piecewise continuous
couplings.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- Almost no label lies on the graph of a measurable function. -/
lemma ae_graph (Cl : Closed) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∀ᵐ y ∂nu2 Cl m, y.2.1 ≠ φ y.1.1 := by
  have hm : MeasurableSet {y : Lab m | y.2.1 = φ y.1.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (hφ.comp (measurable_fst.comp measurable_fst))
  rw [ae_iff]
  have hs : {y : Lab m | ¬y.2.1 ≠ φ y.1.1} = {y : Lab m | y.2.1 = φ y.1.1} := by ext; simp
  rw [hs, Measure.prod_apply hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
  have h := ae_point (Cl := Cl) (m := m) (φ x.1)
  rw [ae_iff] at h
  simp only [Pi.zero_apply]
  convert h using 2
  ext y; simp

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β}

/-- The scaled values of the couplings in the states of the clock. -/
def svals (Λ : CouplingDrive m) (T : ℝ) (N : ℕ) (δ : ℝ) (s : ℕ) (α : Fin m) : ℂ :=
  ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Λ.vals T N δ α s

lemma svals_sq (Λ : CouplingDrive m) (T : ℝ) (N : ℕ) (δ : ℝ) (s : ℕ) :
    ∑ α, ‖svals Λ T N δ s α‖ ^ 2 ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ∀ α : Fin m, ‖svals Λ T N δ s α‖ ^ 2 ≤ (1 / ((m : ℝ) + 1)) ^ 2 := by
    intro α
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [svals, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Λ.vals_le _ _ _ _)
  refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow,
    ← div_eq_mul_inv, div_le_one (by positivity)]
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- The multiplier of the register, normalized. -/
def zmul (Λ : CouplingDrive m) (T : ℝ) (N : ℕ) (δ : ℝ) (y : Lab m) : ℂ :=
  ((((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) * ovl T N δ (frm N (svals Λ T N δ)) (rg N) y

lemma zmul_eq (Λ : CouplingDrive m) {N : ℕ} {δ : ℝ} {y : Lab m}
    (h : st T N δ y.1.1 ≠ st T N δ y.2.1) : zmul Λ T N δ y =
      Λ.vals T N δ y.1.2 (st T N δ y.1.1) * conj (Λ.vals T N δ y.2.2 (st T N δ y.2.1)) := by
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [zmul, ovl, frm_g _ (st_le N δ _) (st_le N δ _) h, svals, svals, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp

lemma norm_zmul_le (Λ : CouplingDrive m) (N : ℕ) (δ : ℝ) (y : Lab m) :
    ‖zmul Λ T N δ y‖ ≤ ((m : ℝ) + 1) ^ 2 := by
  rw [zmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (norm_ovl_le (frm_unit (svals_sq Λ T N δ)) _ _)

lemma measurable_zmul (Λ : CouplingDrive m) (N : ℕ) (δ : ℝ) : Measurable (zmul Λ T N δ) :=
  (measurable_ovl _ _).const_mul _

/-- At points with different physical times the clock is eventually in different states. -/
lemma st_ne_eventually (hT : 0 < T) (hβ : 0 ≤ β) {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1)
    {s s' : ℝ} (h : (kz T β s).re ≠ (kz T β s').re) :
    ∀ᶠ J : ℕ in atTop, st T (J + 1) (δs J) s ≠ st T (J + 1) (δs J) s' := by
  have hz : Tendsto (fun J : ℕ => T / ((J + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hd : 0 < |(kz T β s).re - (kz T β s').re| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr h); linarith
  filter_upwards [hz.eventually (gt_mem_nhds hd)] with J hJ he
  have hp : ∀ t : ℝ, 0 ≤ (kz T β t).re := fun t => by rw [kz_re]; exact le_max_left _ _
  have h1 := st_near hT hβ (Nat.succ_pos J) (hδs J).1 (hδs J).2 s
  have h2 := st_near hT hβ (Nat.succ_pos J) (hδs J).1 (hδs J).2 s'
  simp only [Nat.succ_eq_add_one] at h1 h2
  have hle : |(kz T β s).re - (kz T β s').re| ≤ 2 * (T / ((J + 1 : ℕ) : ℝ)) := by
    rcases h1 with ⟨a1, a2⟩ | ⟨l, -, -, a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨l', -, -, b1, b2⟩
    · rw [abs_le]; constructor <;> linarith [hp s, hp s']
    · omega
    · omega
    · have hl : l = l' := by omega
      subst hl
      rw [abs_le] at a2 b2 ⊢
      constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]
  linarith

/-- **`DB` is stable under driven couplings at `β = 0`.** -/
theorem DB.couple_zero (hb : β = 0) (Λ : CouplingDrive m) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) :
    DB hT hβ (cpl (Λ.along T β) K) := by
  intro δs hδs ε hε
  set ν := nu2 (kel hT hβ) m
  set B : ℝ := ((m : ℝ) + 1) ^ 2
  have hB : 0 < B := by positivity
  let g : ℕ → Lab m → ℂ := fun J => zmul Λ T (J + 1) (δs J)
  have hg1 : ∀ J y, ‖g J y‖ ≤ B := fun J y => norm_zmul_le Λ _ _ y
  have hgm : ∀ J, Measurable (g J) := fun J => measurable_zmul Λ _ _
  have hgi : ∀ J {L : Lab m → ℂ}, Integrable L ν → Integrable (fun y => g J y * L y) ν :=
    fun J L hL => hL.bdd_mul (hgm J).aestronglyMeasurable (Eventually.of_forall (hg1 J))
  have i0 := integrable_cpl (Λ.measurable_along hT hβ) (Λ.along_le T β) hK
  -- almost all pairs of points have different physical times
  have hgood : ∀ᵐ y ∂ν, (kz T β y.1.1).re ≠ (kz T β y.2.1).re := by
    filter_upwards [ae_label (Cl := kel hT hβ) (m := m) (F := ∅),
      ae_graph (kel hT hβ) (φ := fun x => 2 * T - x) (by fun_prop)] with y h1 h2 h3
    obtain ⟨-, -, h4, h5, h6⟩ := h1
    have h5' : 0 ≤ y.1.1 ∧ y.1.1 ≤ 2 * T := ⟨h5.1, by
      have h7 : y.1.1 ≤ 2 * T + β := h5.2
      linarith⟩
    have h6' : 0 ≤ y.2.1 ∧ y.2.1 ≤ 2 * T := ⟨h6.1, by
      have h7 : y.2.1 ≤ 2 * T + β := h6.2
      linarith⟩
    rw [kz_re, kz_re, max_eq_right (le_min h5'.1 (by linarith)),
      max_eq_right (le_min h6'.1 (by linarith))] at h3
    rcases le_total y.1.1 (2 * T - y.1.1) with a | a <;>
      rcases le_total y.2.1 (2 * T - y.2.1) with b | b
    · rw [min_eq_left a, min_eq_left b] at h3; exact h4 h3
    · rw [min_eq_left a, min_eq_right b] at h3; exact h2 (by linarith)
    · rw [min_eq_right a, min_eq_left b] at h3; exact h2 h3.symm
    · rw [min_eq_right a, min_eq_right b] at h3; exact h4 (by linarith)
  have hconv : Tendsto (fun J => knr ν ((fun y => g J y * K y) - cpl (Λ.along T β) K)) atTop
      (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y => B * ‖K y‖ + ‖K y‖)
      (fun J => ((hgi J hK).sub i0).norm.aestronglyMeasurable)
      ((hK.norm.const_mul B).add hK.norm) (fun J => Eventually.of_forall fun y => ?_) ?_
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_cpl_le (Λ.along_le T β) K y))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg1 J y) (norm_nonneg _)
    · filter_upwards [hgood] with y hy
      have t1 := vals_tendsto hT hβ Λ hδs y.1.2 y.1.1
      have t2 := (Complex.continuous_conj.tendsto _).comp (vals_tendsto hT hβ Λ hδs y.2.2 y.2.1)
      have t3 := (((t1.mul t2).mul_const (K y)).sub_const (cpl (Λ.along T β) K y)).norm
      have e : Λ.along T β y.1.2 y.1.1 * conj (Λ.along T β y.2.2 y.2.1) * K y -
          cpl (Λ.along T β) K y = 0 := by rw [cpl, sub_self]
      rw [e, norm_zero] at t3
      refine t3.congr' ?_
      filter_upwards [st_ne_eventually hT hβ hδs hy] with J hJ
      simp only [Pi.sub_apply, g]
      rw [zmul_eq Λ hJ]
      rfl
  filter_upwards [h δs hδs (ε / (2 * B)) (by positivity),
    hconv.eventually (gt_mem_nhds (half_pos hε))] with J hJ hJ2
  obtain ⟨K', hc, hk⟩ := hJ
  obtain ⟨K₁, hc₁, he⟩ := cone_mult (hT := hT) (hβ := hβ) (hN := Nat.succ_pos J)
    (hδ := (hδs J).1) (hδ1 := (hδs J).2)
    (frm_unit (N := J + 1) (svals_sq Λ T (J + 1) (δs J))) (f := rf (J + 1) m) (g := rg (J + 1))
    (frm_f _) hc
  refine ⟨B • K₁, hc₁.smul hB.le, ?_⟩
  have h1 : knr ν (B • K₁ - fun y => g J y * K y) ≤ ε / 2 := by
    have e1 : knr ν (B • K₁ - fun y => g J y * K y) = ∫ y, ‖g J y * (K' - K) y‖ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [he] with y hy
      simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
      rw [← hy, mul_sub, ← mul_assoc]
      rfl
    rw [e1]
    have i1 := hc.integrable.sub hK
    calc ∫ y, ‖g J y * (K' - K) y‖ ∂ν ≤ ∫ y, B * ‖(K' - K) y‖ ∂ν := by
          refine integral_mono (hgi J i1).norm (i1.norm.const_mul B) fun y => ?_
          simp only [norm_mul]
          exact mul_le_mul_of_nonneg_right (hg1 J y) (norm_nonneg _)
      _ = B * knr ν (K' - K) := integral_const_mul _ _
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left hk hB.le
      _ = ε / 2 := by field_simp
  have t := knr_tri (((hc₁.smul hB.le).integrable).sub (hgi J hK)) ((hgi J hK).sub i0)
  linarith

/-- **`DB` is stable under driven couplings** for every `β ≥ 0`. -/
theorem DB.couple_all (Λ : CouplingDrive m) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) :
    DB hT hβ (cpl (Λ.along T β) K) := by
  rcases hβ.eq_or_lt with h0 | h0
  · exact DB.couple_zero h0.symm Λ hK h
  · exact DB.couple h0 Λ hK h

/-- **Limits of driven couplings.** If the couplings `Λ_n` converge almost everywhere on the contour
    to `f`, then `f_α K_αα' f̄_α'` is the kernel of a driven bath whenever `K` is. -/
theorem DB.couple_lim (Λ : ℕ → CouplingDrive m) {f : Fin m → ℝ → ℂ}
    (hf : ∀ᵐ s ∂cm (kel hT hβ), ∀ α, Tendsto (fun n => (Λ n).along T β α s) atTop (𝓝 (f α s)))
    {K : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) :
    Integrable (cpl f K) (nu2 (kel hT hβ) m) ∧ DB hT hβ (cpl f K) := by
  set ν := nu2 (kel hT hβ) m
  have h1 : ∀ᵐ x ∂nu1 (kel hT hβ) m, ∀ α, Tendsto (fun n => (Λ n).along T β α x.1) atTop
      (𝓝 (f α x.1)) := Measure.quasiMeasurePreserving_fst.ae hf
  have h2 : ∀ᵐ y ∂ν, Tendsto (fun n => cpl ((Λ n).along T β) K y) atTop (𝓝 (cpl f K y)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with y a b
    exact ((a y.1.2).mul ((Complex.continuous_conj.tendsto _).comp (b y.2.2))).mul_const (K y)
  have i1 := fun n => integrable_cpl ((Λ n).measurable_along hT hβ) ((Λ n).along_le T β) hK
  have hm : AEStronglyMeasurable (cpl f K) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (i1 n).aestronglyMeasurable) h2
  have hb : ∀ᵐ y ∂ν, ‖cpl f K y‖ ≤ ‖K y‖ := by
    filter_upwards [h2] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun n => norm_cpl_le ((Λ n).along_le T β) K y)
  have hi : Integrable (cpl f K) ν := Integrable.mono hK hm hb
  refine ⟨hi, DB.limit hi fun e he => ?_⟩
  have hconv : Tendsto (fun n => knr ν (cpl ((Λ n).along T β) K - cpl f K)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖K y‖ + ‖K y‖)
      (fun n => ((i1 n).sub hi).norm.aestronglyMeasurable) (hK.norm.add hK.norm) (fun n => ?_) ?_
    · filter_upwards [hb] with y hy
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_cpl_le ((Λ n).along_le T β) K y) hy)
    · filter_upwards [h2] with y hy
      have t := (hy.sub_const (cpl f K y)).norm
      rw [sub_self, norm_zero] at t
      exact t
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds he)).exists
  exact ⟨_, i1 n, DB.couple_all (Λ n) hK h, hn.le⟩

lemma DB.zero : DB hT hβ (0 : Lab m → ℂ) := StatK.zero.db

lemma DB.add {K K' : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m))
    (hK' : Integrable K' (nu2 (kel hT hβ) m)) (h : DB hT hβ K) (h' : DB hT hβ K') :
    DB hT hβ (K + K') := by
  intro δs hδs e he
  filter_upwards [h δs hδs (e / 2) (half_pos he), h' δs hδs (e / 2) (half_pos he)] with J a b
  obtain ⟨A, a1, a2⟩ := a
  obtain ⟨B, b1, b2⟩ := b
  refine ⟨A + B, a1.sum b1, ?_⟩
  have : A + B - (K + K') = (A - K) + (B - K') := by abel
  rw [this]
  exact (knr_add_le (a1.integrable.sub hK) (b1.integrable.sub hK')).trans (by linarith)

/-- Finite sums of kernels of driven baths. -/
lemma DB.sum {ι : Type*} (s : Finset ι) {K : ι → Lab m → ℂ}
    (h : ∀ i, Integrable (K i) (nu2 (kel hT hβ) m) ∧ DB hT hβ (K i)) :
    Integrable (∑ i ∈ s, K i) (nu2 (kel hT hβ) m) ∧ DB hT hβ (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simpa using DB.zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1, DB.add (h i).1 ih.1 (h i).2 ih.2⟩

end

end ImpurityComplexity.Hyb
