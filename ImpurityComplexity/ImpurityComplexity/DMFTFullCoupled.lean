import ImpurityComplexity.DMFTFullCouple

/-!
# Theorem 6 with a drive of the impurity and of the couplings

A `CouplingDrive` gives the couplings `λ_α(x)` on the real branches, continuous in the physical time
with `|λ_α| ≤ 1`, and their values on the imaginary leg, such as `1`; they may jump at time `0`.
`DB.couple`: for `β > 0` the kernel `λ_α Δ_αα' λ̄_α'` of a driven bath is again the kernel of a
driven bath. `stability_coupled` is the contour stability lemma for impurities driven as in the
paper, and `dmft_coupled_iterations`, `dmft_coupled_fixed`, `dmft_coupled_converges` are the two
parts of the DMFT theorem for the self-consistency map `Δ ↦ t² G[λ Δ λ̄]`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ}

/-- **Driven couplings** `λ_α(x)` on the real branches, and their values on the imaginary leg. -/
structure CouplingDrive (m : ℕ) where
  l : Fin m → ℝ → ℂ
  l0 : Fin m → ℂ
  cont : ∀ α, Continuous (l α)
  le : ∀ α x, ‖l α x‖ ≤ 1
  le0 : ∀ α, ‖l0 α‖ ≤ 1

/-- Constant couplings `λ = 1`. -/
def CouplingDrive.one (m : ℕ) : CouplingDrive m := ⟨fun _ _ => 1, fun _ => 1,
  fun _ => continuous_const, fun _ _ => by simp, fun _ => by simp⟩

namespace CouplingDrive

variable (Λ : CouplingDrive m)

/-- The couplings along the contour: `λ_α(Re z)` on the real branches. -/
def along (T β : ℝ) (α : Fin m) (s : ℝ) : ℂ :=
  if 0 < s ∧ s < 2 * T then Λ.l α (kz T β s).re else Λ.l0 α

lemma along_le (T β : ℝ) (α : Fin m) (s : ℝ) : ‖Λ.along T β α s‖ ≤ 1 := by
  unfold along; split_ifs; exacts [Λ.le _ _, Λ.le0 _]

lemma measurable_along (hT : 0 < T) (hβ : 0 ≤ β) (α : Fin m) : Measurable (Λ.along T β α) :=
  Measurable.ite (p := fun s => 0 < s ∧ s < 2 * T) measurableSet_Ioo
    ((Λ.cont α).measurable.comp (Complex.continuous_re.comp (kel hT hβ).cont).measurable)
    measurable_const

/-- The values in the states of the clock. -/
def vals (T : ℝ) (N : ℕ) (δ : ℝ) (α : Fin m) : ℕ → ℂ
  | 0 => Λ.l0 α
  | j + 1 => Λ.l α (xg T N δ j)

lemma vals_le (N : ℕ) (δ : ℝ) (α : Fin m) : ∀ j, ‖Λ.vals T N δ α j‖ ≤ 1
  | 0 => Λ.le0 α
  | _ + 1 => Λ.le α _

end CouplingDrive

/-- The state of the clock is `0` near time `0` and otherwise belongs to a slightly earlier time. -/
lemma st_near (hT : 0 < T) (hβ : 0 ≤ β) {N : ℕ} {δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (t : ℝ) : (st T N δ t = 0 ∧ (kz T β t).re ≤ T / N) ∨ ∃ l, 0 < t ∧ t < 2 * T ∧
      st T N δ t = l + 1 ∧ |xg T N δ l - (kz T β t).re| ≤ T / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hTN : 0 < T / N := div_pos hT hN'
  have hX : (kz T β t).re = max 0 (min t (2 * T - t)) := kz_re T β t
  obtain ⟨s, -, -, h2, h3, -, -⟩ := acc_clock hT hβ hN hδ hδ1 0 t N 0 (by omega)
  have hst : st T N δ t = s := st_eq (by omega) fun j hj => h3 j (by omega) (by omega)
  rcases Nat.eq_zero_or_pos s with hs | hs
  · left
    refine ⟨by rw [hst, hs], ?_⟩
    have hA : ¬ Drive.Act T N δ t 0 := fun h => by
      have := (h3 0 (by omega) (by omega)).mp h
      omega
    have h0 : xg T N δ 0 ≤ T / N := by
      unfold xg
      rw [Nat.cast_zero, zero_add]
      gcongr
      nlinarith
    rw [hX]
    refine max_le hTN.le ?_
    by_contra hc
    rw [not_le, lt_min_iff] at hc
    exact hA ⟨h0.trans_lt hc.1, by linarith [hc.2]⟩
  · right
    obtain ⟨l, rfl⟩ : ∃ l, s = l + 1 := ⟨s - 1, by omega⟩
    have hA : Drive.Act T N δ t l := (h3 l (by omega) (by omega)).mpr (by omega)
    have hl0 := xg_pos hT hN hδ (T := T) l
    have hXl : (kz T β t).re = min t (2 * T - t) := by
      rw [hX]
      exact max_eq_right (le_min (by linarith [hA.1]) (by linarith [hA.2]))
    have hlt : xg T N δ l < (kz T β t).re := by
      rw [hXl]; exact lt_min hA.1 (by linarith [hA.2])
    have hle : (kz T β t).re ≤ xg T N δ l + T / N := by
      by_cases hl : l + 1 < N
      · have h6 : ¬ Drive.Act T N δ t (l + 1) := fun h => by
          have := (h3 (l + 1) (by omega) (by omega)).mp h
          omega
        rw [← xg_succ hN, hXl]
        by_contra hc
        rw [not_le, lt_min_iff] at hc
        exact h6 ⟨hc.1, by linarith [hc.2]⟩
      · have h7 : (kz T β t).re ≤ T := by
          rw [hXl]
          rcases le_total t T with h | h
          · exact (min_le_left _ _).trans h
          · exact (min_le_right _ _).trans (by linarith)
        have h8 : T ≤ xg T N δ l + T / N := by
          rw [← xg_succ hN]
          unfold xg
          rw [le_div_iff₀ hN']
          have : (N : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ l + 1)
          nlinarith
        exact h7.trans h8
    refine ⟨l, by linarith [hA.1], by linarith [hA.2], hst, ?_⟩
    rw [abs_le]; constructor <;> linarith

/-- The piecewise constant couplings converge to the driven ones. -/
lemma vals_tendsto (hT : 0 < T) (hβ : 0 ≤ β) (Λ : CouplingDrive m) {δs : ℕ → ℝ}
    (hδs : ∀ J, 0 < δs J ∧ δs J < 1) (α : Fin m) (t : ℝ) :
    Tendsto (fun J : ℕ => Λ.vals T (J + 1) (δs J) α (st T (J + 1) (δs J) t)) atTop
      (𝓝 (Λ.along T β α t)) := by
  have hz : Tendsto (fun J : ℕ => T / ((J + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hn := fun J : ℕ => st_near hT hβ (Nat.succ_pos J) (hδs J).1 (hδs J).2 t
  by_cases ht : 0 < t ∧ t < 2 * T
  · have hX : 0 < (kz T β t).re := by
      rw [kz_re]; exact lt_max_of_lt_right (lt_min ht.1 (by linarith [ht.2]))
    rw [CouplingDrive.along, ite_eq_left ht]
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨d, hd, hdc⟩ := Metric.continuousAt_iff.mp (Λ.cont α).continuousAt e he
    filter_upwards [hz.eventually (gt_mem_nhds (lt_min hX hd))] with J hJ
    rcases hn J with ⟨-, h2⟩ | ⟨l, -, -, h3, h4⟩
    · exact absurd (h2.trans_lt (hJ.trans_le (min_le_left _ _))) (lt_irrefl _)
    · rw [h3]
      refine hdc ?_
      rw [Real.dist_eq]
      exact h4.trans_lt (hJ.trans_le (min_le_right _ _))
  · rw [CouplingDrive.along, ite_eq_right ht]
    refine tendsto_const_nhds.congr fun J => ?_
    rcases hn J with ⟨h1, -⟩ | ⟨l, h1, h2, -, -⟩
    · rw [h1]; rfl
    · exact absurd ⟨h1, h2⟩ ht

/-- **`DB` is stable under driven couplings.** For `β > 0`, if `K` is the kernel of a driven bath,
    so is `λ_α(z) K_αα'(z, z') λ̄_α'(z')`. -/
theorem DB.couple (hβ0 : 0 < β) (Λ : CouplingDrive m) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) :
    DB hT hβ (cpl (Λ.along T β) K) := by
  intro δs hδs ε hε
  set ν := nu2 (kel hT hβ) m
  set f : ℕ → Fin m → ℝ → ℂ := fun J α s =>
    Λ.vals T (J + 1) (δs J) α (st T (J + 1) (δs J) s)
  have hf1 : ∀ J α s, ‖f J α s‖ ≤ 1 := fun J α s => Λ.vals_le _ _ _ _
  have hfm : ∀ J α, Measurable (f J α) := fun J α =>
    (measurable_from_nat (f := Λ.vals T (J + 1) (δs J) α)).comp measurable_st
  have hgm := Λ.measurable_along hT hβ
  have hg1 := Λ.along_le T β
  have i0 := integrable_cpl hgm hg1 hK
  have hconv : Tendsto (fun J => knr ν (cpl (f J) K - cpl (Λ.along T β) K)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖K y‖ + ‖K y‖)
      (fun J => ((integrable_cpl (hfm J) (hf1 J) hK).sub i0).norm.aestronglyMeasurable)
      (hK.norm.add hK.norm) (fun J => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_cpl_le (hf1 J) K y) (norm_cpl_le hg1 K y))
    · have t1 := vals_tendsto hT hβ Λ hδs y.1.2 y.1.1
      have t2 := (Complex.continuous_conj.tendsto _).comp (vals_tendsto hT hβ Λ hδs y.2.2 y.2.1)
      have t3 := (((t1.mul t2).mul_const (K y)).sub_const (cpl (Λ.along T β) K y)).norm
      have e : Λ.along T β y.1.2 y.1.1 * conj (Λ.along T β y.2.2 y.2.1) * K y -
          cpl (Λ.along T β) K y = 0 := by rw [cpl, sub_self]
      rw [e, norm_zero] at t3
      exact t3
  filter_upwards [h δs hδs (ε / 3) (by linarith),
    hconv.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))] with J hJ hJ2
  obtain ⟨K', hc, hk⟩ := hJ
  obtain ⟨K'', hc'', hk''⟩ := clock_cone (hT := hT) (hβ := hβ) (hN := Nat.succ_pos J)
    (hδ := (hδs J).1) (hδ1 := (hδs J).2) hβ0 (μ := Λ.vals T (J + 1) (δs J))
    (fun α j => Λ.vals_le _ _ α j) hc (ε / 3) (by linarith)
  have i1 := integrable_cpl (hfm J) (hf1 J) hc.integrable
  have i2 := integrable_cpl (hfm J) (hf1 J) hK
  have h2 : knr ν (cpl (f J) K' - cpl (f J) K) ≤ ε / 3 := by
    rw [← cpl_sub]
    exact (knr_cpl_le (hf1 J) (hc.integrable.sub hK)).trans hk
  have h3 : knr ν (K'' - cpl (f J) K') ≤ ε / 3 := hk''
  refine ⟨K'', hc'', ?_⟩
  have t1 := knr_tri (hc''.integrable.sub i1) (i1.sub i0)
  have t2 := knr_tri (i1.sub i2) (i2.sub i0)
  linarith

lemma measurable_level_term (ω : ℝ) (c : Fin m → Fin m → ℂ) : Measurable fun y : Lab m =>
    c y.1.2 y.2.2 * level (kel hT hβ) (y.1.1, y.2.1) ω := by
  have h1 : Measurable fun q : ℝ × ℝ => (q, ω) := measurable_id.prodMk measurable_const
  have h2 := (measurable_level (kel hT hβ)).comp h1
  simp only [Function.comp_def] at h2
  exact measurable_of_channels fun c' => h2.const_mul (c c'.1 c'.2)

/-- The kernel of a discrete bath with levels `ω_p` and amplitudes `V_αp`. -/
def mbath (hT : 0 < T) (hβ : 0 ≤ β) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) (y : Lab m) :
    ℂ := -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) *
      ∑ p, V y.1.2 p * conj (V y.2.2 p) * level (kel hT hβ) (y.1.1, y.2.1) (ω p)

lemma integrable_mbath {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    Integrable (mbath hT hβ ω V) (nu2 (kel hT hβ) m) := by
  have hs : Measurable fun y : Lab m =>
      ∑ p, V y.1.2 p * conj (V y.2.2 p) * level (kel hT hβ) (y.1.1, y.2.1) (ω p) :=
    Finset.measurable_sum _ fun p _ =>
      measurable_level_term (ω p) fun α α' => V α p * conj (V α' p)
  have hm : Measurable (mbath hT hβ ω V) := Sys.measurable_dzdz.mul hs
  refine Integrable.mono' (integrable_const ((kel hT hβ).M * (kel hT hβ).M *
    ∑ p, (∑ α, ‖V α p‖) * (∑ α, ‖V α p‖) * 1)) hm.aestronglyMeasurable
    (Eventually.of_forall fun y => norm_weight_le y _ (norm_sum_le_of_le _ fun p _ => ?_))
  have h1 : ∀ α, ‖V α p‖ ≤ ∑ α, ‖V α p‖ := fun α =>
    Finset.single_le_sum (f := fun α => ‖V α p‖) (fun α _ => norm_nonneg _) (Finset.mem_univ α)
  have h0 : 0 ≤ ∑ α, ‖V α p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_mul (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) h0) (norm_level_le _ _ _)
    (norm_nonneg _) (mul_nonneg h0 h0)

/-- **Contour stability for an impurity driven as in the paper**: a time-dependent impurity
    Hamiltonian and time-dependent couplings `λ_α`, several channels, any number of insertions. The
    exact kernel is `λ_α Δ_αα' λ̄_α'` for the hybridization function `Δ` of a bath with finitely
    many levels `ω_p` and amplitudes `V_αp`, weighted by `-ż ż'`. For every integrable kernel `K'`
    within `1/4` of it the correlators differ by at most `4 ‖K' - K‖₁`. By `DB.limit` the same holds
    for limits of such baths. -/
theorem stability_coupled (hβ0 : 0 < β) {S : Imp hT hβ m} (D : Drive S) (hs : S.Nil)
    (Λ : CouplingDrive m) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) {K K' : Lab m → ℂ}
    (hKd : K = cpl (Λ.along T β) (mbath hT hβ ω V))
    (hK' : Integrable K' (nu2 (kel hT hβ) m))
    (hε : knr (nu2 (kel hT hβ) m) (K' - K) ≤ 1 / 4) {X : List (Ins S.N)} (hX : Adw S X) :
    D.Phi K' [] ≠ 0 ∧ ‖D.Phi K X / D.Phi K []‖ ≤ 1 ∧
      ‖D.Phi K' X / D.Phi K' [] - D.Phi K X / D.Phi K []‖ ≤
        4 * knr (nu2 (kel hT hβ) m) (K' - K) := by
  have hi := integrable_mbath (hT := hT) (hβ := hβ) ω V
  have hdb : DB hT hβ K := by
    rw [hKd]; exact DB.couple hβ0 Λ hi (DB.matrix_bath ω V)
  have hKint : Integrable K (nu2 (kel hT hβ) m) := by
    rw [hKd]; exact integrable_cpl (Λ.measurable_along hT hβ) (Λ.along_le T β) hi
  exact stability_driven D hs hKint hK' hdb hε hX

/-! ### The self-consistency map with driven couplings -/

namespace Drive

variable {S : Imp hT hβ m} (D : Drive S)

/-- **The functional of the driven impurity with driven couplings**, `Δ ↦ G[λ Δ λ̄]`, for `m`
    spin-orbitals with equal baths. Since `|λ_α| ≤ 1` the constant is `c = m`. -/
def cplFun (hs : S.Nil) (α₀ : Fin m) (Λ : CouplingDrive m) : ImpFun (kel hT hβ) where
  c := m
  c_pos := by exact_mod_cast Fin.pos α₀
  num K q := D.Phi (cpl (Λ.along T β) (labK K)) (gi S α₀ q)
  den K := D.Phi (cpl (Λ.along T β) (labK K)) []
  Z₀ := S.Z
  Z₀_pos := S.Z_pos
  den_zero := by
    have h : cpl (Λ.along T β) (labK (m := m) (0 : ℝ × ℝ → ℂ)) = 0 := by
      funext y; simp [cpl, labK]
    rw [h, Phi, phyb_zero, D.cor_nil]
  num_zero q := by
    have h : cpl (Λ.along T β) (labK (m := m) (0 : ℝ × ℝ → ℂ)) = 0 := by
      funext y; simp [cpl, labK]
    rw [h, Phi, phyb_zero]
    exact D.norm_cor (gi_adw α₀ q).norm
  num_meas K hm hK := D.measurable_num hs α₀
    (measurable_cpl (Λ.measurable_along hT hβ) (measurable_labK hm))
    (integrable_cpl (Λ.measurable_along hT hβ) (Λ.along_le T β) (integrable_labK hK))
  num_congr K K' h := funext fun q => phyb_congr (by
    filter_upwards [labK_congr (m := m) h] with y hy
    simp only [cpl, hy]) _
  den_congr K K' h := phyb_congr (by
    filter_upwards [labK_congr (m := m) h] with y hy
    simp only [cpl, hy]) _
  num_lip K K' hK hK' q := by
    have i1 := integrable_labK (m := m) hK
    have i2 := integrable_labK (m := m) hK'
    have hf := Λ.measurable_along hT hβ
    have hf1 := Λ.along_le T β
    have h := norm_phyb_sub_le (D.base hs) (gi_adw α₀ q).norm (integrable_cpl hf hf1 i1)
      (integrable_cpl hf hf1 i2)
    refine h.trans ?_
    have n1 := knr_cpl_le hf1 i1
    have n2 := knr_cpl_le hf1 (i2.sub i1)
    rw [knr_labK hK] at n1
    rw [cpl_sub, ← labK_sub, knr_labK (hK'.sub hK)] at n2
    have p1 := Real.add_one_le_exp (knr (nu2 (kel hT hβ) m)
      (cpl (Λ.along T β) (labK K') - cpl (Λ.along T β) (labK K)))
    have p2 := knr_nonneg (ν := nu2 (kel hT hβ) m)
      (cpl (Λ.along T β) (labK K') - cpl (Λ.along T β) (labK K))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr n1) S.Z_pos.le)
      (by linarith [Real.exp_le_exp.mpr n2]) (by linarith)
      (mul_nonneg S.Z_pos.le (Real.exp_pos _).le)
  den_lip K K' hK hK' := by
    have i1 := integrable_labK (m := m) hK
    have i2 := integrable_labK (m := m) hK'
    have hf := Λ.measurable_along hT hβ
    have hf1 := Λ.along_le T β
    have h := norm_phyb_sub_le (D.base hs) (X := []) (by simp) (integrable_cpl hf hf1 i1)
      (integrable_cpl hf hf1 i2)
    refine h.trans ?_
    have n1 := knr_cpl_le hf1 i1
    have n2 := knr_cpl_le hf1 (i2.sub i1)
    rw [knr_labK hK] at n1
    rw [cpl_sub, ← labK_sub, knr_labK (hK'.sub hK)] at n2
    have p1 := Real.add_one_le_exp (knr (nu2 (kel hT hβ) m)
      (cpl (Λ.along T β) (labK K') - cpl (Λ.along T β) (labK K)))
    have p2 := knr_nonneg (ν := nu2 (kel hT hβ) m)
      (cpl (Λ.along T β) (labK K') - cpl (Λ.along T β) (labK K))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr n1) S.Z_pos.le)
      (by linarith [Real.exp_le_exp.mpr n2]) (by linarith)
      (mul_nonneg S.Z_pos.le (Real.exp_pos _).le)

variable (Λ : CouplingDrive m)

lemma cpl_dominated (hβ0 : 0 < β) (hs : S.Nil) (α₀ : Fin m) {Δ : L1C (kel hT hβ)}
    (h : Δ ∈ baths hT hβ m) : (D.cplFun hs α₀ Λ).Dominated (ker (kel hT hβ) Δ) := by
  have hf := Λ.measurable_along hT hβ
  have hf1 := Λ.along_le T β
  have hK := integrable_kerL (kel hT hβ) Δ
  have hKl := integrable_labK (m := m) hK
  have hKc := integrable_cpl hf hf1 hKl
  obtain ⟨Z, hZ, hZK, hdom⟩ := D.dom hs hKc (DB.couple hβ0 Λ hKl h)
  have hnil : Adw S [] := ⟨by simp, by simp, by simp, by simp [Dis]⟩
  refine ⟨Z, hZ, hZK, fun q => hdom _ (gi_adw α₀ q), fun K' hK' => ?_⟩
  have i2 := integrable_labK (m := m) hK'
  have i3 := integrable_cpl hf hf1 i2
  have n2 := knr_cpl_le hf1 (i2.sub hKl)
  rw [cpl_sub, ← labK_sub, knr_labK (hK'.sub hK)] at n2
  have n3 : Z * (Real.exp (knr (nu2 (kel hT hβ) m) (cpl (Λ.along T β) (labK K') -
      cpl (Λ.along T β) (labK (ker (kel hT hβ) Δ)))) - 1) ≤
      Z * (Real.exp (m * knorm (cm (kel hT hβ)) (K' - ker (kel hT hβ) Δ)) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr n2]) hZ.le
  refine ⟨fun q => ?_, ?_⟩
  · have h1 := norm_phyb_add_sub_le (D.base hs) (gi_adw α₀ q).norm hKc (i3.sub hKc) (B' := Z)
      fun a => (Adw_labels (gi_adw α₀ q) a).mono fun u hu => hdom _ hu
    rw [add_sub_cancel] at h1
    exact h1.trans n3
  · have h1 := norm_phyb_add_sub_le (D.base hs) (X := []) (by simp) hKc (i3.sub hKc) (B' := Z)
      fun a => (Adw_labels hnil a).mono fun u hu => hdom _ hu
    rw [add_sub_cancel] at h1
    exact h1.trans n3

lemma ker_green_cpl (hs : S.Nil) (α₀ : Fin m) (Δ : L1C (kel hT hβ)) :
    ker (kel hT hβ) (inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ)) =ᵐ[cm2 (kel hT hβ)]
      entry α₀ (D.gK (cpl (Λ.along T β) (labK (ker (kel hT hβ) Δ)))) := by
  filter_upwards [ker_congr _ (coe_inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ)),
    ae_ne (kel hT hβ), ae_mem_Icc (kel hT hβ)] with q hq hq2 hq3
  have h3 := extB_of_mem (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ) ⟨q.1, hq3.1⟩ ⟨q.2, hq3.2⟩
  have h4 : gi S α₀ (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩) = S.gr ((q.1, α₀), (q.2, α₀)) := by
    rw [gi, greenIns, ite_eq_right hq2]; rfl
  have h5 : ((D.cplFun hs α₀ Λ).green Δ).1 (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩) =
      D.Phi (cpl (Λ.along T β) (labK (ker (kel hT hβ) Δ)))
        (gi S α₀ (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩)) /
        D.Phi (cpl (Λ.along T β) (labK (ker (kel hT hβ) Δ))) [] := rfl
  rw [h4] at h5
  rw [hq, ker, entry, gK, ← h5, ← h3]

/-- **Step 2 with driven couplings.** -/
theorem cpl_step (hβ0 : 0 < β) (hs : S.Nil) (α₀ : Fin m) (t : ℝ) {Δ : L1C (kel hT hβ)}
    (h : Δ ∈ baths hT hβ m) :
    dmftMap (inc (kel hT hβ)) t (D.cplFun hs α₀ Λ).green Δ ∈ baths hT hβ m := by
  have hf := Λ.measurable_along hT hβ
  have hf1 := Λ.along_le T β
  have hKl := integrable_labK (m := m) (integrable_kerL (kel hT hβ) Δ)
  have hKm : Measurable (cpl (Λ.along T β) (labK (m := m) (ker (kel hT hβ) Δ))) :=
    measurable_cpl hf (measurable_labK (measurable_kerL _ Δ))
  have hKc := integrable_cpl hf hf1 hKl
  have hd := DB.couple hβ0 Λ hKl h
  have h1 := D.gK_db hs hKm hKc hd
  have h2 := (h1.diag α₀ (D.measurable_gK hs hKm hKc) (D.integrable_gK hs hKm hKc hd)).smul
    (sq_nonneg t)
  have e : ∀ κ : ℝ × ℝ → ℂ, (t ^ 2) • labK (m := m) κ = labK ((t ^ 2) • κ) := fun κ => by
    funext y; simp only [labK, Pi.smul_apply]; split_ifs <;> simp
  rw [diagK, e] at h2
  refine h2.congr (labK_congr ?_)
  exact ((ker_smul_ae _ (t ^ 2) _).trans
    ((D.ker_green_cpl Λ hs α₀ Δ).const_smul (t ^ 2))).symm

end Drive

/-! ### The theorem -/

variable {S : Imp hT hβ m}

/-- **Theorem 6(a) with a drive of the impurity and of the couplings.** As `dmft_driven_iterations`,
    for the map `Δ ↦ t² G[λ Δ λ̄]` with driven couplings `Λ` (`|λ_α| ≤ 1`) and `β > 0`. -/
theorem dmft_coupled_iterations (hβ0 : 0 < β) (D : Drive S) (hs : S.Nil) (α₀ : Fin m)
    (Λ : CouplingDrive m) {t η : ℝ} {R : ℕ}
    {Δ Δt : ℕ → L1C (kel hT hβ)} {Gt : ℕ → BM (CT (kel hT hβ))} (h0 : Δ 0 ∈ Drive.baths hT hβ m)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - (D.cplFun hs α₀ Λ).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r))
    (hguard : m * max ‖Δt 0 - Δ 0‖ ((4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
      t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range (R - 1), (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ≤ 1 / 4) :
    (∀ r ≤ R, Δ r ∈ Drive.baths hT hβ m) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * ‖Δt 0 - Δ 0‖ +
        t ^ 2 * (2 * T + β) ^ 2 * η *
          ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ∧
      (m * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖(D.cplFun hs α₀ Λ).green (Δt R) - (D.cplFun hs α₀ Λ).green (Δ R)‖ ≤
          4 * m * ‖Δt R - Δ R‖) := by
  have hc : (D.cplFun hs α₀ Λ).c = m := rfl
  have he : ∀ e₀ r, dmftError (D.cplFun hs α₀ Λ).c t (arcLen (kel hT hβ)) e₀ η r =
      (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * e₀ + t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j := by
    intro e₀ r
    simp only [dmftError, dmftRate, hc, arcLen_kel]
  have h := (D.cplFun hs α₀ Λ).finite_iterations (B := Drive.baths hT hβ m)
    (fun Δ h => D.cpl_dominated Λ hβ0 hs α₀ h) (fun Δ h => D.cpl_step Λ hβ0 hs α₀ t h)
    (subset_closure h0) hΔ hGt hΔt (by rw [he, hc]; exact hguard)
  simp only [he] at h
  simp only [hc] at h
  exact ⟨fun r hr => DB.closure (fun _ h => h) _ (h.1 r hr), h.2⟩

/-- **Theorem 6(b), the fixed point, with driven couplings.** No condition on `β` is needed. -/
theorem dmft_coupled_fixed (D : Drive S) (hs : S.Nil) (α₀ : Fin m) (Λ : CouplingDrive m) {t : ℝ}
    (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 3) :
    (∀ Δ : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 →
        m * ‖t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ)‖ ≤ 1 / 8) ∧
      (∀ Δ Δ' : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 → m * ‖Δ'‖ ≤ 1 / 8 →
        ‖t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ) -
            t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ')‖ ≤
          4 * m * t ^ 2 * (2 * T + β) ^ 2 * ‖Δ - Δ'‖) ∧
      ∃! Δ : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 ∧
        t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δ) = Δ := by
  have hc : (D.cplFun hs α₀ Λ).c = m := rfl
  have h := (D.cplFun hs α₀ Λ).fixed_point (t := t) (by rw [hc, arcLen_kel]; exact hq)
  simpa only [hc, arcLen_kel] using h

/-- **Theorem 6(b), convergence, with driven couplings.** -/
theorem dmft_coupled_converges (D : Drive S) (hs : S.Nil) (α₀ : Fin m) (Λ : CouplingDrive m)
    {t δ η : ℝ} (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4) (hδ : 0 < δ) (hη : η ≤ 1 / 2)
    (hη' : 8 * m * t ^ 2 * (2 * T + β) ^ 2 * η ≤ (1 - 4 * m * t ^ 2 * (2 * T + β) ^ 2) * δ)
    {Δs : L1C (kel hT hβ)} (hball : m * ‖Δs‖ ≤ 1 / 8)
    (hfix : t ^ 2 • inc (kel hT hβ) ((D.cplFun hs α₀ Λ).green Δs) = Δs) {R : ℕ}
    (hR : R = ⌈Real.log (1 / δ) / Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊)
    {Δt : ℕ → L1C (kel hT hβ)} {Gt : ℕ → BM (CT (kel hT hβ))} (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - (D.cplFun hs α₀ Λ).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r)) :
    (∀ r ≤ R, m * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖(D.cplFun hs α₀ Λ).green (Δt R) - (D.cplFun hs α₀ Λ).green Δs‖ ≤ δ := by
  have hc : (D.cplFun hs α₀ Λ).c = m := rfl
  have h := (D.cplFun hs α₀ Λ).converges (t := t) (δ := δ) (η := η) (Δs := Δs) (R := R) (Δt := Δt)
    (Gt := Gt) (by simpa only [hc, arcLen_kel] using hq) hδ hη
    (by simpa only [hc, arcLen_kel] using hη') (by rw [hc]; exact hball) hfix
    (by simpa only [hc, arcLen_kel] using hR) h0 hGt hΔt
  simpa only [hc] using h

end

end ImpurityComplexity.Hyb
