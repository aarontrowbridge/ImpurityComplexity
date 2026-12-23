import ImpurityComplexity.DMFTFullChan

/-!
# The Green's function of an impurity in a bath is the kernel of a bath

`Sys.gK S K` and `Drive.gK D K` are the Green's functions `⟨T_C a_α(σ) a_α'†(σ')⟩` of an impurity at
the kernel `K`, weighted as kernels on labels. If `K` is approximable, the Green's function is the
limit of those of the finite systems that approximate it, hence a limit of kernels of the cone
(`Sys.gK_lim`). For a driven impurity it is a kernel of a driven bath whenever `K` is
(`Drive.gK_db`): this is Step 2 of the DMFT theorem with a drive.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The functional is measurable in external insertions that depend measurably on a parameter. -/
lemma measurable_phyb_param {n : Type*} [Fintype n] [DecidableEq n] {Y Ω : Type*}
    [MeasurableSpace Y] [MeasurableSpace Ω] {c : List (Ins n) → ℂ} {ν : Measure Y}
    [IsFiniteMeasure ν] {b : Y → List (Ins n)} {B : ℝ} (h : Base c b ν B) {K : Y → ℂ}
    (hKm : Measurable K) (hK : Integrable K ν) (X : Ω → List (Ins n))
    (hX : ∀ ω, ∀ x ∈ X ω, ‖x.op‖ ≤ 1)
    (hm : ∀ r : ℕ, Measurable fun q : Ω × (Fin r → Y) => c (X q.1 ++ bl b q.2)) :
    Measurable fun ω => phyb c ν b K (X ω) := by
  have hterm : ∀ r : ℕ, Measurable fun ω => pterm c ν b K (X ω) r := by
    intro r
    have hprod : Measurable fun q : Ω × (Fin r → Y) => ∏ j, K (q.2 j) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        hKm.comp ((measurable_pi_apply j).comp measurable_snd)
    exact measurable_const.mul
      ((hprod.mul (hm r)).stronglyMeasurable.integral_prod_right').measurable
  exact measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum (Finset.range N) fun r _ => hterm r)
    (tendsto_pi_nhds.mpr fun ω => (summable_pterm h (hX ω) hK).hasSum.tendsto_sum_nat)

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ}

/-- The insertions `a_α(σ) a_α'†(σ')` of the Green's function. -/
def Sys.gr (S : Sys k m) (y : Lab m) : List (Ins S.N) := gblk S.a (fun α => (S.a α)ᴴ) y

lemma Sys.gr_norm (S : Sys k m) (y : Lab m) : ∀ x ∈ S.gr y, ‖x.op‖ ≤ 1 := by
  intro x hx
  simp only [Sys.gr, gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact S.a_norm _
  · exact S.norm_aH _

lemma Sys.gr_graded (S : Sys k m) (y : Lab m) : ∀ x ∈ S.gr y, Graded S.P x := by
  intro x hx
  simp only [Sys.gr, gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [Graded, ite_true, neg_one_smul]; exact S.Pa _
  · simp only [Graded, ite_true, neg_one_smul]; exact S.PaH _

/-- A function of labels is measurable if it is measurable in the points for fixed channels. -/
lemma measurable_of_channels {f : Lab m → ℂ}
    (h : ∀ c : Fin m × Fin m, Measurable fun q : ℝ × ℝ => f ((q.1, c.1), (q.2, c.2))) :
    Measurable f := by
  have hG := measurable_from_prod_countable_left
    (f := fun x : (ℝ × ℝ) × (Fin m × Fin m) => f ((x.1.1, x.2.1), (x.1.2, x.2.2))) h
  exact hG.comp measurable_sepL

/-- A bound for the norm of a bounded kernel. -/
lemma knr_le_of_ae {F : Lab m → ℂ} {c : ℝ} (h : ∀ᵐ y ∂nu2 Cl m, ‖F y‖ ≤ c) :
    knr (nu2 Cl m) F ≤ c * (nu2 Cl m).real Set.univ := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const c) h).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

lemma norm_weight_le (y : Lab m) (r : ℂ) {c : ℝ} (h : ‖r‖ ≤ c) :
    ‖-(Cl.dz y.1.1 * Cl.dz y.2.1) * r‖ ≤ Cl.M * Cl.M * c := by
  rw [norm_mul, norm_neg, norm_mul]
  exact mul_le_mul (mul_le_mul (Cl.dz_le _) (Cl.dz_le _) (norm_nonneg _) (M_nonneg Cl)) h
    (norm_nonneg _) (mul_nonneg (M_nonneg Cl) (M_nonneg Cl))

/-! ### With kicks -/

namespace Sys

/-- The Green's function at the kernel `K`. -/
def gK (S : Sys k m) (K : Lab m → ℂ) (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) * (S.Phi K (S.gr y) / S.Phi K [])

variable {S : Sys k m}

lemma measurable_dzdz : Measurable fun y : Lab m => -(Cl.dz y.1.1 * Cl.dz y.2.1) :=
  ((Cl.dz_meas.comp (measurable_fst.comp measurable_fst)).mul
    (Cl.dz_meas.comp (measurable_fst.comp measurable_snd))).neg

lemma measurable_gK (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 Cl m)) : Measurable (S.gK K) := by
  refine measurable_dzdz.mul (Measurable.div_const ?_ _)
  refine measurable_of_channels fun c => ?_
  refine measurable_phyb_param (S.base hs) hm hK (fun q : ℝ × ℝ => S.gr ((q.1, c.1), (q.2, c.2)))
    (fun q => S.gr_norm _) fun r => ?_
  have h := measurable_tctr_labels (Ω := ℝ × ℝ) (w := fun _ => (1 : Matrix S.N S.N ℂ))
    Cl.toContour S.H continuous_const
    (S.E.map (fun x => ((fun _ => x.t : ℝ × ℝ → ℝ), x.op, x.odd)) ++
      [((fun q => q.1 : ℝ × ℝ → ℝ), S.a c.1, true), ((fun q => q.2 : ℝ × ℝ → ℝ), (S.a c.2)ᴴ, true)])
    (by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, -, rfl⟩ | rfl | rfl
      · exact measurable_const
      · exact measurable_fst
      · exact measurable_snd)
    (fun α => (S.a α)ᴴ) S.a r
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  rw [tctr_one, cor, List.map_append, List.map_map, List.append_assoc]
  congr 2
  conv_rhs => rw [← List.map_id S.E]
  rfl

lemma ae_adx_gr (S : Sys k m) : ∀ᵐ y ∂nu2 Cl m, Adx S (S.gr y) := by
  filter_upwards [ae_label (Cl := Cl) (m := m) (F := (S.E.map Ins.t).toFinset)] with y hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  refine ⟨S.gr_graded y, S.gr_norm y, fun x hx => ?_, ?_⟩
  · simp only [gr, gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h4
    · exact h5
  · refine dis_two S (fun x hx he => h1 ?_) (fun x hx he => h2 ?_) h3 _ _ _ _
    · rw [← he, List.mem_toFinset]; exact List.mem_map_of_mem hx
    · rw [← he, List.mem_toFinset]; exact List.mem_map_of_mem hx

/-- **The Green's function at an approximable kernel is a limit of bath kernels.** -/
theorem gK_lim (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m)) (h : App S K) :
    BathLim k (S.gK K) := by
  intro ε hε
  obtain ⟨Z, hZ, hZK, hdom⟩ := h.dom hs hK
  set V := (nu2 Cl m).real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hM := M_nonneg Cl
  set C := Cl.M * Cl.M * V + 1
  have hC : 0 < C := by positivity
  set e := ε * Z / (2 * C)
  have he : 0 < e := by positivity
  obtain ⟨R, hR⟩ := h e he
  refine ⟨R.S.K, Cone.single _, ?_⟩
  have hpt : ∀ᵐ y ∂nu2 Cl m, ‖(R.S.K - S.gK K) y‖ ≤ Cl.M * Cl.M * (2 * e / Z) := by
    filter_upwards [ae_adx_gr S] with y hy
    have h0 := hR [] (adx_nil S)
    have h1 := hR _ hy
    have h2 := hdom _ hy
    have hρ := R.L_nil_pos
    have hL := R.norm_L_le (S.gr_norm y)
    rw [R.L_nil, hZK] at h0
    have e1 : R.S.cor (gblk R.S.a (fun α => (R.S.a α)ᴴ) y) / R.S.Z =
        R.L (S.gr y) / ((R.S.Z / R.z : ℝ) : ℂ) := by
      have e2 : (S.gr y).map R.ins = gblk R.S.a (fun α => (R.S.a α)ᴴ) y := by
        simp only [gr, gblk, List.map_cons, List.map_nil, Rz.ins, R.em_a, R.em_aH]
      rw [Rz.L, e2]
      have hz : (R.z : ℂ) ≠ 0 := by exact_mod_cast R.z_pos.ne'
      have hZ' : (R.S.Z : ℂ) ≠ 0 := by exact_mod_cast R.S.Z_pos.ne'
      push_cast
      field_simp
    have e3 : (R.S.K - S.gK K) y = -(Cl.dz y.1.1 * Cl.dz y.2.1) *
        (R.L (S.gr y) / ((R.S.Z / R.z : ℝ) : ℂ) - S.Phi K (S.gr y) / Z) := by
      rw [Pi.sub_apply, Sys.K, gK, e1, hZK]; ring
    rw [e3]
    refine norm_weight_le y _ ?_
    set ρ := R.S.Z / R.z
    set a := R.L (S.gr y)
    set b := S.Phi K (S.gr y)
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
    have e4 : a / (ρ : ℂ) - b / Z = ((a - b) + a / ρ * (Z - ρ)) / Z := by
      field_simp; ring
    have h3 : ‖a / (ρ : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_one hρ]; exact hL
    rw [e4, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) hZ.le
    have h4 : ‖a / (ρ : ℂ) * (Z - ρ)‖ ≤ 1 * e := by
      rw [norm_mul, norm_sub_rev]
      exact mul_le_mul h3 h0 (norm_nonneg _) zero_le_one
    linarith
  refine (knr_le_of_ae hpt).trans ?_
  have : Cl.M * Cl.M * (2 * e / Z) * V = ε * ((Cl.M * Cl.M * V) / C) := by
    simp only [e]; field_simp
  rw [this]
  have h5 : (Cl.M * Cl.M * V) / C ≤ 1 := (div_le_one hC).mpr (by simp only [C]; linarith)
  nlinarith

end Sys

/-! ### With a drive -/

namespace Drive

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {S : Imp hT hβ m} (D : Drive S)

/-- **The Green's function of a driven impurity** at the kernel `K`. -/
def gK (K : Lab m → ℂ) (y : Lab m) : ℂ :=
  -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) * (D.Phi K (S.gr y) / D.Phi K [])

lemma measurable_gK (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) : Measurable (D.gK K) := by
  refine Sys.measurable_dzdz.mul (Measurable.div_const ?_ _)
  refine measurable_of_channels fun c => ?_
  refine measurable_phyb_param (D.base hs) hm hK
    (fun q : ℝ × ℝ => S.gr ((q.1, c.1), (q.2, c.2))) (fun q => S.gr_norm _) fun r => ?_
  exact D.measurable_cor (Ω := ℝ × ℝ)
    [((fun q => q.1 : ℝ × ℝ → ℝ), S.a c.1, true), ((fun q => q.2 : ℝ × ℝ → ℝ), (S.a c.2)ᴴ, true)]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact measurable_fst
      · exact measurable_snd)
    (fun α => (S.a α)ᴴ) S.a r

lemma ae_adw_gr (S : Imp hT hβ m) : ∀ᵐ y ∂nu2 (kel hT hβ) m, Adw S (S.gr y) := by
  filter_upwards [Sys.ae_adx_gr S] with y hy
  exact ⟨hy.graded, hy.norm, hy.mem, (List.pairwise_append.mp hy.dis).2.1⟩

lemma ae_avoid_gr {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1) :
    ∀ᵐ y ∂nu2 (kel hT hβ) m, D.Avoid hδs (S.gr y) :=
  ae_all_iff.mpr fun J => (Sys.ae_adx_gr (D.SJ hδs J)).mono fun _ hy => hy.dis

lemma norm_ratio_le (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m))
    (h : DB hT hβ K) {X : List (Ins S.N)} (hX : Adw S X) : ‖D.Phi K X / D.Phi K []‖ ≤ 1 := by
  obtain ⟨Z, hZ, hZK, hdom⟩ := D.dom hs hK h
  rw [hZK, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
  exact hdom X hX

lemma integrable_gK (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) :
    Integrable (D.gK K) (nu2 (kel hT hβ) m) := by
  refine Integrable.mono' (integrable_const _) (D.measurable_gK hs hm hK).aestronglyMeasurable
    ((ae_adw_gr S).mono fun y hy => norm_weight_le y _ (D.norm_ratio_le hs hK h hy))

/-- **Step 2 with a drive.** At the kernel of a driven bath, the Green's function of a driven
    impurity is the kernel of a driven bath. -/
theorem gK_db (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) : DB hT hβ (D.gK K) := by
  intro δs hδs ε hε
  set ν := nu2 (kel hT hβ) m
  set V := ν.real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  have hM := M_nonneg (kel hT hβ)
  set M2 := (kel hT hβ).M * (kel hT hβ).M
  have hM2 : 0 ≤ M2 := mul_nonneg hM hM
  have hnil := fun J => D.SJ_nil hδs hs J
  obtain ⟨Z, hZ, hZK, -⟩ := D.dom hs hK h
  have hZc : D.Phi K [] ≠ 0 := by rw [hZK]; exact_mod_cast hZ.ne'
  have ha0 : D.Avoid hδs [] := fun J => by rw [List.append_nil]; exact (D.SJ hδs J).E_dis
  -- comparison of the kernel `K` with a close kernel of the cone, with kicks
  have hcmp : ∀ J, ∀ K' : Lab m → ℂ, Cone (kJ hT hβ hδs J) m K' → knr ν (K' - K) ≤ 1 / 4 →
      ∀ y, Adx (D.SJ hδs J) (S.gr y) →
        ‖(D.SJ hδs J).Phi K' (S.gr y) / (D.SJ hδs J).Phi K' []‖ ≤ 1 ∧
        ‖(D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K [] -
          (D.SJ hδs J).Phi K' (S.gr y) / (D.SJ hδs J).Phi K' []‖ ≤ 4 * knr ν (K' - K) := by
    intro J K' hc hk y hy
    have hsym : knr ν (K - K') = knr ν (K' - K) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact norm_sub_rev _ _
    have hlim : BathLim (kJ hT hβ hδs J) K' := fun e he =>
      ⟨K', hc, by rw [sub_self]; simpa [knr] using he.le⟩
    have h1 := stability_labels (hnil J) hc.integrable hK hlim (by rw [hsym]; exact hk) hy
    rw [hsym] at h1
    exact h1.2
  -- the Green's functions with kicks converge
  have hconv : Tendsto (fun J => knr ν ((D.SJ hδs J).gK K - D.gK K)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M2 * 2 + M2 * 1)
      (Eventually.of_forall fun J => (((D.SJ hδs J).measurable_gK (hnil J) hm hK).sub
        (D.measurable_gK hs hm hK)).norm.aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [h δs hδs (1 / 4) (by norm_num)] with J hJ
      obtain ⟨K', hc, hk⟩ := hJ
      filter_upwards [Sys.ae_adx_gr (D.SJ hδs J), ae_adw_gr S] with y hy hy'
      obtain ⟨b1, b2⟩ := hcmp J K' hc hk y hy
      have b3 : ‖(D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K []‖ ≤ 2 := by
        have := norm_sub_norm_le ((D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K [])
          ((D.SJ hδs J).Phi K' (S.gr y) / (D.SJ hδs J).Phi K' [])
        linarith
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_weight_le y _ b3)
        (norm_weight_le y _ (D.norm_ratio_le hs hK h hy')))
    · filter_upwards [D.ae_avoid_gr hδs] with y hy
      have t1 := D.phi_tendsto hδs hs hK (S.gr_norm y) hy
      have t0 := D.phi_tendsto hδs hs hK (X := []) (by simp) ha0
      have t2 := ((t1.div t0 hZc).const_mul
        (-((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1))).sub_const (D.gK K y)
      have t3 := t2.norm
      have e1 : -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) *
          (D.Phi K (S.gr y) / D.Phi K []) - D.gK K y = 0 := by rw [gK, sub_self]
      rw [e1, norm_zero] at t3
      exact t3
  set C := M2 * 4 * V + 1
  have hC : 0 < C := by positivity
  set e₁ := min (1 / 4) (ε / 3 / C)
  have he₁ : 0 < e₁ := lt_min (by norm_num) (by positivity)
  filter_upwards [h δs hδs e₁ he₁, hconv.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))]
    with J hJ hJ2
  obtain ⟨K', hc, hk⟩ := hJ
  obtain ⟨K'', hc'', hk''⟩ := (D.SJ hδs J).gK_lim (hnil J) hc.integrable (hc.app (hnil J))
    (ε / 3) (by linarith)
  have hk4 : knr ν (K' - K) ≤ 1 / 4 := hk.trans (min_le_left _ _)
  have h2 : knr ν ((D.SJ hδs J).gK K' - (D.SJ hδs J).gK K) ≤ ε / 3 := by
    have hpt : ∀ᵐ y ∂ν, ‖((D.SJ hδs J).gK K' - (D.SJ hδs J).gK K) y‖ ≤ M2 * (4 * e₁) := by
      filter_upwards [Sys.ae_adx_gr (D.SJ hδs J)] with y hy
      have b2 := (hcmp J K' hc hk4 y hy).2
      have e2 : ((D.SJ hδs J).gK K' - (D.SJ hδs J).gK K) y =
          -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) *
          ((D.SJ hδs J).Phi K' (S.gr y) / (D.SJ hδs J).Phi K' [] -
            (D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K []) := by
        rw [mul_sub]; rfl
      rw [e2]
      refine norm_weight_le y _ ?_
      rw [norm_sub_rev]
      exact b2.trans (by linarith)
    refine (knr_le_of_ae hpt).trans ?_
    have h3 : e₁ * C ≤ ε / 3 := by
      calc e₁ * C ≤ ε / 3 / C * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
        _ = ε / 3 := by field_simp
    calc M2 * (4 * e₁) * V = e₁ * (M2 * 4 * V) := by ring
      _ ≤ e₁ * C := mul_le_mul_of_nonneg_left (by simp only [C]; linarith) he₁.le
      _ ≤ ε / 3 := h3
  have i1 : Integrable ((D.SJ hδs J).gK K') ν := by
    refine Integrable.mono' (integrable_const _)
      ((D.SJ hδs J).measurable_gK (hnil J) hc.measurable hc.integrable).aestronglyMeasurable
      ((Sys.ae_adx_gr (D.SJ hδs J)).mono fun y hy => norm_weight_le y _ (hcmp J K' hc hk4 y hy).1)
  have i2 : Integrable (D.gK K) ν := D.integrable_gK hs hm hK h
  have i3 : Integrable ((D.SJ hδs J).gK K) ν := by
    refine Integrable.mono' (integrable_const _)
      ((D.SJ hδs J).measurable_gK (hnil J) hm hK).aestronglyMeasurable
      ((Sys.ae_adx_gr (D.SJ hδs J)).mono fun y hy => norm_weight_le y _ (c := 2) ?_)
    have b := hcmp J K' hc hk4 y hy
    have := norm_sub_norm_le ((D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K [])
      ((D.SJ hδs J).Phi K' (S.gr y) / (D.SJ hδs J).Phi K' [])
    change ‖(D.SJ hδs J).Phi K (S.gr y) / (D.SJ hδs J).Phi K []‖ ≤ 2
    linarith [b.1, b.2]
  refine ⟨K'', hc'', ?_⟩
  have t1 := knr_tri (hc''.integrable.sub i1) (i1.sub i2)
  have t2 := knr_tri (i1.sub i3) (i3.sub i2)
  linarith

end Drive

end

end ImpurityComplexity.Hyb
