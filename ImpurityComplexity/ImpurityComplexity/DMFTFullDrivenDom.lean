import ImpurityComplexity.DMFTFullDrivenCor

/-!
# Contour stability for driven impurities

`DB K`: for every choice of the kick times, `K` is a limit in `L¹` of kernels of baths with these
kicks. `Drive.dom`: at such a kernel the functional of a driven impurity is dominated by its
partition function. `stability_driven` is the contour stability lemma for driven impurities, with
several channels, any number of insertions, and constant `4`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ}

/-- **Kernels of driven baths** on the one-fold contour: for all sequences of kick times, `K` is a
    limit in `L¹((C × m)²)` of kernels in the cone of these kicks. -/
def DB (hT : 0 < T) (hβ : 0 ≤ β) (K : Lab m → ℂ) : Prop :=
  ∀ (δs : ℕ → ℝ) (hδs : ∀ J, 0 < δs J ∧ δs J < 1), ∀ e > 0, ∀ᶠ J in atTop,
    ∃ K', Cone (Drive.kJ hT hβ hδs J) m K' ∧ knr (nu2 (kel hT hβ) m) (K' - K) ≤ e

/-- Kick times that avoid a finite set of points. -/
lemma exists_offset (F : Finset ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < N) : ∃ δ : ℝ, (0 < δ ∧ δ < 1) ∧
    ∀ j < N, xg T N δ j ∉ F ∧ 2 * T - xg T N δ j ∉ F := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set bad : Finset ℝ := (F ×ˢ Finset.range N).image (fun p => p.1 * N / T - p.2) ∪
    (F ×ˢ Finset.range N).image (fun p => (2 * T - p.1) * N / T - p.2)
  obtain ⟨δ, hδ, hb⟩ := (Set.Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finset bad
  refine ⟨δ, hδ, fun j hj => ?_⟩
  have h : ∀ f : ℝ, xg T N δ j = f → δ = f * N / T - j := by
    rintro f rfl
    unfold xg
    field_simp
    ring
  constructor
  · intro hf
    refine hb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_, j), Finset.mem_product.mpr
      ⟨hf, Finset.mem_range.mpr hj⟩, (h _ rfl).symm⟩))
  · intro hf
    refine hb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(_, j), Finset.mem_product.mpr
      ⟨hf, Finset.mem_range.mpr hj⟩, ?_⟩))
    simp only [sub_sub_cancel]
    exact (h _ rfl).symm

/-- Admissible insertions of a driven impurity. -/
structure Adw (S : Imp hT hβ m) (X : List (Ins S.N)) : Prop where
  graded : ∀ x ∈ X, Graded S.P x
  norm : ∀ x ∈ X, ‖x.op‖ ≤ 1
  mem : ∀ x ∈ X, x.t ∈ Set.Icc (0 : ℝ) (2 * T + β)
  dis : Dis X

namespace Drive

variable {S : Imp hT hβ m} (D : Drive S)

/-- For every admissible list there are kick times that avoid it at all stages. -/
lemma exists_avoid {X : List (Ins S.N)} (hX : Dis X) :
    ∃ (δs : ℕ → ℝ) (hδs : ∀ J, 0 < δs J ∧ δs J < 1), D.Avoid hδs X := by
  choose δs h1 h2 using fun J : ℕ =>
    exists_offset (X.map Ins.t).toFinset hT (J + 1) (Nat.succ_pos J)
  refine ⟨δs, h1, fun J => ?_⟩
  rw [Dis, List.pairwise_append]
  refine ⟨(D.SJ h1 J).E_dis, hX, fun x hx y hy he => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have hy' : y.t ∈ (X.map Ins.t).toFinset := by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem hy
  rw [← he] at hy'
  revert hy'
  change (Fin.append (fun j : Fin (J + 1) => xg T (J + 1) (δs J) j)
    fun j : Fin (J + 1) => 2 * T - xg T (J + 1) (δs J) j) j ∈ _ → False
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (h2 J i i.2).1
  · rw [Fin.append_right]; exact (h2 J i i.2).2

lemma Adw_adx {δs : ℕ → ℝ} {hδs : ∀ J, 0 < δs J ∧ δs J < 1} {X : List (Ins S.N)} (h : Adw S X)
    (ha : D.Avoid hδs X) (J : ℕ) : Adx (D.SJ hδs J) X := ⟨h.graded, h.norm, h.mem, ha J⟩

/-- Changing the kernel, with kicks. -/
lemma phi_sub_le {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1) (hs : S.Nil) {K K' : Lab m → ℂ}
    (hK : Integrable K (nu2 (kel hT hβ) m)) (hK' : Integrable K' (nu2 (kel hT hβ) m))
    {X : List (Ins S.N)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) {e : ℝ}
    (he : knr (nu2 (kel hT hβ) m) (K' - K) ≤ e) (J : ℕ) :
    ‖(D.SJ hδs J).Phi K' X - (D.SJ hδs J).Phi K X‖ ≤
      S.Z * Real.exp (knr (nu2 (kel hT hβ) m) K) * (Real.exp e - 1) := by
  refine (norm_phyb_sub_le ((D.SJ hδs J).base (D.SJ_nil hδs hs J)) hX hK hK').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg S.Z_pos.le (Real.exp_pos _).le)
  linarith [Real.exp_le_exp.mpr he]

/-- **The functional of a driven impurity is dominated** at kernels of driven baths. -/
theorem dom (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m))
    (h : DB hT hβ K) :
    ∃ Z : ℝ, 0 < Z ∧ D.Phi K [] = Z ∧ ∀ X, Adw S X → ‖D.Phi K X‖ ≤ Z := by
  set W := S.Z * Real.exp (knr (nu2 (kel hT hβ) m) K)
  have hW : 0 < W := mul_pos S.Z_pos (Real.exp_pos _)
  have key : ∀ X, Adw S X → ‖D.Phi K X‖ ≤ (D.Phi K []).re ∧ (D.Phi K []).im = 0 := by
    intro X hX
    obtain ⟨δs, hδs, ha⟩ := D.exists_avoid hX.dis
    have ha0 : D.Avoid hδs [] := fun J => by
      rw [List.append_nil]; exact (D.SJ hδs J).E_dis
    have t1 := D.phi_tendsto hδs hs hK hX.norm ha
    have t0 := D.phi_tendsto hδs hs hK (X := []) (by simp) ha0
    -- eventually, up to `2 r` and `r`
    have ev : ∀ r > 0, ∀ᶠ J in atTop, ‖(D.SJ hδs J).Phi K X‖ ≤ ((D.SJ hδs J).Phi K []).re + 2 * r ∧
        |((D.SJ hδs J).Phi K []).im| ≤ r := by
      intro r hr
      have hlim : Tendsto (fun x => W * (Real.exp x - 1)) (𝓝 0) (𝓝 0) := by
        have := ((Real.continuous_exp.tendsto 0).sub_const 1).const_mul W
        simpa using this
      obtain ⟨d, hd, hdW⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds hr))
      have hd2 : W * (Real.exp (d / 2) - 1) < r := hdW (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]; linarith)
      filter_upwards [h δs hδs (d / 2) (half_pos hd)] with J hJ
      obtain ⟨K', hc, hk⟩ := hJ
      have hs' := D.SJ_nil hδs hs J
      obtain ⟨Z, -, hZ, hdom⟩ := (hc.app hs').dom hs' hc.integrable
      have a1 := D.phi_sub_le hδs hs hK hc.integrable hX.norm hk J
      have a2 := D.phi_sub_le hδs hs hK hc.integrable (X := []) (by simp) hk J
      have a3 : ‖(D.SJ hδs J).Phi K' X‖ ≤ Z := hdom X (Adw_adx D hX ha J)
      have a4 := (Complex.abs_re_le_norm _).trans (a2.trans hd2.le)
      have a5 := (Complex.abs_im_le_norm _).trans (a2.trans hd2.le)
      have hZ' : (D.SJ hδs J).Phi K' ([] : List (Ins S.N)) = Z := hZ
      rw [hZ', Complex.sub_re, Complex.ofReal_re, abs_le] at a4
      rw [hZ', Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at a5
      refine ⟨?_, a5⟩
      have a6 := norm_sub_norm_le ((D.SJ hδs J).Phi K X) ((D.SJ hδs J).Phi K' X)
      rw [norm_sub_rev] at a6
      have a7 := a6.trans (a1.trans hd2.le)
      have a8 : ‖(D.SJ hδs J).Phi K X‖ ≤ ‖(D.SJ hδs J).Phi K' X‖ + r := by linarith
      have a9 : Z - ((D.SJ hδs J).Phi K []).re ≤ r := a4.2
      exact a8.trans ((add_le_add_left a3 r).trans (by linarith))
    have tr : Tendsto (fun J => ((D.SJ hδs J).Phi K []).re) atTop (𝓝 (D.Phi K []).re) :=
      (Complex.continuous_re.tendsto _).comp t0
    have ti : Tendsto (fun J => |((D.SJ hδs J).Phi K []).im|) atTop (𝓝 |(D.Phi K []).im|) :=
      ((Complex.continuous_im.tendsto _).comp t0).abs
    constructor
    · refine le_of_forall_pos_le_add fun r hr => ?_
      have h1 := le_of_tendsto_of_tendsto t1.norm (tr.add_const (2 * (r / 2)))
        ((ev (r / 2) (half_pos hr)).mono fun J hJ => hJ.1)
      linarith
    · refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (abs_nonneg _))
      rw [zero_add]
      exact le_of_tendsto ti ((ev r hr).mono fun J hJ => hJ.2)
  have hnil : Adw S [] := ⟨by simp, by simp, by simp, by simp [Dis]⟩
  have hre : D.Phi K [] = ((D.Phi K []).re : ℂ) :=
    Complex.ext rfl (by simp [(key [] hnil).2])
  have hbound : ∀ X, Adw S X → ‖D.Phi K X‖ ≤ (D.Phi K []).re := fun X hX => (key X hX).1
  have hb := D.base hs
  refine ⟨_, lt_of_le_of_ne ((norm_nonneg _).trans (hbound [] hnil)) fun h0 => ?_, hre, hbound⟩
  have h1 := norm_phyb_add_sub_le hb (X := []) (by simp) hK hK.neg (B' := 0) fun a => by
    filter_upwards [ae_dis (Cl := kel hT hβ) (Z := ([] : List (Ins S.N))) (by simp [Dis])
      (fun α => (S.a α)ᴴ) S.a a] with u hu
    refine (hbound _ ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hu.1⟩).trans h0.symm.le
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_graded y x hy
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_norm y x hy
    · exact hu.2 x hx
  rw [zero_mul, add_neg_cancel, phyb_zero] at h1
  have h2 : phyb D.cor (nu2 (kel hT hβ) m) S.blk K [] = 0 := by
    change D.Phi K [] = 0
    rw [hre, ← h0, Complex.ofReal_zero]
  rw [h2, sub_zero, D.cor_nil, Complex.norm_real, Real.norm_of_nonneg S.Z_pos.le] at h1
  exact absurd h1 (not_le.mpr S.Z_pos)

/-- Adding pairs at almost all labels keeps a list admissible. -/
lemma Adw_labels {X : List (Ins S.N)} (h : Adw S X) (r : ℕ) :
    ∀ᵐ p ∂pnu (nu2 (kel hT hβ) m) r, Adw S (X ++ bl S.blk p) := by
  filter_upwards [ae_dis (Cl := kel hT hβ) h.dis (fun α => (S.a α)ᴴ) S.a r] with p hp
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hp.1⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.graded x hx
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_graded y x hy
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.norm x hx
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_norm y x hy
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.mem x hx
    · exact hp.2 x hx

/-- **Contour stability for a driven impurity.** The impurity starts in the thermal state of its
    Hamiltonian at time `0` and is driven with the propagators `u`; it couples to the bath through
    `m` operators `a_α`. Let `K` be a kernel of a (driven) bath in the sense of `DB` and `K'` any
    integrable kernel with `‖K' - K‖₁ ≤ 1/4`, `‖K‖₁ = ∑_αα' ∫∫ |K_αα'|`. For all admissible
    insertions `X`, `Z_{K'} ≠ 0`, the correlator at `K` is bounded by one, and the correlators at
    `K'` and `K` differ by at most `4 ‖K' - K‖₁`, uniformly in the times, the temperature, the
    impurity, the drive, and the number of insertions. -/
theorem _root_.ImpurityComplexity.Hyb.stability_driven (hs : S.Nil) {K K' : Lab m → ℂ}
    (hK : Integrable K (nu2 (kel hT hβ) m)) (hK' : Integrable K' (nu2 (kel hT hβ) m))
    (h : DB hT hβ K) (hε : knr (nu2 (kel hT hβ) m) (K' - K) ≤ 1 / 4) {X : List (Ins S.N)}
    (hX : Adw S X) :
    D.Phi K' [] ≠ 0 ∧ ‖D.Phi K X / D.Phi K []‖ ≤ 1 ∧
      ‖D.Phi K' X / D.Phi K' [] - D.Phi K X / D.Phi K []‖ ≤
        4 * knr (nu2 (kel hT hβ) m) (K' - K) := by
  obtain ⟨Z, hZ, hZK, hdom⟩ := D.dom hs hK h
  have hb := D.base hs
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have hnil : Adw S [] := ⟨by simp, by simp, by simp, by simp [Dis]⟩
  have hN := norm_phyb_add_sub_le hb hX.norm hK (hK'.sub hK) (B' := Z) fun a =>
    (Adw_labels hX a).mono fun u hu => hdom _ hu
  have hD := norm_phyb_add_sub_le hb (X := []) (by simp) hK (hK'.sub hK) (B' := Z) fun a =>
    (Adw_labels hnil a).mono fun u hu => hdom _ hu
  rw [add_sub_cancel] at hN hD
  change ‖D.Phi K' X - D.Phi K X‖ ≤ _ at hN
  change ‖D.Phi K' [] - D.Phi K []‖ ≤ _ at hD
  have hG : ‖D.Phi K X / (Z : ℂ)‖ ≤ 1 := by
    rw [norm_div, hZn, div_le_one hZ]; exact hdom X hX
  rw [hZK] at hD ⊢
  obtain ⟨h1, h2⟩ := ratio_stability hZ (knr_nonneg _) hε hG
    (by rw [div_le_iff₀ hZ, mul_comm]; exact hN) (by rw [div_le_iff₀ hZ, mul_comm]; exact hD)
  exact ⟨h1, hG, h2⟩

end Drive

end

end ImpurityComplexity.Hyb
