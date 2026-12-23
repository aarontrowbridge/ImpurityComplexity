import ImpurityComplexity.ModesSparse
import ImpurityComplexity.ThermalZeroBeta

/-!
# Quadratures at infinite temperature: error bounds for every `β ≥ 0`

`folds_sharp_of_nonneg` and `node_driven_of_nonneg` are `folds_sharp` and `node_driven` with
`0 ≤ β` in place of `0 < β`: the error bounds of an arbitrary quadrature, with drives, in terms of
the length `2 (P + 1) T + β` of the contour. `NodeData₀` and `ModeData₀` are the hypotheses of
`prop_modes` for `β ≥ 0`, with a contour of positive length.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith Set
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m L P M : ℕ} {β : ℝ}

section discrete
variable (D : DiscreteModel m L) {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- **`folds_sharp` for `β ≥ 0`.** If the modes `G'` reproduce the bath kernels up to `η` and
    `η Lc² ≤ 1/4`, `Lc = m (2 (P + 1) T + β)`, the denominator is at least `e^{-β‖h₀‖}/2`, the
    numerator at most twice the denominator, and the auxiliary correlator equals the contour-ordered
    one up to `4 η Lc²`. -/
theorem folds_sharp_of_nonneg {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 ≤ β) (l : List (FStep m P)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : (l.map fun s => s.t).sum ≤ T) (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * Lc m P T β ^ 2 ≤ 1 / 4) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF G' β h₀ l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖) ∧
        ‖auxCorrF G' β h₀ l - corrF D β h₀ l‖ ≤ 4 * (η * Lc m P T β ^ 2) := by
  set W : ℝ := Lc m P T β with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m P), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hexp : Real.exp (η * W ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds (by positivity : 0 ≤ η * W ^ 2) hsmall
    linarith
  have main : ∀ l' : List (FStep m P), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValF G' β h₀ l' - sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) ∧ ‖sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤ Z := by
    intro l' hl' hT'
    have h0 := hs0 l'
    have h1 := exchange_sharp (contourF D G' l' h₀ H hβ) (wcontourF D G' l' h₀ H hβ) hZpos.le
      hη (trimOf_wcontourF D G' l' h₀ H hβ) (sys_boundF_of_nonneg D G' H hh hβ l' hl')
      (wkb_contourF D G' hc hη hβ H l' hT')
    rw [contourF_value, small_eq_auxF] at h1
    constructor
    · obtain ⟨w1, w2⟩ := W_wcontourF D G' l' h₀ H hβ
      refine h1.trans ((le_of_eq (congrArg₂ (fun x y => Z * (Real.exp (η * (x * y)) - 1))
        w1 w2)).trans ?_)
      simp only [← sq]
      have h2 : 0 ≤ Lc m P (l'.map fun s => s.t).sum β := by unfold Lc; positivity
      have h3 : Lc m P (l'.map fun s => s.t).sum β ≤ W := by rw [hW]; unfold Lc; gcongr
      gcongr
    · rw [← contourF_value D G' h₀ H hβ l']
      exact sys_boundF_of_nonneg D G' H hh hβ l' hl' _ (bare_sysWord _)
  have e : ∀ l' : List (FStep m P), (Cw D l' * thermal D β h₀).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * heat (HW D h₀ fun _ => 1) β).trace := by
    intro l'; rw [thermal, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : Cw D ([] : List (FStep m P)) = 1 := Cw_nil D
  have e0 : (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, him, hZ]; push_cast; rfl
  have hcorr : corrF D β h₀ l = (Cw D l * thermal D β h₀).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrF, hC0, Matrix.one_mul, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  obtain ⟨a1, hle⟩ := main l hl hT
  have b1 : ‖auxValF G' β h₀ ([] : List (FStep m P)) - (Z : ℂ)‖ ≤
      Z * (Real.exp (η * W ^ 2) - 1) := by
    have h1 := (main [] (by simp) (by simpa using (hs0 l).trans hT)).1
    rw [e0] at h1
    have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
    rwa [h2, one_mul] at h1
  constructor
  · have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    have hz3 : Z * (Real.exp (η * W ^ 2) - 1) ≤ Z * (1 / 3) :=
      mul_le_mul_of_nonneg_left hexp hZpos.le
    have c1 : 2 / 3 * Z ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
      have := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m P)))
      rw [hZn, norm_sub_rev] at this
      linarith
    have c2 : ‖auxValF G' β h₀ l‖ ≤ 4 / 3 * Z := by
      have := norm_le_norm_add_norm_sub' (auxValF G' β h₀ l)
        (sgnF l * (Cw D l * thermal D β h₀).trace)
      linarith
    have c3 := partition_lower D hβ hh
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, k2⟩ := ratio_stability (N := sgnF l * (Cw D l * thermal D β h₀).trace)
      (N_tilde := auxValF G' β h₀ l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZpos
      (by positivity : 0 ≤ η * W ^ 2) hsmall
      (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
        exact (div_le_one hZpos).mpr hle)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact a1)
      (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact b1)
    have e1 : auxCorrF G' β h₀ l - corrF D β h₀ l = sgnF l * (auxValF G' β h₀ l /
        auxValF G' β h₀ ([] : List (FStep m P)) -
          sgnF l * (Cw D l * thermal D β h₀).trace / (Z : ℂ)) := by
      rw [auxCorrF, hcorr]
      exact sign_out (sgnF_sq l) _ _ _
    rw [e1, norm_mul, norm_sgnF, one_mul]
    exact k2

end discrete

section continuous
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T ε ε' δ ℓ : ℝ} {z : Fin M → ℂ}
  {W : Fin M → Matrix (Fin m) (Fin m) ℂ} {h₀ : IOp m}

/-- **`node_driven` for `β ≥ 0`**: the error of an arbitrary quadrature, with drives. -/
theorem node_driven_of_nonneg (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hβ : 0 ≤ β) (hT : 0 ≤ T) (hq : IsNodeQuad Γ β T ε z W) (hε : 0 ≤ ε)
    (h1 : 4 * (ε * Lc m P T β ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hℓ : 0 ≤ ℓ) {l : List (FLeg m P)} (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsDrivenCorrF Γ β T h₀ l c) {N : ℕ}
    (hN : N ≠ 0) :
    (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N))‖ ≤
        2 * ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖) ∧
      ‖auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * Lc m P T β ^ 2) + 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have key : ∀ κ > 0,
      (Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖ ∧
        ‖auxValF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N))‖ ≤
          2 * ‖auxValF (nodeFam z W) β h₀ ([] : List (FStep m P))‖) ∧
      ‖auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (ε * Lc m P T β ^ 2) + 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
    intro κ hκ
    obtain ⟨r1, r2⟩ := refine_okF hN l hl
    obtain ⟨e, he, h⟩ := exists_err (Lc m P T β) (show 0 < min (κ / 2) (1 - 4 *
      (ε * Lc m P T β ^ 2)) from lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min he (lt_min he' one_pos))
    obtain ⟨U, hU⟩ := exists_props D hℓ hl
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hD' := hD.mono (min_le_right _ _)
    obtain ⟨a1, a2⟩ := folds_sharp_of_nonneg D (nodeFam z W) H hh hβ (l.flatMap (FLeg.refine N)) r1
      (r2.trans_le hlT) (by positivity) (hq.close (hD.mono (min_le_left _ _))) (by linarith)
    have a3 := h' L D (hD'.mono (min_le_left _ _)) U hU
    have a4 := corrD_sub_le D hβ hℓ (v_le_bΓ hi hβ hT hD' (min_le_right _ _)) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxCorrF (nodeFam z W) β h₀ (l.flatMap (FLeg.refine N)))
      (corrF D β h₀ (l.flatMap (FLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF D β h₀ (l.flatMap (FLeg.refine N)))
      (corrD D β h₀ l U) c
    linarith
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (key κ hκ).2⟩

end continuous

/-! ## The hypotheses for `β ≥ 0` -/

section data
variable {Ω : Type u}

/-- `NodeData` for `β ≥ 0`. -/
structure NodeData₀ (P : ℕ) (T L Q : ℝ) (β : Ω → ℝ) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop where
  β_nonneg : ∀ ω, 0 ≤ β ω
  len : ∀ ω, 2 * (P + 1) * T + β ω ≤ L
  node_le : ∀ ω i, ‖z ω i‖ ≤ Q
  weight_le : ∀ ω i, ‖W ω i‖ ≤ Q
  fermi_le : ∀ ω i, ‖gu (β ω) 0 (z ω i)‖ ≤ Q
  no_pole : ∀ ω i, 1 + Complex.exp (β ω * z ω i) ≠ 0

/-- **What is asked of a family of continuous baths and quadratures, `β ≥ 0`.** As `ModeData`; the
    contour of every instance has positive length `2 (P + 1) T + β`, which holds in particular if it
    is at least `1`. -/
structure ModeData₀ (P : ℕ) (T L δ Q : ℝ) (β : Ω → ℝ) (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (z : Ω → Fin M → ℂ) (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop extends
    NodeData₀ P T L Q β z W where
  len_pos : ∀ ω, 0 < 2 * (P + 1) * T + β ω
  int : ∀ ω, Integrable fun x : ℝ => Γ ω x
  pos : ∀ ω, ∀ x : ℝ, (Γ ω x).PosSemidef
  mass : ∀ ω, ∫ x : ℝ, ‖Γ ω x‖ ≤ Q
  quad : ∀ ω, IsNodeQuad (Γ ω) (β ω) T (δ / (32 * m ^ 2 * (2 * (P + 1) * T + β ω) ^ 2)) (z ω) (W ω)

/-- What is asked of a family of discrete baths and quadratures, `β ≥ 0`. As `DiscreteData`. -/
structure DiscreteData₀ (P : ℕ) (T L δ Q : ℝ) (β : Ω → ℝ) {Lb : Ω → ℕ}
    (D : ∀ ω, DiscreteModel m (Lb ω)) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop extends NodeData₀ P T L Q β z W where
  len_pos : ∀ ω, 0 < 2 * (P + 1) * T + β ω
  v_le : ∀ ω, (D ω).v ≤ Q
  quad : ∀ ω, Fam.Close (physFam (D ω)) (nodeFam (z ω) (W ω)) (β ω) T
    (δ / (32 * m ^ 2 * (2 * (P + 1) * T + β ω) ^ 2))

section known
variable {T L δ Q B ℓ : ℝ} {β : Ω → ℝ} {Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ} {z : Ω → Fin M → ℂ}
  {W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ} {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)}

lemma NodeData.nonneg (A : NodeData P T L Q β z W) : NodeData₀ P T L Q β z W :=
  ⟨fun ω => (A.β_pos ω).le, A.len, A.node_le, A.weight_le, A.fermi_le, A.no_pole⟩

/-- The hypotheses of `prop_modes` are a special case. -/
lemma ModeData.nonneg (hT : 0 ≤ T) (A : ModeData P T L δ Q β Γ z W) :
    ModeData₀ P T L δ Q β Γ z W :=
  { A.toNodeData.nonneg with
    len_pos := fun ω => by have := A.β_pos ω; positivity
    int := A.int
    pos := A.pos
    mass := A.mass
    quad := A.quad }

lemma NodeData₀.known (A : NodeData₀ P T L Q β z W) (hQ : 1 ≤ Q) {R μ : ℝ}
    (hR : Q * (1 + Q) ≤ R) (N : ℕ) :
    NKnown (fun ω => nodeFam (z ω) (W ω)) (modeInputs β z W h₀ l N) β Q R μ := by
  have hR1 : 1 + Q ≤ R := le_trans (by nlinarith) hR
  have h1R : 1 ≤ R := by linarith
  have ng1 : ∀ ω i, ‖gu (β ω) (β ω) (z ω i)‖ ≤ 1 + Q := fun ω i => by
    rw [gu_compl (A.no_pole ω i)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith [A.fermi_le ω i]
  have m0 : ∀ i : Fin M, (fun ω => gu (β ω) 0 (z ω i)) ∈ modeInputs β z W h₀ l N := fun i =>
    .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
  exact
    { w := fun i => .inr (.inl ⟨(ofLex i).1, rfl⟩)
      a := fun α i => by
        have h1 : ‖if α = (ofLex i).2 then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        exact dcost_gauss (g_ite gauss.one_mem gauss.zero_mem) (h1.trans h1R)
      b := fun α i => .inr (.inr (.inl ⟨((ofLex i).1, (ofLex i).2, α), rfl⟩))
      g0 := fun i => (dmem (m0 (ofLex i).1)).le (by omega) (by omega)
      g1 := fun i => by
        have e : (fun ω => gu (β ω) (β ω) ((nodeFam (z ω) (W ω)).w i)) =
            fun ω => 1 - gu (β ω) 0 (z ω (ofLex i).1) := by
          funext ω; exact gu_compl (A.no_pole ω _)
        rw [e]
        exact ((dcost_gauss gauss.one_mem (by simpa using h1R)).bind (k' := 1) (d' := 1)
          fun S' s1 s2 => dcost_sub (sub_single.mp s2) (s1 (m0 (ofLex i).1)) fun ω => by
            rw [← gu_compl (A.no_pole ω _)]; exact (ng1 ω _).trans hR1).le le_rfl (by omega)
      nw := fun ω i => A.node_le ω _
      na := fun ω α i => by
        show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> simp
      nb := fun ω α i => (norm_apply_le_l2_opNorm (W ω (ofLex i).1) (ofLex i).2 α).trans
        (A.weight_le ω _)
      ng0 := fun ω i => (A.fermi_le ω _).trans (by linarith)
      ng1 := fun ω i => ng1 ω _
      one_le := hQ
      le := hR }

/-- The inputs are bounded. -/
lemma modeInputs_le_of_nonneg (A : NodeData₀ P T L Q β z W) (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hQ : 1 ≤ Q) (H : DriveAdmissible T B ℓ h₀ l) (N : ℕ) :
    ∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ Q * (1 + Q) + B + L + 3 := by
  have hq : Q ≤ Q * (1 + Q) := by nlinarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_nonneg ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    constructor <;> nlinarith
  rintro x (hx | ⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ | hx) ω
  · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_of_nonneg (A.β_nonneg ω)]
    linarith [(hTL ω).2]
  · have := A.node_le ω i
    have := A.β_nonneg ω; have := (hTL ω).2
    show ‖z ω i‖ ≤ _; linarith
  · have := (norm_apply_le_l2_opNorm (W ω p.1) p.2.1 p.2.2).trans (A.weight_le ω p.1)
    have := A.β_nonneg ω; have := (hTL ω).2
    show ‖W ω p.1 p.2.1 p.2.2‖ ≤ _; linarith
  · have := A.fermi_le ω i
    have := A.β_nonneg ω; have := (hTL ω).2
    show ‖gu (β ω) 0 (z ω i)‖ ≤ _; linarith
  · have := (norm_apply_le_l2_opNorm (h₀ ω) p.1 p.2).trans (H.prep ω).2.2
    have := A.β_nonneg ω; have := (hTL ω).2
    show ‖h₀ ω p.1 p.2‖ ≤ _; linarith
  · have hL : 0 < L := by linarith
    rcases hx with hx | ⟨g, hg, hx | ⟨p, rfl⟩ | ⟨k, hk, ⟨p, rfl⟩ | ⟨α, rfl⟩⟩⟩
    · rcases hx with hx | hx
      · rw [hx]; simp; positivity
      · rw [Set.mem_singleton_iff.mp hx]; simp only [norm_one]; linarith
    · rw [hx]
      have h1 : (g ω).t ≤ T := by
        refine le_trans ?_ (H.time ω)
        exact List.single_le_sum (fun x hx => by
          obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; exact (s' ω).t_nonneg) _
          (List.mem_map.mpr ⟨g, hg, rfl⟩)
      have h2 : (g ω).t / N ≤ (g ω).t := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · subst h0; simp [(g ω).t_nonneg]
        · exact div_le_self (g ω).t_nonneg (by exact_mod_cast h0)
      show ‖(((g ω).t / N : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (g ω).t_nonneg N.cast_nonneg)]
      linarith [(hTL ω).1]
    · have := (norm_apply_le_l2_opNorm (g ω).A p.1 p.2).trans (H.leg ω g hg).1.2.1
      show ‖(g ω).A p.1 p.2‖ ≤ _; linarith
    · have := (norm_apply_le_l2_opNorm ((g ω).h (k * ((g ω).t / N))) p.1 p.2).trans
        ((H.leg ω g hg).2 _ (grid_mem_Icc (g ω).t_nonneg hk))
      show ‖(g ω).h (k * ((g ω).t / N)) p.1 p.2‖ ≤ _; linarith
    · have := (g ω).lam_le (k * ((g ω).t / N)) α
      show ‖(g ω).lam (k * ((g ω).t / N)) α‖ ≤ _; linarith

end known

end data

/-- The error `ε = δ/(32 m² L²)` of the quadrature against the length of the contour. -/
lemma eps_len_of_nonneg {T β δ : ℝ} (hL : 0 < 2 * ((P : ℝ) + 1) * T + β) (hδ : 0 < δ) :
    0 ≤ δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) ∧
      δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) * Lc m P T β ^ 2 ≤ δ / 32 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [Lc, h0]; simp; positivity
  · have hm : (0 : ℝ) < m := by exact_mod_cast h0
    rw [Lc]
    refine le_of_eq ?_
    field_simp

/-- The error of the constant steps. -/
lemma steps_small_of_nonneg {T L β δ Q ℓ v : ℝ} (hT : 0 ≤ T) (hL : 2 * (P + 1) * T + β ≤ L)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) (hv0 : 0 ≤ v) (hv : v ≤ m * (4 * Q + 2)) {N : ℕ}
    (hN : N ≠ 0) (hNK : 32 * (P + 1) * ℓ * (1 + m * (4 * Q + 2)) * L ^ 2 / δ ≤ N) :
    4 * (P + 1) * (ℓ * (1 + v) * T ^ 2 / N) ≤ δ / 8 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hTL : T ≤ L := by
    have : 0 ≤ (P : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT
    nlinarith
  rw [div_le_iff₀ hδ] at hNK
  rw [mul_div_assoc', div_le_iff₀ hN0]
  have h3 : 0 ≤ ℓ * (1 + m * (4 * Q + 2)) := mul_nonneg hℓ (by linarith)
  have h4 : 4 * (P + 1) * (ℓ * (1 + v) * T ^ 2) ≤
      4 * (P + 1) * (ℓ * (1 + m * (4 * Q + 2)) * L ^ 2) := by gcongr
  linarith

end ImpurityComplexity.Folds
