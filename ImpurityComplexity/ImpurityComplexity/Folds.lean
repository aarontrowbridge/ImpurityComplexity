import ImpurityComplexity.FoldsValue
import ImpurityComplexity.ContinuousBath

/-!
# Theorem 1 for several folds

`corrF` is the contour-ordered correlator on `P + 1` folds (`2(P + 1)` branches) with operators on
any fold and branch; `auxCorrF` is the correlator of the impurity copies with damped modes, written
without reference to the bath. `folds`: closeness of the one-fold kernels up to `η` gives the error
`4 η W²`, `W = 4 m (P + 1) (T + β)`. `theorem_one_folds`: for a sectorial positive density,
`O(log²(W/δ))` quadrature nodes suffice for the error `δ`, with a constant independent of the number
of folds. `card_auxF`: the auxiliary model has dimension `4^((P + 1) m (M + 1))`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {β : ℝ} {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- **The contour-ordered correlator of impurity and bath** in the thermal state of `H(h₀)`. -/
noncomputable def corrF (D : DiscreteModel m L) (β : ℝ) (h₀ : IOp m) (l : List (FStep m P)) : ℂ :=
  (Cw D l * heat (HW D h₀ fun _ => 1) β).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-! ## The auxiliary model -/

/-- Basis of the impurity copies with the auxiliary modes. -/
abbrev AuxIxF (m P : ℕ) (J : Type*) :=
  (Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset (Lex (Fin (P + 1) × Lex (J ⊕ J)))

/-- Generator of the impurity copies and auxiliary modes, in real (`re`) or imaginary time. -/
noncomputable def auxGenF (P : ℕ) (β : ℝ) (re : Bool) (h : IOp m) (lam : Fin m → ℂ) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  ext _ (LF P (sp (pp m)) re (lgen re h)) +
    ∑ k, fz G' P re k • (efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k) +
    ∑ c : Fin ((P + 1) * (4 * m)), ext _ (clF lam re (decF c).1 (dec (decF c).2) •
        dr (sp (pp m)) true (decF c).1
          (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)) *
      (∑ k, fx G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0 k •
          ef (Pr fun _ => sp (pp m)) k +
        ∑ k, fy G' β re (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2 k •
          efd (Pr fun _ => sp (pp m)) k)

/-- Evolution along the contour: steps, latest first, after the preparation on the first fold. -/
noncomputable def auxProdF (β : ℝ) (h₀ : IOp m) (l : List (FStep m P)) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  l.foldr (fun s Y => ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
      exp ((s.t : ℂ) • auxGenF G' P β true s.h s.lam) * Y)
    (ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false)) *
      exp ((β : ℂ) • auxGenF G' P β false h₀ fun _ => 1) * 1)

/-- The unnormalized auxiliary value: start on the ring of links `1` with empty modes, close every
    fold by the trace. -/
noncomputable def auxValF (β : ℝ) (h₀ : IOp m) (l : List (FStep m P)) : ℂ :=
  fn (vac _ (rr (Finset (Fin m)) (P + 1))) (vac _ (gg (1 : IOp m) fun _ => 1)) (auxProdF G' β h₀ l)

/-- **The auxiliary correlator**, with the sign that restores contour order. -/
noncomputable def auxCorrF (β : ℝ) (h₀ : IOp m) (l : List (FStep m P)) : ℂ :=
  sgnF l * (auxValF G' β h₀ l / auxValF G' β h₀ ([] : List (FStep m P)))

lemma small_eq_auxF (D : DiscreteModel m L) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (FStep m P)) : (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (full ((contourF D G' l h₀ H hβ).map segS)) = auxValF G' β h₀ l := by
  have e : full ((contourF D G' l h₀ H hβ).map segS) = auxProdF G' β h₀ l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have : full ((contourF D G' (s :: l) h₀ H hβ).map segS) =
        ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
          exp ((s.t : ℂ) • auxGenF G' P β true s.h s.lam) *
          full ((contourF D G' l h₀ H hβ).map segS) := rfl
      rw [this, ih]; rfl
  rw [e, auxValF]
  show fn (vac _ (rr (Occ m L) (P + 1) ᵥ* JF D β P)) _ _ = _
  rw [rr_JF]; rfl

/-- **Dimension of the auxiliary model**: `4^(p m (M + 1))` for `p = P + 1` folds, `M` nodes and `m`
    spin-orbitals. -/
theorem card_auxF (m P M : ℕ) :
    Fintype.card (AuxIxF m P (Lex (Fin M × Fin m))) = 4 ^ ((P + 1) * m * (M + 1)) := by
  have h1 : Fintype.card (Lex (Fin M × Fin m)) = M * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h : Fintype.card (Lex (Fin (P + 1) × Lex (Lex (Fin M × Fin m) ⊕ Lex (Fin M × Fin m)))) =
      (P + 1) * (2 * (M * m)) := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, h1,
      Fintype.card_fin]; ring
  rw [Fintype.card_prod, Fintype.card_finset, h, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_add, ← pow_mul, ← pow_add,
    show 4 = 2 ^ 2 from rfl, ← pow_mul]
  congr 1; ring

/-! ## Discrete baths -/

lemma sign_out {s : ℂ} (h : s * s = 1) (x c z : ℂ) :
    s * x - c / z = s * (x - s * c / z) := by
  linear_combination (c / z) * h

/-- **Theorem 1 for `P + 1` folds and a discrete bath.** If the damped modes `G'` reproduce the bath
    kernels up to `η`, the auxiliary correlator equals the contour-ordered one up to `4 η W²`, where
    `W = 4 m (P + 1) (T + β)`. -/
theorem folds (D : DiscreteModel m L) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hβ : 0 < β) (l : List (FStep m P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ} (hT : (l.map fun s => s.t).sum ≤ T)
    (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF G' β h₀ l - corrF D β h₀ l‖ ≤ 4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hW
  set p : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hp
  set Z : ℝ := (Zb D β)⁻¹ * p with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m P), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have main : ∀ l' : List (FStep m P), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValF G' β h₀ l' - sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) := by
    intro l' hl' hT'
    have h0 := hs0 l'
    have h1 := exchange (contourF D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_boundF D G' H hh hβ l' hl') (kb_contourF D G' hc hη hβ.le H l' hT')
    rw [contourF_value, small_eq_auxF] at h1
    refine h1.trans ?_
    rw [Wt_contourF]
    have : (4 * m * (P + 1) * ((l'.map fun s => s.t).sum + β)) ^ 2 ≤ W ^ 2 := by
      rw [hW]; gcongr
    gcongr
  have e : ∀ l' : List (FStep m P), (Cw D l' * thermal D β h₀).trace =
      ((Zb D β : ℂ))⁻¹ * (Cw D l' * heat (HW D h₀ fun _ => 1) β).trace := by
    intro l'; rw [thermal, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hC0 : Cw D ([] : List (FStep m P)) = 1 := Cw_nil D
  have e0 : (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace = (Z : ℂ) := by
    rw [e, hC0, Matrix.one_mul, him, hZ]; push_cast; rfl
  have hcorr : corrF D β h₀ l = (Cw D l * thermal D β h₀).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrF, hC0, Matrix.one_mul, mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  have hle : ‖sgnF l * (Cw D l * thermal D β h₀).trace‖ ≤ Z := by
    rw [← contourF_value D G' h₀ H hβ.le l]
    exact sys_boundF D G' H hh hβ l hl _ (bare_sysWord _)
  obtain ⟨k1, k2⟩ := ratio_stability (N := sgnF l * (Cw D l * thermal D β h₀).trace)
    (N_tilde := auxValF G' β h₀ l) (Z_tilde := auxValF G' β h₀ ([] : List (FStep m P))) hZpos
    (by positivity : 0 ≤ η * W ^ 2) hsmall
    (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
      exact (div_le_one hZpos).mpr hle)
    (by rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]; exact main l hl hT)
    (by
      have h1 := main [] (by simp) (by simpa using (hs0 l).trans hT)
      rw [e0] at h1
      have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
      rw [h2, one_mul] at h1
      rw [div_le_iff₀ hZpos, mul_comm (Real.exp _ - 1)]
      exact h1)
  refine ⟨k1, ?_⟩
  have e1 : auxCorrF G' β h₀ l - corrF D β h₀ l = sgnF l * (auxValF G' β h₀ l /
      auxValF G' β h₀ ([] : List (FStep m P)) -
        sgnF l * (Cw D l * thermal D β h₀).trace / (Z : ℂ)) := by
    rw [auxCorrF, hcorr]
    exact sign_out (sgnF_sq l) _ _ _
  rw [e1, norm_mul, norm_sgnF, one_mul]
  exact k2

/-! ## Continuous baths -/

/-- **Theorem 1 for several folds, error bound.** For a sectorial spectral density `Γ` there is a constant
    `K` such that, for `W = 4m(P + 1)(T + β) ≥ 1` and `δ < 1/2`, a quadrature rule with at most
    `K log²(W/δ)` nodes in the lower half plane gives a correlator of the impurity with damped modes
    that is within `δ` of the correlator of every discrete bath that approximates `Γ`. -/
theorem continuous_folds {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (L : ℕ) (D : DiscreteModel m L) (h₀ : IOp m) (l : List (FStep m P)),
          Approximates D Γ β T (δ / (8 * (4 * m * (P + 1) * (T + β)) ^ 2)) →
          pp m * h₀ = h₀ * pp m → h₀.IsHermitian → (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
          (l.map fun s => s.t).sum ≤ T →
          auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ‖auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l‖ ≤ δ := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨25 * K, by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hW0 : 0 < W := by linarith
  set ε : ℝ := δ / (8 * W ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    rw [hε, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨q, h1, h2, -, h4⟩ := hq ε hε0 hε1
  refine ⟨q, ?_, fun p hp => (h2 p hp).2.1, ?_⟩
  · refine h1.trans ?_
    have hx : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
    have hx0 : 0 < W / δ := by positivity
    have hlog : Real.log (1 / ε) ≤ 5 * Real.log (W / δ) := by
      have e : (5 : ℝ) * Real.log (W / δ) = Real.log ((W / δ) ^ 5) := by rw [Real.log_pow]; norm_num
      rw [e]
      refine Real.log_le_log (by positivity) ?_
      have e2 : 1 / ε = 8 * W ^ 2 / δ := by rw [hε, one_div_div]
      have e3 : (W / δ) ^ 5 = (W / δ) ^ 3 * (W / δ) ^ 2 := by ring
      have e4 : (8 : ℝ) ≤ (W / δ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      have e5 : W ^ 2 / δ ≤ (W / δ) ^ 2 := by
        rw [div_pow, div_le_div_iff_of_pos_left (by positivity) hδ (by positivity)]
        nlinarith
      calc 1 / ε = 8 * (W ^ 2 / δ) := by rw [e2]; ring
        _ ≤ _ := by rw [e3]; gcongr
    have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε0]; linarith)
    calc K * Real.log (1 / ε) ^ 2 ≤ K * (5 * Real.log (W / δ)) ^ 2 := by gcongr
      _ = _ := by ring
  · intro L D h₀ l hD H hh hl hlT
    have hη : (0 : ℝ) ≤ 2 * ε := by positivity
    have hval : 2 * ε * W ^ 2 = δ / 4 := by rw [hε]; field_simp; norm_num
    have hc : Fam.Close (physFam D) (ruleFam Γ q) β T (2 * ε) := by
      intro α α' s u hs hsT hu huβ
      have a1 := hD α α' s u hs hsT hu huβ
      obtain ⟨-, a2⟩ := h4 _ (adm_kernel hu huβ hs)
      have a3 : ‖KΓ Γ β s u α α' - (ruleFam Γ q).K β α α' s u‖ ≤ ε := by
        rw [ruleFam_K, ← Matrix.sub_apply]
        exact (norm_apply_le_l2_opNorm _ α α').trans a2
      calc _ = ‖((ruleFam Γ q).K β α α' s u - KΓ Γ β s u α α') +
            (KΓ Γ β s u α α' - (physFam D).K β α α' s u)‖ := by congr 1; ring
        _ ≤ ε + ε := norm_add_le_of_le (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
        _ = _ := by ring
    have := folds (ruleFam Γ q) D H hh hβ l hl hlT hη hc (by
      rw [← hWdef, hval]; linarith)
    rw [← hWdef, hval] at this
    refine ⟨this.1, this.2.trans_eq (by ring)⟩

/-- `c` is the correlator of the continuous bath `Γ`: the limit of the correlators of discrete baths
    that approximate `Γ`. -/
def IsCorrF (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T : ℝ) (h₀ : IOp m) (l : List (FStep m P))
    (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
    ‖corrF D β h₀ l - c‖ ≤ κ

lemma IsCorrF.unique {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) {β T : ℝ} {h₀ : IOp m} {l : List (FStep m P)} {c c' : ℂ}
    (h : IsCorrF Γ β T h₀ l c) (h' : IsCorrF Γ β T h₀ l c') : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε, hε, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨ε', hε', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min hε hε')
  rw [dist_eq_norm]
  calc ‖c - c'‖ = ‖(c - corrF D β h₀ l) + (corrF D β h₀ l - c')‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_add_le_of_le
        (by rw [norm_sub_rev]; exact h L D (hD.mono (min_le_left _ _)))
        (h' L D (hD.mono (min_le_right _ _)))
    _ = κ := by ring

/-- **Theorem 1 for several folds.** Let the spectral density `Γ` be sectorial and positive on the real
    axis. The correlator of the continuous bath exists, and with at most `K log²(W/δ)` quadrature
    nodes in the lower half plane, `W = 4m(P + 1)(T + β) ≥ 1`, the correlator of the impurity with `2m`
    damped modes per node equals it up to `δ < 1/2`. `K` depends only on `Γ`, not on the number `P + 1` of folds. -/
theorem theorem_one_folds {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
          ∃ c, IsCorrF Γ β T h₀ l c ∧ auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ := by
  have hi : Integrable fun x : ℝ => Γ x := by
    obtain ⟨_, -, hq⟩ := quadrature G
    obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
    have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
    simpa using this
  obtain ⟨K, hK, hmain⟩ := continuous_folds G
  refine ⟨K, hK, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := hmain P β T δ hβ hT hδ hδ2 hW
  refine ⟨q, h1, h2, fun h₀ l H hh hl hlT => ?_⟩
  have hW0 : (0 : ℝ) < 4 * m * (P + 1) * (T + β) := by linarith
  -- approximants of every quality
  have hd : ∀ n : ℕ, ∃ z : ℂ, ∃ ε > 0, ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
      ‖z - corrF D β h₀ l‖ ≤ 1 / (n + 3) := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 3) := by positivity
    have hn2 : (1 : ℝ) / (n + 3) < 1 / 2 := by
      refine one_div_lt_one_div_of_lt (by norm_num) ?_
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨q', -, -, h⟩ := hmain P β T _ hβ hT hn hn2 hW
    exact ⟨auxCorrF (ruleFam Γ q') β h₀ l, _, by positivity,
      fun L D hD => (h L D h₀ l hD H hh hl hlT).2⟩
  choose z ε hε hz using hd
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n k N hn hk
      obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min (hε n) (hε k))
      have a1 := hz n L D (hD.mono (min_le_left _ _))
      have a2 := hz k L D (hD.mono (min_le_right _ _))
      have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 3) ≤ 1 / (N + 1) := fun j hj => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [dist_eq_norm]
      calc ‖z n - z k‖ = ‖(z n - corrF D β h₀ l) - (z k - corrF D β h₀ l)‖ := by congr 1; ring
        _ ≤ 1 / (N + 1) + 1 / (N + 1) := norm_sub_le_of_le (a1.trans (b n hn)) (a2.trans (b k hk))
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcorr : IsCorrF Γ β T h₀ l c := by
    intro κ hκ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
    obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
    set n := max N N' with hn
    refine ⟨ε n, hε n, fun L D hD => ?_⟩
    have a1 := hz n L D hD
    have a2 := (hN n (le_max_left _ _)).le
    rw [dist_eq_norm] at a2
    have a3 : (1 : ℝ) / (n + 3) ≤ κ / 2 := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hN'.le
      have : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right N N'
      linarith
    calc ‖corrF D β h₀ l - c‖ = ‖(z n - c) - (z n - corrF D β h₀ l)‖ := by congr 1; ring
      _ ≤ κ / 2 + κ / 2 := norm_sub_le_of_le a2 (a1.trans a3)
      _ = κ := by ring
  refine ⟨c, hcorr, ?_, ?_⟩
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (show 0 < δ / (8 * (4 * m * (P + 1) * (T + β)) ^ 2) by positivity)
    exact (h3 L D h₀ l hD H hh hl hlT).1
  · refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨ε', hε', h⟩ := hcorr κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T)
      (lt_min hε' (show 0 < δ / (8 * (4 * m * (P + 1) * (T + β)) ^ 2) by positivity))
    have a1 := (h3 L D h₀ l (hD.mono (min_le_right _ _)) H hh hl hlT).2
    have a2 := h L D (hD.mono (min_le_left _ _))
    calc _ = ‖(auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l) + (corrF D β h₀ l - c)‖ := by
          congr 1; ring
      _ ≤ δ + κ := norm_add_le_of_le a1 a2

end ImpurityComplexity.Folds
