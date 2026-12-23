import ImpurityComplexity.OneFold
import ImpurityComplexity.AxisRule

/-!
# Theorem 1 for one fold: the error bound

`auxCorr` is the correlator of the impurity with a family of damped modes, written without any
reference to the bath. `continuous_one_fold`: for a sectorial density `Γ`, `O(log²(W/δ))` modes per
orbital suffice for the error `δ`, uniformly over all discrete baths that approximate `Γ`.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords DiscreteModel Thermofield Sectorial MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m L : ℕ} {β : ℝ} {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- Basis of impurity density matrices with the auxiliary modes. -/
abbrev AuxIx (m : ℕ) (J : Type*) := (Finset (Fin m) × Finset (Fin m)) × Finset (Lex (J ⊕ J))

/-- Generator of impurity and auxiliary modes, in real (`re`) or imaginary time. -/
noncomputable def auxGen (β : ℝ) (re : Bool) (h : IOp m) (lam : Fin m → ℂ) : Matrix (AuxIx m J) (AuxIx m J) ℂ :=
  ext _ (lgen re h) + ∑ k, G'.z re k • (efd (sp (pp m)) k * ef (sp (pp m)) k) +
    ∑ c : Fin (4 * m), ext _ (cl lam re (dec c) • eo (dd (dec c).2 (dag (dec c).1)) (lft (dec c).1) true) *
      (∑ k, G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0 k • ef (sp (pp m)) k +
        ∑ k, G'.y β re (dec c).1 (dec c).2 k • efd (sp (pp m)) k)

/-- Evolution along the contour. -/
noncomputable def auxProd (β : ℝ) (h₀ : IOp m) (l : List (Step m)) :
    Matrix (AuxIx m J) (AuxIx m J) ℂ :=
  l.foldr (fun s Y => ext _ (eo s.A s.left s.o) * exp ((s.t : ℂ) • auxGen G' β true s.h s.lam) * Y)
    (ext _ (eo 1 true false) * exp ((β : ℂ) • auxGen G' β false h₀ fun _ => 1) * 1)

/-- The unnormalized auxiliary correlator: impurity trace with the auxiliary modes empty. -/
noncomputable def auxVal (β : ℝ) (h₀ : IOp m) (l : List (Step m)) : ℂ :=
  fn (vac _ (vc 1)) (vac _ (vc 1)) (auxProd G' β h₀ l)

/-- **The auxiliary correlator.** -/
noncomputable def auxCorr (β : ℝ) (h₀ : IOp m) (l : List (Step m)) : ℂ :=
  auxVal G' β h₀ l / auxVal G' β h₀ []

lemma trace_Jb (D : DiscreteModel m L) : vc 1 ᵥ* Jb D β = vc 1 := by
  classical
  funext q
  obtain ⟨Y, hY⟩ := vc_surj (Pi.single q (1 : ℂ))
  have h : (vc 1 ᵥ* Jb D β) ⬝ᵥ vc Y = vc 1 ⬝ᵥ vc Y := by
    rw [← dotProduct_mulVec, Jb_vc, trace_vc, trace_vc, trace_kronecker, trace_ρb, mul_one]
  rw [hY] at h
  simpa using h

lemma small_eq_aux (D : DiscreteModel m L) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (Step m)) : small D G' β h₀ H hβ l = auxVal G' β h₀ l := by
  have e : full ((contour D G' l h₀ H hβ).map segS) = auxProd G' β h₀ l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have : full ((contour D G' (s :: l) h₀ H hβ).map segS) =
        ext _ (eo s.A s.left s.o) * exp ((s.t : ℂ) • auxGen G' β true s.h s.lam) *
          full ((contour D G' l h₀ H hβ).map segS) := rfl
      rw [this, ih]; rfl
  rw [small, e, auxVal]
  show fn (vac _ (vc 1 ᵥ* Jb D β)) _ _ = _
  rw [trace_Jb]; rfl

/-- `one_fold` in terms of `auxCorr`. -/
theorem one_fold' (D : DiscreteModel m L) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hβ : 0 < β) (l : List (Step m))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ} (hT : (l.map Step.t).sum ≤ T) (hη : 0 ≤ η)
    (hc : Fam.Close (physFam D) G' β T η) (hsmall : η * (4 * m * (T + β)) ^ 2 ≤ 1 / 4) :
    auxVal G' β h₀ [] ≠ 0 ∧
      ‖auxCorr G' β h₀ l - corr D β h₀ l‖ ≤ 4 * (η * (4 * m * (T + β)) ^ 2) := by
  have := one_fold D G' H hh hβ l hl hT hη hc hsmall
  rwa [small_eq_aux, small_eq_aux] at this

/-- **Dimension of the auxiliary model**: `4^(m(M+1))` for `M` nodes and `m` spin-orbitals. -/
lemma card_aux (m M : ℕ) : Fintype.card (AuxIx m (Lex (Fin M × Fin m))) = 4 ^ (m * (M + 1)) := by
  have h : Fintype.card (Lex (Lex (Fin M × Fin m) ⊕ Lex (Fin M × Fin m))) = 2 * (M * m) := by
    have h1 : Fintype.card (Lex (Fin M × Fin m)) = M * m := by
      rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [Fintype.card_lex, Fintype.card_sum, h1]; ring
  show Fintype.card ((Finset (Fin m) × Finset (Fin m)) × Finset (Lex _)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, h,
    Fintype.card_fin, ← pow_add, ← pow_add, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  congr 1; ring

/-! ## Continuous baths -/

/-- The kernel of the spectral density `Γ`. -/
noncomputable def KΓ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β s u : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  ∫ x : ℝ, (gu β u x * Complex.exp (-Complex.I * x * s)) • Γ x

/-- The discrete bath `D` reproduces the kernels of `Γ` up to `ε`. -/
def Approximates (D : DiscreteModel m L) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (β T ε : ℝ) : Prop :=
  ∀ α α' s u, 0 ≤ s → s ≤ T → 0 ≤ u → u ≤ β →
    ‖(physFam D).K β α α' s u - KΓ Γ β s u α α'‖ ≤ ε

/-- The auxiliary modes of a quadrature rule: `m` for each node. -/
noncomputable def ruleFam (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (l : List (ℂ × ℂ)) :
    Fam (Lex (Fin l.length × Fin m)) m where
  w k := (l.get (ofLex k).1).1
  a α k := if α = (ofLex k).2 then 1 else 0
  b α k := (l.get (ofLex k).1).2 * Γ (l.get (ofLex k).1).1 (ofLex k).2 α

lemma ruleFam_K (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (l : List (ℂ × ℂ)) (α α' : Fin m) (s u : ℝ) :
    (ruleFam Γ l).K β α α' s u =
      ruleSum l (fun z => (gu β u z * Complex.exp (-Complex.I * z * s)) • Γ z) α α' := by
  have h1 : (ruleFam Γ l).K β α α' s u = ∑ q : Fin l.length × Fin m,
      (if α = q.2 then 1 else 0) * ((l.get q.1).2 * Γ (l.get q.1).1 q.2 α') *
        (gu β u (l.get q.1).1 * Complex.exp (-Complex.I * (l.get q.1).1 * s)) := rfl
  have h2 : l = List.ofFn l.get := (List.ofFn_get l).symm
  have h3 : ruleSum l (fun z => (gu β u z * Complex.exp (-Complex.I * z * s)) • Γ z) =
      ∑ i, (l.get i).2 • ((gu β u (l.get i).1 * Complex.exp (-Complex.I * (l.get i).1 * s)) •
        Γ (l.get i).1) := by
    conv_lhs => rw [h2]
    exact ruleSum_ofFn _ _
  rw [h1, Fintype.sum_prod_type, h3, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ.symm]) (by simp)]
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp; ring

/-- **Theorem 1 for one fold, error bound.** For a sectorial spectral density `Γ` there is a constant
    `K` such that, for `W = 4m(T + β) ≥ 1` and `δ < 1/2`, a quadrature rule with at most
    `K log²(W/δ)` nodes in the lower half plane gives a correlator of the impurity with damped modes
    that is within `δ` of the correlator of every discrete bath that approximates `Γ`. -/
theorem continuous_one_fold {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) : ∃ K : ℝ, 0 < K ∧ ∀ β T δ : ℝ, 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (T + β) / δ) ^ 2 ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (L : ℕ) (D : DiscreteModel m L) (h₀ : IOp m) (l : List (Step m)),
          Approximates D Γ β T (δ / (8 * (4 * m * (T + β)) ^ 2)) →
          pp m * h₀ = h₀ * pp m → h₀.IsHermitian → (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
          (l.map Step.t).sum ≤ T →
          auxVal (ruleFam Γ q) β h₀ [] ≠ 0 ∧
            ‖auxCorr (ruleFam Γ q) β h₀ l - corr D β h₀ l‖ ≤ δ := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨25 * K, by positivity, fun β T δ hβ hT hδ hδ2 hW => ?_⟩
  set W : ℝ := 4 * m * (T + β) with hWdef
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
    have := one_fold' (ruleFam Γ q) D H hh hβ l hl hlT hη hc (by
      rw [← hWdef, hval]; linarith)
    rw [← hWdef, hval] at this
    refine ⟨this.1, this.2.trans_eq (by ring)⟩

end ImpurityComplexity.Exchange
