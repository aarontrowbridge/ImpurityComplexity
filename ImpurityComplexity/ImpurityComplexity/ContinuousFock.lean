import ImpurityComplexity.ContinuousFockTensor
import ImpurityComplexity.ContinuousGapSpec
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The fermionic Fock space over a measure space

`FockSp μ` is the Hilbert sum over `n` of the antisymmetric functions in `L²(Xⁿ)`. `annih f`
annihilates and `creat f` creates a quantum in the state `f ∈ L²(X)`, `vac` is the vacuum. They
satisfy the canonical anticommutation relations (`annih_creat`, `annih_annih`), and the states
`creat f₁ ⋯ creat fₙ vac` span a dense subspace (`fock_ext`). `bathEnergy w` is the operator that
multiplies functions of `n` quanta by `w x₁ + ⋯ + w xₙ`, on its natural domain.
-/

namespace ImpurityComplexity.ContFock

set_option linter.unusedSectionVars false

open MeasureTheory ComplexConjugate Equiv ContinuousLinearMap ContGap GappedHam
open scoped InnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}

/-- The sign of a permutation as a complex number. -/
noncomputable def sg (σ : Perm (Fin n)) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

lemma sg_mul (σ τ : Perm (Fin n)) : sg (σ * τ) = sg σ * sg τ := by
  simp [sg]

lemma sg_sq (σ : Perm (Fin n)) : sg σ * sg σ = 1 := by
  rw [← sg_mul, sg, Perm.sign_mul, ← sq, Int.units_sq]; simp

lemma sg_inv (σ : Perm (Fin n)) : sg σ⁻¹ = sg σ := by simp [sg]

lemma conj_sg (σ : Perm (Fin n)) : conj (sg σ) = sg σ := by simp [sg]

lemma sg_tail (σ : Perm (Fin n)) : sg (tail σ) = sg σ := by rw [sg, sign_tail, sg]

lemma sg_cyc (k : Fin (n + 1)) : sg (cyc k) = (-1) ^ (k : ℕ) := by rw [sg, sign_cyc]; simp

variable (μ) in
/-- The antisymmetric functions of `n` quanta. -/
noncomputable def anti (n : ℕ) : Submodule ℂ (Tup μ n) where
  carrier := {ψ | ∀ σ, perm σ ψ = sg σ • ψ}
  add_mem' := fun {ψ φ} h1 h2 σ => by rw [map_add, h1 σ, h2 σ, smul_add]
  zero_mem' := fun σ => by rw [map_zero, smul_zero]
  smul_mem' := fun c ψ h σ => by rw [map_smul, h σ, smul_comm]

lemma isClosed_anti : IsClosed (anti μ n : Set (Tup μ n)) := by
  have h : (anti μ n : Set (Tup μ n)) = ⋂ σ, {ψ | perm σ ψ = sg σ • ψ} := by
    ext ψ; simp [anti]
  rw [h]
  exact isClosed_iInter fun σ => isClosed_eq (perm σ).continuous (continuous_const_smul _)

instance : CompleteSpace (anti μ n) := isClosed_anti.completeSpace_coe

/-! ## One quantum more or less -/

/-- `n + 1` antisymmetrized quanta from `f` and `n` quanta, times `n + 1`. -/
noncomputable def wedge (f : Lp ℂ 2 μ) : Tup μ n →L[ℂ] Tup μ (n + 1) :=
  ∑ k, sg (cyc k) • (perm (cyc k) ∘L tens f)

lemma wedge_apply (f : Lp ℂ 2 μ) (ψ : Tup μ n) :
    wedge f ψ = ∑ k, sg (cyc k) • perm (cyc k) (tens f ψ) := by
  rw [wedge, sum_apply]; rfl

/-- Contraction of the first quantum with `f`. -/
noncomputable def contr (f : Lp ℂ 2 μ) : Tup μ (n + 1) →L[ℂ] Tup μ n := adjoint (tens f)

lemma contr_tens (f g : Lp ℂ 2 μ) (ψ : Tup μ n) : contr f (tens g ψ) = ⟪f, g⟫_ℂ • ψ := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [contr, adjoint_inner_right, inner_tens, inner_smul_right]

lemma contr_perm_tail (σ : Perm (Fin n)) (f : Lp ℂ 2 μ) (ψ : Tup μ (n + 1)) :
    contr f (perm (tail σ) ψ) = perm σ (contr f ψ) := by
  refine congrArg (fun S : Tup μ (n + 1) →L[ℂ] Tup μ n => S ψ)
    (tup_hom_ext (S := contr f ∘L perm (tail σ)) (T := perm σ ∘L contr f) fun g φ => ?_)
  show contr f (perm (tail σ) (tens g φ)) = perm σ (contr f (tens g φ))
  rw [perm_tail_tens, contr_tens, contr_tens, map_smul]

lemma contr_mem {f : Lp ℂ 2 μ} {ψ : Tup μ (n + 1)} (h : ψ ∈ anti μ (n + 1)) :
    contr f ψ ∈ anti μ n := fun σ => by
  rw [← contr_perm_tail, h, map_smul, sg_tail]

lemma wedge_mem {f : Lp ℂ 2 μ} {ψ : Tup μ n} (h : ψ ∈ anti μ n) : wedge f ψ ∈ anti μ (n + 1) := by
  intro σ
  rw [wedge_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  obtain ⟨τ, hτ⟩ := exists_tail (σ * cyc k)
  rw [Perm.mul_apply, cyc_zero] at hτ
  rw [map_smul, perm_mul, hτ, ← perm_mul, perm_tail_tens, h, map_smul, map_smul, smul_smul,
    smul_smul]
  congr 1
  have h1 := congrArg sg hτ
  rw [sg_mul, sg_mul, sg_tail] at h1
  calc sg (cyc k) * sg τ = (sg σ * sg σ) * sg (cyc k) * sg τ := by rw [sg_sq, one_mul]
    _ = sg σ * (sg σ * sg (cyc k)) * sg τ := by ring
    _ = sg σ * sg (cyc (σ k)) * (sg τ * sg τ) := by rw [h1]; ring
    _ = _ := by rw [sg_sq, mul_one]

lemma inner_wedge (f : Lp ℂ 2 μ) (ψ : Tup μ n) {Φ : Tup μ (n + 1)} (h : Φ ∈ anti μ (n + 1)) :
    ⟪Φ, wedge f ψ⟫_ℂ = (n + 1 : ℂ) * ⟪contr f Φ, ψ⟫_ℂ := by
  rw [wedge_apply, inner_sum]
  have h1 : ∀ k : Fin (n + 1), ⟪Φ, sg (cyc k) • perm (cyc k) (tens f ψ)⟫_ℂ = ⟪contr f Φ, ψ⟫_ℂ :=
    fun k => by
      have h2 := inner_perm (cyc k)⁻¹ Φ (tens f ψ)
      rw [inv_inv, h, sg_inv, inner_smul_left, conj_sg] at h2
      rw [inner_smul_right, ← h2, ← mul_assoc, sg_sq, one_mul, contr, adjoint_inner_left]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- The anticommutation relation on all functions. -/
lemma contr_wedge (f g : Lp ℂ 2 μ) (ψ : Tup μ (n + 1)) :
    contr f (wedge g ψ) = ⟪f, g⟫_ℂ • ψ - wedge g (contr f ψ) := by
  refine congrArg (fun S : Tup μ (n + 1) →L[ℂ] Tup μ (n + 1) => S ψ)
    (tup_hom_ext (S := contr f ∘L wedge g) (T := ⟪f, g⟫_ℂ • 1 - wedge g ∘L contr f) fun h φ => ?_)
  show contr f (wedge g (tens h φ)) = ⟪f, g⟫_ℂ • tens h φ - wedge g (contr f (tens h φ))
  rw [wedge_apply, Fin.sum_univ_succ, map_add, map_sum, contr_tens, map_smul, wedge_apply]
  have h0 : cyc (0 : Fin (n + 1 + 1)) = 1 := by rw [cyc, Fin.cycleRange_zero]; rfl
  have h1 : ∀ j : Fin (n + 1), contr f (sg (cyc j.succ) • perm (cyc j.succ) (tens g (tens h φ))) =
      -(sg (cyc j) • perm (cyc j) (tens g (⟪f, h⟫_ℂ • φ))) := fun j => by
    rw [perm_cyc_succ, map_smul, contr_tens, map_smul, map_smul, sg_cyc, sg_cyc, Fin.val_succ,
      pow_succ, mul_neg_one, neg_smul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_neg_distrib, h0, perm_one, contr_tens,
    sub_eq_add_neg]
  congr 1
  rw [sg]; simp

lemma contr_wedge_zero (f g : Lp ℂ 2 μ) (ψ : Tup μ 0) :
    contr f (wedge g ψ) = ⟪f, g⟫_ℂ • ψ := by
  rw [wedge_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : cyc (0 : Fin (0 + 1)) = 1 := by rw [cyc, Fin.cycleRange_zero]; rfl
  rw [h0, perm_one, map_smul, contr_tens, sg]; simp

lemma contr_contr (f g : Lp ℂ 2 μ) {ψ : Tup μ (n + 1 + 1)} (h : ψ ∈ anti μ (n + 1 + 1)) :
    contr f (contr g ψ) = -contr g (contr f ψ) := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [inner_neg_right, contr, adjoint_inner_right, contr, adjoint_inner_right, contr,
    adjoint_inner_right, contr, adjoint_inner_right, ← perm_swap f g φ, inner_perm]
  have h1 : cyc (1 : Fin (n + 1 + 1)) = cyc (Fin.succ 0) := rfl
  rw [h, sg_inv, inner_smul_right, sg_cyc]
  simp

/-- The annihilator of `f` from `n + 1` to `n` quanta. -/
noncomputable def an (n : ℕ) (f : Lp ℂ 2 μ) : anti μ (n + 1) →L[ℂ] anti μ n :=
  (((√(n + 1) : ℝ) : ℂ) • (contr f ∘L (anti μ (n + 1)).subtypeL)).codRestrict _ fun ψ =>
    (anti μ n).smul_mem _ (contr_mem ψ.2)

/-- The creator of `f` from `n` to `n + 1` quanta. -/
noncomputable def cr (n : ℕ) (f : Lp ℂ 2 μ) : anti μ n →L[ℂ] anti μ (n + 1) :=
  ((((√(n + 1))⁻¹ : ℝ) : ℂ) • (wedge f ∘L (anti μ n).subtypeL)).codRestrict _ fun ψ =>
    (anti μ (n + 1)).smul_mem _ (wedge_mem ψ.2)

lemma coe_an (f : Lp ℂ 2 μ) (ψ : anti μ (n + 1)) :
    (an n f ψ : Tup μ n) = ((√(n + 1) : ℝ) : ℂ) • contr f ψ := rfl

lemma coe_cr (f : Lp ℂ 2 μ) (ψ : anti μ n) :
    (cr n f ψ : Tup μ (n + 1)) = (((√(n + 1))⁻¹ : ℝ) : ℂ) • wedge f ψ := rfl

lemma sqrt_ne (n : ℕ) : ((√(n + 1) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'

lemma inner_cr (f : Lp ℂ 2 μ) (Φ : anti μ (n + 1)) (ψ : anti μ n) :
    ⟪Φ, cr n f ψ⟫_ℂ = ⟪an n f Φ, ψ⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_an, coe_cr, inner_smul_right, inner_smul_left,
    inner_wedge f _ Φ.2, Complex.conj_ofReal, ← mul_assoc]
  congr 1
  have h : (n + 1 : ℂ) = ((√(n + 1) : ℝ) : ℂ) * ((√(n + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  rw [h, Complex.ofReal_inv, inv_mul_cancel_left₀ (sqrt_ne n)]

lemma an_cr (f g : Lp ℂ 2 μ) (ψ : anti μ (n + 1)) :
    an (n + 1) f (cr (n + 1) g ψ) = ⟪f, g⟫_ℂ • ψ - cr n g (an n f ψ) := by
  refine Subtype.ext ?_
  rw [coe_an, coe_cr, map_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (sqrt_ne _),
    one_smul, contr_wedge, Submodule.coe_sub, coe_cr, coe_an, map_smul, smul_smul,
    Complex.ofReal_inv, inv_mul_cancel₀ (sqrt_ne _), one_smul]
  rfl

lemma an_cr_zero (f g : Lp ℂ 2 μ) (ψ : anti μ 0) : an 0 f (cr 0 g ψ) = ⟪f, g⟫_ℂ • ψ := by
  refine Subtype.ext ?_
  rw [coe_an, coe_cr, map_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (sqrt_ne _),
    one_smul, contr_wedge_zero]
  rfl

lemma an_an (f g : Lp ℂ 2 μ) (ψ : anti μ (n + 1 + 1)) :
    an n f (an (n + 1) g ψ) = -an n g (an (n + 1) f ψ) := by
  refine Subtype.ext ?_
  rw [coe_an, coe_an, map_smul, contr_contr f g ψ.2, Submodule.coe_neg, coe_an, coe_an, map_smul,
    smul_neg, smul_neg]

omit [IsFiniteMeasure μ] in
lemma inner_smul_self_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : Lp ℂ 2 μ) (x : V) : (⟪⟪f, f⟫_ℂ • x, x⟫_ℂ).re = ‖f‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, map_pow]
  simp only [Complex.coe_algebraMap, Complex.conj_ofReal]
  norm_cast

lemma norm_cr_le (f : Lp ℂ 2 μ) (ψ : anti μ n) : ‖cr n f ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  have h1 : ⟪cr n f ψ, cr n f ψ⟫_ℂ = ⟪an n f (cr n f ψ), ψ⟫_ℂ := inner_cr f _ ψ
  have h2 : (‖cr n f ψ‖ ^ 2 : ℝ) ≤ ‖f‖ ^ 2 * ‖ψ‖ ^ 2 := by
    have h3 : (‖cr n f ψ‖ ^ 2 : ℝ) = (⟪an n f (cr n f ψ), ψ⟫_ℂ).re := by
      rw [← h1, inner_self_eq_norm_sq_to_K]; norm_cast
    have h4 : (⟪⟪f, f⟫_ℂ • ψ, ψ⟫_ℂ).re = ‖f‖ ^ 2 * ‖ψ‖ ^ 2 := inner_smul_self_left f ψ
    rw [h3]
    cases n with
    | zero => rw [an_cr_zero, h4]
    | succ n =>
      rw [an_cr, inner_sub_left, Complex.sub_re, h4]
      have h5 : 0 ≤ (⟪cr n f (an n f ψ), ψ⟫_ℂ).re := by
        rw [← inner_conj_symm, inner_cr, inner_self_eq_norm_sq_to_K, Complex.conj_re]
        norm_cast; exact sq_nonneg _
      linarith
  rw [← mul_pow] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

lemma norm_an_le (f : Lp ℂ 2 μ) (Φ : anti μ (n + 1)) : ‖an n f Φ‖ ≤ ‖f‖ * ‖Φ‖ := by
  rcases (norm_nonneg (an n f Φ)).eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    have h1 : ‖an n f Φ‖ * ‖an n f Φ‖ = ‖⟪Φ, cr n f (an n f Φ)⟫_ℂ‖ := by
      rw [inner_cr, inner_self_eq_norm_sq_to_K, ← sq]; simp
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖Φ‖ * ‖cr n f (an n f Φ)‖ ≤ ‖Φ‖ * (‖f‖ * ‖an n f Φ‖) :=
          mul_le_mul_of_nonneg_left (norm_cr_le f _) (norm_nonneg _)
      _ = _ := by ring

/-! ## The Fock space -/

variable (μ) in
/-- The fermionic Fock space: the Hilbert sum of the antisymmetric functions of `n` quanta. -/
abbrev FockSp := lp (fun n : ℕ => anti μ n) 2

lemma summable_sq (ψ : FockSp μ) : Summable fun n => ‖ψ n‖ ^ 2 := by
  have := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa using this

lemma memℓp_of {ψ : ∀ n, anti μ n} (h : Summable fun n => ‖ψ n‖ ^ 2) : Memℓp ψ 2 := by
  refine memℓp_gen ?_
  simpa using h

lemma norm_sq_fock (ψ : FockSp μ) : ‖ψ‖ ^ 2 = ∑' n, ‖ψ n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  simpa using this

/-- The annihilator of a quantum in the state `f`. -/
noncomputable def annih (f : Lp ℂ 2 μ) : FockSp μ →L[ℂ] FockSp μ :=
  have hs : ∀ ψ : FockSp μ, Summable fun n => ‖an n f (ψ (n + 1))‖ ^ 2 := fun ψ =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_an_le f (ψ (n + 1))) 2
        rwa [mul_pow] at this)
      (((summable_nat_add_iff 1).mpr (summable_sq ψ)).mul_left (‖f‖ ^ 2))
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun n => an n f (ψ (n + 1)), memℓp_of (hs ψ)⟩
      map_add' := fun ψ φ => by
        ext1; funext n
        show an n f (ψ (n + 1) + φ (n + 1)) = _
        rw [map_add]; rfl
      map_smul' := fun c ψ => by
        ext1; funext n
        show an n f (c • ψ (n + 1)) = _
        rw [map_smul]; rfl } ‖f‖ fun ψ => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_fock, norm_sq_fock ψ, ← tsum_mul_left]
    rw [((summable_sq ψ).mul_left (‖f‖ ^ 2)).tsum_eq_zero_add]
    refine le_add_of_nonneg_of_le (by positivity) ((hs ψ).tsum_le_tsum (fun n => ?_)
      ((summable_nat_add_iff 1).mpr ((summable_sq ψ).mul_left (‖f‖ ^ 2))))
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_an_le f (ψ (n + 1))) 2
    rwa [mul_pow] at this

lemma annih_apply (f : Lp ℂ 2 μ) (ψ : FockSp μ) (n : ℕ) : annih f ψ n = an n f (ψ (n + 1)) := rfl

/-- The creator of a quantum in the state `f`. -/
noncomputable def creat (f : Lp ℂ 2 μ) : FockSp μ →L[ℂ] FockSp μ := adjoint (annih f)

lemma star_annih (f : Lp ℂ 2 μ) : star (annih f) = creat f := star_eq_adjoint _

lemma star_creat (f : Lp ℂ 2 μ) : star (creat f) = annih f := by
  rw [star_eq_adjoint, creat, adjoint_adjoint]

lemma inner_single (n : ℕ) (φ : anti μ n) (ψ : FockSp μ) :
    ⟪(lp.single 2 n φ : FockSp μ), ψ⟫_ℂ = ⟪φ, ψ n⟫_ℂ :=
  lp.inner_single_left (𝕜 := ℂ) (G := fun n : ℕ => anti μ n) n φ ψ

lemma creat_succ (f : Lp ℂ 2 μ) (ψ : FockSp μ) (n : ℕ) : creat f ψ (n + 1) = cr n f (ψ n) := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [← inner_single (n + 1) φ, creat, adjoint_inner_right, inner_cr, ← inner_single n]
  congr 1
  ext1; funext k
  rw [annih_apply]
  by_cases hk : k = n
  · subst hk; rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hk, lp.single_apply_ne _ _ _ (by omega), map_zero]

lemma creat_zero (f : Lp ℂ 2 μ) (ψ : FockSp μ) : creat f ψ 0 = 0 := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [← inner_single 0 φ, creat, adjoint_inner_right, inner_zero_right]
  have : annih f (lp.single 2 0 φ) = 0 := by
    ext1; funext k
    rw [annih_apply, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k), map_zero]; rfl
  rw [this, inner_zero_left]

/-- `b(f) b(g)† + b(g)† b(f) = ⟨f, g⟩`. -/
theorem annih_creat (f g : Lp ℂ 2 μ) (ψ : FockSp μ) :
    annih f (creat g ψ) = ⟪f, g⟫_ℂ • ψ - creat g (annih f ψ) := by
  ext1; funext n
  show an n f (creat g ψ (n + 1)) = ⟪f, g⟫_ℂ • ψ n - creat g (annih f ψ) n
  rw [creat_succ]
  cases n with
  | zero => rw [creat_zero, sub_zero, an_cr_zero]
  | succ n => rw [creat_succ, an_cr, annih_apply]

/-- `b(f) b(g) = - b(g) b(f)`. -/
theorem annih_annih (f g : Lp ℂ 2 μ) (ψ : FockSp μ) :
    annih f (annih g ψ) = -annih g (annih f ψ) := by
  ext1; funext n
  exact an_an f g (ψ (n + 1 + 1))

theorem creat_creat (f g : Lp ℂ 2 μ) (ψ : FockSp μ) :
    creat f (creat g ψ) = -creat g (creat f ψ) := by
  refine ext_inner_left ℂ fun φ => ?_
  rw [inner_neg_right]
  simp only [creat, adjoint_inner_right]
  rw [annih_annih, inner_neg_left]

lemma cr_add (f g : Lp ℂ 2 μ) (ψ : anti μ n) : cr n (f + g) ψ = cr n f ψ + cr n g ψ := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_cr, coe_cr, coe_cr, ← smul_add]
  congr 1
  simp only [wedge_apply, map_add, add_apply, smul_add, Finset.sum_add_distrib]

lemma cr_smul (c : ℂ) (f : Lp ℂ 2 μ) (ψ : anti μ n) : cr n (c • f) ψ = c • cr n f ψ := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_cr, coe_cr, smul_comm c]
  congr 1
  simp only [wedge_apply, map_smul, smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

lemma creat_ext {A B : FockSp μ} (h0 : A 0 = B 0) (h : ∀ n, A (n + 1) = B (n + 1)) : A = B := by
  ext1; funext n
  cases n with
  | zero => exact h0
  | succ n => exact h n

lemma creat_add (f g : Lp ℂ 2 μ) (ψ : FockSp μ) : creat (f + g) ψ = creat f ψ + creat g ψ := by
  refine creat_ext ?_ fun n => ?_
  · show _ = creat f ψ 0 + creat g ψ 0
    rw [creat_zero, creat_zero, creat_zero, add_zero]
  · show _ = creat f ψ (n + 1) + creat g ψ (n + 1)
    rw [creat_succ, creat_succ, creat_succ, cr_add]

lemma creat_smul (c : ℂ) (f : Lp ℂ 2 μ) (ψ : FockSp μ) : creat (c • f) ψ = c • creat f ψ := by
  refine creat_ext ?_ fun n => ?_
  · show _ = c • creat f ψ 0
    rw [creat_zero, creat_zero, smul_zero]
  · show _ = c • creat f ψ (n + 1)
    rw [creat_succ, creat_succ, cr_smul]

/-- `creat` as a linear map in the state of the quantum. -/
noncomputable def creatₗ (ψ : FockSp μ) : Lp ℂ 2 μ →ₗ[ℂ] FockSp μ where
  toFun f := creat f ψ
  map_add' f g := creat_add f g ψ
  map_smul' c f := creat_smul c f ψ

lemma creat_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → Lp ℂ 2 μ) (ψ : FockSp μ) :
    creat (∑ i ∈ s, c i • f i) ψ = ∑ i ∈ s, c i • creat (f i) ψ := by
  have h := map_sum (creatₗ ψ) (fun i => c i • f i) s
  simp only [map_smul] at h
  exact h

/-! ## The vacuum -/

lemma one_mem : (memLp_const (1 : ℂ)).toLp _ ∈ anti μ 0 := fun σ => by
  have h : σ = 1 := Subsingleton.elim _ _
  rw [h, perm_one, sg]; simp

variable (μ) in
/-- The vacuum. -/
noncomputable def vac : FockSp μ := lp.single 2 0 ⟨_, one_mem⟩

lemma vac_succ (n : ℕ) : vac μ (n + 1) = 0 := lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)

lemma annih_vac (f : Lp ℂ 2 μ) : annih f (vac μ) = 0 := by
  ext1; funext n
  rw [annih_apply, vac_succ, map_zero]; rfl

lemma tup_zero {ψ : Tup μ 0} (h : ⟪(memLp_const (1 : ℂ)).toLp _, ψ⟫_ℂ = 0) : ψ = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_rep ψ
  have h1 : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
  rw [inner_toLp, h1] at h
  have h2 : f default = 0 := by
    rw [integral_const, Measure.pi_of_empty (fun _ : Fin 0 => μ) default] at h
    simpa using h
  refine (MemLp.toLp_eq_toLp_iff hf MemLp.zero).mpr (.of_forall fun x => ?_)
  rw [h1, h2]; rfl

/-- The states that are orthogonal to the vacuum and stay so under all annihilators vanish. -/
theorem fock_ext {S : Set (FockSp μ)} (h0 : ∀ ψ ∈ S, ⟪vac μ, ψ⟫_ℂ = 0)
    (h1 : ∀ ψ ∈ S, ∀ f, annih f ψ ∈ S) {ψ : FockSp μ} (hψ : ψ ∈ S) : ψ = 0 := by
  have key : ∀ n, ∀ ψ ∈ S, ψ n = 0 := by
    intro n
    induction n with
    | zero =>
      intro ψ hψ
      have h2 := h0 ψ hψ
      rw [vac, inner_single] at h2
      exact Subtype.ext (tup_zero h2)
    | succ n ih =>
      intro ψ hψ
      refine Subtype.ext (tup_ext fun f φ => ?_)
      have h2 := congrArg Subtype.val (ih _ (h1 ψ hψ f))
      rw [annih_apply, coe_an] at h2
      have h3 := (smul_eq_zero.mp h2).resolve_left (sqrt_ne n)
      rw [← adjoint_inner_right]
      show ⟪φ, contr f _⟫_ℂ = 0
      rw [h3, inner_zero_right]
  ext1; funext n
  exact key n ψ hψ

/-! ## The energy of the bath -/

section diag
variable {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
  [∀ n, CompleteSpace (G n)]

lemma memℓp_two {ψ : ∀ n, G n} : Memℓp ψ 2 ↔ Summable fun n => ‖ψ n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp

/-- The direct sum of bounded operators on its natural domain. -/
noncomputable def diag (S : ∀ n, G n →L[ℂ] G n) : lp G 2 →ₗ.[ℂ] lp G 2 where
  domain :=
    { carrier := {ψ | Memℓp (fun n => S n (ψ n)) 2}
      add_mem' := fun {ψ φ} h1 h2 => by
        have : (fun n => S n ((ψ + φ) n)) = (fun n => S n (ψ n)) + fun n => S n (φ n) :=
          funext fun n => map_add (S n) _ _
        show Memℓp _ 2
        rw [this]; exact h1.add h2
      zero_mem' := by
        have : (fun n => S n ((0 : lp G 2) n)) = 0 := funext fun n => map_zero (S n)
        show Memℓp _ 2
        rw [this]; exact zero_memℓp
      smul_mem' := fun c ψ h => by
        have : (fun n => S n ((c • ψ) n)) = c • fun n => S n (ψ n) :=
          funext fun n => map_smul (S n) _ _
        show Memℓp _ 2
        rw [this]; exact h.const_smul c }
  toFun :=
    { toFun := fun ψ => ⟨fun n => S n ((ψ : lp G 2) n), ψ.2⟩
      map_add' := fun ψ φ => by
        ext1; funext n; exact map_add (S n) _ _
      map_smul' := fun c ψ => by
        ext1; funext n; exact map_smul (S n) _ _ }

/-- A direct sum of nonnegative bounded operators is self-adjoint and nonnegative. -/
theorem semiBdd_diag {S : ∀ n, G n →L[ℂ] G n} (hs : ∀ n, star (S n) = S n)
    (h0 : ∀ n x, 0 ≤ (⟪x, S n x⟫_ℂ).re) : SemiBdd (diag S) 0 where
  symm := fun x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun n => proj_inner (hs n) _ _
  lower := fun x => by
    rw [neg_zero, zero_mul, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
    exact tsum_nonneg fun n => h0 n _
  surj := fun c hc y => by
    have h1 : ∀ n, ∃ x, S n x + (c : ℂ) • x = y n := fun n => by
      obtain ⟨x, hx⟩ := (SemiBdd.of_bdd (hs n) (b := 0)
        (fun x => by rw [neg_zero, zero_mul]; exact h0 n x)).surj c hc (y n)
      exact ⟨x, hx⟩
    choose x hx using h1
    have h2 : ∀ n, ‖x n‖ ≤ c⁻¹ * ‖y n‖ := fun n => by
      have := (SemiBdd.of_bdd (hs n) (b := 0)
        (fun x => by rw [neg_zero, zero_mul]; exact h0 n x)).coercive (c := c) ⟨x n, trivial⟩
      rw [sub_zero] at this
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm, ← hx n]
      exact this
    have h3 : Memℓp x 2 := memℓp_two.mpr (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => by
        have := pow_le_pow_left₀ (norm_nonneg _) (h2 n) 2
        rwa [mul_pow] at this) ((memℓp_two.mp (lp.memℓp y)).mul_left (c⁻¹ ^ 2)))
    have h4 : (fun n => S n (x n)) = ⇑y - (c : ℂ) • x := funext fun n =>
      eq_sub_of_add_eq (hx n)
    refine ⟨⟨⟨x, h3⟩, ?_⟩, ?_⟩
    · show Memℓp (fun n => S n (x n)) 2
      rw [h4]; exact (lp.memℓp y).sub (h3.const_smul _)
    · ext1; funext n; exact hx n

end diag

section energy
variable {w : X → ℝ} {C : ℝ}

lemma mulTup_mem (hw : Measurable w) (hC : ∀ x, |w x| ≤ C) {ψ : Tup μ n} (h : ψ ∈ anti μ n) :
    mulTup w hw C hC n ψ ∈ anti μ n := fun σ => by
  rw [← mulTup_perm, h σ, map_smul]

/-- Multiplication by `w x₁ + ⋯ + w xₙ` on antisymmetric functions of `n` quanta. -/
noncomputable def mulSec (w : X → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) (n : ℕ) :
    anti μ n →L[ℂ] anti μ n :=
  (mulTup w hw C hC n ∘L (anti μ n).subtypeL).codRestrict (anti μ n) fun ψ =>
    mulTup_mem hw hC ψ.2

variable (hw : Measurable w) (hC : ∀ x, |w x| ≤ C)

lemma coe_mulSec (ψ : anti μ n) : (mulSec w hw C hC n ψ : Tup μ n) = mulTup w hw C hC n ψ := rfl

lemma star_mulSec : star (mulSec (μ := μ) w hw C hC n) = mulSec w hw C hC n := by
  rw [star_eq_adjoint]
  refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_mulSec, coe_mulSec]
  exact mulTup_symm hw hC _ _

variable (μ) in
/-- The energy of the bath: functions of `n` quanta are multiplied by `w x₁ + ⋯ + w xₙ`. -/
noncomputable def bathEnergy (w : X → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ x, |w x| ≤ C) :
    FockSp μ →ₗ.[ℂ] FockSp μ := diag fun n => mulSec w hw C hC n

lemma mulTup_wedge (f : Lp ℂ 2 μ) (ψ : Tup μ n) : mulTup w hw C hC (n + 1) (wedge f ψ) =
    wedge (mulOne w hw C hC f) ψ + wedge f (mulTup w hw C hC n ψ) := by
  simp only [wedge_apply, map_sum, map_smul, mulTup_perm, mulTup_tens, map_add, smul_add,
    Finset.sum_add_distrib]

/-- `[H, b(f)†] = b(w f)†` on functions of `n` quanta. -/
lemma mulSec_cr (f : Lp ℂ 2 μ) (ψ : anti μ n) : mulSec w hw C hC (n + 1) (cr n f ψ) =
    cr n (mulOne w hw C hC f) ψ + cr n f (mulSec w hw C hC n ψ) := by
  refine Subtype.ext ?_
  rw [coe_mulSec, coe_cr, map_smul, mulTup_wedge, smul_add]
  rfl

lemma inner_mulTup {w : X → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {f : (Fin n → X) → ℂ}
    (hf : MemLp f 2 (Measure.pi fun _ => μ)) :
    (⟪hf.toLp f, mulTup w hw C hC n (hf.toLp f)⟫_ℂ).re =
      ∫ x, wsum w n x * ‖f x‖ ^ 2 ∂Measure.pi fun _ => μ := by
  rw [mulTup, mulOp_toLp, inner_toLp]
  have h2 : (fun x : Fin n → X => conj (f x) * ((wsum w n x : ℂ) * f x)) =
      fun x => ((wsum w n x * ‖f x‖ ^ 2 : ℝ) : ℂ) := funext fun x => by
    rw [mul_left_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]

/-- The energy of the bath is self-adjoint and nonnegative for `w ≥ 0`. -/
theorem semiBdd_bathEnergy (h0 : ∀ x, 0 ≤ w x) : SemiBdd (bathEnergy μ w hw C hC) 0 :=
  semiBdd_diag (fun _ => star_mulSec hw hC) fun n ψ => by
    obtain ⟨f, hf, h1⟩ := exists_rep (ψ : Tup μ n)
    rw [Submodule.coe_inner, coe_mulSec, ← h1, inner_mulTup hw hC hf]
    exact integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun i _ => h0 _) (sq_nonneg _)

end energy

end ImpurityComplexity.ContFock
