import ImpurityComplexity.GroundCluster
import ImpurityComplexity.SpectralProjection
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The spectrum of a semibounded operator and its finite models

`spec H` is the spectrum of an operator with a domain. `HasSpecGap H g`: it has a least element
`E₀` and no other point below `E₀ + g`. `SemiBdd H b`: `H` is self-adjoint and at least `-b`.
`IsModel H b κ A J`: the finite-dimensional operator `A` is close to `H` on the range of the
isometry `J`. `SemiBdd.exists_cluster`: a gap of `H` gives a cluster of low energies of `A` with
every smaller gap, if `J` reaches an approximate ground state. `SemiBdd.hasSpecGap` is the converse.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open ContinuousLinearMap GappedHam
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The spectrum of an operator with a domain: the real numbers `x` for which `H - x` is not a
    bijection of the domain onto the space. -/
def spec (H : F →ₗ.[ℂ] F) : Set ℝ :=
  {x | ¬ Function.Bijective fun ψ : H.domain => H ψ - (x : ℂ) • (ψ : F)}

/-- **A spectral gap.** The spectrum has a least element `E₀`, and all other points of the spectrum
    are at least `E₀ + g`. -/
def HasSpecGap (H : F →ₗ.[ℂ] F) (g : ℝ) : Prop :=
  ∃ E₀, IsLeast (spec H) E₀ ∧ ∀ x ∈ spec H, x ≠ E₀ → E₀ + g ≤ x

/-- `H` is symmetric, at least `-b`, and `H + c` is onto for `c > b`. Then `H` is self-adjoint
    (`SemiBdd.isSelfAdjoint`). -/
structure SemiBdd (H : F →ₗ.[ℂ] F) (b : ℝ) : Prop where
  symm : ∀ x y : H.domain, ⟪H x, y⟫_ℂ = ⟪(x : F), H y⟫_ℂ
  lower : ∀ x : H.domain, -b * ‖(x : F)‖ ^ 2 ≤ (⟪(x : F), H x⟫_ℂ).re
  surj : ∀ c, b < c → ∀ y, ∃ x : H.domain, H x + (c : ℂ) • (x : F) = y

/-- `R` is the resolvent `(H + c)⁻¹`. -/
structure IsRes (H : F →ₗ.[ℂ] F) (c : ℝ) (R : F →L[ℂ] F) : Prop where
  sa : star R = R
  mem : ∀ y, R y ∈ H.domain
  right : ∀ y, H ⟨R y, mem y⟩ + (c : ℂ) • R y = y
  left : ∀ x : H.domain, R (H x + (c : ℂ) • (x : F)) = x

variable {H : F →ₗ.[ℂ] F} {b c : ℝ} {R : F →L[ℂ] F}

namespace SemiBdd

lemma coercive (h : SemiBdd H b) (x : H.domain) :
    (c - b) * ‖(x : F)‖ ≤ ‖H x + (c : ℂ) • (x : F)‖ := by
  rcases (norm_nonneg (x : F)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h1 := h.lower x
    have h2 : (⟪(x : F), H x + (c : ℂ) • (x : F)⟫_ℂ).re =
        (⟪(x : F), H x⟫_ℂ).re + c * ‖(x : F)‖ ^ 2 := by
      rw [inner_add_right, Complex.add_re, re_inner_smul_self]
    have h3 := (Complex.re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (x : F) (H x + (c : ℂ) • (x : F)))
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith

theorem exists_res (h : SemiBdd H b) (hc : b < c) :
    ∃ R, IsRes H c R ∧ ∀ y, ‖R y‖ ≤ (c - b)⁻¹ * ‖y‖ := by
  have hcb : 0 < c - b := by linarith
  let L : H.domain →ₗ[ℂ] F := H.toFun + (c : ℂ) • H.domain.subtype
  have hL : ∀ x, L x = H x + (c : ℂ) • (x : F) := fun x => rfl
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun x hx => by
    have h1 := h.coercive (c := c) x
    rw [← hL, hx, norm_zero] at h1
    have h2 : ‖(x : F)‖ = 0 := le_antisymm (by
      by_contra h3
      push Not at h3
      have := mul_pos hcb h3
      linarith) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp h2)
  let e := LinearEquiv.ofBijective L ⟨hinj, fun y => h.surj c hc y⟩
  have he : ∀ y, H (e.symm y) + (c : ℂ) • (e.symm y : F) = y := fun y => e.apply_symm_apply y
  have hb : ∀ y, ‖(e.symm y : F)‖ ≤ (c - b)⁻¹ * ‖y‖ := fun y => by
    have h1 := h.coercive (c := c) (e.symm y)
    rw [he] at h1
    rwa [inv_mul_eq_div, le_div_iff₀ hcb, mul_comm]
  let R : F →L[ℂ] F := LinearMap.mkContinuous (H.domain.subtype ∘ₗ e.symm.toLinearMap) _ hb
  have hR : ∀ y, R y = e.symm y := fun y => rfl
  refine ⟨R, ⟨?_, fun y => (e.symm y).2, he, fun x => ?_⟩, hb⟩
  · rw [star_eq_adjoint]
    refine ((eq_adjoint_iff R R).mpr fun x y => ?_).symm
    rw [hR, hR]
    conv_lhs => rw [← he y]
    conv_rhs => rw [← he x]
    rw [inner_add_right, inner_add_left, h.symm, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  · rw [hR]; exact congrArg _ (e.symm_apply_apply x)

theorem isSelfAdjoint (h : SemiBdd H b) : IsSelfAdjoint H := by
  obtain ⟨R, hR, -⟩ := h.exists_res (lt_add_one b)
  set c := b + 1
  have hd : Dense (H.domain : Set F) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have h1 : ∀ z, ⟪z, R y⟫_ℂ = 0 := fun z => by
      rw [← proj_inner hR.sa]; exact hy _ (hR.mem z)
    have h2 : R y = 0 := inner_self_eq_zero.mp (h1 _)
    have h3 := hR.right y
    have h4 : (⟨R y, hR.mem y⟩ : H.domain) = 0 := Subtype.ext h2
    rw [h4, h2, LinearPMap.map_zero, smul_zero, add_zero] at h3
    exact h3.symm
  have hle : H ≤ H.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y => h.symm x y
  refine (LinearPMap.isSelfAdjoint_def).mpr (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  refine le_antisymm hle.1 fun y hy => ?_
  -- the adjoint has no larger domain
  set z := H.adjoint ⟨y, hy⟩ + (c : ℂ) • y with hz
  have h1 : y = R z := by
    refine ext_inner_right ℂ fun v => ?_
    rw [proj_inner hR.sa, hz, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    have h2 := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ ⟨R v, hR.mem v⟩
    have h3 := hR.right v
    conv_lhs => rw [← h3]
    rw [inner_add_right, inner_smul_right]
    exact congrArg (· + _) h2.symm
  rw [h1]; exact hR.mem z

/-- A bounded self-adjoint perturbation. -/
theorem add_bdd (h : SemiBdd H 0) {W : F →L[ℂ] F} (hW : star W = W) :
    SemiBdd ((W : F →ₗ[ℂ] F) +ᵥ H) ‖W‖ where
  symm := fun x y => by
    have h1 := h.symm x y
    show ⟪W (x : F) + H x, (y : F)⟫_ℂ = ⟪(x : F), W (y : F) + H y⟫_ℂ
    rw [inner_add_left, inner_add_right, proj_inner hW]
    exact congrArg _ h1
  lower := fun x => by
    have h1 := h.lower x
    show _ ≤ (⟪(x : F), W (x : F) + H x⟫_ℂ).re
    rw [inner_add_right, Complex.add_re]
    have h2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (x : F) (W (x : F)))
    have h3 := W.le_opNorm (x : F)
    have h4 := (abs_le.mp h2).1
    have h5 : ‖(x : F)‖ * ‖W (x : F)‖ ≤ ‖W‖ * ‖(x : F)‖ ^ 2 := by
      nlinarith [norm_nonneg (x : F)]
    have h6 : (0 : ℝ) ≤ (⟪(x : F), H x⟫_ℂ).re := by simpa using h1
    linarith
  surj := fun c hc y => by
    have hc0 : 0 < c := (norm_nonneg _).trans_lt hc
    obtain ⟨R, hR, hRn⟩ := h.exists_res hc0
    have h1 : ‖-(W * R)‖ < 1 := by
      rw [norm_neg]
      have h2 : ‖R‖ ≤ c⁻¹ := opNorm_le_bound _ (by positivity) fun y => by
        have := hRn y; rwa [sub_zero] at this
      calc ‖W * R‖ ≤ ‖W‖ * c⁻¹ := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ < 1 := by rw [← div_eq_mul_inv, div_lt_one hc0]; exact hc
    have h2 := isUnit_one_sub_of_norm_lt_one h1
    obtain ⟨z, hz⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h2).2 y
    refine ⟨⟨R z, hR.mem z⟩, ?_⟩
    show W (R z) + H ⟨R z, hR.mem z⟩ + (c : ℂ) • R z = y
    rw [add_assoc, hR.right, ← hz]
    simp [add_comm]

/-- A bounded self-adjoint operator. -/
theorem of_bdd {A : F →L[ℂ] F} (hA : star A = A) {b : ℝ}
    (hb : ∀ x, -b * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) :
    SemiBdd ((A : F →ₗ[ℂ] F).toPMap ⊤) b where
  symm := fun x y => proj_inner hA _ _
  lower := fun x => hb x
  surj := fun c hc y => by
    have h1 : IsUnit (A + (c : ℂ) • (1 : F →L[ℂ] F)) := by
      have hcb : 0 < c - b := by linarith
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨c - b, hcb.le⟩) hcb
        fun x => ?_
      have e : (A + (c : ℂ) • (1 : F →L[ℂ] F)) x = A x + (c : ℂ) • x := rfl
      rw [e, ← inner_conj_symm, Complex.norm_conj]
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [inner_add_right, Complex.add_re, re_inner_smul_self]
      show ‖x‖ ^ 2 * (c - b) ≤ _
      linarith [hb x]
    obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h1).2 y
    exact ⟨⟨x, trivial⟩, hx⟩

end SemiBdd

/-! ## The spectrum of the resolvent -/

/-- The points of `spec H` are the inverses of the points of the spectrum of the resolvent. -/
theorem IsRes.mem_spec (hR : IsRes H c R) {x : ℝ} (hx : x + c ≠ 0) :
    x ∈ spec H ↔ (((x + c)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R := by
  have hx' : ((x + c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [spectrum.mem_iff, spec, Set.mem_ofPred_eq, not_iff_not,
    ContinuousLinearMap.isUnit_iff_bijective]
  let e : F → H.domain := fun y => ⟨R y, hR.mem y⟩
  have he : Function.Bijective e := by
    refine ⟨fun y z h => ?_, fun x => ⟨H x + (c : ℂ) • (x : F), Subtype.ext (hR.left x)⟩⟩
    have h1 : R y = R z := congrArg Subtype.val h
    rw [← hR.right y, ← hR.right z]
    exact congrArg₂ (· + ·) (congrArg H h) (by rw [h1])
  have key : (fun y => (algebraMap ℂ (F →L[ℂ] F) (((x + c)⁻¹ : ℝ) : ℂ) - R) y) =
      (fun y => (((x + c)⁻¹ : ℝ) : ℂ) • y) ∘
        (fun ψ : H.domain => H ψ - (x : ℂ) • (ψ : F)) ∘ e := by
    funext y
    show (((x + c)⁻¹ : ℝ) : ℂ) • y - R y =
      (((x + c)⁻¹ : ℝ) : ℂ) • (H ⟨R y, hR.mem y⟩ - (x : ℂ) • R y)
    rw [eq_sub_of_add_eq (hR.right y), sub_sub, ← add_smul, smul_sub, smul_smul]
    congr 1
    have : (((x + c)⁻¹ : ℝ) : ℂ) * ((c : ℂ) + x) = 1 := by
      rw [Complex.ofReal_inv, add_comm (c : ℂ), ← Complex.ofReal_add]
      exact inv_mul_cancel₀ hx'
    rw [this, one_smul]
  have hs : Function.Bijective fun y : F => (((x + c)⁻¹ : ℝ) : ℂ) • y := by
    have h0 : (((x + c)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hx
    exact (MulAction.toPerm (Units.mk0 _ h0)).bijective
  show _ ↔ Function.Bijective (fun y => (algebraMap ℂ (F →L[ℂ] F) (((x + c)⁻¹ : ℝ) : ℂ) - R) y)
  rw [key, hs.of_comp_iff', Function.Bijective.of_comp_iff _ he]

lemma spec_ge (h : SemiBdd H b) {x : ℝ} (hx : x ∈ spec H) : -b ≤ x := by
  by_contra h1
  push Not at h1
  refine hx ⟨fun y z hyz => ?_, fun y => ?_⟩
  · have h2 := h.coercive (c := -x) (y - z)
    have h3 : H (y - z) + ((-x : ℝ) : ℂ) • ((y - z : H.domain) : F) = 0 := by
      have h4 : H y - (x : ℂ) • (y : F) = H z - (x : ℂ) • (z : F) := hyz
      rw [LinearPMap.map_sub]
      push_cast
      rw [neg_smul, smul_sub, ← sub_eq_add_neg, sub_sub_sub_comm, h4, sub_self]
    rw [h3, norm_zero] at h2
    have h5 : ‖((y - z : H.domain) : F)‖ = 0 := by
      by_contra h6
      have h7 : 0 < ‖((y - z : H.domain) : F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h6)
      have := mul_pos (by linarith : 0 < -x - b) h7
      linarith
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp h5))
  · obtain ⟨z, hz⟩ := h.surj (-x) (by linarith) y
    refine ⟨z, ?_⟩
    rw [← hz]; push_cast
    simp [sub_eq_add_neg]

/-- An approximate eigenvector of a bounded self-adjoint operator is close to the spectrum. -/
theorem exists_spectrum_near {A : F →L[ℂ] F} (hA : star A = A) {μ ε : ℝ} {χ : F} (hχ : χ ≠ 0)
    (h : ‖A χ - (μ : ℂ) • χ‖ ≤ ε * ‖χ‖) :
    ∃ ν : ℝ, (ν : ℂ) ∈ spectrum ℂ A ∧ |ν - μ| ≤ ε := by
  have hχ0 : 0 < ‖χ‖ := norm_pos_iff.mpr hχ
  have hε : 0 ≤ ε := by
    by_contra h1
    push Not at h1
    have := mul_neg_of_neg_of_pos h1 hχ0
    linarith [norm_nonneg (A χ - (μ : ℂ) • χ)]
  have hAs : IsSelfAdjoint A := hA
  set B := A - algebraMap ℂ (F →L[ℂ] F) (μ : ℂ) with hB
  have hBs : IsSelfAdjoint B := hAs.sub (IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal μ))
  have hBχ : B χ = A χ - (μ : ℂ) • χ := rfl
  by_cases hu : IsUnit B
  · obtain ⟨u, hu⟩ := hu
    have hinv : IsSelfAdjoint ((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) := by
      have h1 : star u = u := Units.ext (by rw [Units.coe_star, hu]; exact hBs)
      show star _ = _
      rw [← Units.coe_star, star_inv, h1]
    have : Nontrivial F := ⟨χ, 0, hχ⟩
    obtain ⟨z, hz, hzn⟩ := spectrum.exists_eNorm_eq_spectralRadius
      ((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)
    rw [IsSelfAdjoint.spectralRadius_eq_nnNorm (A := F →L[ℂ] F) hinv] at hzn
    have hzn' : ‖z‖ = ‖((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)‖ := by
      have := ENNReal.coe_injective hzn
      exact congrArg NNReal.toReal this
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact spectrum.zero_notMem_iff ℂ |>.mpr (Units.isUnit _) hz
    have h1 : z⁻¹ ∈ spectrum ℂ B := by
      have h2 := (spectrum.inv_mem_iff (r := Units.mk0 z hz0) (a := u⁻¹)).mp hz
      rw [inv_inv, hu] at h2
      simpa using h2
    have h3 : z⁻¹ + μ ∈ spectrum ℂ A := by
      have h4 := spectrum.add_mem_add_iff (R := ℂ) (r := z⁻¹) (s := (μ : ℂ)) (a := B)
      rw [hB, add_sub_cancel] at h4
      exact h4.mpr h1
    have h5 := hAs.mem_spectrum_eq_re h3
    refine ⟨(z⁻¹ + μ).re, by rw [← h5]; exact h3, ?_⟩
    have h6 : z⁻¹ = (((z⁻¹ + μ).re - μ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← h5]; ring
    have h7 : |(z⁻¹ + μ).re - μ| = ‖z⁻¹‖ := by
      conv_rhs => rw [h6]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h7, norm_inv, hzn']
    have h8 : ‖χ‖ ≤ ‖((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)‖ * (ε * ‖χ‖) := by
      have h9 : χ = ((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F) (B χ) := by
        have := congrArg (fun X : F →L[ℂ] F => X χ) (Units.inv_mul u)
        rw [hu] at this
        exact this.symm
      conv_lhs => rw [h9]
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (by rw [hBχ]; exact h)
        (norm_nonneg _))
    have hn : 0 < ‖((u⁻¹ : (F →L[ℂ] F)ˣ) : F →L[ℂ] F)‖ := by rw [← hzn']; exact norm_pos_iff.mpr hz0
    rw [inv_le_iff_one_le_mul₀ hn]
    refine le_of_mul_le_mul_right ?_ hχ0
    linarith
  · refine ⟨μ, ?_, by rw [sub_self, abs_zero]; exact hε⟩
    rw [spectrum.mem_iff]
    intro h1
    refine hu ?_
    rw [hB, ← neg_sub]; exact h1.neg

/-- A point of the spectrum of a bounded self-adjoint operator has approximate eigenvectors. -/
theorem exists_approx_eigenvector {A : F →L[ℂ] F} (hA : star A = A) {μ : ℝ}
    (h : (μ : ℂ) ∈ spectrum ℂ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ, ‖χ‖ = 1 ∧ ‖A χ - (μ : ℂ) • χ‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hAs : IsSelfAdjoint A := hA
  set B := A - algebraMap ℂ (F →L[ℂ] F) (μ : ℂ) with hB
  have hBs : star B = B := hAs.sub (IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal μ))
  have h1 : ∀ x, ε * ‖x‖ ≤ ‖B x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h2 := hcon ((‖x‖⁻¹ : ℂ) • x) (by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0.ne'])
      have h3 : A ((‖x‖⁻¹ : ℂ) • x) - (μ : ℂ) • (‖x‖⁻¹ : ℂ) • x = (‖x‖⁻¹ : ℂ) • B x := by
        show _ = _ • (A x - (μ : ℂ) • x)
        rw [map_smul, smul_sub, smul_comm (μ : ℂ)]
      rw [h3, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_eq_div,
        lt_div_iff₀ hx0] at h2
      exact h2.le
  have h2 : IsUnit (B ^ 2) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨ε ^ 2, by positivity⟩)
      (by show 0 < ε ^ 2; positivity) fun x => ?_
    have h3 : ⟪(B ^ 2) x, x⟫_ℂ = ((‖B x‖ ^ 2 : ℝ) : ℂ) := by
      rw [pow_two]
      show ⟪B (B x), x⟫_ℂ = _
      rw [proj_inner hBs, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    show ‖x‖ ^ 2 * ε ^ 2 ≤ _
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) (h1 x) 2
  have h3 := (isUnit_pow_iff two_ne_zero).mp h2
  rw [spectrum.mem_iff] at h
  refine h ?_
  rw [hB, ← neg_sub] at h3
  simpa using h3.neg

/-! ## Finite models -/

/-- `A` is a finite model of `H`, at least `-b`: the isometry `J` maps into the domain of `H` and
    intertwines `A` and `H` up to `κ`, relative to `‖A φ‖ + ‖φ‖`. -/
structure IsModel {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (H : F →ₗ.[ℂ] F) (b κ : ℝ) (A : G →L[ℂ] G) (J : G →L[ℂ] F) : Prop where
  sa : star A = A
  lower : ∀ φ, -b * ‖φ‖ ^ 2 ≤ (⟪φ, A φ⟫_ℂ).re
  iso : ∀ φ, ‖J φ‖ = ‖φ‖
  mem : ∀ φ, J φ ∈ H.domain
  close : ∀ φ, ‖H ⟨J φ, mem φ⟩ - J (A φ)‖ ≤ κ * (‖A φ‖ + ‖φ‖)

section model
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : G →L[ℂ] G} {J : G →L[ℂ] F} {κ : ℝ}

/-- The resolvents of `H` and of a finite model are close. -/
lemma IsModel.res_close (hM : IsModel H b κ A J) (hb : 0 ≤ b) (hκ : 0 ≤ κ)
    (hR : IsRes H (b + 1) R) (hRn : ∀ y, ‖R y‖ ≤ ‖y‖) {S : G →L[ℂ] G}
    (hS : ∀ y, A (S y) + ((b + 1 : ℝ) : ℂ) • S y = y) (hSn : ∀ y, ‖S y‖ ≤ ‖y‖) (φ : G) :
    ‖R (J φ) - J (S φ)‖ ≤ κ * (b + 3) * ‖φ‖ := by
  set φ' := S φ with hφ'
  have h1 : R (H ⟨J φ', hM.mem φ'⟩ + ((b + 1 : ℝ) : ℂ) • J φ') = J φ' :=
    hR.left ⟨J φ', hM.mem φ'⟩
  have h2 : R (J φ) - J φ' = R (J (A φ') - H ⟨J φ', hM.mem φ'⟩) := by
    conv_lhs => rw [← h1, ← hS φ]
    rw [← map_sub, map_add, map_smul]
    congr 1
    abel
  have h3 : ‖A φ'‖ ≤ (b + 2) * ‖φ‖ := by
    rw [eq_sub_of_add_eq (hS φ)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_left (hSn φ) (by linarith : 0 ≤ b + 1)
    linarith
  rw [h2]
  refine (hRn _).trans ?_
  rw [norm_sub_rev]
  refine (hM.close φ').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hSn φ]) hκ

lemma IsModel.exists_res (hM : IsModel H b κ A J) : ∃ S : G →L[ℂ] G, star S = S ∧
    (∀ y, A (S y) + ((b + 1 : ℝ) : ℂ) • S y = y) ∧
    (∀ y, S (A y + ((b + 1 : ℝ) : ℂ) • y) = y) ∧ ∀ y, ‖S y‖ ≤ ‖y‖ := by
  obtain ⟨S, hS, hSn⟩ := (SemiBdd.of_bdd hM.sa hM.lower).exists_res (lt_add_one b)
  refine ⟨S, hS.sa, hS.right, fun y => hS.left ⟨y, trivial⟩, fun y => ?_⟩
  have := hSn y
  rwa [add_sub_cancel_left, inv_one, one_mul] at this

variable [FiniteDimensional ℂ G]

/-- A cluster from its eigenvalues. -/
lemma cluster_of_eigenvalues {n : ℕ} {A : G →L[ℂ] G} (hA : star A = A)
    (v : OrthonormalBasis (Fin n) ℂ G) {l : Fin n → ℝ} (hv : ∀ i, A (v i) = (l i : ℂ) • v i)
    {e₀ w g : ℝ} (hw : 0 ≤ w) (hl : ∀ i, l i < e₀ + g → |l i - e₀| ≤ w)
    (hne : ∃ i, l i < e₀ + g) : ∃ P₀, IsCluster A P₀ e₀ w g ∧ P₀ ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_isSpectralBelow hA (e₀ + g)
  have hz : ∀ i, ¬ l i < e₀ + g → P (v i) = 0 := fun i hi => by
    by_contra h0
    have h1 : A (P (v i)) = (l i : ℂ) • P (v i) := by
      rw [app_mul hP.comm (v i), show (P * A) (v i) = P (A (v i)) from rfl, hv, map_smul]
    have h2 := hP.below (P (v i)) (app_mul hP.idem _) h0
    rw [h1, re_inner_smul_self] at h2
    have h3 : 0 < ‖P (v i)‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
    exact hi (lt_of_mul_lt_mul_right h2 h3.le)
  refine ⟨P, ⟨hP.sa, hP.idem, hP.comm, IsCluster.width_of_res hw hP.sa hP.idem fun ψ => ?_,
    hP.above⟩, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_eq v, norm_sq_eq v (P ψ), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ⟪v i, A (P ψ) - (e₀ : ℂ) • P ψ⟫_ℂ = ((l i - e₀ : ℝ) : ℂ) * ⟪v i, P ψ⟫_ℂ := by
      rw [inner_sub_right, coord_H v hA hv, inner_smul_right]; push_cast; ring
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hi : l i < e₀ + g
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hl i hi) 2) (sq_nonneg _)
    · rw [← proj_inner hP.sa, hz i hi, inner_zero_left]; simp
  · rintro rfl
    obtain ⟨i, hi⟩ := hne
    have h1 := hP.above (v i) rfl
    rw [hv, re_inner_smul_self, v.orthonormal.1 i] at h1
    linarith

end model

lemma isClosed_spec (h : SemiBdd H b) : IsClosed (spec H) := by
  obtain ⟨R, hR, -⟩ := h.exists_res (lt_add_one b)
  have hpos : ∀ x : ℝ, -b ≤ x → 0 < x + (b + 1) := fun x hx => by linarith
  have e : spec H = {x : ℝ | -b ≤ x} ∩
      {x : ℝ | (((max x (-b) + (b + 1))⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R} := by
    ext x
    constructor
    · intro hx
      have h1 := spec_ge h hx
      refine ⟨h1, ?_⟩
      show (((max x (-b) + (b + 1))⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R
      rw [max_eq_left h1]
      exact (hR.mem_spec (hpos x h1).ne').mp hx
    · rintro ⟨h1, h2⟩
      have h2' : (((max x (-b) + (b + 1))⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R := h2
      rw [max_eq_left h1] at h2'
      exact (hR.mem_spec (hpos x h1).ne').mpr h2'
  rw [e]
  refine (isClosed_le continuous_const continuous_id).inter
    ((spectrum.isClosed (𝕜 := ℂ) R).preimage ?_)
  refine Complex.continuous_ofReal.comp (Continuous.inv₀
    ((continuous_id.max continuous_const).add continuous_const) fun x => ?_)
  exact (hpos _ (le_max_right _ _)).ne'

lemma SemiBdd.spec_nonempty (h : SemiBdd H b) {v : F} (hv : v ≠ 0) : (spec H).Nonempty := by
  obtain ⟨R, hR, -⟩ := h.exists_res (lt_add_one b)
  have : Nontrivial F := ⟨v, 0, hv⟩
  have hRs : IsSelfAdjoint R := hR.sa
  obtain ⟨z, hz, hzn⟩ := spectrum.exists_eNorm_eq_spectralRadius R
  rw [IsSelfAdjoint.spectralRadius_eq_nnNorm (A := F →L[ℂ] F) hRs] at hzn
  have hzn' : ‖z‖ = ‖R‖ := congrArg NNReal.toReal (ENNReal.coe_injective hzn)
  have hR0 : R ≠ 0 := by
    rintro rfl
    have h1 := hR.right v
    have h2 : (⟨(0 : F →L[ℂ] F) v, hR.mem v⟩ : H.domain) = 0 := rfl
    rw [h2, LinearPMap.map_zero] at h1
    have h3 : (0 : F →L[ℂ] F) v = 0 := rfl
    rw [h3, smul_zero, add_zero] at h1
    exact hv h1.symm
  have hzr := hRs.mem_spectrum_eq_re hz
  have hz0 : z.re ≠ 0 := fun h1 => by
    rw [h1] at hzr
    rw [hzr] at hzn'
    simp only [Complex.ofReal_zero, norm_zero] at hzn'
    exact hR0 (norm_eq_zero.mp hzn'.symm)
  refine ⟨z.re⁻¹ - (b + 1), ?_⟩
  have h3 : (z.re⁻¹ - (b + 1)) + (b + 1) = z.re⁻¹ := sub_add_cancel _ _
  rw [hR.mem_spec (by rw [h3]; exact inv_ne_zero hz0), h3, inv_inv, ← hzr]; exact hz

/-- A number close to the inverse `(x + c)⁻¹` of a point of a bounded set comes from a close
    number. -/
lemma inv_close {c M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ x μ : ℝ, 1 ≤ x + c → x + c ≤ M → |μ - (x + c)⁻¹| ≤ κ →
      0 < μ ∧ |μ⁻¹ - c - x| ≤ δ := by
  refine ⟨min (1 / (2 * M)) (δ / (2 * M ^ 2)), by positivity, fun x μ h1 h2 h3 => ?_⟩
  set y := x + c with hy
  have hy0 : 0 < y := by linarith
  have h4 : 1 / M ≤ y⁻¹ := by rw [one_div]; exact inv_anti₀ hy0 h2
  have h5 := h3.trans (min_le_left _ _)
  have h6 := h3.trans (min_le_right _ _)
  have h7 : 1 / (2 * M) ≤ μ := by
    have := (abs_le.mp h5).1
    have e : 1 / M = 2 * (1 / (2 * M)) := by field_simp
    linarith
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h7
  refine ⟨hμ, ?_⟩
  have e : μ⁻¹ - c - x = (y⁻¹ - μ) * (y * μ⁻¹) := by
    have : μ⁻¹ - c - x = μ⁻¹ - y := by rw [hy]; ring
    rw [this]; field_simp
  rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : 0 ≤ y * μ⁻¹)]
  have h8 : μ⁻¹ ≤ 2 * M := by
    rw [inv_le_comm₀ hμ (by positivity), ← one_div]; exact h7
  calc |μ - y⁻¹| * (y * μ⁻¹) ≤ δ / (2 * M ^ 2) * (M * (2 * M)) :=
        mul_le_mul h6 (mul_le_mul h2 h8 (by positivity) hM.le) (by positivity) (by positivity)
    _ = δ := by field_simp

/-- **Energies of `H` and of its finite models.** For a point `x` of the spectrum of `H ≥ -b` and `δ
    > 0`, every sufficiently precise finite model of `H` that comes close to a certain state has an
    energy within `δ` of `x`; and every energy at most `M` of a sufficiently precise finite model is
    within `δ` of the spectrum of `H`. -/
theorem SemiBdd.model_energies (h : SemiBdd H b) (hb : 0 ≤ b) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > 0, (∀ x ∈ spec H, x ≤ M → ∃ χ : F, ∀ {G : Type} [NormedAddCommGroup G]
      [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G] {A : G →L[ℂ] G}
      {J : G →L[ℂ] F}, IsModel H b κ A J → (∃ φ, ‖J φ - χ‖ ≤ κ) →
        ∃ (l : ℝ) (v : G), ‖v‖ = 1 ∧ A v = (l : ℂ) • v ∧ |l - x| ≤ δ) ∧
      ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
        [FiniteDimensional ℂ G] {A : G →L[ℂ] G} {J : G →L[ℂ] F}, IsModel H b κ A J →
        ∀ (l : ℝ) (v : G), ‖v‖ = 1 → A v = (l : ℂ) • v → l ≤ M → ∃ x ∈ spec H, |x - l| ≤ δ := by
  obtain ⟨R, hR, hRn⟩ := h.exists_res (lt_add_one b)
  rw [add_sub_cancel_left, inv_one] at hRn
  simp only [one_mul] at hRn
  obtain ⟨κ₁, hκ₁, hinv⟩ := inv_close (c := b + 1) (M := |M| + b + 1) (δ := δ) (by positivity) hδ
  have hM : ∀ x, x ≤ M → x + (b + 1) ≤ |M| + b + 1 := fun x hx => by linarith [le_abs_self M]
  set κ := min (1 / 2) (κ₁ / (8 * (b + 3))) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκb : κ * (b + 3) ≤ κ₁ / 8 := by
    have h1 : κ ≤ κ₁ / (8 * (b + 3)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hκ8 : κ ≤ κ₁ / 8 := by nlinarith
  have hSv : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {A S : G →L[ℂ] G}
      {l : ℝ} {v : G}, (∀ y, S (A y + ((b + 1 : ℝ) : ℂ) • y) = y) → 0 < l + (b + 1) →
      A v = (l : ℂ) • v → S v = (((l + (b + 1))⁻¹ : ℝ) : ℂ) • v :=
      fun {G _ _ A S l v} hS hl hv => by
    have h1 := hS v
    rw [hv, ← add_smul, ← Complex.ofReal_add, map_smul] at h1
    have h2 := congrArg (fun x => (((l + (b + 1))⁻¹ : ℝ) : ℂ) • x) h1
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne', Complex.ofReal_one,
      one_smul] at h2
  have hlow : ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      {A : G →L[ℂ] G} {J : G →L[ℂ] F} {l : ℝ} {v : G}, IsModel H b κ A J → ‖v‖ = 1 →
      A v = (l : ℂ) • v → 1 ≤ l + (b + 1) := fun {G _ _ _ A J l v} hA hv1 hv => by
    have h1 := hA.lower v
    rw [hv, re_inner_smul_self, hv1] at h1; linarith
  refine ⟨κ, hκ0, fun x hx hxM => ?_, fun {G _ _ _ _ A J} hA l v hv1 hv hl => ?_⟩
  · -- an approximate eigenvector
    have hx1 : 1 ≤ x + (b + 1) := by linarith [spec_ge h hx]
    set μ₀ := (x + (b + 1))⁻¹ with hμ₀
    have hμ₀1 : μ₀ ≤ 1 := inv_le_one_of_one_le₀ hx1
    have hμ₀0 : 0 < μ₀ := inv_pos.mpr (by linarith)
    obtain ⟨χ, hχ1, hχ⟩ := exists_approx_eigenvector hR.sa
      ((hR.mem_spec (by linarith : x + (b + 1) ≠ 0)).mp hx) (show 0 < κ₁ / 8 by positivity)
    rw [← hμ₀] at hχ
    refine ⟨χ, fun {G _ _ _ _ A J} hA ⟨φ, hφ⟩ => ?_⟩
    obtain ⟨S, hSs, hS, hS', hSn⟩ := hA.exists_res
    have hclose := hA.res_close hb hκ0.le hR hRn hS hSn
    obtain ⟨v, l, hv⟩ := exists_eigenbasis hA.sa
    have hl1 : ∀ i, 1 ≤ l i + (b + 1) := fun i => hlow hA (v.orthonormal.1 i) (hv i)
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i, κ₁ ≤ |(l i + (b + 1))⁻¹ - μ₀| := fun i => by
      by_contra h2
      push Not at h2
      obtain ⟨-, h3⟩ := hinv x _ hx1 (hM x hxM) h2.le
      rw [inv_inv, add_sub_cancel_right] at h3
      exact absurd h3 (not_le.mpr (hcon (l i) (v i) (v.orthonormal.1 i) (hv i)))
    have h2 : κ₁ * ‖φ‖ ≤ ‖S φ - (μ₀ : ℂ) • φ‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, norm_sq_eq v, norm_sq_eq v (S φ - _), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_sub_right, coord_H v hSs fun i => hSv hS' (by linarith [hl1 i]) (hv i),
        inner_smul_right, ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ₁.le (h1 i) 2) (sq_nonneg _)
    have h3 : ‖S φ - (μ₀ : ℂ) • φ‖ ≤ κ₁ / 8 * ‖φ‖ + κ₁ / 8 + κ₁ / 8 + κ₁ / 8 := by
      rw [← hA.iso, map_sub, map_smul]
      have e : J (S φ) - (μ₀ : ℂ) • J φ = -(R (J φ) - J (S φ)) + R (J φ - χ) +
          (R χ - (μ₀ : ℂ) • χ) + -((μ₀ : ℂ) • (J φ - χ)) := by
        rw [map_sub, smul_sub]; abel
      rw [e]
      refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) hχ) ?_
      · rw [norm_neg]
        exact (hclose φ).trans (mul_le_mul_of_nonneg_right hκb (norm_nonneg _))
      · exact (hRn _).trans (hφ.trans hκ8)
      · rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₀0.le]
        calc μ₀ * ‖J φ - χ‖ ≤ 1 * κ := mul_le_mul hμ₀1 hφ (norm_nonneg _) zero_le_one
          _ ≤ κ₁ / 8 := by linarith
    have h4 : 1 / 2 ≤ ‖φ‖ := by
      have h5 : ‖χ‖ - ‖J φ - χ‖ ≤ ‖J φ‖ := by
        have := norm_sub_norm_le χ (χ - J φ)
        rwa [sub_sub_cancel, norm_sub_rev χ] at this
      rw [hχ1, hA.iso] at h5
      linarith [min_le_left (1 / 2) (κ₁ / (8 * (b + 3)))]
    nlinarith
  · obtain ⟨S, hSs, hS, hS', hSn⟩ := hA.exists_res
    have hl1 := hlow hA hv1 hv
    have h1 := hA.res_close hb hκ0.le hR hRn hS hSn v
    rw [hSv hS' (by linarith) hv, map_smul] at h1
    obtain ⟨ν, hν, hνμ⟩ := exists_spectrum_near hR.sa (χ := J v) (ε := κ₁)
      (by rw [← norm_pos_iff, hA.iso, hv1]; exact one_pos) (h1.trans (by
        rw [hA.iso]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    obtain ⟨hν0, h2⟩ := hinv l ν hl1 (hM l hl) hνμ
    refine ⟨ν⁻¹ - (b + 1), ?_, h2⟩
    have h3 : (ν⁻¹ - (b + 1)) + (b + 1) = ν⁻¹ := sub_add_cancel _ _
    rw [hR.mem_spec (by rw [h3]; exact inv_ne_zero hν0.ne'), h3, inv_inv]; exact hν

/-- **A spectral gap passes to finite models.** Let `H ≥ -b` have the gap `g > 0`. For `g' < g` and
    `w > 0` there are `κ > 0` and a vector `χ` such that every finite model of `H` with precision
    `κ` whose range comes within `κ` of `χ` has a cluster of energies within `w` of the lowest
    point `E₀` of the spectrum of `H`, with gap `g'`. -/
theorem SemiBdd.exists_cluster (h : SemiBdd H b) (hb : 0 ≤ b) {g : ℝ} (hg : HasSpecGap H g)
    (hg0 : 0 < g) {g' w : ℝ} (hg' : g' < g) (hw : 0 < w) :
    ∃ κ > 0, ∃ (χ : F) (E₀ : ℝ), ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {A : G →L[ℂ] G} {J : G →L[ℂ] F},
      IsModel H b κ A J → (∃ φ, ‖J φ - χ‖ ≤ κ) → ∃ P₀, IsCluster A P₀ E₀ w g' ∧ P₀ ≠ 0 := by
  obtain ⟨E₀, ⟨hE, -⟩, hgap⟩ := hg
  obtain ⟨g₁, h1, h2⟩ := exists_between (max_lt hg' hg0)
  obtain ⟨h3, h4⟩ := max_lt_iff.mp h1
  obtain ⟨δ, hδ, h5⟩ := exists_between (lt_min hw (lt_min h4 (sub_pos.mpr h2)))
  obtain ⟨h6, h7⟩ := lt_min_iff.mp h5
  obtain ⟨h8, h9⟩ := lt_min_iff.mp h7
  obtain ⟨κ, hκ, H₁, H₂⟩ := h.model_energies hb (E₀ + g₁) hδ
  obtain ⟨χ, hχ⟩ := H₁ E₀ hE (by linarith)
  refine ⟨κ, hκ, χ, E₀, fun {G _ _ _ _ A J} hA hφ => ?_⟩
  obtain ⟨v, l, hv⟩ := exists_eigenbasis hA.sa
  obtain ⟨l₀, v₀, hv₀, hl₀, hl₀E⟩ := hχ hA hφ
  have hlow : ∀ i, l i < E₀ + g₁ → |l i - E₀| ≤ w := fun i hi => by
    obtain ⟨x, hx, hxl⟩ := H₂ hA (l i) (v i) (v.orthonormal.1 i) (hv i) hi.le
    have h10 := abs_le.mp hxl
    have h11 : x = E₀ := by
      by_contra h12
      linarith [hgap x hx h12, h10.2]
    rw [h11, abs_sub_comm] at hxl
    exact hxl.trans h6.le
  have hne : ∃ i, l i < E₀ + g₁ := by
    by_contra hcon
    push Not at hcon
    have h10 : (E₀ + g₁) * ‖v₀‖ ^ 2 ≤ (⟪v₀, A v₀⟫_ℂ).re := by
      rw [form_eq v hA.sa hv, norm_sq_eq v, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcon i) (sq_nonneg _)
    rw [hl₀, re_inner_smul_self, hv₀] at h10
    linarith [(abs_le.mp hl₀E).2]
  obtain ⟨P, hP, hP0⟩ := cluster_of_eigenvalues hA.sa v hv hw.le hlow hne
  exact ⟨P, hP.mono le_rfl h3.le, hP0⟩

/-- An energy of an operator with a cluster lies in the cluster or above the gap. -/
lemma cluster_dichotomy {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {A P : G →L[ℂ] G} {e₀ w g : ℝ} (hC : IsCluster A P e₀ w g) {l : ℝ} {v : G}
    (hv1 : ‖v‖ = 1) (hv : A v = (l : ℂ) • v) : |l - e₀| ≤ w ∨ e₀ + g ≤ l := by
  by_cases hP : P v = 0
  · right
    have h1 := hC.gap v hP
    rw [hv, re_inner_smul_self, hv1] at h1; linarith
  · left
    have h1 : A (P v) = (l : ℂ) • P v := by
      rw [app_mul hC.comm v, show (P * A) v = P (A v) from rfl, hv, map_smul]
    have h2 := hC.res v
    rw [h1, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr hP)

/-- A cluster that is not zero contains an energy. -/
lemma cluster_nonempty {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [FiniteDimensional ℂ G] {A P : G →L[ℂ] G} {e₀ w g : ℝ} (hA : star A = A)
    (hC : IsCluster A P e₀ w g) (hP : P ≠ 0) :
    ∃ (l : ℝ) (v : G), ‖v‖ = 1 ∧ A v = (l : ℂ) • v ∧ |l - e₀| ≤ w := by
  obtain ⟨v, l, hv⟩ := exists_eigenbasis hA
  have h1 : ∃ i, P (v i) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hP (ContinuousLinearMap.ext fun x => ?_)
    rw [← v.sum_repr x, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hcon, smul_zero]
  obtain ⟨i, hi⟩ := h1
  refine ⟨l i, v i, v.orthonormal.1 i, hv i, ?_⟩
  have h1 : A (P (v i)) = (l i : ℂ) • P (v i) := by
    rw [app_mul hC.comm (v i), show (P * A) (v i) = P (A (v i)) from rfl, hv, map_smul]
  have h2 := hC.res (v i)
  rw [h1, ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real] at h2
  exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr hi)

/-- **The gap from finite models.** If for all `g' < g` and `w > 0` there are arbitrarily precise
    finite models of `H ≥ -b`, close to any two given states, that have a cluster of width `w` with
    gap `g'`, then `H` has the spectral gap `g`. -/
theorem SemiBdd.hasSpecGap (h : SemiBdd H b) (hb : 0 ≤ b) {g : ℝ} (hg : 0 < g)
    (H' : ∀ g', 0 < g' → g' < g → ∀ w > 0, ∀ κ > 0, ∀ χ : Bool → F, ∃ (G : Type)
      (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (_ : FiniteDimensional ℂ G) (A : G →L[ℂ] G) (J : G →L[ℂ] F) (P₀ : G →L[ℂ] G) (e₀ : ℝ),
      IsModel H b κ A J ∧ (∀ i, ∃ φ, ‖J φ - χ i‖ ≤ κ) ∧ IsCluster A P₀ e₀ w g' ∧ P₀ ≠ 0) :
    HasSpecGap H g := by
  have hne : (spec H).Nonempty := by
    obtain ⟨G, _, _, _, _, A, J, P₀, e₀, hA, -, hC, hP⟩ := H' (g / 2) (by linarith) (by linarith) 1
      one_pos 1 one_pos fun _ => 0
    obtain ⟨-, v, hv, -⟩ := cluster_nonempty hA.sa hC hP
    exact h.spec_nonempty (v := J v) (by rw [← norm_pos_iff, hA.iso, hv]; exact one_pos)
  have hbdd : BddBelow (spec H) := ⟨-b, fun x hx => spec_ge h hx⟩
  set E₀ := sInf (spec H) with hE₀
  have hE : IsLeast (spec H) E₀ :=
    ⟨(isClosed_spec h).csInf_mem hne hbdd, fun x hx => csInf_le hbdd hx⟩
  refine ⟨E₀, hE, fun x hx hxE => ?_⟩
  by_contra hcon
  push Not at hcon
  have h0 : E₀ < x := lt_of_le_of_ne (hE.2 hx) (Ne.symm hxE)
  obtain ⟨δ, hδ, hδ1⟩ := exists_between
    (lt_min (by linarith : 0 < (E₀ + g - x) / 8) (by linarith : 0 < (x - E₀) / 8))
  obtain ⟨d1, d2⟩ := lt_min_iff.mp hδ1
  obtain ⟨g', hg'1, hg'2⟩ := exists_between
    (max_lt (by linarith : g - (E₀ + g - x) / 4 < g) hg)
  obtain ⟨g1, g2⟩ := max_lt_iff.mp hg'1
  obtain ⟨κ, hκ, H₁, H₂⟩ := h.model_energies hb (x + 1) hδ
  obtain ⟨χ₀, hχ₀⟩ := H₁ E₀ hE.1 (by linarith)
  obtain ⟨χ₁, hχ₁⟩ := H₁ x hx (by linarith)
  obtain ⟨G, _, _, _, _, A, J, P₀, e₀, hA, hφ, hC, hP⟩ := H' g' g2 hg'2 δ hδ κ hκ
    fun i => if i then χ₁ else χ₀
  obtain ⟨l₀, v₀, hv₀, hl₀, hl₀E⟩ := hχ₀ hA (hφ false)
  obtain ⟨l₁, v₁, hv₁, hl₁, hl₁x⟩ := hχ₁ hA (hφ true)
  obtain ⟨l₂, v₂, hv₂, hl₂, hl₂e⟩ := cluster_nonempty hA.sa hC hP
  have h1 : E₀ - δ ≤ l₂ := by
    by_cases h2 : l₂ ≤ x + 1
    · obtain ⟨y, hy, hyl⟩ := H₂ hA l₂ v₂ hv₂ hl₂ h2
      linarith [hE.2 hy, (abs_le.mp hyl).2]
    · linarith
  have k0 := abs_le.mp hl₀E
  have k1 := abs_le.mp hl₁x
  have k2 := abs_le.mp hl₂e
  rcases cluster_dichotomy hC hv₁ hl₁ with h2 | h2
  · have k3 := abs_le.mp h2
    rcases cluster_dichotomy hC hv₀ hl₀ with h3 | h3
    · have k4 := abs_le.mp h3
      linarith
    · linarith
  · linarith

end ImpurityComplexity.ContGap
