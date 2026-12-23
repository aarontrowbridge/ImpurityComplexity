import ImpurityComplexity.ContinuousGroundEvolution
import ImpurityComplexity.GroundSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The ground space of an operator with a spectral gap

`groundSpace H` is the eigenspace of the lowest point `lowest H` of the spectrum, `groundProj H` the
projection onto it, and `groundCorr H X Y t = Tr (P₀ e^{iHt} X e^{-iHt} Y) / Tr P₀`. For an operator
with a gap the ground space is not zero (`ground_ne_bot`), and vectors that `H` maps almost to
`lowest H` times themselves are close to it (`ground_near`). `ground_reach`, `cluster_near`: the
clusters of precise finite models approximate the ground space.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open ContinuousLinearMap GappedHam
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {H : F →ₗ.[ℂ] F} {b g : ℝ} {R : F →L[ℂ] F}

/-- The lowest point of the spectrum, the ground energy. -/
noncomputable def lowest (H : F →ₗ.[ℂ] F) : ℝ := sInf (spec H)

/-- **The ground space**: the eigenvectors of `H` for the lowest point of its spectrum. -/
noncomputable def groundSpace (H : F →ₗ.[ℂ] F) : Submodule ℂ F where
  carrier := {ψ | ∃ h : ψ ∈ H.domain, H ⟨ψ, h⟩ = (lowest H : ℂ) • ψ}
  add_mem' := fun {ψ φ} ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨H.domain.add_mem h1 h3, by
    have := H.map_add ⟨ψ, h1⟩ ⟨φ, h3⟩
    rw [h2, h4, ← smul_add] at this; exact this⟩
  zero_mem' := ⟨H.domain.zero_mem, by rw [smul_zero]; exact H.map_zero⟩
  smul_mem' := fun c ψ ⟨h1, h2⟩ => ⟨H.domain.smul_mem c h1, by
    have := H.map_smul c ⟨ψ, h1⟩
    rw [h2, smul_comm] at this; exact this⟩

/-- The projection onto the ground space, or its closure if it is not closed. -/
noncomputable def groundProj (H : F →ₗ.[ℂ] F) : F →L[ℂ] F :=
  (groundSpace H).topologicalClosure.starProjection

/-- The trace of an operator in a Hilbert basis. -/
noncomputable def opTrace (T : F →L[ℂ] F) : ℂ :=
  ∑' i, ⟪(exists_hilbertBasis ℂ F).choose_spec.choose i,
    T ((exists_hilbertBasis ℂ F).choose_spec.choose i)⟫_ℂ

/-- **The ground-state correlator** `Tr (P₀ e^{iHt} X e^{-iHt} Y) / Tr P₀`. -/
noncomputable def groundCorr (H : F →ₗ.[ℂ] F) (X Y : F →L[ℂ] F) (t : ℝ) : ℂ :=
  opTrace (groundProj H * (evolution H (-t) * X * evolution H t * Y)) / opTrace (groundProj H)

/-! ## The trace on a finite-dimensional space -/

section trace
variable {K : Submodule ℂ F} [FiniteDimensional ℂ K] {ι : Type*} [Fintype ι]
  (v : OrthonormalBasis ι ℂ K)

/-- The trace against the projection onto a finite-dimensional space, in any Hilbert basis. -/
theorem hasSum_trace {κ : Type*} (e : HilbertBasis κ ℂ F) (Z : F →L[ℂ] F) :
    HasSum (fun i => ⟪e i, K.starProjection (Z (e i))⟫_ℂ) (∑ j, ⟪(v j : F), Z (v j)⟫_ℂ) := by
  have h1 : ∀ i, ⟪e i, K.starProjection (Z (e i))⟫_ℂ =
      ∑ j, ⟪adjoint Z (v j), e i⟫_ℂ * ⟪e i, (v j : F)⟫_ℂ := fun i => by
    have h2 : K.starProjection (Z (e i)) = ∑ j, ⟪(v j : F), Z (e i)⟫_ℂ • (v j : F) := by
      have h3 := congrArg Subtype.val (v.sum_repr (K.orthogonalProjectionOnto (Z (e i))))
      rw [Submodule.coe_sum] at h3
      refine h3.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [Submodule.coe_smul, v.repr_apply_apply, Submodule.coe_inner]
      congr 1
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (v j) _
    rw [h2, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, adjoint_inner_left]
  simp only [h1]
  have h2 : ∑ j, ⟪(v j : F), Z (v j)⟫_ℂ = ∑ j, ⟪adjoint Z (v j), (v j : F)⟫_ℂ :=
    Finset.sum_congr rfl fun j _ => (adjoint_inner_left _ _ _).symm
  rw [h2]
  exact hasSum_sum fun j _ => e.hasSum_inner_mul_inner _ _

lemma opTrace_proj (Z : F →L[ℂ] F) :
    opTrace (K.starProjection * Z) = ∑ j, ⟪(v j : F), Z (v j)⟫_ℂ :=
  (hasSum_trace v _ Z).tsum_eq

variable (H) in
/-- The correlator in an orthonormal basis of a finite-dimensional ground space. -/
theorem groundCorr_eq [FiniteDimensional ℂ (groundSpace H)] (X Y : F →L[ℂ] F) (t : ℝ) :
    groundCorr H X Y t =
      (∑ i, ⟪(stdOrthonormalBasis ℂ (groundSpace H) i : F),
        (evolution H (-t) * X * evolution H t * Y) (stdOrthonormalBasis ℂ (groundSpace H) i)⟫_ℂ) /
      Module.finrank ℂ (groundSpace H) := by
  have h1 : (groundSpace H).topologicalClosure = groundSpace H :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have h2 : groundProj H = (groundSpace H).starProjection := by
    rw [groundProj]; congr 1
  have h3 := opTrace_proj (stdOrthonormalBasis ℂ (groundSpace H)) (1 : F →L[ℂ] F)
  rw [mul_one] at h3
  rw [groundCorr, h2, opTrace_proj (stdOrthonormalBasis ℂ (groundSpace H)), h3]
  congr 1
  have h4 : ∀ i, ⟪(stdOrthonormalBasis ℂ (groundSpace H) i : F),
      (1 : F →L[ℂ] F) (stdOrthonormalBasis ℂ (groundSpace H) i)⟫_ℂ = 1 := fun i => by
    show ⟪(stdOrthonormalBasis ℂ (groundSpace H) i : F), stdOrthonormalBasis ℂ (groundSpace H) i⟫_ℂ
      = 1
    rw [← Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      (stdOrthonormalBasis ℂ (groundSpace H)).orthonormal.1 i]; simp
  rw [Finset.sum_congr rfl fun i _ => h4 i]; simp

end trace

/-! ## The ground space of an operator with a gap -/

lemma HasSpecGap.isLeast (hg : HasSpecGap H g) : IsLeast (spec H) (lowest H) := by
  obtain ⟨E₀, hE, -⟩ := hg
  rw [lowest, hE.csInf_eq]; exact hE

lemma HasSpecGap.gap (hg : HasSpecGap H g) : ∀ x ∈ spec H, x ≠ lowest H → lowest H + g ≤ x := by
  obtain ⟨E₀, hE, hgap⟩ := hg
  rw [lowest, hE.csInf_eq]; exact hgap

lemma HasSpecGap.one_le (h : SemiBdd H b) (hg : HasSpecGap H g) : 1 ≤ lowest H + (b + 1) := by
  linarith [spec_ge h hg.isLeast.1]

/-- The ground space is the eigenspace of the resolvent. -/
lemma mem_ground_iff (h : SemiBdd H b) (hg : HasSpecGap H g) (hR : IsRes H (b + 1) R) {ψ : F} :
    ψ ∈ groundSpace H ↔ R ψ = (((lowest H + (b + 1))⁻¹ : ℝ) : ℂ) • ψ := by
  have h1 := hg.one_le h
  have hc : ((lowest H + (b + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : lowest H + (b + 1) ≠ 0)
  constructor
  · rintro ⟨h2, h3⟩
    have h4 := hR.left ⟨ψ, h2⟩
    rw [h3, ← add_smul, ← Complex.ofReal_add, map_smul] at h4
    have h5 := congrArg (fun x => (((lowest H + (b + 1))⁻¹ : ℝ) : ℂ) • x) h4
    simp only [smul_smul] at h5
    rwa [Complex.ofReal_inv, inv_mul_cancel₀ hc, one_smul, ← Complex.ofReal_inv] at h5
  · intro h2
    have h3 : ψ = ((lowest H + (b + 1) : ℝ) : ℂ) • R ψ := by
      rw [h2, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]
    have h4 : ψ ∈ H.domain := by rw [h3]; exact H.domain.smul_mem _ (hR.mem ψ)
    refine ⟨h4, ?_⟩
    have h5 : (⟨ψ, h4⟩ : H.domain) = ((lowest H + (b + 1) : ℝ) : ℂ) • ⟨R ψ, hR.mem ψ⟩ :=
      Subtype.ext h3
    rw [h5, LinearPMap.map_smul, eq_sub_of_add_eq (hR.right ψ), smul_sub, smul_smul,
      mul_comm, ← smul_smul, ← h3, ← sub_smul]
    congr 1; push_cast; ring

/-- **Almost eigenvectors for the ground energy are close to the ground space.** -/
theorem ground_near (h : SemiBdd H b) (hg : HasSpecGap H g) (hg0 : 0 < g)
    (hR : IsRes H (b + 1) R) : ∃ γ > 0, ∀ χ, ∃ ψ ∈ groundSpace H,
      ‖χ - ψ‖ ≤ γ * ‖R χ - (((lowest H + (b + 1))⁻¹ : ℝ) : ℂ) • χ‖ := by
  have h1 := hg.one_le h
  set μ₀ := (lowest H + (b + 1))⁻¹ with hμ₀
  set μ₁ := (lowest H + g + (b + 1))⁻¹ with hμ₁
  have hμ : μ₁ < μ₀ := inv_strictAnti₀ (by linarith) (by linarith)
  have hμ₁0 : 0 < μ₁ := inv_pos.mpr (by linarith)
  have hsa : IsSelfAdjoint R := hR.sa
  -- the spectrum of the resolvent
  have hsp : ∀ x ∈ spectrum ℝ R, x = μ₀ ∨ x ≤ μ₁ := fun x hx => by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inr hμ₁0.le
    · have h2 : (x : ℂ) ∈ spectrum ℂ R := (spectrum.algebraMap_mem_iff ℂ).mpr hx
      have h3 : (x⁻¹ - (b + 1)) + (b + 1) = x⁻¹ := sub_add_cancel _ _
      have h4 : x⁻¹ - (b + 1) ∈ spec H := by
        rw [hR.mem_spec (by rw [h3]; exact inv_ne_zero hx0), h3, inv_inv]; exact h2
      have h5 : 0 < x := by
        have := spec_ge h h4
        exact inv_pos.mp (by linarith)
      by_cases h6 : x⁻¹ - (b + 1) = lowest H
      · left; rw [hμ₀, ← h6, h3, inv_inv]
      · right
        have h7 := hg.gap _ h4 h6
        rw [hμ₁, ← inv_inv x]
        exact inv_anti₀ (by linarith) (by linarith)
  set q : ℝ → ℝ := fun x => (max (μ₀ - μ₁) (μ₀ - x))⁻¹ with hq
  have hqpos : ∀ x, 0 < max (μ₀ - μ₁) (μ₀ - x) := fun x => lt_max_of_lt_left (by linarith)
  have hqc : Continuous q :=
    (continuous_const.max (continuous_const.sub continuous_id)).inv₀ fun x => (hqpos x).ne'
  have hpc : Continuous fun x : ℝ => μ₀ - x := continuous_const.sub continuous_id
  set D : F →L[ℂ] F := cfc (fun x : ℝ => μ₀ - x) R with hD
  have hDR : D = (μ₀ : ℂ) • 1 - R := by
    rw [hD, cfc_sub (fun _ => μ₀) (fun x => x) R (continuous_const.continuousOn)
      (continuous_id.continuousOn), cfc_const μ₀ R hsa, cfc_id' ℝ R hsa,
      Algebra.algebraMap_eq_smul_one]
    rfl
  set B : F →L[ℂ] F := cfc q R with hB
  have hkey : D * (B * D) = D := by
    rw [hB, hD, ← cfc_mul q (fun x : ℝ => μ₀ - x) R hqc.continuousOn hpc.continuousOn,
      ← cfc_mul (fun x : ℝ => μ₀ - x) (fun x => q x * (μ₀ - x)) R hpc.continuousOn
        (hqc.mul hpc).continuousOn]
    refine cfc_congr fun x hx => ?_
    rcases hsp x hx with rfl | hx
    · simp
    · have h2 : max (μ₀ - μ₁) (μ₀ - x) = μ₀ - x := max_eq_right (by linarith)
      have h3 : μ₀ - x ≠ 0 := by linarith
      simp only [hq, h2]; field_simp
  refine ⟨‖B‖ + 1, by positivity, fun χ => ⟨χ - B (D χ), ?_, ?_⟩⟩
  · rw [mem_ground_iff h hg hR, ← hμ₀]
    have h2 : D (χ - B (D χ)) = 0 := by
      rw [map_sub, show D (B (D χ)) = D χ from congrArg (fun T : F →L[ℂ] F => T χ) hkey, sub_self]
    generalize χ - B (D χ) = y at h2 ⊢
    rw [hDR] at h2
    exact (sub_eq_zero.mp h2).symm
  · rw [sub_sub_cancel]
    have h2 : D χ = -(R χ - (μ₀ : ℂ) • χ) := by rw [hDR, neg_sub]; rfl
    refine (B.le_opNorm _).trans ?_
    rw [h2, norm_neg]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **There is a ground state.** -/
theorem ground_ne_bot (h : SemiBdd H b) (hg : HasSpecGap H g) (hg0 : 0 < g) :
    groundSpace H ≠ ⊥ := by
  obtain ⟨R, hR, -⟩ := h.exists_res (lt_add_one b)
  obtain ⟨γ, hγ, hnear⟩ := ground_near h hg hg0 hR
  have h1 := hg.one_le h
  obtain ⟨χ, hχ1, hχ⟩ := exists_approx_eigenvector hR.sa
    ((hR.mem_spec (by linarith : lowest H + (b + 1) ≠ 0)).mp hg.isLeast.1)
    (show 0 < 1 / (2 * γ) by positivity)
  obtain ⟨ψ, hψ, hd⟩ := hnear χ
  intro hbot
  rw [hbot, Submodule.mem_bot] at hψ
  rw [hψ, sub_zero, hχ1] at hd
  have h2 := hd.trans (mul_le_mul_of_nonneg_left hχ hγ.le)
  have h3 : γ * (1 / (2 * γ)) = 1 / 2 := by field_simp
  linarith

/-! ## Clusters of finite models -/

section model
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : G →L[ℂ] G} {J : G →L[ℂ] F} {P₀ S : G →L[ℂ] G} {κ w g' : ℝ}

lemma IsModel.adjoint_mul (hM : IsModel H b κ A J) (φ : G) : adjoint J (J φ) = φ := by
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self J).mp hM.iso
  exact congrArg (fun T : G →L[ℂ] G => T φ) h1

lemma IsModel.norm_adjoint_le (hM : IsModel H b κ A J) (ψ : F) : ‖adjoint J ψ‖ ≤ ‖ψ‖ := by
  refine ((adjoint J).le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact J.opNorm_le_bound zero_le_one fun φ => by rw [hM.iso, one_mul]

/-- A state in the cluster is close to the ground space. -/
theorem cluster_near (h : SemiBdd H b) (hb : 0 ≤ b) (hg : HasSpecGap H g) (hg0 : 0 < g) {δ : ℝ}
    (hδ : 0 < δ) : ∃ κ > 0, ∃ w > 0, ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] {A : G →L[ℂ] G} {J : G →L[ℂ] F} {P₀ : G →L[ℂ] G} {g' : ℝ},
      IsModel H b κ A J → IsCluster A P₀ (lowest H) w g' → ∀ v, ∃ ψ ∈ groundSpace H,
        ‖J (P₀ v) - ψ‖ ≤ δ * ‖P₀ v‖ := by
  obtain ⟨R, hR, hRn⟩ := h.exists_res (lt_add_one b)
  rw [add_sub_cancel_left, inv_one] at hRn
  simp only [one_mul] at hRn
  obtain ⟨γ, hγ, hnear⟩ := ground_near h hg hg0 hR
  have h1 := hg.one_le h
  refine ⟨δ / (2 * γ * (b + 3)), by positivity, δ / (2 * γ), by positivity,
    fun {G _ _ _ A J P₀ g'} hM hC v => ?_⟩
  obtain ⟨S, -, hS, hS', hSn⟩ := hM.exists_res
  set μ₀ := (lowest H + (b + 1))⁻¹ with hμ₀
  have hμ₀1 : μ₀ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hμ₀0 : 0 < μ₀ := inv_pos.mpr (by linarith)
  set y := P₀ v with hy
  obtain ⟨ψ, hψ, hd⟩ := hnear (J y)
  refine ⟨ψ, hψ, hd.trans ?_⟩
  have h2 : ‖S y - (μ₀ : ℂ) • y‖ ≤ δ / (2 * γ) * ‖y‖ := by
    have h3 : S y - (μ₀ : ℂ) • y = -((μ₀ : ℂ) • S (A y - (lowest H : ℂ) • y)) := by
      have h4 := hS' y
      rw [map_add, map_smul] at h4
      have h5 : S (A y) = y - ((b + 1 : ℝ) : ℂ) • S y := eq_sub_of_add_eq h4
      have h6 : (μ₀ : ℂ) * ((b + 1 : ℝ) : ℂ) + (μ₀ : ℂ) * (lowest H : ℂ) = 1 := by
        rw [← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_mul, add_comm (b + 1), hμ₀,
          inv_mul_cancel₀ (by linarith), Complex.ofReal_one]
      rw [map_sub, map_smul, h5]
      have h7 : S y = ((μ₀ : ℂ) * ((b + 1 : ℝ) : ℂ) + (μ₀ : ℂ) * (lowest H : ℂ)) • S y := by
        rw [h6, one_smul]
      conv_lhs => rw [h7]
      module
    rw [h3, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₀0.le]
    calc μ₀ * ‖S (A y - (lowest H : ℂ) • y)‖ ≤ 1 * ‖A y - (lowest H : ℂ) • y‖ :=
          mul_le_mul hμ₀1 (hSn _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hC.res v
  have h3 : ‖R (J y) - (μ₀ : ℂ) • J y‖ ≤ δ / (2 * γ) * ‖y‖ + δ / (2 * γ) * ‖y‖ := by
    have e : R (J y) - (μ₀ : ℂ) • J y = (R (J y) - J (S y)) + J (S y - (μ₀ : ℂ) • y) := by
      rw [map_sub, map_smul]; abel
    rw [e]
    refine norm_add_le_of_le ?_ (by rw [hM.iso]; exact h2)
    refine (hM.res_close hb (by positivity) hR hRn hS hSn y).trans (le_of_eq ?_)
    field_simp
  refine (mul_le_mul_of_nonneg_left h3 hγ.le).trans (le_of_eq ?_)
  field_simp; ring

/-- Outside a cluster the resolvent is smaller. -/
lemma cluster_res_le (hC : IsCluster A P₀ (lowest H) w g') (h0 : 0 < lowest H + g' + (b + 1))
    (hS : ∀ y, A (S y) + ((b + 1 : ℝ) : ℂ) • S y = y)
    (hS' : ∀ y, S (A y + ((b + 1 : ℝ) : ℂ) • y) = y) {η : G} (hη : P₀ η = 0) :
    ‖S η‖ ≤ (lowest H + g' + (b + 1))⁻¹ * ‖η‖ := by
  have hcomm : P₀ (S η) = 0 := by
    have h1 := hS' (P₀ (S η))
    have h2 : A (P₀ (S η)) = P₀ (A (S η)) := app_mul hC.comm (S η)
    rw [h2, ← map_smul, ← map_add, hS, hη, map_zero] at h1
    exact h1.symm
  have h1 := hC.gap _ hcomm
  have h2 : (⟪S η, η⟫_ℂ).re = (⟪S η, A (S η)⟫_ℂ).re + (b + 1) * ‖S η‖ ^ 2 := by
    have h3 : (⟪S η, η⟫_ℂ).re = (⟪S η, A (S η) + ((b + 1 : ℝ) : ℂ) • S η⟫_ℂ).re := by rw [hS]
    rw [h3, inner_add_right, Complex.add_re, re_inner_smul_self]
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (S η) η)
  rcases (norm_nonneg (S η)).eq_or_lt with h4 | h4
  · rw [← h4]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ h0]
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith

/-- **The cluster contains the ground states** that the model reaches. -/
theorem ground_reach (h : SemiBdd H b) (hb : 0 ≤ b) (hg : HasSpecGap H g) (hg' : 0 < g') {δ : ℝ}
    (hδ : 0 < δ) : ∃ κ > 0, ∀ {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] {A : G →L[ℂ] G} {J : G →L[ℂ] F} {P₀ : G →L[ℂ] G} {w : ℝ},
      IsModel H b κ A J → IsCluster A P₀ (lowest H) w g' → ∀ ψ ∈ groundSpace H, ‖ψ‖ = 1 →
        (∃ φ, ‖J φ - ψ‖ ≤ κ) → ‖J (P₀ (adjoint J ψ)) - ψ‖ ≤ δ := by
  obtain ⟨R, hR, hRn⟩ := h.exists_res (lt_add_one b)
  rw [add_sub_cancel_left, inv_one] at hRn
  simp only [one_mul] at hRn
  have h1 := hg.one_le h
  set μ₀ := (lowest H + (b + 1))⁻¹ with hμ₀
  set m₁ := (lowest H + g' + (b + 1))⁻¹ with hm₁
  have hμ₀1 : μ₀ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hμ₀0 : 0 < μ₀ := inv_pos.mpr (by linarith)
  have hγ : 0 < μ₀ - m₁ := sub_pos.mpr (inv_strictAnti₀ (by linarith) (by linarith))
  obtain ⟨κ, hκ, hκ1⟩ := exists_between
    (lt_min (one_pos : (0 : ℝ) < 1) (show 0 < δ / (2 + (2 * b + 8) / (μ₀ - m₁)) by positivity))
  obtain ⟨k1, k2⟩ := lt_min_iff.mp hκ1
  rw [lt_div_iff₀ (by positivity)] at k2
  refine ⟨κ, hκ, fun {G _ _ _ A J P₀ w} hM hC ψ hψ hψ1 ⟨φ, hφ⟩ => ?_⟩
  obtain ⟨S, -, hS, hS', hSn⟩ := hM.exists_res
  have hφ2 : ‖φ‖ ≤ 2 := by
    rw [← hM.iso]
    have h2 := norm_add_le (J φ - ψ) ψ
    rw [sub_add_cancel, hψ1] at h2; linarith
  -- the reached state is an approximate eigenvector
  have h2 : ‖S φ - (μ₀ : ℂ) • φ‖ ≤ κ * (2 * b + 8) := by
    rw [← hM.iso, map_sub, map_smul]
    have h3 := (mem_ground_iff h hg hR).mp hψ
    have e : J (S φ) - (μ₀ : ℂ) • J φ = -(R (J φ) - J (S φ)) + R (J φ - ψ) +
        -((μ₀ : ℂ) • (J φ - ψ)) := by
      rw [map_sub, h3, smul_sub]; abel
    rw [e]
    have k3 := hM.res_close hb hκ.le hR hRn hS hSn φ
    have k4 : κ * (b + 3) * ‖φ‖ ≤ κ * (b + 3) * 2 := mul_le_mul_of_nonneg_left hφ2 (by positivity)
    have k5 : ‖(μ₀ : ℂ) • (J φ - ψ)‖ ≤ κ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₀0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ₀1).trans hφ
    calc _ ≤ κ * (b + 3) * 2 + κ + κ := by
          refine norm_add_le_of_le (norm_add_le_of_le ?_ ((hRn _).trans hφ)) (by rwa [norm_neg])
          rw [norm_neg]; exact k3.trans k4
      _ = _ := by ring
  -- its part outside the cluster is small
  set η := φ - P₀ φ with hη
  have hPη : P₀ η = 0 := by rw [hη, map_sub, app_mul hC.idem, sub_self]
  have hSP : P₀ (S φ) = S (P₀ φ) := by
    have h3 := hS' (P₀ (S φ))
    have h4 : A (P₀ (S φ)) = P₀ (A (S φ)) := app_mul hC.comm (S φ)
    rw [h4, ← map_smul, ← map_add, hS] at h3
    exact h3.symm
  have h3 : ‖S η - (μ₀ : ℂ) • η‖ ≤ κ * (2 * b + 8) := by
    have e : S η - (μ₀ : ℂ) • η = (S φ - (μ₀ : ℂ) • φ) - P₀ (S φ - (μ₀ : ℂ) • φ) := by
      have k3 : P₀ (S φ - (μ₀ : ℂ) • φ) = S (P₀ φ) - (μ₀ : ℂ) • P₀ φ := by
        rw [map_sub, map_smul, hSP]
      rw [k3, hη, map_sub, smul_sub]; abel
    rw [e]
    have k3 : star (1 - P₀) = 1 - P₀ := by rw [star_sub, star_one, hC.sa]
    have k4 : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hC.idem, sub_self, sub_zero]
    exact (norm_proj_le k3 k4 _).trans h2
  have h4 : (μ₀ - m₁) * ‖η‖ ≤ κ * (2 * b + 8) := by
    have k3 := cluster_res_le hC (by linarith) hS hS' hPη
    have k4 : ‖(μ₀ : ℂ) • η‖ = μ₀ * ‖η‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ₀0.le]
    have k5 := norm_sub_norm_le ((μ₀ : ℂ) • η) (S η)
    rw [k4, norm_sub_rev ((μ₀ : ℂ) • η) (S η)] at k5
    rw [← hm₁] at k3
    linarith
  have h5 : ‖η‖ ≤ κ * ((2 * b + 8) / (μ₀ - m₁)) := by
    rw [← mul_div_assoc, le_div_iff₀ hγ]; linarith
  have h6 : ‖adjoint J ψ - φ‖ ≤ κ := by
    have k3 : adjoint J ψ - φ = adjoint J (ψ - J φ) := by rw [map_sub, hM.adjoint_mul]
    rw [k3]
    exact (hM.norm_adjoint_le _).trans (by rw [norm_sub_rev]; exact hφ)
  have e : J (P₀ (adjoint J ψ)) - ψ = J (P₀ (adjoint J ψ - φ)) + -(J η) + (J φ - ψ) := by
    rw [hη]; simp only [map_sub]; abel
  rw [e]
  calc _ ≤ κ + κ * ((2 * b + 8) / (μ₀ - m₁)) + κ := by
        refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) hφ
        · rw [hM.iso]; exact (norm_proj_le hC.sa hC.idem _).trans h6
        · rw [norm_neg, hM.iso]; exact h5
    _ = κ * (2 + (2 * b + 8) / (μ₀ - m₁)) := by ring
    _ ≤ δ := k2.le

/-- Orthonormal ground states that the cluster contains up to `δ` bound its rank from below. -/
theorem card_le_rank [FiniteDimensional ℂ G] (hM : IsModel H b κ A J) (hsa : star P₀ = P₀)
    (hi : P₀ * P₀ = P₀) {k : ℕ} {v : Fin k → F} (hv : Orthonormal ℂ v) {δ : ℝ}
    (h : ∀ i, ‖J (P₀ (adjoint J (v i))) - v i‖ ≤ δ) : k * (1 - δ) ≤ hs P₀ := by
  have h1 : ∀ i, 1 - δ ≤ ‖P₀ (adjoint J (v i))‖ ^ 2 := fun i => by
    have h2 : (⟪v i, J (P₀ (adjoint J (v i)))⟫_ℂ).re = ‖P₀ (adjoint J (v i))‖ ^ 2 := by
      rw [← adjoint_inner_left, ← app_mul hi, ← proj_inner hsa, app_mul hi,
        inner_self_eq_norm_sq_to_K]; norm_cast
    have h3 : ⟪v i, J (P₀ (adjoint J (v i)))⟫_ℂ =
        1 + ⟪v i, J (P₀ (adjoint J (v i))) - v i⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hv.1 i]; simp
    have h4 := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (v i) (J (P₀ (adjoint J (v i))) - v i))
    rw [hv.1 i, one_mul] at h4
    have h5 := (abs_le.mp (h4.trans (h i))).1
    rw [← h2, h3, Complex.add_re, Complex.one_re]; linarith
  set e := stdOrthonormalBasis ℂ G
  have h2 : ∑ i, ‖P₀ (adjoint J (v i))‖ ^ 2 ≤ hs P₀ := by
    have h3 : ∀ i, ‖P₀ (adjoint J (v i))‖ ^ 2 = ∑ j, ‖⟪v i, J (P₀ (e j))⟫_ℂ‖ ^ 2 := fun i => by
      rw [norm_sq_eq e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← proj_inner hsa, adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm, hs]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hM.iso]
    exact hv.sum_inner_products_le _
  calc (k : ℝ) * (1 - δ) = ∑ _i : Fin k, (1 - δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum fun i _ => h1 i).trans h2

end model

end ImpurityComplexity.ContGap
