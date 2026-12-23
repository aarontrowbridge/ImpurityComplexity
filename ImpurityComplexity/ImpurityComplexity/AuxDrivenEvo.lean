import ImpurityComplexity.AuxContinuous

/-!
# Ordered exponentials

`IsOrdExp A t U`: `U = 𝒯 exp ∫₀ᵗ A(s) ds`, the value at `t` of the solution of `V' = A(s) V`,
`V(0) = 1`. For a continuous matrix `A` it exists (`exists_ordExp`), it is unique
(`IsOrdExp.unique`), and it is the limit of the products of `N` constant steps (`tendsto_steps`).
`Evo A` contains the solution for all times and its inverse, so that `p a b = V(b) V(a)⁻¹` is the
propagator from `a` to `b`; `Evo.duhamel` is Duhamel's formula for two generators.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace MeasureTheory Filter Topology Set

section ring
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- **The ordered exponential** `U = 𝒯 exp ∫₀ᵗ A(s) ds`: the value at `t` of the solution of
    `V' = A(s) V`, `V(0) = 1`. -/
def IsOrdExp (A : ℝ → R) (t : ℝ) (U : R) : Prop :=
  ∃ V : ℝ → R, V 0 = 1 ∧ V t = U ∧ ∀ s ∈ Icc 0 t, HasDerivWithinAt V (A s * V s) (Icc 0 t) s

/-- The solution of `V' = A V`, `V(0) = 1` for all times, and its inverse. -/
structure Evo (A : ℝ → R) where
  V : ℝ → R
  Vi : ℝ → R
  V0 : V 0 = 1
  VVi : ∀ s, V s * Vi s = 1
  ViV : ∀ s, Vi s * V s = 1
  dV : ∀ s, HasDerivAt V (A s * V s) s
  dVi : ∀ s, HasDerivAt Vi (-(Vi s * A s)) s

namespace Evo
variable {A B : ℝ → R} (e : Evo A)

/-- The propagator from `a` to `b`. -/
def p (a b : ℝ) : R := e.V b * e.Vi a

lemma p_self (a : ℝ) : e.p a a = 1 := e.VVi a
lemma p_mul (a b c : ℝ) : e.p b c * e.p a b = e.p a c := by
  rw [p, p, p, mul_assoc, ← mul_assoc (e.Vi b), e.ViV, one_mul]
lemma p_zero (t : ℝ) : e.p 0 t = e.V t := by
  have h := e.VVi 0
  rw [e.V0, one_mul] at h
  rw [p, h, mul_one]

lemma cont_V : Continuous e.V := continuous_iff_continuousAt.mpr fun s => (e.dV s).continuousAt
lemma cont_Vi : Continuous e.Vi := continuous_iff_continuousAt.mpr fun s => (e.dVi s).continuousAt
lemma cont_p {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => e.p (f x) (g x) :=
  (e.cont_V.comp hg).mul (e.cont_Vi.comp hf)

/-- The solution is unique. -/
lemma eq_V {A' : ℝ → R} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ s ∈ Icc 0 t, A' s = A s) {U : R}
    (h : IsOrdExp A' t U) : U = e.V t := by
  obtain ⟨W, h0, rfl, hW⟩ := h
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => e.Vi s * W s) 0 (Icc 0 t) s := by
    intro s hs
    refine ((e.dVi s).hasDerivWithinAt.mul (hW s hs)).congr_deriv ?_
    rw [hA s hs]; noncomm_ring
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := 0) (by simp) t ⟨ht, le_rfl⟩
  have h2 : e.Vi 0 = 1 := by have := e.VVi 0; rwa [e.V0, one_mul] at this
  rw [zero_mul, h0, h2, mul_one] at h1
  have h3 : e.Vi t * W t = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  calc W t = e.V t * (e.Vi t * W t) := by rw [← mul_assoc, e.VVi, one_mul]
    _ = _ := by rw [h3, mul_one]

lemma isOrdExp {A' : ℝ → R} {t : ℝ} (hA : ∀ s ∈ Icc 0 t, A' s = A s) :
    IsOrdExp A' t (e.V t) :=
  ⟨e.V, e.V0, rfl, fun s hs => by rw [hA s hs]; exact (e.dV s).hasDerivWithinAt⟩

lemma const_of_deriv {f : ℝ → R} (h : ∀ s, HasDerivAt f 0 s) (a b : ℝ) : f a = f b :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) a b

lemma Vi0 : e.Vi 0 = 1 := by have := e.VVi 0; rwa [e.V0, one_mul] at this

/-- Two solutions have the same propagators. -/
lemma p_unique (e' : Evo A) (a b : ℝ) : e.p a b = e'.p a b := by
  have hd : ∀ s, HasDerivAt (fun s => e'.Vi s * e.V s) 0 s := by
    intro s
    refine ((e'.dVi s).mul (e.dV s)).congr_deriv ?_
    noncomm_ring
  have h1 : ∀ s, e'.Vi s * e.V s = 1 := fun s =>
    (const_of_deriv hd s 0).trans (by rw [e.V0, e'.Vi0, one_mul])
  have h2 : ∀ s, e.V s = e'.V s := fun s => by
    calc e.V s = e'.V s * (e'.Vi s * e.V s) := by rw [← mul_assoc, e'.VVi, one_mul]
      _ = _ := by rw [h1, mul_one]
  have h3 : ∀ s, e.Vi s = e'.Vi s := fun s => by
    calc e.Vi s = e.Vi s * (e'.V s * e'.Vi s) := by rw [e'.VVi, mul_one]
      _ = _ := by rw [← h2, ← mul_assoc, e.ViV, one_mul]
  rw [p, p, h2, h3]

/-- The solution for an equal generator. -/
def congr (h : ∀ s, B s = A s) : Evo B where
  V := e.V
  Vi := e.Vi
  V0 := e.V0
  VVi := e.VVi
  ViV := e.ViV
  dV s := by rw [h]; exact e.dV s
  dVi s := by rw [h]; exact e.dVi s

lemma congr_p (h : ∀ s, B s = A s) (a b : ℝ) : (e.congr h).p a b = e.p a b := rfl

/-- What commutes with the generator commutes with the solution. -/
lemma comm {x : R} (h : ∀ s, Commute x (A s)) (s : ℝ) : Commute x (e.V s) ∧ Commute x (e.Vi s) := by
  have hd : ∀ s, HasDerivAt (fun s => e.Vi s * (x * e.V s)) 0 s := by
    intro s
    refine ((e.dVi s).mul ((e.dV s).const_mul x)).congr_deriv ?_
    rw [← mul_assoc x, (h s).eq]; noncomm_ring
  have h1 : e.Vi s * (x * e.V s) = e.Vi 0 * (x * e.V 0) := const_of_deriv hd s 0
  rw [e.V0, e.Vi0, mul_one, one_mul] at h1
  have h2 : x * e.V s = e.V s * x := by
    calc x * e.V s = e.V s * (e.Vi s * (x * e.V s)) := by rw [← mul_assoc, e.VVi, one_mul]
      _ = _ := by rw [h1]
  refine ⟨h2, ?_⟩
  calc x * e.Vi s = e.Vi s * (e.V s * x) * e.Vi s := by rw [← mul_assoc, e.ViV, one_mul]
    _ = e.Vi s * x := by rw [← h2, mul_assoc, mul_assoc, e.VVi, mul_one]

lemma comm_p {x : R} (h : ∀ s, Commute x (A s)) (a b : ℝ) : Commute x (e.p a b) :=
  (e.comm h b).1.mul_right (e.comm h a).2

/-- The image under a homomorphism. -/
def map {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] [CompleteSpace R']
    (ε : R →ₐ[ℂ] R') (hε : Continuous ε) : Evo fun s => ε (A s) where
  V s := ε (e.V s)
  Vi s := ε (e.Vi s)
  V0 := by rw [e.V0, map_one]
  VVi s := by rw [← map_mul, e.VVi, map_one]
  ViV s := by rw [← map_mul, e.ViV, map_one]
  dV s := by
    have := ((⟨ε.toLinearMap, hε⟩ : R →L[ℂ] R').restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (e.dV s)
    refine this.congr_deriv ?_
    exact map_mul ε _ _
  dVi s := by
    have := ((⟨ε.toLinearMap, hε⟩ : R →L[ℂ] R').restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (e.dVi s)
    refine this.congr_deriv ?_
    show ε (-(e.Vi s * A s)) = _
    rw [map_neg, map_mul]

lemma map_p {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] [CompleteSpace R']
    (ε : R →ₐ[ℂ] R') (hε : Continuous ε) (a b : ℝ) : (e.map ε hε).p a b = ε (e.p a b) :=
  (map_mul ε _ _).symm

/-- A constant generator. -/
noncomputable def const (X : R) : Evo fun _ => X where
  V s := exp ((s : ℂ) • X)
  Vi s := exp (((-s : ℝ) : ℂ) • X)
  V0 := by rw [Complex.ofReal_zero, zero_smul, exp_zero]
  VVi s := by
    have e : ((-s : ℝ) : ℂ) • X = -((s : ℂ) • X) := by push_cast; rw [neg_smul]
    rw [e]; exact exp_mul_exp_neg ((s : ℂ) • X)
  ViV s := by
    have e : ((-s : ℝ) : ℂ) • X = -((s : ℂ) • X) := by push_cast; rw [neg_smul]
    rw [e]; exact exp_neg_mul_exp ((s : ℂ) • X)
  dV s := (hasDerivAt_exp_ofReal X s).congr_deriv (exp_comm_self X s)
  dVi s := by
    have h := (hasDerivAt_exp_ofReal X (0 - s)).comp_const_sub 0 s
    simp only [zero_sub] at h
    exact h

lemma const_p (X : R) (a b : ℝ) : (const X).p a b = exp (((b - a : ℝ) : ℂ) • X) := by
  show exp ((b : ℂ) • X) * exp (((-a : ℝ) : ℂ) • X) = _
  rw [← exp_add_commute (((Commute.refl X).smul_left _).smul_right _), ← add_smul]
  congr 2; push_cast; ring

/-- A generator with an additional constant that commutes with it. -/
noncomputable def addConst (X : R) (h : ∀ s, Commute X (A s)) : Evo fun s => A s + X where
  V s := e.V s * (const X).V s
  Vi s := (const X).Vi s * e.Vi s
  V0 := by rw [e.V0, (const X).V0, one_mul]
  VVi s := by
    rw [mul_assoc, ← mul_assoc ((const X).V s), (const X).VVi, one_mul, e.VVi]
  ViV s := by
    rw [mul_assoc, ← mul_assoc (e.Vi s), e.ViV, one_mul, (const X).ViV]
  dV s := by
    refine ((e.dV s).mul ((const X).dV s)).congr_deriv ?_
    have := (e.comm h s).1.eq
    rw [← mul_assoc (e.V s) X, ← this]; noncomm_ring
  dVi s := by
    refine (((const X).dVi s).mul (e.dVi s)).congr_deriv ?_
    have := (e.comm h s).2.eq
    rw [mul_add, neg_mul, mul_assoc _ X, this]; noncomm_ring

lemma addConst_p (X : R) (h : ∀ s, Commute X (A s)) (a b : ℝ) :
    (e.addConst X h).p a b = e.p a b * exp (((b - a : ℝ) : ℂ) • X) := by
  have h1 : Commute ((const X).p a b) (e.Vi a) := by
    rw [const_p]; exact (((e.comm h a).2.smul_left _).exp_left)
  rw [← const_p]
  show e.V b * (const X).V b * ((const X).Vi a * e.Vi a) = _
  calc _ = e.V b * ((const X).p a b * e.Vi a) := by rw [p]; noncomm_ring
    _ = _ := by rw [h1.eq, ← mul_assoc]; rfl

/-- **Duhamel's formula** for the generators `A` and `B = A + W`. -/
lemma duhamel (g : Evo B) {W : ℝ → R} (hB : ∀ s, B s = A s + W s) (hW : Continuous W) (a b : ℝ) :
    g.p a b = e.p a b + ∫ u in a..b, e.p u b * (W u * g.p a u) := by
  have hd : ∀ u, HasDerivAt (fun u => e.p u b * g.p a u) (e.p u b * (W u * g.p a u)) u := by
    intro u
    refine (((e.dVi u).const_mul (e.V b)).mul ((g.dV u).mul_const (g.Vi a))).congr_deriv ?_
    rw [hB, p, p]; noncomm_ring
  have hc : Continuous fun u => e.p u b * (W u * g.p a u) :=
    (e.cont_p continuous_id continuous_const).mul (hW.mul (g.cont_p continuous_const continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _),
    e.p_self, g.p_self]
  simp

/-- Growth of the propagator. -/
lemma norm_p_le [NormOneClass R] {G : ℝ} (hG : ∀ s, ‖A s‖ ≤ G) {a b : ℝ} (hab : a ≤ b) :
    ‖e.p a b‖ ≤ Real.exp (G * (b - a)) := by
  have hd : ∀ s, HasDerivAt (fun s => e.p a s) (A s * e.p a s) s := fun s => by
    refine ((e.dV s).mul_const (e.Vi a)).congr_deriv ?_
    rw [p, mul_assoc]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => e.p a s)
    (f' := fun s => A s * e.p a s) (δ := 1) (K := G) (ε := 0) (a := a) (b := b)
    (e.cont_p continuous_const continuous_id).continuousOn (fun s _ => (hd s).hasDerivWithinAt)
    (by simp [e.p_self]) (fun s _ => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hG s) (norm_nonneg _)))
    b ⟨hab, le_rfl⟩
  rwa [gronwallBound_ε0, one_mul] at h

end Evo

lemma IsOrdExp.congr {A A' : ℝ → R} {t : ℝ} {U : R} (h : IsOrdExp A t U)
    (hA : ∀ s ∈ Icc 0 t, A' s = A s) : IsOrdExp A' t U := by
  obtain ⟨V, h0, h1, h2⟩ := h
  exact ⟨V, h0, h1, fun s hs => by rw [hA s hs]; exact h2 s hs⟩

end ring

/-! ## Matrices -/

section matrix
open Matrix Exchange
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The time `s`, moved into `[0, t]`. -/
def clamp (t s : ℝ) : ℝ := max 0 (min s t)

lemma clamp_mem {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : clamp t s ∈ Icc 0 t :=
  ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
lemma clamp_eq {t s : ℝ} (hs : s ∈ Icc 0 t) : clamp t s = s := by
  rw [clamp, min_eq_left hs.2, max_eq_right hs.1]
lemma continuous_clamp (t : ℝ) : Continuous (clamp t) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma isProp_iff {A : ℝ → Matrix n n ℂ} {t : ℝ} {U : Matrix n n ℂ} :
    IsProp (fun s => Complex.I • A s) t U ↔ IsOrdExp A t U := by
  have e : ∀ (s : ℝ) (V : Matrix n n ℂ), (-Complex.I) • (Complex.I • A s * V) = A s * V := by
    intro s V
    rw [smul_mul_assoc, smul_smul]; simp
  simp only [IsProp, IsOrdExp, e]

/-- **The ordered exponential exists** for a continuous generator. -/
theorem exists_ordExp {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    ∃ U, IsOrdExp A t U := by
  obtain ⟨U, hU⟩ := exists_isProp ht (hc.const_smul Complex.I)
  exact ⟨U, isProp_iff.mp hU⟩

/-- The solution for all times, for a generator that is constant outside `[0, t]`. -/
lemma exists_global {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : Continuous A)
    (h0 : ∀ s ≤ 0, A s = A 0) (h1 : ∀ s, t ≤ s → A s = A t) :
    ∃ V : ℝ → Matrix n n ℂ, V 0 = 1 ∧ ∀ s, HasDerivAt V (A s * V s) s := by
  obtain ⟨_, V, v0, -, hV⟩ := exists_ordExp ht hc.continuousOn
  let F : ℝ → Matrix n n ℂ := fun s => if s ≤ 0 then (Evo.const (A 0)).V s else
    if s ≤ t then V s else (Evo.const (A t)).V (s - t) * V t
  have f0 : ∀ s ∈ Iic (0 : ℝ), F s = (Evo.const (A 0)).V s := fun s hs => ite_eq_left hs
  have f1 : ∀ s ∈ Icc 0 t, F s = V s := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, f0 0 self_mem_Iic, v0, (Evo.const (A 0)).V0]
    · show ite _ _ _ = _
      rw [ite_eq_right (not_le.mpr h), ite_eq_left hs.2]
  have f2 : ∀ s ∈ Ici t, F s = (Evo.const (A t)).V (s - t) * V t := by
    intro s hs
    rcases (mem_Ici.mp hs).eq_or_lt with h | h
    · rw [← h, f1 t ⟨ht, le_rfl⟩, sub_self, (Evo.const (A t)).V0, one_mul]
    · show ite _ _ _ = _
      rw [ite_eq_right (not_le.mpr (ht.trans_lt h)), ite_eq_right (not_le.mpr h)]
  refine ⟨F, (f0 0 self_mem_Iic).trans (Evo.const (A 0)).V0, fun s => ?_⟩
  have hU : Iic (0 : ℝ) ∪ Icc 0 t ∪ Ici t = univ := by
    rw [Iic_union_Icc_eq_Iic ht, Iic_union_Ici]
  rw [← hasDerivWithinAt_univ, ← hU]
  refine (HasDerivWithinAt.union ?_ ?_).union ?_
  · by_cases h : s ∈ Iic (0 : ℝ)
    · rw [f0 s h, h0 s h]
      exact ((Evo.const (A 0)).dV s).hasDerivWithinAt.congr f0 (f0 s h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Iic.closure_eq])
  · by_cases h : s ∈ Icc 0 t
    · rw [f1 s h]; exact (hV s h).congr f1 (f1 s h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  · by_cases h : s ∈ Ici t
    · rw [f2 s h, h1 s h, ← mul_assoc]
      exact ((((Evo.const (A t)).dV (s - t)).comp_sub_const s t).mul_const
        (V t)).hasDerivWithinAt.congr f2 (f2 s h)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Ici.closure_eq])

/-- A continuous generator on `[0, t]`, continued by constants, has a solution for all times. -/
lemma nonempty_evo {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    Nonempty (Evo fun s => A (clamp t s)) := by
  have c1 : Continuous fun s => A (clamp t s) :=
    hc.comp_continuous (continuous_clamp t) (clamp_mem ht)
  have c0 : ∀ s ≤ 0, clamp t s = 0 := fun s hs => max_eq_left ((min_le_left _ _).trans hs)
  have c2 : ∀ s, t ≤ s → clamp t s = t := fun s hs => by
    rw [clamp, min_eq_right hs, max_eq_right ht]
  obtain ⟨V, v0, hV⟩ := exists_global ht c1 (fun s hs => by simp only [c0 s hs, c0 0 le_rfl])
    fun s hs => by simp only [c2 s hs, c2 t le_rfl]
  obtain ⟨W, w0, hW⟩ := exists_global (A := fun s => -(A (clamp t s))ᴴ) ht
    (c1.matrix_conjTranspose.neg) (fun s hs => by simp only [c0 s hs, c0 0 le_rfl])
    fun s hs => by simp only [c2 s hs, c2 t le_rfl]
  have dW : ∀ s, HasDerivAt (fun s => (W s)ᴴ) (-((W s)ᴴ * A (clamp t s))) s := by
    intro s
    have := (hW s).star
    refine this.congr_deriv ?_
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose,
      Matrix.mul_neg]
  have h1 : ∀ s, (W s)ᴴ * V s = 1 := by
    intro s
    have hd : ∀ s, HasDerivAt (fun s => (W s)ᴴ * V s) 0 s := by
      intro s
      refine ((dW s).mul (hV s)).congr_deriv ?_
      noncomm_ring
    have := Evo.const_of_deriv hd s 0
    simpa [v0, w0] using this
  exact ⟨⟨V, fun s => (W s)ᴴ, v0, fun s => mul_eq_one_comm.mp (h1 s), h1, hV, dW⟩⟩

/-- The solution for a continuous generator, continued by constants. -/
noncomputable def evoC {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    Evo fun s => A (clamp t s) := (nonempty_evo ht hc).some

lemma IsOrdExp.unique {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t))
    {U U' : Matrix n n ℂ} (h : IsOrdExp A t U) (h' : IsOrdExp A t U') : U = U' := by
  have e : ∀ s ∈ Icc 0 t, A s = A (clamp t s) := fun s hs => by rw [clamp_eq hs]
  exact ((evoC ht hc).eq_V ht e h).trans ((evoC ht hc).eq_V ht e h').symm

open Classical in
/-- **The ordered exponential** `𝒯 exp ∫₀ᵗ A(s) ds` as a function of the generator. -/
noncomputable def ordExp (A : ℝ → Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  if h : ∃ U, IsOrdExp A t U then h.choose else 1

lemma isOrdExp_ordExp {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    IsOrdExp A t (ordExp A t) := by
  have h := exists_ordExp ht hc
  rw [ordExp, dite_eq_left h]; exact h.choose_spec

lemma evoC_V {A : ℝ → Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn A (Icc 0 t)) :
    (evoC ht hc).V t = ordExp A t :=
  ((evoC ht hc).eq_V ht (fun s hs => by rw [clamp_eq hs]) (isOrdExp_ordExp ht hc)).symm

/-- For a constant generator the ordered exponential is the exponential. -/
lemma ordExp_const (X : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ordExp (fun _ => X) t = exp ((t : ℂ) • X) :=
  (Evo.const X).eq_V ht (fun _ _ => rfl) (isOrdExp_ordExp ht continuousOn_const)

end matrix

end ImpurityComplexity.ModeWords
