import ImpurityComplexity.ThermalContour
import ImpurityComplexity.LocalEvolution
import ImpurityComplexity.BathSupport
import ImpurityComplexity.StripContinuation

/-!
# Dynamics from static expectation values (Theorem 5, arbitrary discrete baths)

For a quantum impurity model with an arbitrary finite bath, the thermal correlator `C_AB(t)` is a
fixed linear combination of the static expectation values `Tr (ρ ad_H^k(A) B) / k!`, `k ≤ N`, up to
an error `δ`, once `N ≥ 2κ log(16κ/δ)`. The weights do not depend on the model, and the values may
be given with exponentially small relative errors. Each operator `ad_H^k(A)` acts on the impurity
and at most `k` bath modes per channel. What is left to an algorithm is to compute these static
values.
-/

namespace ImpurityComplexity

open Matrix Complex NormedSpace
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Tr (e^{-βH} X) / Tr e^{-βH}`. -/
noncomputable def thermalAvg (H : Matrix n n ℂ) (β : ℝ) (X : Matrix n n ℂ) : ℂ :=
  (heat H (β : ℂ) * X).trace / (heat H (β : ℂ)).trace

/-- `C_AB(t) = Tr (ρ e^{iHt} A e^{-iHt} B)`. -/
noncomputable def correlator (H : Matrix n n ℂ) (β : ℝ) (A B : Matrix n n ℂ) (t : ℝ) : ℂ :=
  thermalAvg H β (exp ((I * t) • H) * A * exp (-((I * t) • H)) * B)

/-- The static data `Tr (ρ ad_H^k(A) B) / k!`. -/
noncomputable def staticValue (H : Matrix n n ℂ) (β : ℝ) (A B : Matrix n n ℂ) (k : ℕ) : ℂ :=
  thermalAvg H β (((k.factorial : ℂ)⁻¹ • (ImpurityModel.adj H ^ k) A) * B)

/-- The thermal average as a continuous linear functional. -/
noncomputable def avgL (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((heat H (β : ℂ)).trace)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (heat H β)))

lemma avgL_apply (H : Matrix n n ℂ) (β : ℝ) (X : Matrix n n ℂ) : avgL H β X = thermalAvg H β X := by
  show ((heat H (β : ℂ)).trace)⁻¹ • (heat H β * X).trace = _
  rw [thermalAvg, smul_eq_mul, div_eq_inv_mul]

variable [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
include hH

omit [Nonempty n] in
lemma heat_unitary (y : ℝ) : ‖heat H ((y : ℂ) * I)‖ ≤ 1 := by
  refine norm_le_one_of_unitary ?_
  have : (heat H ((y : ℂ) * I))ᴴ = heat H (-((y : ℂ) * I)) := by
    rw [heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq, heat]
    simp
  rw [this, ← heat_add, neg_add_cancel, heat_zero]

include hβ

/-- Two-time thermal words are bounded by one. -/
lemma norm_word_div_le {l : List (ℝ × Matrix n n ℂ)} (hl : l ≠ [])
    (hp : ∀ p ∈ l, 0 ≤ p.1 ∧ ‖p.2‖ ≤ 1) (hs : (l.map Prod.fst).sum = β) {C : Matrix n n ℂ}
    (hC : ‖C‖ ≤ 1) : ‖(word H l * C).trace / (heat H (β : ℂ)).trace‖ ≤ 1 := by
  obtain ⟨hZ, hZr⟩ := partition_pos hH hβ
  have h := thermal_correlator_le H hH l hl hp C hC
  rw [hs] at h
  rw [hZr, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_one hZ]
  exact h

lemma norm_thermalAvg_le {X : Matrix n n ℂ} {r : ℝ} (hr : 0 < r) (hX : ‖X‖ ≤ r) :
    ‖thermalAvg H β X‖ ≤ r := by
  have h1 : ‖((r⁻¹ : ℝ) : ℂ) • X‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    simpa using hX
  have h2 := norm_word_div_le hH hβ (l := [(β, 1)]) (by simp)
    (by intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨hβ, norm_one_matrix_le⟩) (by simp) h1
  have h3 : (word H [(β, 1)] * (((r⁻¹ : ℝ) : ℂ) • X)).trace / (heat H (β : ℂ)).trace =
      ((r⁻¹ : ℝ) : ℂ) * thermalAvg H β X := by
    simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_smul_comm, Matrix.trace_smul, smul_eq_mul, thermalAvg, mul_div_assoc]
  rw [h3, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr,
    mul_one] at h2
  exact h2

omit hβ in
/-- If real-exponent evolution by at most `η` keeps `‖A‖ ≤ 2`, the correlator is bounded by `2` on
    the strip `-η ≤ Re z ≤ β + η`. -/
lemma norm_correlator_strip_le (hβ : 0 ≤ β) {A B : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {η : ℝ} (hloc : ∀ r : ℝ, |r| ≤ η → ‖heat H (-(r : ℂ)) * A * heat H r‖ ≤ 2) {z : ℂ}
    (h1 : -η ≤ z.re) (h2 : z.re ≤ β + η) :
    ‖thermalAvg H β (heat H (-z) * A * heat H z * B)‖ ≤ 2 := by
  obtain ⟨r, y, rfl⟩ : ∃ r y : ℝ, z = r + y * I := ⟨z.re, z.im, (re_add_im z).symm⟩
  have hr : ((r : ℂ) + y * I).re = r := by simp
  rw [hr] at h1 h2
  have hU := heat_unitary hH y
  have hU' : ‖heat H (-((y : ℂ) * I))‖ ≤ 1 := by
    have := heat_unitary hH (-y); rwa [ofReal_neg, neg_mul] at this
  have hmul : ∀ {x y : Matrix n n ℂ} {a b : ℝ}, 0 ≤ a → ‖x‖ ≤ a → ‖y‖ ≤ b → ‖x * y‖ ≤ a * b :=
    fun ha hx hy => (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ha)
  -- conjugation by a real-time propagator
  have hconj : ∀ s : ℝ, |s| ≤ η →
      ‖heat H (-((s : ℂ) + y * I)) * A * heat H ((s : ℂ) + y * I)‖ ≤ 2 := by
    intro s hs
    have e : heat H (-((s : ℂ) + y * I)) * A * heat H ((s : ℂ) + y * I) =
        heat H (-((y : ℂ) * I)) * (heat H (-(s : ℂ)) * A * heat H s) * heat H (y * I) := by
      rw [neg_add, add_comm (-(s : ℂ)), heat_add, heat_add]; noncomm_ring
    rw [e]
    simpa using hmul (by norm_num) (hmul zero_le_one hU' (hloc s hs)) hU
  rcases le_or_gt r 0 with h | h
  · refine norm_thermalAvg_le hH hβ (by norm_num) ?_
    simpa using hmul (by norm_num) (hconj r (abs_le.mpr ⟨by linarith, by linarith⟩)) hB
  rcases le_or_gt r β with h' | h'
  · -- inside: a thermal word
    have hw := norm_word_div_le hH hβ
      (l := [(β - r, heat H (-((y : ℂ) * I)) * A), (r, heat H (y * I))]) (by simp)
      (by
        intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by simpa using h', by simpa using hmul zero_le_one hU' hA⟩
        · exact ⟨h.le, hU⟩) (by simp) hB
    have e : heat H (β : ℂ) * (heat H (-((r : ℂ) + y * I)) * A * heat H ((r : ℂ) + y * I) * B) =
        word H [(β - r, heat H (-((y : ℂ) * I)) * A), (r, heat H (y * I))] * B := by
      have e1 : heat H (β : ℂ) * heat H (-((r : ℂ) + y * I)) =
          heat H ((β - r : ℝ) : ℂ) * heat H (-((y : ℂ) * I)) := by
        rw [← heat_add, ← heat_add]; congr 1; push_cast; ring
      simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, e1, heat_add H (r : ℂ)]
      simp only [mul_assoc]
    rw [thermalAvg, e]
    exact hw.trans (by norm_num)
  · -- beyond `β`: cyclicity
    set s := r - β with hs
    have hz : (r : ℂ) + y * I = ((s : ℂ) + y * I) + β := by rw [hs]; push_cast; ring
    have e : (heat H (β : ℂ) * (heat H (-((r : ℂ) + y * I)) * A * heat H ((r : ℂ) + y * I) * B)).trace
        = (heat H (β : ℂ) *
            (B * (heat H (-((s : ℂ) + y * I)) * A * heat H ((s : ℂ) + y * I)))).trace := by
      have e1 : heat H (β : ℂ) * heat H (-((r : ℂ) + y * I)) = heat H (-((s : ℂ) + y * I)) := by
        rw [← heat_add]; congr 1; rw [hz]; ring
      have e2 : heat H (β : ℂ) * (heat H (-((r : ℂ) + y * I)) * A * heat H ((r : ℂ) + y * I) * B) =
          (heat H (-((s : ℂ) + y * I)) * A * heat H ((s : ℂ) + y * I)) * (heat H (β : ℂ) * B) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, e1, hz, heat_add H _ (β : ℂ)]
        simp only [mul_assoc]
      rw [e2, Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [thermalAvg, e, ← thermalAvg]
    refine norm_thermalAvg_le hH hβ (by norm_num) ?_
    simpa using hmul zero_le_one hB (hconj s (abs_le.mpr ⟨by linarith, by linarith⟩))

omit hH hβ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- **Theorem 5 (arbitrary discrete baths), mathematical content.** Let `Λ = max (Λ_imp + 4v) (E + v)`, `b = β + 1/Λ`,
    `ϑ = π/(2Λb)` and `N ≥ 2κ log(16κ/δ)`. Then `C_AB(t)` is reproduced to accuracy `δ` by static
    expectation values `c' k`, `k ≤ N`, known to accuracy `ε Λ^k` with `ε 6^(N+1) ≤ δ/2`. The
    weights depend only on `b, ϑ, t, N`. -/
theorem dynamics_from_statics (M : ImpurityModel (Matrix n n ℂ) V ι) (hH : M.H.IsHermitian)
    {Λi E Λ : ℝ} (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E)
    (hΛdef : Λ = max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖)) (hΛ : 0 < Λ)
    (hβ : 0 ≤ β) {A B : Matrix n n ℂ} (hA : A ∈ M.imp) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1)
    {b ϑ : ℝ} (hb : b = β + 1 / Λ) (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N)
    {c' : ℕ → ℂ} (hc' : ∀ k ≤ N, ‖c' k - staticValue M.H β A B k‖ ≤ ε * Λ ^ k)
    (hε : ε * 6 ^ (N + 1) ≤ δ / 2) :
    ‖correlator M.H β A B t - ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k * c' k‖ ≤ δ := by
  have hheat : ∀ z : ℂ, exp (z • M.H) = heat M.H (-z) ∧ exp (-(z • M.H)) = heat M.H z :=
    fun z => ⟨by simp [heat], by simp [heat]⟩
  let F : ℂ → ℂ := fun z => thermalAvg M.H β (exp (z • M.H) * A * exp (-(z • M.H)) * B)
  have hsmul : ∀ (z : ℂ) k, (ImpurityModel.adj (z • M.H) ^ k) A =
      z ^ k • (ImpurityModel.adj M.H ^ k) A := by
    intro z k
    have h1 : ImpurityModel.adj (z • M.H) = z • ImpurityModel.adj M.H := by
      ext1 y
      simp only [ImpurityModel.adj_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
        smul_sub]
    rw [h1, smul_pow, LinearMap.smul_apply]
  refine continuation (F := F) (c := staticValue M.H β A B) hβ hΛ ?_ ?_ ?_ ?_ hb hϑ t hδ hN hc' hε
  · -- size of the static values
    intro k
    refine norm_thermalAvg_le hH hβ (by positivity) ?_
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h := M.nested_commutator_le hHi hE hE0 hA hA1 k
    rw [← hΛdef] at h
    calc _ ≤ ‖((k.factorial : ℂ)⁻¹ • (ImpurityModel.adj M.H ^ k) A)‖ * 1 :=
          (norm_mul_le _ _).trans (by gcongr)
      _ = (k.factorial : ℝ)⁻¹ * ‖(ImpurityModel.adj M.H ^ k) A‖ := by
          rw [mul_one, norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * Λ ^ k) := by gcongr
      _ = Λ ^ k := by field_simp
  · -- Taylor series
    intro z
    have h := ((hasSum_conj (z • M.H) A).mul_right B).mapL (avgL M.H β)
    rw [avgL_apply] at h
    convert h using 2 with k
    rw [avgL_apply, hsmul, staticValue, smul_comm, ← avgL_apply, ← avgL_apply,
      smul_mul_assoc (z ^ k), _root_.map_smul, smul_eq_mul, mul_comm]
  · -- entire
    have h1 : Differentiable ℂ fun z : ℂ => heat M.H (-z) :=
      (differentiable_heat M.H).comp differentiable_neg
    have : F = fun z => avgL M.H β (heat M.H (-z) * A * heat M.H z * B) := by
      ext z; rw [avgL_apply, ← (hheat z).1, ← (hheat z).2]
    rw [this]
    exact (avgL M.H β).differentiable.comp
      (((h1.mul_const A).mul (differentiable_heat M.H)).mul_const B)
  · -- bound on the strip
    intro z h1 h2
    show ‖thermalAvg _ _ _‖ ≤ 2
    rw [(hheat z).1, (hheat z).2]
    refine norm_correlator_strip_le hH hβ hA1 hB1 (fun r hr => ?_) h1 h2
    have h := M.norm_evolution_le_two hHi hE hE0 hA hA1 (w := (r : ℂ)) (by
      rw [← hΛdef, Complex.norm_real, Real.norm_eq_abs]
      calc |r| * Λ ≤ 1 / (2 * Λ) * Λ := by gcongr
        _ = 1 / 2 := by field_simp)
    rwa [(hheat r).1, (hheat r).2] at h

end ImpurityComplexity
