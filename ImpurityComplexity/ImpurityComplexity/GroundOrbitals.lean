import ImpurityComplexity.FockRotation
import ImpurityComplexity.GappedModel
import ImpurityComplexity.QuenchValue
import ImpurityComplexity.Resolvent
import ImpurityComplexity.SpectralProjection

/-!
# The bath quanta of low eigenvectors lie in few orbitals

Lemma `lem:orbitals` of the paper for a bath with finitely many levels `Δ ≤ e p ≤ E`. Let `ψ` be an
eigenvector of `H = HS e f s` whose energy is at most `κ ≤ Δ/2` above a lower bound `E₀` of `H`.
Commuting `b_p` with `H` gives `b_p ψ = -∑ c, conj (f c p) (H - λ + e p)⁻¹ O_c ψ`. The resolvent is a
polynomial in `ξ(e p) = 1/(e p + iE)` up to a small error, so `p ↦ b_p ψ` lies close to the span of
the orbitals `orb c j = conj (f c) ξ^j`. A subspace `S` that contains them up to `ζ` therefore holds
almost all quanta. After a rotation of the bath `S` is spanned by the first modes.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix hiding ext
open Finset hiding sum_apply
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker

/-! ## The coefficients of the resolvent -/

section coefficients
variable {Δ E : ℝ}

lemma norm_poleCentre_le (hΔ : 0 < Δ) (hΔE : Δ ≤ E) : ‖poleCentre Δ E‖ ≤ 1 / Δ := by
  have hE := hΔ.trans_le hΔE
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : 1 / (2 * E) ≤ 1 / (2 * Δ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / Δ = 1 / (2 * Δ) + 1 / (2 * Δ) := by field_simp; norm_num
  linarith

lemma pole_sub_centre (hΔ : 0 < Δ) (hΔE : Δ ≤ E) {x : ℝ} (hx : 0 ≤ x) :
    poleFun E (-x) - poleCentre Δ E ≠ 0 ∧ ‖(poleFun E (-x) - poleCentre Δ E)⁻¹‖ ≤ 2 * Δ := by
  have hρ : 0 < 1 / (2 * Δ) := by positivity
  have h1 := le_norm_poleFun_neg_sub (hΔ.trans_le hΔE) hΔ hx
  refine ⟨norm_pos_iff.1 (hρ.trans_le h1), ?_⟩
  rw [norm_inv]
  simpa using inv_anti₀ hρ h1

/-- An explicit bound on the coefficients of `resolvent_approximation`. -/
lemma norm_resolventCoeff_le (hΔ : 0 < Δ) (hΔE : Δ ≤ E) (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖resolventCoeff Δ E n k x‖ ≤ 4 ^ (n + 1) * Δ ^ k / E := by
  have hE := hΔ.trans_le hΔE
  have hξ := norm_poleFun_le hE (-x)
  have h1 : ‖(if k = 0 then -poleFun E (-x) else 0 : ℂ)‖ ≤ Δ ^ k / E := by
    split_ifs with h
    · subst h; simpa using hξ
    · rw [norm_zero]; positivity
  have h2 : ∀ j ∈ range (n + 1), ‖(-poleCentre Δ E) ^ (j - k) * (j.choose k : ℂ) *
      ((poleFun E (-x) - poleCentre Δ E)⁻¹) ^ (j + 1)‖ ≤ 2 * Δ ^ (k + 1) * 4 ^ j := by
    intro j _
    rcases lt_or_ge j k with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp; positivity
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_natCast]
    have h3 : ((j.choose k : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j k
    calc _ ≤ (1 / Δ) ^ (j - k) * 2 ^ j * (2 * Δ) ^ (j + 1) := by
          gcongr
          · exact norm_poleCentre_le hΔ hΔE
          · exact (pole_sub_centre hΔ hΔE hx).2
      _ = 2 * Δ ^ (k + 1) * 4 ^ j := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [Nat.add_sub_cancel_left, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow 2 2]
          have : (1 / Δ) ^ d * Δ ^ d = 1 := by rw [← mul_pow]; field_simp; simp
          calc _ = ((1 / Δ) ^ d * Δ ^ d) * (2 * Δ ^ (k + 1) * (2 ^ (k + d) * 2 ^ (k + d))) := by ring
            _ = _ := by rw [this, one_mul]
  have h4 : ∑ j ∈ range (n + 1), (4 : ℝ) ^ j ≤ 4 ^ (n + 1) / 3 := by
    rw [geom_sum_eq (by norm_num)]; norm_num; linarith
  have h5 : (1 : ℝ) ≤ 4 ^ (n + 1) / 3 := by
    have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  rw [resolventCoeff]
  refine (norm_add_le _ _).trans ((add_le_add h1
    (?_ : _ ≤ (1 / E) ^ 2 * (2 * Δ ^ (k + 1) * (4 ^ (n + 1) / 3)))).trans ?_)
  · rw [norm_mul, norm_pow]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hξ 2) ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ((sum_le_sum h2).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · have h6 : (1 / E) ^ 2 * (2 * Δ ^ (k + 1) * (4 ^ (n + 1) / 3)) ≤
        Δ ^ k / E * (2 * (4 ^ (n + 1) / 3)) := by
      have : (1 / E) ^ 2 * (2 * Δ ^ (k + 1) * (4 ^ (n + 1) / 3)) =
        Δ / E * (Δ ^ k / E * (2 * (4 ^ (n + 1) / 3))) := by rw [pow_succ]; ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hE).mpr hΔE)
    have h7 : Δ ^ k / E ≤ Δ ^ k / E * (4 ^ (n + 1) / 3) := le_mul_of_one_le_right (by positivity) h5
    calc _ ≤ _ := add_le_add h7 h6
      _ = _ := by ring

/-- The error of `resolvent_approximation`, for the explicit coefficients. -/
lemma resolventCoeff_approx (hΔ : 0 < Δ) (n : ℕ) {x ω : ℝ} (hx : 0 ≤ x) (h1 : Δ ≤ ω) (h2 : ω ≤ E) :
    ‖(1 : ℂ) / ((ω : ℂ) + x) - ∑ j ∈ range (n + 1), resolventCoeff Δ E n j x * poleFun E ω ^ j‖ ≤
      4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n + 1) := by
  have hΔE := h1.trans h2
  have hE := hΔ.trans_le hΔE
  have hρ : 0 < 1 / (2 * Δ) := by positivity
  obtain ⟨hne, hinv⟩ := pole_sub_centre hΔ hΔE hx
  rw [sum_resolventCoeff]
  set μ := √(1 - Δ ^ 2 / E ^ 2) with hμ
  have hm : 0 ≤ 1 - Δ ^ 2 / E ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hΔ.le hΔE 2
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ1 : Δ ^ 2 / (2 * E ^ 2) ≤ 1 - μ := by
    have hs : μ ^ 2 = 1 - Δ ^ 2 / E ^ 2 := Real.sq_sqrt hm
    have h3 : Δ ^ 2 / (2 * E ^ 2) = Δ ^ 2 / E ^ 2 / 2 := by field_simp
    rw [h3]; nlinarith [sq_nonneg (1 - μ)]
  have hb := norm_poleFun_sub_le_band hΔ h1 h2
  have hgap : Δ / (4 * E ^ 2) ≤ ‖poleFun E (-x) - poleFun E ω‖ := by
    have h4 := norm_sub_norm_le (poleFun E (-x) - poleCentre Δ E) (poleFun E ω - poleCentre Δ E)
    rw [sub_sub_sub_cancel_right] at h4
    have h5 := mul_le_mul_of_nonneg_right hμ1 hρ.le
    have h6 : Δ ^ 2 / (2 * E ^ 2) * (1 / (2 * Δ)) = Δ / (4 * E ^ 2) := by field_simp; ring
    rw [h6] at h5
    linarith [le_norm_poleFun_neg_sub (Δ := Δ) hE hΔ hx]
  have hgap0 : 0 < Δ / (4 * E ^ 2) := by positivity
  have hne2 : poleFun E (-x) - poleFun E ω ≠ 0 := norm_pos_iff.1 (hgap0.trans_le hgap)
  have hωx : (ω : ℂ) + x ≠ 0 := by
    have : (0 : ℝ) < ω + x := by linarith
    exact_mod_cast this.ne'
  have hrem := geom_remainder hne (a := poleFun E ω - poleCentre Δ E)
    (by rwa [sub_sub_sub_cancel_right]) (n + 1)
  rw [sub_sub_sub_cancel_right] at hrem
  rw [one_div_add_eq hE hωx hne2, add_sub_add_left_eq_sub, div_eq_mul_inv, ← mul_sub, hrem, norm_mul,
    norm_mul, norm_pow, norm_pow, norm_mul, norm_inv (_ - poleFun E ω)]
  have hr1 : ‖poleFun E ω - poleCentre Δ E‖ * ‖(poleFun E (-x) - poleCentre Δ E)⁻¹‖ ≤ μ := by
    calc _ ≤ μ * (1 / (2 * Δ)) * (2 * Δ) := mul_le_mul hb hinv (norm_nonneg _) (by positivity)
      _ = μ := by field_simp
  calc _ ≤ (1 / E) ^ 2 * (μ ^ (n + 1) * (Δ / (4 * E ^ 2))⁻¹) := by
        gcongr
        exact norm_poleFun_le hE _
    _ = 4 / Δ * μ ^ (n + 1) := by field_simp

/-- A shift `δ ≤ κ ≤ Δ/2` of the energy changes the resolvent by at most `2κ/Δ²`. -/
lemma resolventCoeff_approx_shift (hΔ : 0 < Δ) (n : ℕ) {x ω δ κ : ℝ} (hx : 0 ≤ x) (h1 : Δ ≤ ω)
    (h2 : ω ≤ E) (hδ : 0 ≤ δ) (hδκ : δ ≤ κ) (hκ : κ ≤ Δ / 2) :
    ‖(1 : ℂ) / ((ω + x - δ : ℝ) : ℂ) -
        ∑ j ∈ range (n + 1), resolventCoeff Δ E n j x * poleFun E ω ^ j‖ ≤
      4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n + 1) + 2 * κ / Δ ^ 2 := by
  have h3 : Δ ≤ ω + x := by linarith
  have h4 : Δ / 2 ≤ ω + x - δ := by linarith
  have h5 : ‖(1 : ℂ) / ((ω + x - δ : ℝ) : ℂ) - 1 / ((ω : ℂ) + x)‖ ≤ 2 * κ / Δ ^ 2 := by
    have h6 : (1 : ℂ) / ((ω + x - δ : ℝ) : ℂ) - 1 / ((ω : ℂ) + x) =
        ((δ / ((ω + x - δ) * (ω + x)) : ℝ) : ℂ) := by
      have e1 : ω + x - δ ≠ 0 := by linarith
      have e2 : ω + x ≠ 0 := by linarith
      rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div,
        ← Complex.ofReal_sub]
      congr 1; field_simp; ring
    have h7 : 0 < (ω + x - δ) * (ω + x) := mul_pos (by linarith) (by linarith)
    rw [h6, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ h7.le)]
    calc _ ≤ κ / (Δ / 2 * Δ) := div_le_div₀ (hδ.trans hδκ) hδκ (by positivity)
          (mul_le_mul h4 h3 hΔ.le (by linarith))
      _ = _ := by field_simp
  have h8 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h5 (resolventCoeff_approx (E := E) hΔ n hx h1 h2))
  linarith

end coefficients

/-! ## Families of vectors indexed by the bath levels -/

section families

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {κ ι : Type*} [Fintype κ]
  [Fintype ι]

/-- The triangle inequality for the norm `√(∑ k, ‖x k‖²)`. -/
lemma l2_add_le (x y : κ → F) :
    √(∑ k, ‖x k + y k‖ ^ 2) ≤ √(∑ k, ‖x k‖ ^ 2) + √(∑ k, ‖y k‖ ^ 2) := by
  have h : ∀ z : κ → F, √(∑ k, ‖z k‖ ^ 2) = ‖(WithLp.toLp 2 z : PiLp 2 fun _ : κ => F)‖ :=
    fun z => (PiLp.norm_eq_of_L2 _).symm
  rw [h x, h y, h fun k => x k + y k]
  exact norm_add_le (WithLp.toLp 2 x : PiLp 2 fun _ : κ => F) (WithLp.toLp 2 y)

lemma l2_sum_le (s : Finset ι) (x : ι → κ → F) :
    √(∑ k, ‖∑ a ∈ s, x a k‖ ^ 2) ≤ ∑ a ∈ s, √(∑ k, ‖x a k‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l2_add_le _ _).trans (add_le_add_right ih _)

/-- Bessel's inequality for vector-valued coefficients. -/
lemma bessel_family [FiniteDimensional ℂ F] {L : ℕ} {u : κ → EuclideanSpace ℂ (Fin L)}
    (hu : Orthonormal ℂ u) (R : Fin L → F) :
    ∑ k, ‖∑ p, conj (u k p) • R p‖ ^ 2 ≤ ∑ p, ‖R p‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ F
  simp only [← b.sum_sq_norm_inner_right]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ (α := Fin L))]
  refine Finset.sum_le_sum fun i _ => ?_
  let w : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 fun p => ⟪b i, R p⟫_ℂ
  have h1 : ∀ k, ⟪b i, ∑ p, conj (u k p) • R p⟫_ℂ = ⟪u k, w⟫_ℂ := by
    intro k
    rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_right]; simp [w, mul_comm]
  have h2 : ∑ p, ‖⟪b i, R p⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  simp only [h1, h2]
  exact hu.sum_inner_products_le w

/-- If `p ↦ B p` is `∑ a, o a ⊗ φ a` up to `θ` and the orthonormal family `u` sees at most `ζ a` of
    `o a`, then `u` sees at most `θ + ∑ a, ζ a ‖φ a‖` of `B`. -/
lemma outside_le [FiniteDimensional ℂ F] {L : ℕ} {u : κ → EuclideanSpace ℂ (Fin L)}
    (hu : Orthonormal ℂ u) (B : Fin L → F) (o : ι → EuclideanSpace ℂ (Fin L)) (φ : ι → F) {θ : ℝ}
    {ζ : ι → ℝ} (hθ : √(∑ p, ‖B p - ∑ a, o a p • φ a‖ ^ 2) ≤ θ) (hζ0 : ∀ a, 0 ≤ ζ a)
    (hζ : ∀ a, ∑ k, ‖⟪u k, o a⟫_ℂ‖ ^ 2 ≤ ζ a ^ 2) :
    √(∑ k, ‖∑ p, conj (u k p) • B p‖ ^ 2) ≤ θ + ∑ a, ζ a * ‖φ a‖ := by
  have e : ∀ k, ∑ p, conj (u k p) • B p = (∑ p, conj (u k p) • (B p - ∑ a, o a p • φ a)) +
      ∑ a, ⟪u k, o a⟫_ℂ • φ a := by
    intro k
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := univ (α := Fin L)) (t := univ (α := ι))]
    simp only [← Finset.sum_smul]
    have : ∀ a, ⟪u k, o a⟫_ℂ = ∑ p, conj (u k p) * o a p := fun a => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun p _ => by simp [mul_comm]
    simp only [this, sub_add_cancel]
  simp only [e]
  refine (l2_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Real.sqrt_le_sqrt (bessel_family hu _)).trans hθ
  · refine (l2_sum_le univ fun a k => ⟪u k, o a⟫_ℂ • φ a).trans (Finset.sum_le_sum fun a _ => ?_)
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (hζ0 a) (norm_nonneg _), ?_⟩
    simp only [norm_smul, mul_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hζ a) (sq_nonneg _)

/-- An orthonormal family orthogonal to `S` sees only the part of `o` outside `S`. -/
lemma sum_inner_orthogonal_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {u : κ → G} (hu : Orthonormal ℂ u) (S : Submodule ℂ G)
    (hS : ∀ k, u k ∈ Sᗮ) (o : G) {ζ : ℝ} (h : ‖o - S.starProjection o‖ ≤ ζ) :
    ∑ k, ‖⟪u k, o⟫_ℂ‖ ^ 2 ≤ ζ ^ 2 := by
  have h1 : ∀ k, ⟪u k, o⟫_ℂ = ⟪u k, o - S.starProjection o⟫_ℂ := fun k => by
    rw [inner_sub_right, (Submodule.mem_orthogonal' S (u k)).mp (hS k) _
      (Submodule.starProjection_apply_mem S o), sub_zero]
  simp only [h1]
  exact (hu.sum_inner_products_le _).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- The abstract form of the lemma. If `(H - lam + e p) B p = -∑ c, g c p x c` with `‖x c‖ ≤ 1`, then
    `B p` is `∑ c j, g c p ξ(e p)^j φ c j` up to a small error. -/
lemma orbital_approx [FiniteDimensional ℂ F] [CompleteSpace F] {H : F →L[ℂ] F} (hH : star H = H)
    {L n : ℕ} {e : Fin L → ℝ} {Δ E E₀ lam κ : ℝ} (hΔ : 0 < Δ) (hΔE : Δ ≤ E) (he : ∀ p, Δ ≤ e p)
    (he' : ∀ p, e p ≤ E) (hlow : ∀ φ, E₀ * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re) (h1 : E₀ ≤ lam)
    (h2 : lam ≤ E₀ + κ) (hκ : κ ≤ Δ / 2) (g : Fin n → Fin L → ℂ) {x : Fin n → F}
    (hx : ∀ c, ‖x c‖ ≤ 1) {B : Fin L → F}
    (hB : ∀ p, H (B p) - (lam : ℂ) • B p + (e p : ℂ) • B p = -∑ c, g c p • x c) (n₀ : ℕ) :
    ∃ φ : Fin n → Fin (n₀ + 1) → F, (∀ c j, ‖φ c j‖ ≤ 4 ^ (n₀ + 1) * Δ ^ (j : ℕ) / E) ∧
      √(∑ p, ‖B p - ∑ c, ∑ j : Fin (n₀ + 1),
          (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j‖ ^ 2) ≤
        (∑ c, √(∑ p, ‖g c p‖ ^ 2)) *
          (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * κ / Δ ^ 2) := by
  have hE := hΔ.trans_le hΔE
  obtain ⟨b, l, hb⟩ := GappedHam.exists_eigenbasis hH
  have hl : ∀ i, 0 ≤ l i - E₀ := fun i => by
    have := hlow (b i)
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at this
    simpa using this
  set ε := 4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * κ / Δ ^ 2 with hε
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ κ := by linarith
    positivity
  let a : Fin (n₀ + 1) → Fin (Module.finrank ℂ F) → ℂ := fun j i =>
    resolventCoeff Δ E n₀ j (l i - E₀)
  let φ : Fin n → Fin (n₀ + 1) → F := fun c j => -∑ i, (a j i * ⟪b i, x c⟫_ℂ) • b i
  have hφ : ∀ c j i, ⟪b i, φ c j⟫_ℂ = -(a j i * ⟪b i, x c⟫_ℂ) := fun c j i => by
    simp only [φ, inner_neg_right, b.orthonormal.inner_right_fintype]
  have hn : ∀ y : F, ‖y‖ ^ 2 = ∑ i, ‖⟪b i, y⟫_ℂ‖ ^ 2 := GappedHam.norm_sq_eq b
  refine ⟨φ, fun c j => ?_, ?_⟩
  · have h0 : 0 ≤ 4 ^ (n₀ + 1) * Δ ^ (j : ℕ) / E := by positivity
    refine le_of_sq_le_sq ?_ h0
    calc ‖φ c j‖ ^ 2 = ∑ i, ‖a j i‖ ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 := by
          rw [hn]; exact Finset.sum_congr rfl fun i _ => by rw [hφ, norm_neg, norm_mul, mul_pow]
      _ ≤ ∑ i, (4 ^ (n₀ + 1) * Δ ^ (j : ℕ) / E) ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_resolventCoeff_le hΔ hΔE n₀ j (hl i)) 2)
            (sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← hn]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx c))
  -- the error in the eigenbasis
  let r : Fin L → Fin (Module.finrank ℂ F) → ℂ := fun p i =>
    1 / ((e p + (l i - E₀) - (lam - E₀) : ℝ) : ℂ) - ∑ j, a j i * poleFun E (e p) ^ (j : ℕ)
  have hr : ∀ p i, ‖r p i‖ ≤ ε := fun p i => by
    have := resolventCoeff_approx_shift (E := E) hΔ n₀ (hl i) (he p) (he' p) (sub_nonneg.mpr h1)
      (by linarith : lam - E₀ ≤ κ) hκ
    rwa [Finset.sum_range] at this
  have hc : ∀ p i, ⟪b i, B p - ∑ c, ∑ j : Fin (n₀ + 1), (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j⟫_ℂ =
      ∑ c, -(g c p * r p i * ⟪b i, x c⟫_ℂ) := by
    intro p i
    have h3 := congrArg (fun y => ⟪b i, y⟫_ℂ) (hB p)
    simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right, inner_sum,
      GappedHam.coord_H b hH hb] at h3
    have h4 : ((e p + (l i - E₀) - (lam - E₀) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < e p + (l i - E₀) - (lam - E₀) := by linarith [he p, hl i]
      exact_mod_cast this.ne'
    have h5 : ⟪b i, B p⟫_ℂ = -(∑ c, g c p * ⟪b i, x c⟫_ℂ) *
        (1 / ((e p + (l i - E₀) - (lam - E₀) : ℝ) : ℂ)) := by
      rw [← h3, mul_one_div, eq_div_iff h4]; push_cast; ring
    rw [inner_sub_right, h5, inner_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h6 : ⟪b i, ∑ j : Fin (n₀ + 1), (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j⟫_ℂ =
        -(g c p * (∑ j, a j i * poleFun E (e p) ^ (j : ℕ)) * ⟪b i, x c⟫_ℂ) := by
      rw [inner_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, hφ]; ring
    rw [h6]
    ring
  have e1 : ∀ T : Fin L → Fin (Module.finrank ℂ F) → ℂ,
      ∑ p, ∑ i, ‖T p i‖ ^ 2 = ∑ q : Fin L × Fin (Module.finrank ℂ F), ‖T q.1 q.2‖ ^ 2 := fun T =>
    (Fintype.sum_prod_type fun q : Fin L × Fin (Module.finrank ℂ F) => ‖T q.1 q.2‖ ^ 2).symm
  simp only [hn, hc]
  rw [e1 fun p i => ∑ c, -(g c p * r p i * ⟪b i, x c⟫_ℂ), Finset.sum_mul]
  refine (l2_sum_le univ fun c (q : Fin L × Fin (Module.finrank ℂ F)) =>
    -(g c q.1 * r q.1 q.2 * ⟪b q.2, x c⟫_ℂ)).trans (Finset.sum_le_sum fun c _ => ?_)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  calc _ ≤ ∑ i, ‖g c p‖ ^ 2 * ε ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_neg, norm_mul, norm_mul, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hr p i) 2) (sq_nonneg _)) (sq_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← hn]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hx c))

end families

/-! ## Commuting `b_p` with the Hamiltonian -/

namespace Quench

open Exchange (ext ef efd ef_car ef_ef)

variable {i : Type*} [Fintype i] [DecidableEq i] {L n : ℕ} {P : Matrix i i ℂ}
variable (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (s : QStep P n)

/-- `b_p H = (H + e p) b_p + ∑ c, conj (f c p) O_c`. -/
lemma ef_HS (hP : Par P) (hs : s.on = true) (p : Fin L) : ef P p * HS e f s =
    (HS e f s + (e p : ℂ) • 1) * ef P p + ∑ c, conj (f c p) • ext (Fin L) (s.O c) := by
  have h1 : ef P p * ext (Fin L) s.h = ext (Fin L) s.h * ef P p := by
    rw [b_ext s.h_even]; simp [Exchange.sg]
  have ho : ∀ {A : Matrix i i ℂ}, HasPar P A true →
      ef P p * ext (Fin L) A = -(ext (Fin L) A * ef P p) := fun h => by
    rw [b_ext h]; simp [Exchange.sg]
  have hcar : ∀ q, ef P p * (ef P q)ᴴ = (if p = q then 1 else 0) - (ef P q)ᴴ * ef P p := fun q => by
    rw [efd_eq hP]; exact eq_sub_of_add_eq (ef_car hP.sq p q)
  have hcc : ∀ q, ef P p * ef P q = -(ef P q * ef P p) := fun q =>
    eq_neg_of_add_eq_zero_left (ef_ef hP.sq p q)
  have h2 : ∀ c, ef P p * bf P f c = -(bf P f c * ef P p) := fun c => by
    simp only [bf, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hcc, smul_neg,
      Finset.sum_neg_distrib]
  have h3 : ∀ c, ef P p * (bf P f c)ᴴ = conj (f c p) • 1 - (bf P f c)ᴴ * ef P p := fun c => by
    simp only [bfH, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hcar, smul_sub,
      Finset.sum_sub_distrib]
    simp
  have h4 : ef P p * Hq P e = (Hq P e + (e p : ℂ) • 1) * ef P p := by
    have h5 : ∀ q, ef P p * ((ef P q)ᴴ * ef P q) =
        (ef P q)ᴴ * ef P q * ef P p + if p = q then ef P p else 0 := fun q => by
      rw [← mul_assoc, hcar, sub_mul, mul_assoc, hcc, mul_neg, sub_neg_eq_add, add_comm, ← mul_assoc]
      split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul]
    simp only [Hq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h5, smul_add,
      Finset.sum_add_distrib, add_mul, one_mul]
    simp
  have h6 : ∀ c, ef P p * ((ext (Fin L) (s.O c))ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) (s.O c)) =
      ((ext (Fin L) (s.O c))ᴴ * bf P f c + (bf P f c)ᴴ * ext (Fin L) (s.O c)) * ef P p +
        conj (f c p) • ext (Fin L) (s.O c) := fun c => by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h3, ext_H, ho ((s.O_odd c).H hP), neg_mul, mul_assoc, h2,
      sub_mul, mul_assoc _ (ef P p), ho (s.O_odd c), smul_mul_assoc, one_mul, add_mul]
    simp only [mul_neg, neg_neg, sub_neg_eq_add, mul_assoc]
    abel
  rw [HS, ite_eq_left hs, mul_add, mul_add, h1, h4, Finset.mul_sum, Finset.sum_congr rfl fun c _ => h6 c,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [add_mul]
  abel

lemma norm_op_ext_le (c : Fin n) (ψ : EuclideanSpace ℂ (St i L)) :
    ‖op (ext (Fin L) (s.O c)) ψ‖ ≤ ‖ψ‖ :=
  ((op (ext (Fin L) (s.O c))).le_opNorm ψ).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((Exchange.norm_ext_le (s.O c)).trans (s.O_le c)))

lemma op_mul_apply {m : Type*} [Fintype m] [DecidableEq m] (X Y : Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ m) : op (X * Y) ψ = op X (op Y ψ) := by
  rw [op, map_mul]; rfl

lemma op_smul_apply {m : Type*} [Fintype m] [DecidableEq m] (a : ℂ) (X : Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ m) : op (a • X) ψ = a • op X ψ := by
  rw [op, map_smul]; rfl

lemma op_sum_apply {m ι : Type*} [Fintype m] [DecidableEq m] (t : Finset ι) (X : ι → Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ m) : op (∑ a ∈ t, X a) ψ = ∑ a ∈ t, op (X a) ψ := by
  rw [op, map_sum]
  exact map_sum (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ m) ψ) _ t

lemma op_add_apply {m : Type*} [Fintype m] [DecidableEq m] (X Y : Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ m) : op (X + Y) ψ = op X ψ + op Y ψ := by
  rw [op, map_add]; rfl

lemma op_one_apply {m : Type*} [Fintype m] [DecidableEq m] (ψ : EuclideanSpace ℂ m) :
    op (1 : Matrix m m ℂ) ψ = ψ := by
  rw [op, map_one]; rfl

/-- **Pull-through.** `(H - lam + e p) b_p ψ = -∑ c, conj (f c p) O_c ψ` for `H ψ = lam ψ`. -/
theorem pull_through (hP : Par P) (hs : s.on = true) {ψ : EuclideanSpace ℂ (St i L)} {lam : ℝ}
    (hψ : op (HS e f s) ψ = (lam : ℂ) • ψ) (p : Fin L) :
    op (HS e f s) (op (ef P p) ψ) - (lam : ℂ) • op (ef P p) ψ + (e p : ℂ) • op (ef P p) ψ =
      -∑ c, conj (f c p) • op (ext (Fin L) (s.O c)) ψ := by
  have h := congrArg (fun X => op X ψ) (ef_HS e f s hP hs p)
  simp only [op_mul_apply, hψ, map_smul (op (ef P p)), op_add_apply, op_sum_apply, op_smul_apply,
    op_one_apply] at h
  rw [h]
  abel

/-! ## The orbitals -/

/-- The orbital `conj (f c) ξ^j`. -/
noncomputable def orb (E : ℝ) (c : Fin n) (j : ℕ) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun p => conj (f c p) * poleFun E (e p) ^ j

/-- The annihilator of a quantum in the orbital `u`. -/
noncomputable def orbMode (P : Matrix i i ℂ) (u : EuclideanSpace ℂ (Fin L)) :
    Matrix (St i L) (St i L) ℂ := ∑ p, conj (u p) • ef P p

/-- An eigenvector of `H = HS e f s` with an energy between the lower bound `E₀` of `H` and `E₀ + κ`,
    for a bath with levels in `[Δ, E]`. -/
structure LowEigenvector (Δ E E₀ lam κ : ℝ) (ψ : EuclideanSpace ℂ (St i L)) : Prop where
  parity : Par P
  herm : s.h.IsHermitian
  on : s.on = true
  Δ_pos : 0 < Δ
  Δ_le : Δ ≤ E
  gap : ∀ p, Δ ≤ e p
  band : ∀ p, e p ≤ E
  low : ∀ φ : EuclideanSpace ℂ (St i L), E₀ * ‖φ‖ ^ 2 ≤ (⟪φ, op (HS e f s) φ⟫_ℂ).re
  eig : op (HS e f s) ψ = (lam : ℂ) • ψ
  lam_le : lam ≤ E₀ + κ
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ Δ / 2
  norm_le : ‖ψ‖ ≤ 1

/-- The error `θ` for the orbitals `j ≤ n₀`. -/
noncomputable def orbErr (Δ E κ : ℝ) (n₀ : ℕ) : ℝ := (∑ c, √(∑ p, ‖f c p‖ ^ 2)) *
  (4 / Δ * √(1 - Δ ^ 2 / E ^ 2) ^ (n₀ + 1) + 2 * κ / Δ ^ 2)

/-- `θ` and the part of the orbitals outside a subspace, given by `ζ`. -/
noncomputable def outErr (Δ E κ : ℝ) (n₀ : ℕ) (ζ : Fin n → Fin (n₀ + 1) → ℝ) : ℝ :=
  orbErr f Δ E κ n₀ + ∑ c, ∑ j, ζ c j * (4 ^ (n₀ + 1) * Δ ^ (j : ℕ) / E)

variable {e f s} {Δ E E₀ lam κ : ℝ} {ψ : EuclideanSpace ℂ (St i L)}
  (h : LowEigenvector e f s Δ E E₀ lam κ ψ) (n₀ : ℕ)
include h

lemma LowEigenvector.orbErr_nonneg : 0 ≤ orbErr f Δ E κ n₀ := by
  have := h.κ_nonneg
  have := h.Δ_pos
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)

/-- **The bath quanta of a low eigenvector lie in few orbitals** (`lem:orbitals`, first part):
    `p ↦ b_p ψ` is `∑ c j, orb c j ⊗ φ c j` up to `θ`, with explicit bounds on the vectors `φ c j`. -/
theorem ground_orbitals : ∃ φ : Fin n → Fin (n₀ + 1) → EuclideanSpace ℂ (St i L),
    (∀ c j, ‖φ c j‖ ≤ 4 ^ (n₀ + 1) * Δ ^ (j : ℕ) / E) ∧
    ∑ p, ‖op (ef P p) ψ - ∑ c, ∑ j : Fin (n₀ + 1), orb e f E c j p • φ c j‖ ^ 2 ≤
      orbErr f Δ E κ n₀ ^ 2 := by
  have hE := h.Δ_pos.trans_le h.Δ_le
  have hΔ := h.Δ_pos
  rcases eq_or_ne ψ 0 with rfl | h0
  · exact ⟨0, fun c j => by simp; positivity, by simpa using sq_nonneg _⟩
  have h1 : E₀ ≤ lam := by
    have h2 := h.low ψ
    rw [h.eig, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at h2
    have h3 : (((‖ψ‖ : ℝ) : ℂ) ^ 2).re = ‖ψ‖ ^ 2 := by norm_cast
    rw [show ((RCLike.ofReal ‖ψ‖ : ℂ)) = ((‖ψ‖ : ℝ) : ℂ) from rfl, h3] at h2
    exact le_of_mul_le_mul_right h2 (by have := norm_pos_iff.mpr h0; positivity)
  have hH : star (op (HS e f s)) = op (HS e f s) := by rw [op_star, (HS_herm e f h.herm).eq]
  obtain ⟨φ, h2, h3⟩ := orbital_approx hH hΔ h.Δ_le h.gap h.band h.low h1 h.lam_le h.κ_le
    (fun c p => conj (f c p)) (fun c => (norm_op_ext_le s c ψ).trans h.norm_le)
    (pull_through e f s h.parity h.on h.eig) n₀
  refine ⟨φ, h2, ?_⟩
  simp only [Complex.norm_conj] at h3
  exact (Real.sqrt_le_left (h.orbErr_nonneg n₀)).mp h3

/-- **Few quanta outside a subspace that contains the orbitals** (`lem:orbitals`, second part). If
    `S` contains `orb c j` up to `ζ c j`, the modes of an orthonormal family in `Sᗮ` hold at most
    `(θ + ∑ c j, ζ c j 4^(n₀+1) Δ^j / E)²` quanta. -/
theorem quanta_outside {κ' : Type*} [Fintype κ'] {u : κ' → EuclideanSpace ℂ (Fin L)}
    (hu : Orthonormal ℂ u) (S : Submodule ℂ (EuclideanSpace ℂ (Fin L))) (hS : ∀ k, u k ∈ Sᗮ)
    {ζ : Fin n → Fin (n₀ + 1) → ℝ}
    (hζ : ∀ c (j : Fin (n₀ + 1)), ‖orb e f E c j - S.starProjection (orb e f E c j)‖ ≤ ζ c j) :
    ∑ k, ‖op (orbMode P (u k)) ψ‖ ^ 2 ≤ outErr f Δ E κ n₀ ζ ^ 2 := by
  obtain ⟨φ, h1, h2⟩ := ground_orbitals h n₀
  have hζ0 : ∀ c j, 0 ≤ ζ c j := fun c j => (norm_nonneg _).trans (hζ c j)
  have h3 := outside_le hu (fun p => op (ef P p) ψ)
    (fun a : Fin n × Fin (n₀ + 1) => orb e f E a.1 a.2) (fun a => φ a.1 a.2)
    (θ := orbErr f Δ E κ n₀) (ζ := fun a => ζ a.1 a.2)
    (Real.sqrt_le_iff.mpr ⟨h.orbErr_nonneg n₀, by simpa only [Fintype.sum_prod_type] using h2⟩)
    (fun a => hζ0 _ _) fun a => sum_inner_orthogonal_le hu S hS _ (hζ _ _)
  have h4 : ∀ k, op (orbMode P (u k)) ψ = ∑ p, conj (u k p) • op (ef P p) ψ := fun k => by
    simp only [orbMode, op_sum_apply, op_smul_apply]
  simp only [h4]
  refine (Real.sqrt_le_iff.mp (h3.trans ?_)).2
  rw [Fintype.sum_prod_type, outErr]
  exact add_le_add_right (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h1 c j) (hζ0 c j)) _

omit h

/-! ## After a rotation of the bath -/

/-- A bath operator on the full space. -/
def onBath (i : Type*) [DecidableEq i] (X : Fock L) : Matrix (St i L) (St i L) ℂ :=
  (1 : Matrix i i ℂ) ⊗ₖ X

/-- The rotated modes are the modes of the orbitals `u k`. -/
lemma onBath_ef {u : Fin L → EuclideanSpace ℂ (Fin L)} {𝒰 : Fock L}
    (hr : ∀ k, 𝒰 * jw k * 𝒰ᴴ = ∑ p, rowU u k p • jw p) (k : Fin L) :
    onBath i 𝒰 * ef P k * (onBath i 𝒰)ᴴ = orbMode P (u k) := by
  rw [onBath, ef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hr, Matrix.one_mul, Matrix.mul_one, orbMode]
  ext ⟨a, S⟩ ⟨b, T⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, ef, Finset.mul_sum, rowU,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The old modes in terms of the rotated ones. -/
lemma onBath_ef_inv {u : Fin L → EuclideanSpace ℂ (Fin L)} (hu : Orthonormal ℂ u) {𝒰 : Fock L}
    (hU : 𝒰ᴴ * 𝒰 = 1) (hr : ∀ k, 𝒰 * jw k * 𝒰ᴴ = ∑ p, rowU u k p • jw p) (p : Fin L) :
    (onBath i 𝒰)ᴴ * ef P p * onBath i 𝒰 = ∑ k, u k p • ef P k := by
  rw [onBath, ef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, fock_rotation_inv (rowU_mem hu) hU hr, Matrix.one_mul, Matrix.mul_one]
  ext ⟨a, S⟩ ⟨b, T⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, ef, Finset.mul_sum, rowU,
    smul_eq_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma norm_op_unitary {m : Type*} [Fintype m] [DecidableEq m] {X : Matrix m m ℂ} (hX : Xᴴ * X = 1)
    (φ : EuclideanSpace ℂ m) : ‖op X φ‖ = ‖φ‖ := by
  have h1 : ‖op X φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    have h2 : ⟪op X φ, op X φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, op_star,
        ← op_mul_apply, hX, op_one_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- The weight of the filled level `k`. -/
lemma norm_ef_sq (hP : Par P) (k : Fin L) (φ : EuclideanSpace ℂ (St i L)) :
    ‖op (ef P k) φ‖ ^ 2 = ∑ x : St i L, (if k ∈ x.2 then 1 else 0) * ‖φ x‖ ^ 2 := by
  have h1 : (ef P k)ᴴ * ef P k =
      diagonal fun x : St i L => ((if k ∈ x.2 then 1 else 0 : ℝ) : ℂ) := by
    rw [ef, conjTranspose_kronecker, ← mul_kronecker_mul, hP.herm, hP.sq, jw_number, ← diagonal_one,
      diagonal_kronecker_diagonal]
    congr 1; funext x; split_ifs <;> simp
  have h2 : ⟪op (ef P k) φ, op (ef P k) φ⟫_ℂ = ⟪φ, op ((ef P k)ᴴ * ef P k) φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, op_star,
      ← op_mul_apply]
  rw [← form_diag, ← h1, ← h2, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The orbitals become modes.** Let `u` be an orthonormal basis of `ℂ^L` whose vectors outside
    the positions `I` are orthogonal to `S`, and `𝒰` the rotation of the bath with
    `𝒰 b_k 𝒰† = ∑ p, conj (u k p) b_p`. In the rotated vector `𝒰† ψ` the expected number of quanta
    outside the modes `I` is at most `(θ + ∑ c j, ζ c j 4^(n₀+1) Δ^j / E)²`. -/
theorem quanta_outside_rotated (h : LowEigenvector e f s Δ E E₀ lam κ ψ) (n₀ : ℕ)
    {u : Fin L → EuclideanSpace ℂ (Fin L)} (hu : Orthonormal ℂ u) {𝒰 : Fock L}
    (hU : 𝒰 * 𝒰ᴴ = 1) (hr : ∀ k, 𝒰 * jw k * 𝒰ᴴ = ∑ p, rowU u k p • jw p) (I : Finset (Fin L))
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin L))) (hS : ∀ k ∉ I, u k ∈ Sᗮ)
    {ζ : Fin n → Fin (n₀ + 1) → ℝ}
    (hζ : ∀ c (j : Fin (n₀ + 1)), ‖orb e f E c j - S.starProjection (orb e f E c j)‖ ≤ ζ c j) :
    ∑ x : St i L, ((x.2 \ I).card : ℝ) * ‖op (onBath i 𝒰)ᴴ ψ x‖ ^ 2 ≤ outErr f Δ E κ n₀ ζ ^ 2 := by
  have hV : (onBath i 𝒰) * (onBath i 𝒰)ᴴ = 1 := by
    rw [onBath, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU, Matrix.one_mul,
      one_kronecker_one]
  have h1 := quanta_outside h n₀ (hu.comp (fun k : {k // k ∉ I} => k.1) Subtype.val_injective) S
    (fun k => hS k.1 k.2) hζ
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ k, ‖op (orbMode P (u k)) ψ‖ ^ 2 = ‖op (ef P k) (op (onBath i 𝒰)ᴴ ψ)‖ ^ 2 := by
    intro k
    have h3 : ‖op (onBath i 𝒰)ᴴ (op (orbMode P (u k)) ψ)‖ = ‖op (orbMode P (u k)) ψ‖ :=
      norm_op_unitary (by rw [conjTranspose_conjTranspose]; exact hV) _
    have hV' := mul_eq_one_comm.mp hV
    rw [← h3, ← op_mul_apply, ← op_mul_apply, ← onBath_ef hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hV', Matrix.one_mul]
  have h4 : ∀ x : St i L, ((x.2 \ I).card : ℝ) = ∑ k : {k // k ∉ I}, if k.1 ∈ x.2 then 1 else 0 := by
    intro x
    rw [← Finset.sum_subtype (univ.filter (· ∉ I)) (by simp) fun k => if k ∈ x.2 then (1 : ℝ) else 0,
      Finset.sum_boole]
    congr 2; ext k; simp [and_comm]
  simp only [Function.comp_apply, h2, norm_ef_sq h.parity]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [h4, Finset.sum_mul]

/-- The weight of the configurations with a quantum outside `I` is at most the number of such
    quanta. -/
lemma weight_outside_le (I : Finset (Fin L)) (φ : EuclideanSpace ℂ (St i L)) :
    ∑ x : St i L with ¬ x.2 ⊆ I, ‖φ x‖ ^ 2 ≤ ∑ x : St i L, ((x.2 \ I).card : ℝ) * ‖φ x‖ ^ 2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : x.2 ⊆ I
  · rw [ite_eq_right (not_not.mpr h)]; positivity
  · have h1 : (1 : ℝ) ≤ ((x.2 \ I).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h)
    rw [ite_eq_left h]
    exact le_mul_of_one_le_left (sq_nonneg _) h1

variable (e f)

/-- **Ground states live in few modes.** For given levels, couplings and `n₀` there is a rotation
    `𝒰` of the bath and a number `M ≤ n (n₀ + 1)` such that for every eigenvector `ψ` with an energy
    in `[E₀, E₀ + κ]`, and every impurity, the rotated vector `𝒰† ψ` has at most `θ²` quanta outside
    the first `M` modes, `θ = (∑ c, ‖f c‖) (4/Δ μ^(n₀+1) + 2κ/Δ²)`. -/
theorem exists_ground_rotation (E : ℝ) (n₀ : ℕ) :
    ∃ (M : ℕ) (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) (𝒰 : Fock L),
      M ≤ n * (n₀ + 1) ∧ M ≤ L ∧ 𝒰ᴴ * 𝒰 = 1 ∧ 𝒰 * 𝒰ᴴ = 1 ∧
      (∀ k, 𝒰 * jw k * 𝒰ᴴ = ∑ p, conj (u k p) • jw p) ∧
      (∀ g : ℕ → ℂ, Commute 𝒰 (diagonal fun S => g S.card)) ∧ 𝒰 * vacB L = vacB L ∧
      ∀ {i : Type*} [Fintype i] [DecidableEq i] {P : Matrix i i ℂ} {s : QStep P n}
        {Δ E₀ lam κ : ℝ} {ψ : EuclideanSpace ℂ (St i L)}, LowEigenvector e f s Δ E E₀ lam κ ψ →
        ∑ x : St i L, ((x.2 \ univ.filter (·.val < M)).card : ℝ) * ‖op (onBath i 𝒰)ᴴ ψ x‖ ^ 2 ≤
          orbErr f Δ E κ n₀ ^ 2 := by
  let o : Fin n × Fin (n₀ + 1) → EuclideanSpace ℂ (Fin L) := fun a => orb e f E a.1 a.2
  let S := Submodule.span ℂ (Set.range o)
  have hM : Module.finrank ℂ S ≤ n * (n₀ + 1) := by
    have h1 : Module.finrank ℂ S ≤ _ := finrank_range_le_card (R := ℂ) o
    simpa using h1
  have hL : Module.finrank ℂ S ≤ L := by simpa using S.finrank_le
  obtain ⟨u, -, h1⟩ := exists_basis_subspace (Fin.castLEEmb hL) S rfl
  obtain ⟨𝒰, h2, h3, h4, h5, h6⟩ := exists_fock_rotation (rowU_mem u.orthonormal)
  refine ⟨_, u, 𝒰, hM, hL, h2, h3, h4, h5, h6, fun {i} _ _ {P s Δ E₀ lam κ ψ} h => ?_⟩
  have h7 := quanta_outside_rotated h n₀ u.orthonormal h3 h4
    (univ.filter (·.val < Module.finrank ℂ S)) S (fun k hk => h1 k ?_) (ζ := 0) ?_
  · simpa [outErr] using h7
  · rintro ⟨l, rfl⟩
    exact hk (by simp)
  · intro c j
    have h8 : orb e f E c j ∈ S := Submodule.subset_span ⟨(c, j), rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr h8]; simp

end Quench

end ImpurityComplexity
