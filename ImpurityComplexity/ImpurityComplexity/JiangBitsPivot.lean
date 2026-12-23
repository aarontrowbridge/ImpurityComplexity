import ImpurityComplexity.JiangFamilyCost
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Pivots and couplings of vectors with integral entries

Let the vectors `v_k` have Gaussian integer entries and let `r` be the part of `x`, also integral,
that is orthogonal to them. By Cramer's rule `d r` is integral for the Gram determinant `d` of the
`v_k`, and `d ‖r‖²` is a nonzero Gaussian integer unless `r = 0`. So `‖r‖² ≥ 1/|d|` (`resid_lower`).
This bounds the pivots of Gram–Schmidt from below (`gs_lower`), and the nonzero couplings `∑_{k ≥ a}
|⟪u_k, h u_j⟫|²` of the first `a` vectors of the orthonormal basis to the others, for a diagonal
matrix `h` with integral entries up to a common denominator (`coupling_lower`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix InnerProductSpace Submodule
open scoped ComplexConjugate

/-! ## Gaussian integers -/

/-- The Gaussian integers as a subring of `ℂ`. -/
def gi : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by rintro _ ⟨p, q, rfl⟩; exact ⟨-p, -q, by push_cast; ring⟩
  add_mem' := by rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    refine ⟨p * p' - q * q', p * q' + q * p', ?_⟩
    push_cast
    linear_combination (q * q' : ℂ) * Complex.I_mul_I

lemma conj_gi {z : ℂ} (h : z ∈ gi) : conj z ∈ gi := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, -q, by simp⟩

lemma int_gi (n : ℤ) : (n : ℂ) ∈ gi := ⟨n, 0, by simp⟩

lemma nat_gi (n : ℕ) : (n : ℂ) ∈ gi := ⟨n, 0, by simp⟩

/-- A nonzero Gaussian integer has modulus at least one. -/
lemma one_le_norm_gi {z : ℂ} (h : z ∈ gi) (h0 : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨p, q, rfl⟩ := h
  have e : ‖(p : ℂ) + q * Complex.I‖ ^ 2 = ((p ^ 2 + q ^ 2 : ℤ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h1 : (1 : ℤ) ≤ p ^ 2 + q ^ 2 := by
    by_contra hc
    have h2 : p ^ 2 + q ^ 2 = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hp : p = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (by nlinarith [sq_nonneg q]) (sq_nonneg p))
    have hq : q = 0 := by subst hp; simpa using h2
    exact h0 (by simp [hp, hq])
  have h2 : (1 : ℝ) ≤ ‖(p : ℂ) + q * Complex.I‖ ^ 2 := by rw [e]; exact_mod_cast h1
  nlinarith [norm_nonneg ((p : ℂ) + q * Complex.I)]

variable {L : ℕ}

lemma inner_gi {x y : EuclideanSpace ℂ (Fin L)} (hx : ∀ p, x p ∈ gi) (hy : ∀ p, y p ∈ gi) :
    ⟪x, y⟫_ℂ ∈ gi := by
  rw [inner_eq_sum]
  exact gi.sum_mem fun p _ => gi.mul_mem (conj_gi (hx p)) (hy p)

section det
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_gi {G : Matrix ι ι ℂ} (h : ∀ i j, G i j ∈ gi) : G.det ∈ gi := by
  rw [Matrix.det_apply']
  exact gi.sum_mem fun σ _ => gi.mul_mem (int_gi _) (gi.prod_mem fun i _ => h _ _)

lemma adj_gi {G : Matrix ι ι ℂ} (h : ∀ i j, G i j ∈ gi) (i j : ι) : G.adjugate i j ∈ gi := by
  rw [Matrix.adjugate_apply]
  refine det_gi fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    exacts [gi.one_mem, gi.zero_mem]
  · exact h k l

/-- The bound `n! M^{2n}` of a Gram determinant of `n` vectors of norm at most `M`. -/
noncomputable def gdet (n : ℕ) (M : ℝ) : ℝ := n.factorial * (M ^ 2) ^ n

lemma one_le_gdet (n : ℕ) {M : ℝ} (hM : 1 ≤ M) : 1 ≤ gdet n M :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero)
    (one_le_pow₀ (one_le_pow₀ hM))

lemma gdet_mono {n n' : ℕ} (h : n ≤ n') {M : ℝ} (hM : 1 ≤ M) : gdet n M ≤ gdet n' M := by
  unfold gdet
  have h1 : (n.factorial : ℝ) ≤ n'.factorial := by exact_mod_cast Nat.factorial_le h
  have h2 := pow_le_pow_right₀ (one_le_pow₀ (n := 2) hM) h
  gcongr

/-- **Residuals of integral vectors.** If `r` is orthogonal to the independent integral vectors
    `v_k` and `x - r` is a combination of them, with `x` integral, then for the Gram determinant `d`
    the vector `d r` is integral, and `‖r‖² ≥ 1/|d|` unless `r = 0`. -/
theorem resid_lower {v : ι → EuclideanSpace ℂ (Fin L)} (hv : LinearIndependent ℂ v)
    (hvi : ∀ k p, v k p ∈ gi) {M : ℝ} (hvM : ∀ k, ‖v k‖ ≤ M) {x r : EuclideanSpace ℂ (Fin L)}
    (hxi : ∀ p, x p ∈ gi) (hr : ∀ k, ⟪v k, r⟫_ℂ = 0) {c : ι → ℂ}
    (hxr : x - r = ∑ l, c l • v l) :
    ∃ d : ℂ, ‖d‖ ≤ gdet (Fintype.card ι) M ∧ (∀ p, d * r p ∈ gi) ∧ d ≠ 0 ∧
      (r ≠ 0 → 1 ≤ ‖d‖ * ‖r‖ ^ 2) := by
  set G : Matrix ι ι ℂ := fun i j => ⟪v i, v j⟫_ℂ with hG
  have hGi : ∀ i j, G i j ∈ gi := fun i j => inner_gi (hvi i) (hvi j)
  set b : ι → ℂ := fun i => ⟪v i, x⟫_ℂ with hb
  have hbi : ∀ i, b i ∈ gi := fun i => inner_gi (hvi i) hxi
  have hbc : b = G *ᵥ c := by
    funext i
    have h1 : ⟪v i, x⟫_ℂ = ⟪v i, x - r⟫_ℂ := by rw [inner_sub_right, hr i, sub_zero]
    show ⟪v i, x⟫_ℂ = _
    rw [h1, hxr, inner_sum, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right, mul_comm]
  have hdc : G.adjugate *ᵥ b = G.det • c := by
    rw [hbc, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hdci : ∀ l, G.det * c l ∈ gi := fun l => by
    have := congrFun hdc l
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, mulVec, dotProduct]
    exact gi.sum_mem fun i _ => gi.mul_mem (adj_gi hGi _ _) (hbi i)
  have hd0 : G.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : ⟪∑ l, w l • v l, ∑ l, w l • v l⟫_ℂ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hw i
      rw [mulVec, dotProduct, Pi.zero_apply] at this
      rw [inner_smul_left, inner_sum]
      have e : ∑ l, ⟪v i, w l • v l⟫_ℂ = 0 := by
        rw [← this]
        exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right, mul_comm]
      rw [e, mul_zero]
    have h2 := inner_self_eq_zero.mp h1
    exact hw0 (funext fun i => (Fintype.linearIndependent_iff.mp hv) w h2 i)
  have hrp : ∀ p, r p = x p - ∑ l, c l * v l p := fun p => by
    have := congrArg (fun y : EuclideanSpace ℂ (Fin L) => y p) hxr
    simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul] at this
    rw [← this]; ring
  have hdr : ∀ p, G.det * r p ∈ gi := fun p => by
    have e : G.det * r p = G.det * x p - ∑ l, G.det * c l * v l p := by
      rw [hrp, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact gi.sub_mem (gi.mul_mem (det_gi hGi) (hxi p))
      (gi.sum_mem fun l _ => gi.mul_mem (hdci l) (hvi l p))
  refine ⟨G.det, ?_, hdr, hd0, fun hr0 => ?_⟩
  · have := Matrix.det_le (A := G) (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ))
      (x := M ^ 2)
      fun i j => by
        show ‖⟪v i, v j⟫_ℂ‖ ≤ M ^ 2
        refine (norm_inner_le_norm _ _).trans ?_
        rw [sq]
        exact mul_le_mul (hvM i) (hvM j) (norm_nonneg _) ((norm_nonneg _).trans (hvM i))
    rw [nsmul_eq_mul] at this
    exact this
  · have h1 : ⟪r, x⟫_ℂ = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
      have e : x = r + ∑ l, c l • v l := by rw [← hxr]; abel
      rw [e, inner_add_right, inner_sum, Finset.sum_eq_zero fun l _ => by
        rw [inner_smul_right, inner_eq_zero_symm.mp (hr l), mul_zero], add_zero,
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have h2 : conj G.det * ((‖r‖ ^ 2 : ℝ) : ℂ) ∈ gi := by
      rw [← h1, inner_eq_sum, Finset.mul_sum]
      refine gi.sum_mem fun p _ => ?_
      rw [← mul_assoc, ← map_mul]
      exact gi.mul_mem (conj_gi (hdr p)) (hxi p)
    have hr1 : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have h3 := one_le_norm_gi h2 (mul_ne_zero ((map_ne_zero _).mpr hd0) (by
      exact_mod_cast (by positivity : ‖r‖ ^ 2 ≠ 0)))
    rwa [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3

end det

/-- A combination of vectors, with a common factor. -/
lemma exists_coef {ι : Type*} [Fintype ι] {v : ι → EuclideanSpace ℂ (Fin L)}
    {y : EuclideanSpace ℂ (Fin L)} (h : y ∈ span ℂ (Set.range v)) (q : ℂ) :
    ∃ c : ι → ℂ, q • y = ∑ l, c l • (q • v l) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨c, ?_⟩
  rw [← hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-! ## Gram–Schmidt -/

section GS

variable {n : ℕ} {f : Fin n → EuclideanSpace ℂ (Fin L)}

lemma sub_gs_mem (f : Fin n → EuclideanSpace ℂ (Fin L)) (k : Fin n) :
    f k - gramSchmidt ℂ f k ∈ span ℂ (Set.range fun l : Set.Iio k => f l) := by
  have e : (Set.range fun l : Set.Iio k => f l) = f '' Set.Iio k := by
    ext y; simp
  rw [e, ← span_gramSchmidt_Iio, gramSchmidt_def, sub_sub_cancel]
  refine sum_mem fun i hi => ?_
  have h1 : span ℂ {gramSchmidt ℂ f i} ≤ span ℂ (gramSchmidt ℂ f '' Set.Iio k) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hi)))
  exact h1 (starProjection_apply_mem _ _)

lemma inner_gs_eq_zero (f : Fin n → EuclideanSpace ℂ (Fin L)) {l k : Fin n} (h : l < k) :
    ⟪f l, gramSchmidt ℂ f k⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (gramSchmidt_inv_triangular ℂ f h)

lemma norm_gs_le (f : Fin n → EuclideanSpace ℂ (Fin L)) (k : Fin n) :
    ‖gramSchmidt ℂ f k‖ ≤ ‖f k‖ := by
  have h0 : ⟪f k - gramSchmidt ℂ f k, gramSchmidt ℂ f k⟫_ℂ = 0 := by
    have h := sub_gs_mem f k
    generalize f k - gramSchmidt ℂ f k = y at h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact inner_gs_eq_zero f l.2
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h0
  rw [sub_add_cancel] at h1
  nlinarith [norm_nonneg (f k), norm_nonneg (gramSchmidt ℂ f k),
    mul_self_nonneg ‖f k - gramSchmidt ℂ f k‖]

/-- **Lower bound for the pivots of Gram–Schmidt.** Let the vectors `f_k` be independent, with
    entries that become Gaussian integers when multiplied by `q`, and `‖q f_k‖ ≤ M`. Then
    `‖w_k‖² ≥ 1 / (n! M^{2n} q²)`, and an integer multiple of `q w_k` is integral. -/
theorem gs_lower (hf : LinearIndependent ℂ f) {q : ℕ} (hq : 1 ≤ q)
    (hqf : ∀ k p, (q : ℂ) * f k p ∈ gi) {M : ℝ} (hM : 1 ≤ M) (hfM : ∀ k, ‖(q : ℂ) • f k‖ ≤ M)
    (k : Fin n) : (gdet n M * q ^ 2)⁻¹ ≤ ‖gramSchmidt ℂ f k‖ ^ 2 ∧
      ∃ d : ℂ, ‖d‖ ≤ gdet n M ∧ d ≠ 0 ∧ ∀ p, d * ((q : ℂ) * gramSchmidt ℂ f k p) ∈ gi := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, hc⟩ := exists_coef (sub_gs_mem f k) (q : ℂ)
  rw [smul_sub] at hc
  have hli : LinearIndependent ℂ fun l : Set.Iio k => (q : ℂ) • f l :=
    (hf.comp _ Subtype.val_injective).units_smul fun _ => Units.mk0 (q : ℂ) hq0
  obtain ⟨d, h1, h2, h3, h4⟩ := resid_lower hli (fun l p => hqf l p) (fun l => hfM l)
    (fun p => hqf k p) (fun l => by
      rw [inner_smul_left, inner_smul_right, inner_gs_eq_zero f l.2, mul_zero, mul_zero]) hc
  have hcard : Fintype.card (Set.Iio k) ≤ n := (Fintype.card_subtype_le _).trans (by simp)
  have h1' := h1.trans (gdet_mono hcard hM)
  refine ⟨?_, d, h1', h3, fun p => h2 p⟩
  have hw := gramSchmidt_ne_zero (𝕜 := ℂ) k hf
  have h5 := h4 (smul_ne_zero hq0 hw)
  rw [norm_smul, Complex.norm_natCast, mul_pow] at h5
  have hg := one_le_gdet n hM
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc 1 ≤ ‖d‖ * (q ^ 2 * ‖gramSchmidt ℂ f k‖ ^ 2) := h5
    _ ≤ gdet n M * (q ^ 2 * ‖gramSchmidt ℂ f k‖ ^ 2) := by gcongr
    _ = _ := by ring

end GS

/-! ## Couplings between the parts of the basis -/

/-- **Lower bound for the couplings.** Let `u` be the orthonormal basis `w_k / ‖w_k‖` of the vectors
    `f_k` of `gs_lower`, and `h = diag(ε_p)` with `q₀ ε_p` integral. The strength `∑_{k ≥ a} |⟪u_k,
    h u_j⟫|²` of the coupling of `u_j` to the vectors from `a` on is `0` or at least `1 / (g (q₀ g
    M)²)`, `g = L! M^{2L}`. -/
theorem coupling_lower {m : ℕ} (D : DiscreteModel m L) {f : Fin L → EuclideanSpace ℂ (Fin L)}
    (hf : LinearIndependent ℂ f) {q q₀ : ℕ} (hq : 1 ≤ q) (hqf : ∀ k p, (q : ℂ) * f k p ∈ gi)
    (hq₀ : 1 ≤ q₀) (hε : ∀ p, (q₀ : ℂ) * (D.ε p : ℂ) ∈ gi) {M : ℝ} (hM : 1 ≤ M)
    (hfM : ∀ k, ‖(q : ℂ) • f k‖ ≤ M) (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (huj : ∀ k, gramSchmidt ℂ f k = ((‖gramSchmidt ℂ f k‖ : ℝ) : ℂ) • u k) (a : ℕ) (j : Fin L)
    (hs : ∑ k ∈ Finset.univ.filter fun k : Fin L => a ≤ k, ‖⟪u k, D.hOne (u j)⟫_ℂ‖ ^ 2 ≠ 0) :
    (gdet L M * (q₀ * gdet L M * M) ^ 2)⁻¹ ≤
      ∑ k ∈ Finset.univ.filter fun k : Fin L => a ≤ k, ‖⟪u k, D.hOne (u j)⟫_ℂ‖ ^ 2 := by
  classical
  set s := ∑ k ∈ Finset.univ.filter fun k : Fin L => a ≤ k, ‖⟪u k, D.hOne (u j)⟫_ℂ‖ ^ 2
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨-, d, hd1, hd0, hd2⟩ := gs_lower hf hq hqf hM hfM j
  set y : EuclideanSpace ℂ (Fin L) := d • ((q : ℂ) • gramSchmidt ℂ f j)
  set x : EuclideanSpace ℂ (Fin L) := (q₀ : ℂ) • D.hOne y with hx
  set α : ℂ := q₀ * (d * (q * ((‖gramSchmidt ℂ f j‖ : ℝ) : ℂ))) with hα
  have hxα : x = α • D.hOne (u j) := by
    simp only [hx, y]
    conv_lhs => rw [huj j]
    simp only [map_smul, smul_smul, hα]
  have hxi : ∀ p, x p ∈ gi := fun p => by
    have e : x p = ((q₀ : ℂ) * (D.ε p : ℂ)) * (d * ((q : ℂ) * gramSchmidt ℂ f j p)) := by
      simp only [hx, y, PiLp.smul_apply, D.hOne_apply, smul_eq_mul]; ring
    rw [e]; exact gi.mul_mem (hε p) (hd2 p)
  set r : EuclideanSpace ℂ (Fin L) :=
    ∑ k ∈ Finset.univ.filter fun k : Fin L => a ≤ k, ⟪u k, x⟫_ℂ • u k with hrdef
  have hur : ∀ k, ⟪u k, r⟫_ℂ = if a ≤ (k : ℕ) then ⟪u k, x⟫_ℂ else 0 := fun k => by
    rw [hrdef, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp u.orthonormal, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hrn : ‖r‖ ^ 2 = ‖α‖ ^ 2 * s := by
    rw [← u.sum_sq_norm_inner_right r, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hur k]
    split_ifs
    · rw [hxα, inner_smul_right, norm_mul, mul_pow]
    · simp
  have hxr : x - r ∈ span ℂ (Set.range fun l : {l : Fin L // (l : ℕ) < a} => f l) := by
    have e : x - r = ∑ k ∈ Finset.univ.filter fun k : Fin L => ¬ a ≤ (k : ℕ), ⟪u k, x⟫_ℂ • u k := by
      conv_lhs => rw [← u.sum_repr' x]
      rw [hrdef, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun k : Fin L => a ≤ (k : ℕ)]
      rw [add_sub_cancel_left]
    rw [e]
    refine sum_mem fun k hk => smul_mem _ _ ?_
    have hk' : (k : ℕ) < a := not_le.mp (Finset.mem_filter.mp hk).2
    have h1 : gramSchmidt ℂ f k ∈ span ℂ (f '' Set.Iic k) :=
      gramSchmidt_mem_span ℂ f le_rfl
    have h2 : u k = (((‖gramSchmidt ℂ f k‖ : ℝ) : ℂ))⁻¹ • gramSchmidt ℂ f k := by
      conv_rhs => rw [huj k]
      rw [smul_smul, norm_smul, u.orthonormal.1 k, mul_one, Complex.norm_real, norm_norm,
        inv_mul_cancel₀, one_smul]
      exact_mod_cast norm_ne_zero_iff.mpr (gramSchmidt_ne_zero (𝕜 := ℂ) k hf)
    rw [h2]
    refine smul_mem _ _ (Submodule.span_mono ?_ h1)
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨⟨l, lt_of_le_of_lt (Fin.le_def.mp hl) hk'⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxr
  have hc' : x - r = ∑ l : {l : Fin L // (l : ℕ) < a}, (c l * (q : ℂ)⁻¹) • ((q : ℂ) • f l) := by
    rw [← hc]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, inv_mul_cancel_right₀ hq0]
  have hli : LinearIndependent ℂ fun l : {l : Fin L // (l : ℕ) < a} => (q : ℂ) • f l :=
    (hf.comp _ Subtype.val_injective).units_smul fun _ => Units.mk0 (q : ℂ) hq0
  obtain ⟨d', h1, -, -, h4⟩ := resid_lower hli (fun l p => hqf l p) (fun l => hfM l) hxi
    (fun l => by
      rw [inner_smul_left, hrdef, inner_sum, Finset.sum_eq_zero, mul_zero]
      intro k hk
      have hk' : (l : Fin L) < k := Fin.lt_def.mpr (lt_of_lt_of_le l.2 (Finset.mem_filter.mp hk).2)
      have h5 := inner_gs_eq_zero f hk'
      rw [huj k, inner_smul_right] at h5
      rw [inner_smul_right, (mul_eq_zero.mp h5).resolve_left (by
        exact_mod_cast norm_ne_zero_iff.mpr (gramSchmidt_ne_zero (𝕜 := ℂ) k hf)), mul_zero]) hc'
  have hg := one_le_gdet L hM
  have h1' := h1.trans (gdet_mono (n' := L) ((Fintype.card_subtype_le _).trans (by simp)) hM)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hαM : ‖α‖ ≤ q₀ * gdet L M * M := by
    rw [hα, norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hd1 ?_ (norm_nonneg _) (by linarith))
      (Nat.cast_nonneg _)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, norm_norm]
    refine (mul_le_mul_of_nonneg_left (norm_gs_le f j) (Nat.cast_nonneg _)).trans ?_
    have := hfM j
    rwa [norm_smul, Complex.norm_natCast] at this
  have hw := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero (𝕜 := ℂ) j hf)
  have hα0 : α ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q₀ ≠ 0))
    (mul_ne_zero hd0 (mul_ne_zero hq0 (by exact_mod_cast hw)))
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hrn
    have := mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα0)) hs
    exact this (by rw [← hrn]; norm_num)
  have h5 := h4 hr0
  rw [hrn] at h5
  have hq₀' : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc 1 ≤ ‖d'‖ * (‖α‖ ^ 2 * s) := h5
    _ ≤ gdet L M * ((q₀ * gdet L M * M) ^ 2 * s) := by gcongr
    _ = _ := by ring

end ImpurityComplexity.Jiang
