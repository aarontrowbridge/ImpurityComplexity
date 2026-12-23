import ImpurityComplexity.RitzGround
import ImpurityComplexity.ArithmeticCost

/-!
# The power method

The low-energy space of a Hermitian matrix `T` is prepared with arithmetic alone:
`powState c T r = (c - T)^r / Tr (c - T)^r`. If `‖T‖ ≤ c`, `Ph` is the spectral projection of `T`
below `θ` and its eigenvalues lie in `[l, l + w]`, then `power_close` bounds the trace of
`(powState c T r - Ph / Tr Ph) X` by `(2 (1 - (1 - w/(c-l))^r) + 3 d ((c-θ)/(c-l))^r) ‖X‖`.
`powState_near` compares the states of two nearby matrices, `cost_powState` counts the operations
for `r = 2^k`, and `Trial.spread` gives the width `w` for the low-energy space of a trial space.
-/

namespace ImpurityComplexity.GappedHam

set_option linter.unusedSectionVars false

open ContinuousLinearMap
open scoped InnerProductSpace

lemma re_inner_smul_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V)
    (a : ℝ) : (⟪x, (a : ℂ) • x⟫_ℂ).re = a * ‖x‖ ^ 2 := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {M : GappedHam E} {Q : M.Cutoff} {T : Truncation Q F} {P₀ : E →L[ℂ] E} {e₀ g : ℝ}
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
variable {I : G →L[ℂ] F} {S : G →L[ℂ] G} {τ θ ζ ρ l : ℝ} {Ph : G →L[ℂ] G}

/-- **Width of the low-energy space.** For a trial space, the energies of `S` below `l + g/2` lie
    in `[l, l + 7ρ]`. -/
theorem Trial.spread (h : Trial T P₀ I S τ θ ζ ρ) (hG : IsGround M.H P₀ e₀ g) (hg : 0 < g)
    (h0 : P₀ ≠ 0) (hτ0 : 0 ≤ τ) (hθ0 : 0 ≤ θ) (hτθ : τ + θ ≤ 1 / 2) (hρg : 12 * ρ ≤ g)
    (hl : IsLowest S l) (hP : IsSpectralBelow S Ph (l + g / 2)) {u : G} (hu : Ph u = u) :
    (⟪u, S u⟫_ℂ).re ≤ (l + 7 * ρ) * ‖u‖ ^ 2 := by
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans h.ham
  have hζρ := h.zeta_le hτ0 hθ0
  have hρ0 : 0 ≤ ρ := hζ0.trans hζρ
  obtain ⟨he1, -⟩ := h.lowest hG hg h0 hρ0 hτθ hl
  have htr := h.trace_eq hG hg h0 hζρ hτθ hρg hl hP
  set R : E →L[ℂ] G := adjoint I ∘L adjoint T.J with hR
  have hlow : ∀ ψ, ‖P₀ ψ‖ / 6 ≤ ‖Ph (R (P₀ ψ))‖ := by
    intro ψ
    have h1 := h.half_le hτθ ψ
    have h2 := h.outside hG hg he1 (by linarith) hP ψ
    have h3 : 4 * ρ / g ≤ 1 / 3 := by rw [div_le_iff₀ hg]; linarith
    have h4 := norm_sub_norm_le (R (P₀ ψ)) (R (P₀ ψ) - Ph (R (P₀ ψ)))
    rw [sub_sub_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (P₀ ψ))
    have e : R (P₀ ψ) = adjoint I (adjoint T.J (P₀ ψ)) := rfl
    rw [e] at h4 ⊢
    linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Ph (R (P₀ ψ)) = u := by
    let f : E →ₗ[ℂ] G := (Ph : G →ₗ[ℂ] G) ∘ₗ (R : E →ₗ[ℂ] G) ∘ₗ (P₀ : E →ₗ[ℂ] E)
    have h1 : LinearMap.range f ≤ LinearMap.range (Ph : G →ₗ[ℂ] G) := by
      rintro _ ⟨ψ, rfl⟩; exact ⟨_, rfl⟩
    have h2 : Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) ≤
        Module.finrank ℂ (LinearMap.range f) := by
      let f' : LinearMap.range (P₀ : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range f :=
        (f.domRestrict _).codRestrict _ fun x => ⟨x, rfl⟩
      refine LinearMap.finrank_le_finrank_of_injective (f := f') ?_
      rw [injective_iff_map_eq_zero]
      rintro ⟨_, ψ, rfl⟩ hx
      have h3 : Ph (R (P₀ (P₀ ψ))) = 0 := congrArg Subtype.val hx
      have h4 := hlow (P₀ ψ)
      rw [h3, norm_zero, app_mul hG.idem] at h4
      exact Subtype.ext (show P₀ ψ = 0 from norm_le_zero_iff.mp (by linarith [norm_nonneg (P₀ ψ)]))
    have h3 : Module.finrank ℂ (LinearMap.range (Ph : G →ₗ[ℂ] G)) =
        Module.finrank ℂ (LinearMap.range (P₀ : E →ₗ[ℂ] E)) := by
      rw [tr_proj hP.idem, tr_proj hG.idem] at htr; exact_mod_cast htr
    have h4 := Submodule.eq_of_le_of_finrank_le h1 (h3.le.trans h2)
    have h5 : u ∈ LinearMap.range f := by rw [h4]; exact ⟨u, hu⟩
    obtain ⟨ψ, hψ⟩ := h5
    exact ⟨ψ, hψ⟩
  have e : (⟪u, S u⟫_ℂ).re = e₀ * ‖u‖ ^ 2 + (⟪u, S u - (e₀ : ℂ) • u⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]; ring
  have h6 : ‖S u - (e₀ : ℂ) • u‖ ≤ ρ * ‖P₀ ψ‖ := by
    rw [← hψ, app_mul hP.comm, mul_apply_eq_comp, ← map_smul, ← map_sub]
    exact (norm_proj_le hP.sa hP.idem _).trans (h.residual hG ψ)
  have h7 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (S u - (e₀ : ℂ) • u))
  have h8 : ‖P₀ ψ‖ ≤ 6 * ‖u‖ := by have := hlow ψ; rw [hψ] at this; linarith
  have h9 := mul_le_mul_of_nonneg_left h6 (norm_nonneg u)
  have h10 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hρ0 (norm_nonneg u))
  have h11 := mul_le_mul_of_nonneg_right (show e₀ ≤ l + ρ by linarith) (sq_nonneg ‖u‖)
  nlinarith [sq_nonneg ‖u‖]

end ImpurityComplexity.GappedHam

namespace ImpurityComplexity.Power

set_option linter.unusedSectionVars false

open Matrix GappedHam ContinuousLinearMap
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ## Operators that are diagonal in an orthonormal basis -/

section eig

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)

lemma tr_eq_sum_basis (X : E →L[ℂ] E) : tr X = ∑ i, ⟪b i, X (b i)⟫_ℂ :=
  LinearMap.trace_eq_sum_inner _ b

/-- An operator that is diagonal in `b` pairs with `X` to at most `∑ |f i| ‖X‖`. -/
lemma norm_tr_diag_le {A : E →L[ℂ] E} {f : ι → ℂ} (hA : ∀ i, A (b i) = f i • b i)
    (X : E →L[ℂ] E) : ‖tr (A * X)‖ ≤ (∑ i, ‖f i‖) * ‖X‖ := by
  rw [tr_mul_comm, tr_eq_sum_basis b, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  show ‖⟪b i, X (A (b i))⟫_ℂ‖ ≤ _
  rw [hA, map_smul, inner_smul_right, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1 i, one_mul]
  exact (X.le_opNorm _).trans (by rw [b.orthonormal.1 i, mul_one])

lemma pow_apply_eig {A : E →L[ℂ] E} {i : ι} {μ : ℂ} (h : A (b i) = μ • b i) (r : ℕ) :
    (A ^ r) (b i) = μ ^ r • b i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

lemma coord_eig {A : E →L[ℂ] E} (hA : star A = A) {s : ι → ℝ}
    (hs : ∀ i, A (b i) = (s i : ℂ) • b i) (i : ι) (ψ : E) : ⟪b i, A ψ⟫_ℂ = s i * ⟪b i, ψ⟫_ℂ := by
  rw [← proj_inner hA, hs, inner_smul_left, Complex.conj_ofReal]

/-- The operator norm from real eigenvalues. -/
lemma norm_le_of_eig {A : E →L[ℂ] E} (hA : star A = A) {s : ι → ℝ}
    (hs : ∀ i, A (b i) = (s i : ℂ) • b i) {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |s i| ≤ R) : ‖A‖ ≤ R := by
  refine opNorm_le_bound _ hR fun ψ => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right (A ψ), ← b.sum_sq_norm_inner_right ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coord_eig b hA hs i ψ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

omit [FiniteDimensional ℂ E] [Fintype ι] in
/-- A spectral projection on an eigenvector. -/
lemma spec_apply {H P : E →L[ℂ] E} {θ : ℝ} (hP : IsSpectralBelow H P θ) {x : E} {μ : ℝ}
    (hx : H x = (μ : ℂ) • x) : P x = if μ < θ then x else 0 := by
  have hc : H (P x) = (μ : ℂ) • P x := by
    rw [app_mul hP.comm, mul_apply_eq_comp, hx, map_smul]
  split_ifs with h
  · set y := x - P x with hy
    have h1 : P y = 0 := by rw [hy, map_sub, app_mul hP.idem, sub_self]
    have h2 : H y = (μ : ℂ) • y := by rw [hy, map_sub, hx, hc, smul_sub]
    have h3 := hP.above y h1
    rw [h2, re_inner_smul_self] at h3
    have h4 : ‖y‖ ^ 2 ≤ 0 := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_pos (sub_pos.mpr h) hc']
    have h4 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    have h5 : y = 0 := norm_le_zero_iff.mp h4
    rw [hy, sub_eq_zero] at h5
    exact h5.symm
  · by_contra h0
    have h1 := hP.below (P x) (app_mul hP.idem x) h0
    rw [hc, re_inner_smul_self] at h1
    have : 0 < ‖P x‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
    push Not at h
    nlinarith

end eig

/-! ## The state of the power method -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The state of the power method, `(c - T)^r / Tr (c - T)^r`. -/
noncomputable def powState (c : ℝ) (T : Matrix n n ℂ) (r : ℕ) : Matrix n n ℂ :=
  ((((c : ℂ) • 1 - T) ^ r).trace)⁻¹ • ((c : ℂ) • 1 - T) ^ r

/-- A density matrix if `c - T ≥ 0`. -/
theorem powState_density {c : ℝ} {T : Matrix n n ℂ} (hc : ((c : ℂ) • 1 - T).PosSemidef) (r : ℕ)
    (h0 : (((c : ℂ) • 1 - T) ^ r).trace ≠ 0) :
    (powState c T r).PosSemidef ∧ (powState c T r).trace = 1 := by
  have h := hc.pow r
  exact ⟨h.smul (inv_nonneg_of_nonneg h.trace_nonneg),
    by rw [powState, trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩

/-- `c - T ≥ 0` if `‖T‖ ≤ c`. -/
lemma sub_psd {c : ℝ} {T : Matrix n n ℂ} (hT : T.IsHermitian) (hc : ‖T‖ ≤ c) :
    ((c : ℂ) • 1 - T).PosSemidef := by
  have h1 : T ≤ algebraMap ℝ (Matrix n n ℂ) ‖T‖ := IsSelfAdjoint.le_algebraMap_norm_self T hT
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h1
  have h2 : (((c - ‖T‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hc)
  have e : (c : ℂ) • (1 : Matrix n n ℂ) - T = ((c - ‖T‖ : ℝ) : ℂ) • 1 + (‖T‖ • 1 - T) := by
    rw [← Complex.coe_smul ‖T‖]; push_cast; rw [sub_smul]; abel
  rw [e]; exact h2.add h1

lemma op_sa {T : Matrix n n ℂ} (hT : T.IsHermitian) : star (op T) = op T := by
  rw [op_star, hT.eq]

lemma trace_eq_sum {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ n))
    (X : Matrix n n ℂ) : X.trace = ∑ i, ⟪b i, op X (b i)⟫_ℂ := by
  rw [← Quench.tr_op, tr_eq_sum_basis b]

lemma op_shift (c : ℝ) (T : Matrix n n ℂ) : op ((c : ℂ) • 1 - T) = (c : ℂ) • 1 - op T := by
  rw [op, map_sub, map_smul, map_one]

/-- Eigenvalues of a Hermitian matrix with `‖T‖ ≤ c`, and of the powers of `c - T`. -/
lemma eig_data {T : Matrix n n ℂ} (hT : T.IsHermitian) {c : ℝ} (hc : ‖T‖ ≤ c) :
    ∃ (k : ℕ) (b : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ n)) (lam : Fin k → ℝ),
      k = Fintype.card n ∧ (∀ i, op T (b i) = (lam i : ℂ) • b i) ∧ (∀ i, lam i ≤ c) ∧
      (∀ r i, op (((c : ℂ) • 1 - T) ^ r) (b i) = (((c - lam i) ^ r : ℝ) : ℂ) • b i) ∧
      ∀ r, (((c : ℂ) • 1 - T) ^ r).trace = ((∑ i, (c - lam i) ^ r : ℝ) : ℂ) := by
  obtain ⟨b, lam, hb⟩ := exists_eigenbasis (op_sa hT)
  have hM : ∀ r i, op (((c : ℂ) • 1 - T) ^ r) (b i) = (((c - lam i) ^ r : ℝ) : ℂ) • b i := by
    intro r i
    have h1 : op ((c : ℂ) • 1 - T) (b i) = (((c - lam i : ℝ)) : ℂ) • b i := by
      rw [op_shift, sub_apply, smul_apply, one_apply_eq_self, hb, ← sub_smul, Complex.ofReal_sub]
    have h2 : op (((c : ℂ) • 1 - T) ^ r) = (op ((c : ℂ) • 1 - T)) ^ r := map_pow _ _ _
    rw [h2, pow_apply_eig b h1, Complex.ofReal_pow]
  refine ⟨_, b, lam, finrank_euclideanSpace, hb, fun i => ?_, hM, fun r => ?_⟩
  · have h1 : ‖op T (b i)‖ ≤ c :=
      ((op T).le_opNorm _).trans (by rw [b.orthonormal.1 i, mul_one]; exact hc)
    rw [hb, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  · rw [trace_eq_sum b]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; push_cast; ring

/-- The lowest eigenvalue is attained in the eigenbasis. -/
lemma lowest_eig {T : Matrix n n ℂ} {k : ℕ} (b : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ n))
    (hT : T.IsHermitian) {lam : Fin k → ℝ} (hb : ∀ i, op T (b i) = (lam i : ℂ) • b i) {l : ℝ}
    (hl : IsLowest (op T) l) : (∀ i, l ≤ lam i) ∧ ∃ i, lam i = l := by
  have hge : ∀ i, l ≤ lam i := by
    intro i
    have := hl.le (b i)
    rwa [hb, re_inner_smul_self, b.orthonormal.1 i, one_pow, mul_one, mul_one] at this
  refine ⟨hge, ?_⟩
  obtain ⟨ψ, h1, h2⟩ := hl.attained
  have hs1 := b.sum_sq_norm_inner_right ψ
  rw [h1, one_pow] at hs1
  rcases isEmpty_or_nonempty (Fin k) with hE | hE
  · simp at hs1
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ (hge i)⟩
  rw [← h2, form_eq b (op_sa hT) hb, ← mul_one (lam i), ← hs1, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ _)) (sq_nonneg _)

/-! ## A bound on sums -/

/-- The weights of the power method, normalized to the largest one. -/
lemma sum_abs_le {ι : Type*} [Fintype ι] (y : ι → ℝ) (L : ι → Prop) [DecidablePred L] {m₀ q : ℝ}
    (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) (hL : ∀ i, L i → m₀ ≤ y i) (hH : ∀ i, ¬ L i → y i ≤ q)
    (hi : ∃ i, L i ∧ y i = 1) (hm₀ : 0 ≤ m₀) (hq : 0 ≤ q) :
    ∑ i, |y i / ∑ j, y j - (if L i then 1 else 0) / (Finset.univ.filter L).card| ≤
      2 * (1 - m₀) + 3 * Fintype.card ι * q := by
  classical
  obtain ⟨i₀, hi₀, hy₀⟩ := hi
  set Z := ∑ j, y j with hZ
  set p : ℕ := (Finset.univ.filter L).card with hp
  set d := Fintype.card ι
  have hZ1 : 1 ≤ Z := hy₀ ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i₀)
  have hZ0 : 0 < Z := by linarith
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hm1 : m₀ ≤ 1 := (hL i₀ hi₀).trans (h1 i₀)
  have hpd : (p : ℝ) ≤ d := by exact_mod_cast Finset.card_filter_le _ _
  have hZle : Z ≤ p + d * q := by
    rw [hZ, ← Finset.sum_filter_add_sum_filter_not Finset.univ L]
    have a1 : ∑ j ∈ Finset.univ.filter L, y j ≤ p := by
      have := Finset.sum_le_sum (s := Finset.univ.filter L) fun j _ => h1 j
      simpa using this
    have a2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ L j), y j ≤ d * q := by
      have := Finset.sum_le_sum (s := Finset.univ.filter fun j => ¬ L j) fun j hj =>
        hH j (Finset.mem_filter.mp hj).2
      rw [Finset.sum_const, nsmul_eq_mul] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hq)
      exact_mod_cast Finset.card_filter_le _ _
    linarith
  set β := m₀ / (p + d * q) with hβ
  have hpdq : 0 < (p : ℝ) + d * q := by positivity
  have hβp : β ≤ 1 / p := by
    rw [hβ, div_le_div_iff₀ hpdq (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hq]
  have hβy : ∀ i, L i → β ≤ y i / Z := by
    intro i hi
    calc β ≤ m₀ / Z := div_le_div_of_nonneg_left hm₀ hZ0 hZle
      _ ≤ y i / Z := div_le_div_of_nonneg_right (hL i hi) hZ0.le
  have hterm : ∀ i, |y i / Z - (if L i then 1 else 0) / p| ≤
      if L i then y i / Z + (1 / p - 2 * β) else q := by
    intro i
    split_ifs with hi
    · have := hβy i hi
      rw [abs_le]; constructor <;> linarith
    · rw [zero_div, sub_zero, abs_of_nonneg (div_nonneg (h0 i) hZ0.le), div_le_iff₀ hZ0]
      nlinarith [hH i hi]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_ite, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← hp]
  have b1 : ∑ i ∈ Finset.univ.filter L, y i / Z ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hZ0]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => h0 j
  have b2 : ((Finset.univ.filter fun i => ¬ L i).card : ℝ) ≤ d := by
    exact_mod_cast Finset.card_filter_le _ _
  have b3 : (p : ℝ) * (1 / p - 2 * β) = 1 - 2 * (p * β) := by field_simp
  have b4 : m₀ - d * q ≤ p * β := by
    have hdq : 0 ≤ (d : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
    rw [hβ, mul_div_assoc', le_div_iff₀ hpdq]
    nlinarith [mul_nonneg hdq (by linarith : (0 : ℝ) ≤ p + d * q - m₀)]
  have b5 := mul_le_mul_of_nonneg_right b2 hq
  nlinarith

/-- The same bound for the eigenvalues of `T`. -/
lemma power_sum_le {ι : Type*} [Fintype ι] {lam : ι → ℝ} {l θ c w : ℝ} (hge : ∀ i, l ≤ lam i)
    (hle : ∀ i, lam i ≤ c) (hmin : ∃ i, lam i = l) (hlow : ∀ i, lam i < θ → lam i ≤ l + w)
    (hlθ : l < θ) (hθc : θ ≤ c) (hwc : l + w ≤ c) (r : ℕ) :
    ∑ i, |(c - lam i) ^ r / (∑ j, (c - lam j) ^ r) -
      (if lam i < θ then 1 else 0) / (Finset.univ.filter fun j => lam j < θ).card| ≤
      2 * (1 - (1 - w / (c - l)) ^ r) + 3 * Fintype.card ι * ((c - θ) / (c - l)) ^ r := by
  classical
  have ha : 0 < c - l := by linarith
  set y : ι → ℝ := fun i => ((c - lam i) / (c - l)) ^ r with hy
  have e1 : ∀ i, (c - lam i) ^ r = (c - l) ^ r * y i := fun i => by
    show _ = _ * ((c - lam i) / (c - l)) ^ r
    rw [div_pow, mul_div_cancel₀ _ (pow_pos ha r).ne']
  have e2 : ∑ j, (c - lam j) ^ r = (c - l) ^ r * ∑ j, y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => e1 j
  have e3 : ∀ i, (c - lam i) ^ r / (∑ j, (c - lam j) ^ r) = y i / ∑ j, y j := by
    intro i; rw [e1, e2, mul_div_mul_left _ _ (pow_pos ha r).ne']
  simp only [e3]
  obtain ⟨i₀, hi₀⟩ := hmin
  refine sum_abs_le y (fun i => lam i < θ) (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    (fun i hi => ?_) ⟨i₀, by rw [hi₀]; exact hlθ, by rw [hy]; simp [hi₀, ha.ne']⟩ ?_ ?_
  · exact pow_nonneg (div_nonneg (by linarith [hle i]) ha.le) r
  · exact pow_le_one₀ (div_nonneg (by linarith [hle i]) ha.le)
      (by rw [div_le_one ha]; linarith [hge i])
  · refine pow_le_pow_left₀ ?_ ?_ r
    · rw [sub_nonneg, div_le_one ha]; linarith
    · rw [le_div_iff₀ ha, sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']; linarith [hlow i hi]
  · refine pow_le_pow_left₀ (div_nonneg (by linarith [hle i]) ha.le) ?_ r
    exact div_le_div_of_nonneg_right (by push Not at hi; linarith) ha.le
  · exact pow_nonneg (by rw [sub_nonneg, div_le_one ha]; linarith) r
  · exact pow_nonneg (div_nonneg (by linarith) ha.le) r

/-! ## Closeness to the spectral projection -/

/-- **The power method.** Let `‖T‖ ≤ c`, `l` the lowest eigenvalue of `T` and `Ph` its spectral
    projection below `θ`, whose eigenvalues lie in `[l, l + w]`. Then `powState c T r` pairs with
    every `X` as `Ph / Tr Ph` does, up to `(2 (1 - (1 - w/(c-l))^r) + 3 d ((c-θ)/(c-l))^r) ‖X‖`. -/
theorem power_close {T Ph : Matrix n n ℂ} (hT : T.IsHermitian) {l θ c w : ℝ}
    (hl : IsLowest (op T) l) (hP : IsSpectralBelow (op T) (op Ph) θ) (hc : ‖T‖ ≤ c)
    (hw : ∀ ψ, op Ph ψ = ψ → (⟪ψ, op T ψ⟫_ℂ).re ≤ (l + w) * ‖ψ‖ ^ 2)
    (hlθ : l < θ) (hθc : θ ≤ c) (hwc : l + w ≤ c) (r : ℕ) (X : Matrix n n ℂ) :
    ‖((powState c T r - Ph.trace⁻¹ • Ph) * X).trace‖ ≤
      (2 * (1 - (1 - w / (c - l)) ^ r) + 3 * Fintype.card n * ((c - θ) / (c - l)) ^ r) * ‖X‖ := by
  classical
  obtain ⟨k, b, lam, hk, hb, hle, hM, htr⟩ := eig_data hT hc
  subst hk
  obtain ⟨hge, hmin⟩ := lowest_eig b hT hb hl
  have hPb : ∀ i, op Ph (b i) = if lam i < θ then b i else 0 := fun i => spec_apply hP (hb i)
  have hlow : ∀ i, lam i < θ → lam i ≤ l + w := by
    intro i hi
    have := hw (b i) (by rw [hPb, ite_eq_left_iff.mpr (fun h => absurd hi h)])
    rwa [hb, re_inner_smul_self, b.orthonormal.1 i, one_pow, mul_one, mul_one] at this
  set Z : ℝ := ∑ j, (c - lam j) ^ r
  set p : ℕ := (Finset.univ.filter fun j => lam j < θ).card
  have hPtr : Ph.trace = (p : ℂ) := by
    rw [trace_eq_sum b]
    have : ∀ i, ⟪b i, op Ph (b i)⟫_ℂ = if lam i < θ then 1 else 0 := by
      intro i; rw [hPb]; split_ifs
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · simp
    simp only [this, Finset.sum_boole, p]
  set f : Fin (Fintype.card n) → ℂ := fun i =>
    (((c - lam i) ^ r / Z - (if lam i < θ then 1 else 0) / p : ℝ) : ℂ) with hf
  have e : powState c T r - Ph.trace⁻¹ • Ph =
      ((Z : ℂ))⁻¹ • ((c : ℂ) • 1 - T) ^ r - ((p : ℂ))⁻¹ • Ph := by rw [powState, htr, hPtr]
  have hA : ∀ i, op (powState c T r - Ph.trace⁻¹ • Ph) (b i) = f i • b i := by
    intro i
    have hop : ∀ (A B : Matrix n n ℂ) (x y : ℂ), op (x • A - y • B) = x • op A - y • op B :=
      fun A B x y => by rw [op, map_sub, map_smul, map_smul]
    rw [e, hop, sub_apply, smul_apply, smul_apply, hM, hPb, hf]
    by_cases h : lam i < θ
    · simp only [h, ↓reduceIte]; push_cast; rw [smul_smul, ← sub_smul]; congr 1; ring
    · simp only [h, ↓reduceIte]; push_cast; rw [smul_smul, smul_zero, sub_zero]; congr 1; ring
  have h1 := norm_tr_diag_le b hA (op X)
  rw [← map_mul, Quench.tr_op] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h2 := power_sum_le hge hle hmin hlow hlθ hθc hwc r
  rw [Fintype.card_fin] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h2
  rw [hf, Complex.norm_real, Real.norm_eq_abs]

lemma one_sub_pow_le {x : ℝ} (h1 : x ≤ 1) (r : ℕ) : 1 - (1 - x) ^ r ≤ r * x := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) r
  rw [← sub_eq_add_neg] at this
  linarith

lemma pow_le_exp {y : ℝ} (h1 : y ≤ 1) (r : ℕ) : (1 - y) ^ r ≤ Real.exp (-(r * y)) := by
  calc (1 - y) ^ r ≤ Real.exp (-y) ^ r :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)]) r
    _ = Real.exp (-(r * y)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `power_close` with the bound `2 r w/(c-l) + 3 d exp(-r (θ-l)/(c-l))`. -/
theorem power_close' {T Ph : Matrix n n ℂ} (hT : T.IsHermitian) {l θ c w : ℝ}
    (hl : IsLowest (op T) l) (hP : IsSpectralBelow (op T) (op Ph) θ) (hc : ‖T‖ ≤ c)
    (hw : ∀ ψ, op Ph ψ = ψ → (⟪ψ, op T ψ⟫_ℂ).re ≤ (l + w) * ‖ψ‖ ^ 2)
    (hlθ : l < θ) (hθc : θ ≤ c) (hwc : l + w ≤ c) (r : ℕ) (X : Matrix n n ℂ) :
    ‖((powState c T r - Ph.trace⁻¹ • Ph) * X).trace‖ ≤
      (2 * r * w / (c - l) + 3 * Fintype.card n * Real.exp (-(r * (θ - l) / (c - l)))) * ‖X‖ := by
  have ha : 0 < c - l := by linarith
  refine (power_close hT hl hP hc hw hlθ hθc hwc r X).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  have h1 := one_sub_pow_le (x := w / (c - l)) (by rw [div_le_one ha]; linarith) r
  have e : (c - θ) / (c - l) = 1 - (θ - l) / (c - l) := by field_simp; ring
  have h2 := pow_le_exp (y := (θ - l) / (c - l)) (by rw [div_le_one ha]; linarith) r
  rw [← e, ← mul_div_assoc] at h2
  have h3 : (0 : ℝ) ≤ 3 * Fintype.card n := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have e2 : 2 * (r * (w / (c - l))) = 2 * r * w / (c - l) := by ring
  nlinarith

lemma shift_herm {T : Matrix n n ℂ} (hT : T.IsHermitian) (c : ℝ) :
    ((c : ℂ) • (1 : Matrix n n ℂ) - T).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hT.eq,
    Complex.star_def, Complex.conj_ofReal]

/-- The trace of `(c - T)^r` is at least `(c - l)^r`, so the state is defined. -/
theorem trace_pow_ge {T : Matrix n n ℂ} (hT : T.IsHermitian) {l c : ℝ} (hl : IsLowest (op T) l)
    (hc : ‖T‖ ≤ c) (r : ℕ) :
    (c - l) ^ r ≤ ((((c : ℂ) • 1 - T) ^ r).trace).re ∧
      (((c : ℂ) • 1 - T) ^ r).trace = ((((c : ℂ) • 1 - T) ^ r).trace.re : ℂ) := by
  obtain ⟨k, b, lam, -, hb, hle, -, htr⟩ := eig_data hT hc
  obtain ⟨hge, i₀, hi₀⟩ := lowest_eig b hT hb hl
  rw [htr, Complex.ofReal_re]
  refine ⟨?_, rfl⟩
  rw [← hi₀]
  exact Finset.single_le_sum (fun j _ => pow_nonneg (sub_nonneg.mpr (hle j)) r)
    (Finset.mem_univ i₀)

/-! ## Two nearby matrices -/

/-- The trace of `A Y` is at most `d ‖A‖ ‖Y‖`. -/
lemma norm_trace_mul_le (A Y : Matrix n n ℂ) :
    ‖(A * Y).trace‖ ≤ Fintype.card n * (‖A‖ * ‖Y‖) := by
  rw [trace]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖(A * Y).diag i‖ ≤ ‖A‖ * ‖Y‖ := fun i =>
    (norm_apply_le_l2_opNorm (A * Y) i i).trans (norm_mul_le A Y)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma norm_pow_le_of_le {B : Matrix n n ℂ} {a : ℝ} (ha : 0 ≤ a) (hB : ‖B‖ ≤ a) (j : ℕ) :
    ‖B ^ j‖ ≤ a ^ j := by
  induction j with
  | zero => simpa using norm_one_matrix_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hB (norm_nonneg _) (pow_nonneg ha _))

/-- `‖A^(r+1) - B^(r+1)‖ ≤ (r+1) a^r ‖A - B‖` for `‖A‖, ‖B‖ ≤ a`. -/
lemma norm_pow_sub_pow_le {A B : Matrix n n ℂ} {a : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a) (r : ℕ) :
    ‖A ^ (r + 1) - B ^ (r + 1)‖ ≤ (r + 1) * a ^ r * ‖A - B‖ := by
  have ha : 0 ≤ a := (norm_nonneg A).trans hA
  induction r with
  | zero => simp
  | succ r ih =>
    have e : A ^ (r + 1 + 1) - B ^ (r + 1 + 1) = A * (A ^ (r + 1) - B ^ (r + 1)) +
        (A - B) * B ^ (r + 1) := by
      rw [mul_sub, sub_mul, ← pow_succ', ← pow_succ']; abel
    rw [e]
    have h1 : ‖A * (A ^ (r + 1) - B ^ (r + 1))‖ ≤ a * ((r + 1) * a ^ r * ‖A - B‖) :=
      (norm_mul_le _ _).trans (mul_le_mul hA ih (norm_nonneg _) ha)
    have h2 : ‖(A - B) * B ^ (r + 1)‖ ≤ ‖A - B‖ * a ^ (r + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le_of_le ha hB _)
        (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

/-- **Two nearby matrices.** If `‖T - T'‖ ≤ ε` and `r ε ≤ (c - l)/2`, the states of the power
    method pair with every `X` alike up to `4 d r ε / (c - l) ‖X‖`. -/
theorem powState_near {T T' : Matrix n n ℂ} (hT : T.IsHermitian) (hT' : T'.IsHermitian)
    {l c ε : ℝ} (hl : IsLowest (op T) l) (hc : ‖T‖ ≤ c) (hc' : ‖T'‖ ≤ c) (hlc : l < c)
    (hε : ‖T - T'‖ ≤ ε) {r : ℕ} (hr : r * ε ≤ (c - l) / 2) (X : Matrix n n ℂ) :
    ‖((powState c T' r - powState c T r) * X).trace‖ ≤
      4 * Fintype.card n * r * ε / (c - l) * ‖X‖ := by
  rcases r with _ | r
  · simp [powState]
  obtain ⟨k, b, lam, -, hb, hle, hM, htr⟩ := eig_data hT hc
  obtain ⟨k', b', lam', -, hb', hle', hM', htr'⟩ := eig_data hT' hc'
  obtain ⟨hge, i₀, hi₀⟩ := lowest_eig b hT hb hl
  have ha : 0 < c - l := by linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  set d : ℝ := (Fintype.card n : ℝ)
  set M := (c : ℂ) • (1 : Matrix n n ℂ) - T with hMdef
  set M' := (c : ℂ) • (1 : Matrix n n ℂ) - T' with hM'def
  set Z : ℝ := ∑ i, (c - lam i) ^ (r + 1) with hZ
  set Z' : ℝ := ∑ i, (c - lam' i) ^ (r + 1) with hZ'
  have hZl : (c - l) ^ (r + 1) ≤ Z := by
    rw [hZ, ← hi₀]
    exact Finset.single_le_sum (fun j _ => pow_nonneg (sub_nonneg.mpr (hle j)) _)
      (Finset.mem_univ i₀)
  have hZ0 : 0 < Z := (pow_pos ha _).trans_le hZl
  have hZ'0 : 0 ≤ Z' := Finset.sum_nonneg fun j _ => pow_nonneg (sub_nonneg.mpr (hle' j)) _
  -- norms
  have hMn : ‖M‖ ≤ c - l := by
    refine norm_le_of_eig b (op_sa (shift_herm hT c)) (s := fun i => c - lam i) (fun i => ?_)
      ha.le fun i => ?_
    · have h := hM 1 i; rwa [pow_one, pow_one] at h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hle i))]; linarith [hge i]
  have hM'n : ‖M'‖ ≤ c - l + ε := by
    have e : M' = M + (T - T') := by rw [hMdef, hM'def]; abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hMn hε)
  set D := ‖M ^ (r + 1) - M' ^ (r + 1)‖ with hD
  have hDle : D ≤ (r + 1) * (c - l + ε) ^ r * ε :=
    (norm_pow_sub_pow_le (hMn.trans (by linarith)) hM'n r).trans (by
      rw [show M - M' = T' - T by rw [hMdef, hM'def]; abel, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hε (by positivity))
  -- the two terms
  have e1 : powState c T' (r + 1) - powState c T (r + 1) =
      ((Z : ℂ))⁻¹ • (M' ^ (r + 1) - M ^ (r + 1)) + (((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹) • M' ^ (r + 1) := by
    rw [powState, powState, htr, htr', smul_sub, sub_smul]; abel
  have e2 : ((powState c T' (r + 1) - powState c T (r + 1)) * X).trace =
      ((Z : ℂ))⁻¹ * ((M' ^ (r + 1) - M ^ (r + 1)) * X).trace +
        (((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹) * (M' ^ (r + 1) * X).trace := by
    rw [e1, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
  have t1 : ‖((M' ^ (r + 1) - M ^ (r + 1)) * X).trace‖ ≤ d * (D * ‖X‖) := by
    rw [hD, norm_sub_rev]; exact norm_trace_mul_le _ _
  have t2 : ‖(M' ^ (r + 1) * X).trace‖ ≤ Z' * ‖X‖ := by
    have h := norm_tr_diag_le b' (hM' (r + 1)) (op X)
    rw [← map_mul, Quench.tr_op] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr (hle' i)) _)]
  have t3 : |Z - Z'| ≤ d * D := by
    have h := norm_trace_mul_le (M ^ (r + 1) - M' ^ (r + 1)) 1
    rw [Matrix.mul_one, trace_sub, htr, htr', ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    have h' : |Z - Z'| ≤ d * (D * ‖(1 : Matrix n n ℂ)‖) := h
    refine h'.trans ?_
    have := norm_one_matrix_le (n := n)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hD0 : 0 ≤ D := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hD0]
  have t4 : ‖((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹‖ * Z' ≤ d * D / Z := by
    rcases hZ'0.eq_or_lt with h0 | h0
    · rw [← h0]; simp only [mul_zero]; positivity
    · rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0,
        show (Z'⁻¹ - Z⁻¹) * Z' = (Z - Z') / Z by field_simp, abs_div, abs_of_pos hZ0]
      exact div_le_div_of_nonneg_right t3 hZ0.le
  have hX := norm_nonneg X
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have t5 : ‖((powState c T' (r + 1) - powState c T (r + 1)) * X).trace‖ ≤
      2 * (d * D * ‖X‖) / Z := by
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ0.le]
    have a1 := mul_le_mul_of_nonneg_left t1 (inv_nonneg.mpr hZ0.le)
    have a2 : ‖((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹‖ * ‖(M' ^ (r + 1) * X).trace‖ ≤ d * D / Z * ‖X‖ := by
      calc _ ≤ ‖((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹‖ * (Z' * ‖X‖) :=
            mul_le_mul_of_nonneg_left t2 (norm_nonneg _)
        _ = (‖((Z' : ℂ))⁻¹ - ((Z : ℂ))⁻¹‖ * Z') * ‖X‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right t4 hX
    have e3 : 2 * (d * D * ‖X‖) / Z = Z⁻¹ * (d * (D * ‖X‖)) + d * D / Z * ‖X‖ := by
      field_simp; ring
    linarith
  -- the size of the bound
  have hx : (r + 1 : ℝ) * (ε / (c - l)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ha]; push_cast at hr; linarith
  have hgrow : (c - l + ε) ^ r ≤ 2 * (c - l) ^ r := by
    have e : c - l + ε = (c - l) * (1 + ε / (c - l)) := by field_simp
    rw [e, mul_pow, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha.le _)
    calc (1 + ε / (c - l)) ^ r ≤ Real.exp (ε / (c - l)) ^ r := by
          gcongr; linarith [Real.add_one_le_exp (ε / (c - l))]
      _ = Real.exp (r * (ε / (c - l))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := by
          gcongr
          have : 0 ≤ ε / (c - l) := div_nonneg hε0 ha.le
          nlinarith
      _ ≤ 2 := exp_half_le_two
  have hfin : 2 * (d * D * ‖X‖) / Z ≤ 4 * d * ((r + 1 : ℕ) : ℝ) * ε / (c - l) * ‖X‖ := by
    rw [div_le_iff₀ hZ0]
    have b1 : D ≤ (r + 1) * (2 * (c - l) ^ r) * ε := hDle.trans (by gcongr)
    have b2 : 4 * d * ((r + 1 : ℕ) : ℝ) * ε / (c - l) * ‖X‖ * (c - l) ^ (r + 1) ≤
        4 * d * ((r + 1 : ℕ) : ℝ) * ε / (c - l) * ‖X‖ * Z :=
      mul_le_mul_of_nonneg_left hZl (by positivity)
    have e : 4 * d * ((r + 1 : ℕ) : ℝ) * ε / (c - l) * ‖X‖ * (c - l) ^ (r + 1) =
        2 * (d * ((r + 1) * (2 * (c - l) ^ r) * ε) * ‖X‖) := by
      rw [pow_succ]; push_cast; field_simp; ring
    have b3 : 2 * (d * D * ‖X‖) ≤ 2 * (d * ((r + 1) * (2 * (c - l) ^ r) * ε) * ‖X‖) := by gcongr
    linarith
  exact t5.trans hfin

/-! ## The number of operations -/

section cost

open Arith

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- Operations for `powState` with `r = 2^k` in dimension `d`. -/
def powCost (d k : ℕ) : ℕ := d * d * 2 + (k * (d * d * (2 * d + 1)) + (d * (0 + 1) + 1 + d * d * 1))

lemma powCost_le (d k : ℕ) : powCost d k ≤ (k + 1) * (3 * (d + 1) ^ 3) := by
  unfold powCost; nlinarith [Nat.zero_le (k * d), Nat.zero_le (k * d * d), Nat.zero_le (d * d)]

/-- **Cost of the power method.** From the entries of `T`, `k` squarings give the entries of
    `powState c T (2^k)` for a rational `c`, if the trace never vanishes. -/
theorem cost_powState {T : Ω → Matrix n n ℂ} (hT : mEnt T ⊆ S) (c : ℚ) (k : ℕ)
    (h0 : ∀ ω, (((((c : ℝ) : ℂ)) • 1 - T ω) ^ 2 ^ k).trace ≠ 0) :
    Computes S (mEnt fun ω => powState c (T ω) (2 ^ k)) (powCost (Fintype.card n) k) := by
  set d := Fintype.card n
  set M : Ω → Matrix n n ℂ := fun ω => (((c : ℝ) : ℂ)) • 1 - T ω with hM
  have c1 : Computes S (mEnt M) (d * d * 2) := by
    have h := Computes.range (S := S) (k := 2) (f := fun p : n × n => fun ω => M ω p.1 p.2)
      fun p => by
        have e : (fun ω => M ω p.1 p.2) =
            fun ω => (((if p.1 = p.2 then c else 0 : ℚ) : ℂ)) - T ω p.1 p.2 := by
          funext ω
          simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [e]
        exact (cost_rat _).bind (k' := 1) fun S' h1 h2 =>
          .op (.sub (sub_single.mp h2) (h1 (mEnt_sub.mp hT p.1 p.2)))
    rwa [Fintype.card_prod] at h
  refine c1.bind fun S₁ s1 g1 => ?_
  have c2 : Computes S₁ (mEnt fun ω => M ω ^ 2 ^ k) (k * (d * d * (2 * d + 1))) := by
    refine Computes.loop (T := fun j => mEnt fun ω => M ω ^ 2 ^ j) k (by simpa using g1)
      fun j _ S₂ _ hj => ?_
    have h := Computes.range (S := S₂) (f := fun p : n × n => fun ω => (M ω ^ 2 ^ (j + 1)) p.1 p.2)
      fun p => by
        have e : (fun ω => (M ω ^ 2 ^ (j + 1)) p.1 p.2) = fun ω =>
            (fun x => (M ω ^ 2 ^ j) p.1 x) ⬝ᵥ (fun x => (M ω ^ 2 ^ j) x p.2) := by
          funext ω; rw [pow_succ, pow_mul, sq, Matrix.mul_apply']
        rw [e]
        exact cost_dot (vEnt_sub.mpr fun x => mEnt_sub.mp hj _ _)
          (vEnt_sub.mpr fun x => mEnt_sub.mp hj _ _)
    rwa [Fintype.card_prod] at h
  refine c2.bind fun S₂ s2 g2 => ?_
  have c3 : Computes S₂ {fun ω => (M ω ^ 2 ^ k).trace} (d * (0 + 1) + 1) :=
    cost_sum Finset.univ fun i _ =>
      Computes.of_subset (sub_single.mpr (mEnt_sub.mp g2 i i)) 0
  refine c3.bind fun S₃ s3 g3 => ?_
  have h := Computes.range (S := S₃) (k := 1)
    (f := fun p : n × n => fun ω => powState c (T ω) (2 ^ k) p.1 p.2) fun p => by
      have e : (fun ω => powState c (T ω) (2 ^ k) p.1 p.2) =
          fun ω => (M ω ^ 2 ^ k) p.1 p.2 / (M ω ^ 2 ^ k).trace := by
        funext ω; simp only [powState, hM, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [e]
      exact .op (.div (s3 (mEnt_sub.mp g2 p.1 p.2)) (sub_single.mp g3) h0)
  rwa [Fintype.card_prod] at h

end cost

end ImpurityComplexity.Power
