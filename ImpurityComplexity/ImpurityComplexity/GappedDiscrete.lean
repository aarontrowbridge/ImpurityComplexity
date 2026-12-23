import ImpurityComplexity.GappedModel
import ImpurityComplexity.CutoffChoice

/-!
# Theorem 4: ground states in gapped discrete baths

`gapped_discrete`: for a discrete impurity model with bath levels `Δ ≤ |ε p| ≤ W`, keeping fewer
than `K = ⌈C ℓ / log ℓ⌉` bath excitations, `ℓ = 4 + log ((1 + v|t| + v/g)/δ)`, gives every
ground-state correlator to error `δ/2`. The kept space has dimension at most `2^m (L+1)^K`, and `C`
depends only on the ratios of `W`, `Λ`, `v` to `Δ`.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix GappedHam ContinuousLinearMap DiscreteModel
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### A constant shift of the energy -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →L[ℂ] E} {a : ℝ}

lemma evol_shift (H : E →L[ℂ] E) (a t : ℝ) :
    evol (H + (a : ℂ) • 1) t = Complex.exp (-(t : ℂ) * Complex.I * a) • evol H t := by
  have h : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I * a) •
      (evol H (-s) * evol (H + (a : ℂ) • 1) s)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I * a))
        (Complex.exp ((s : ℂ) * Complex.I * a) * (Complex.I * a)) s := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).mul_const
        (a : ℂ)).cexp
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => evol H (-s)) (Complex.I • (H * evol H (-s))) s := by
      refine ((hasDerivAt_evol H (-s)).scomp s (hasDerivAt_neg s)).congr_deriv ?_
      rw [neg_one_smul, neg_smul, neg_neg]
    refine (h1.smul (h2.mul (hasDerivAt_evol (H + (a : ℂ) • 1) s))).congr_deriv ?_
    simp only [Pi.mul_apply, add_mul, evol_comm H (-s), smul_mul_assoc, mul_smul_comm, mul_add,
      smul_add, one_mul, neg_smul, mul_assoc, smul_smul, mul_neg]
    module
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [neg_zero, evol_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    mul_one] at hc
  have h3 := congrArg (fun X => Complex.exp (-(t : ℂ) * Complex.I * a) • (evol H t * X)) hc
  simp only [mul_smul_comm, smul_smul, ← mul_assoc, evol_mul_neg, one_mul, mul_one,
    ← Complex.exp_add] at h3
  rw [← h3]; ring_nf; simp

lemma evol_conj_shift (A B : E →L[ℂ] E) (t : ℝ) :
    evol (H + (a : ℂ) • 1) (-t) * A * evol (H + (a : ℂ) • 1) t * B =
      evol H (-t) * A * evol H t * B := by
  rw [evol_shift, evol_shift]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
  have : -(t : ℂ) * Complex.I * a + -((-t : ℝ) : ℂ) * Complex.I * a = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_smul]

lemma star_shift (hH : star H = H) : star (H + (a : ℂ) • 1) = H + (a : ℂ) • 1 := by
  rw [star_add, hH, star_smul, star_one]; simp

lemma form_shift (ψ : E) : (⟪ψ, (H + (a : ℂ) • 1) ψ⟫_ℂ).re = (⟪ψ, H ψ⟫_ℂ).re + a * ‖ψ‖ ^ 2 := by
  have e : (H + (a : ℂ) • 1) ψ = H ψ + (a : ℂ) • ψ := rfl
  have e3 : (((‖ψ‖ : ℂ)) ^ 2).re = ‖ψ‖ ^ 2 := by norm_cast
  rw [e, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re,
    Complex.re_ofReal_mul]
  simp only [Complex.coe_algebraMap]; rw [e3]

lemma GappedHam.IsGround.shift {P₀ : E →L[ℂ] E} {e₀ g : ℝ} (h : IsGround (H + (a : ℂ) • 1) P₀ e₀ g) :
    IsGround H P₀ (e₀ - a) g where
  sa := h.sa
  idem := h.idem
  eig := fun ψ => by
    have h1 : H (P₀ ψ) + (a : ℂ) • P₀ ψ = (e₀ : ℂ) • P₀ ψ := h.eig ψ
    rw [eq_sub_of_add_eq h1, ← sub_smul]; push_cast; rfl
  gap := fun ψ h0 => by
    have := h.gap ψ h0
    rw [form_shift] at this; linarith

lemma GappedHam.IsLowest.shift {l : ℝ} (h : IsLowest (H + (a : ℂ) • 1) l) : IsLowest H (l - a) where
  le := fun ψ => by have := h.le ψ; rw [form_shift] at this; linarith
  attained := by
    obtain ⟨ψ, h1, h2⟩ := h.attained
    rw [form_shift, h1] at h2; exact ⟨ψ, h1, by linarith⟩

lemma GappedHam.IsSpectralBelow.shift {P : E →L[ℂ] E} {θ : ℝ} (h : IsSpectralBelow (H + (a : ℂ) • 1) P θ) :
    IsSpectralBelow H P (θ - a) where
  sa := h.sa
  idem := h.idem
  comm := by
    have := h.comm
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at this
    exact add_right_cancel this
  below := fun ψ h1 h2 => by have := h.below ψ h1 h2; rw [form_shift] at this; linarith
  above := fun ψ h1 => by have := h.above ψ h1; rw [form_shift] at this; linarith

end Shift

/-! ### The truncated space -/

/-- Configurations with fewer than `K` bath excitations. -/
abbrev Kept (m L K : ℕ) := {x : Occ m L // x.2.card < K}

theorem card_kept_le (m L K : ℕ) : Fintype.card (Kept m L K) ≤ 2 ^ m * (L + 1) ^ K := by
  classical
  have h1 : Fintype.card (Kept m L K) =
      Fintype.card (Finset (Fin m)) * (Finset.univ.filter fun S : Finset (Fin L) => S.card < K).card := by
    rw [Fintype.card_subtype, ← Finset.card_univ, ← Finset.card_product]
    congr 1; ext x; simp
  rw [h1, Fintype.card_finset, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ?_
  rcases K with _ | k
  · simp
  · have h2 : (Finset.univ.filter fun S : Finset (Fin L) => S.card < k + 1) =
        (Finset.range (k + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h2]
    refine Finset.card_biUnion_le.trans ?_
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (card_small_subsets_le L k).trans (Nat.pow_le_pow_right (by omega) (by omega))

variable {m L : ℕ}

/-- The embedding of the kept configurations. -/
noncomputable def embed (m L K : ℕ) :
    EuclideanSpace ℂ (Kept m L K) →L[ℂ] EuclideanSpace ℂ (Occ m L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 fun x => if h : x.2.card < K then ψ ⟨x, h⟩ else 0
      map_add' := fun ψ φ => by ext x; by_cases h : x.2.card < K <;> simp [h]
      map_smul' := fun z ψ => by ext x; by_cases h : x.2.card < K <;> simp [h] }

lemma embed_apply (K : ℕ) (ψ : EuclideanSpace ℂ (Kept m L K)) (x : Occ m L) :
    embed m L K ψ x = if h : x.2.card < K then ψ ⟨x, h⟩ else 0 := rfl

lemma adjoint_embed_apply (K : ℕ) (φ : EuclideanSpace ℂ (Occ m L)) (y : Kept m L K) :
    adjoint (embed m L K) φ y = φ y.1 := by
  have h : adjoint (embed m L K) φ = WithLp.toLp 2 fun y : Kept m L K => φ y.1 := by
    refine ext_inner_right ℂ fun ψ => ?_
    rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Occ m L => x.2.card < K)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x : Occ m L => ¬ x.2.card < K), add_zero]
    · rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [embed_apply, dite_eq_left y.2]
    · intro x hx
      rw [embed_apply, dite_eq_right (Finset.mem_filter.mp hx).2, inner_zero_right]
  rw [h]

/-- A matrix restricted to the kept configurations. -/
def keep (K : ℕ) (X : Matrix (Occ m L) (Occ m L) ℂ) : Matrix (Kept m L K) (Kept m L K) ℂ :=
  X.submatrix Subtype.val Subtype.val

namespace DiscreteModel

variable {D : DiscreteModel m L} {Δ W Λ v : ℝ}

/-- The truncated space as a `Truncation`. -/
noncomputable def trunc (h : D.Bounds Δ W Λ v) (K : ℕ) :
    Truncation (cutoff h K) (EuclideanSpace ℂ (Kept m L K)) where
  J := embed m L K
  iso := by
    ext ψ y
    show adjoint (embed m L K) (embed m L K ψ) y = ψ y
    rw [adjoint_embed_apply, embed_apply, dite_eq_left y.2]
  range := by
    ext φ x
    show embed m L K (adjoint (embed m L K) φ) x = φ x - (cutoff h K).P φ x
    rw [embed_apply]
    simp only [cutoff, ofLp_toEuclideanCLM, mulVec_diagonal]
    by_cases hx : x.2.card < K
    · rw [dite_eq_left hx, adjoint_embed_apply]; simp [not_le.mpr hx]
    · rw [dite_eq_right hx]; simp [not_lt.mp hx]

lemma cut_eq (h : D.Bounds Δ W Λ v) (K : ℕ) (X : Matrix (Occ m L) (Occ m L) ℂ) :
    (trunc h K).cut (op X) = op (keep K X) := by
  ext ψ y
  show adjoint (embed m L K) (op X (embed m L K ψ)) y = _
  rw [adjoint_embed_apply, ofLp_toEuclideanCLM, ofLp_toEuclideanCLM, mulVec, mulVec, dotProduct,
    dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Occ m L => x.2.card < K),
    Finset.sum_eq_zero (s := Finset.univ.filter fun x : Occ m L => ¬ x.2.card < K), add_zero,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [embed_apply, dite_eq_left z.2]; rfl
  · intro x hx
    rw [embed_apply, dite_eq_right (Finset.mem_filter.mp hx).2, mul_zero]

lemma keep_Ham (h : D.Bounds Δ W Λ v) (K : ℕ) :
    op (keep K D.Ham) = (trunc h K).HK + (D.eb : ℂ) • 1 := by
  rw [← cut_eq h, gapped_H h]
  ext1 ψ
  have := (trunc h K).JJ ψ
  show adjoint (trunc h K).J ((gapped h).H ((trunc h K).J ψ) + (D.eb : ℂ) • (trunc h K).J ψ) = _
  rw [map_add, map_smul, this]; rfl

end DiscreteModel

/-! ### The theorem -/

/-- The constant in the cutoff. -/
noncomputable def cutoffConst (Δ W Λ v : ℝ) : ℝ :=
  4 * (W / Δ) + 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) + 2 * (|Λ| / Δ)

/-- `ℓ = 4 + log ((1 + v|t| + v/g)/δ)`. -/
noncomputable def ellStar (v t g δ : ℝ) : ℝ := 4 + Real.log ((1 + v * |t| + v / g) / δ)

/-- Ground-state correlator: `Tr(P e^{iHt} A e^{-iHt} B) / Tr P`. -/
noncomputable def corr {n : Type*} [Fintype n] [DecidableEq n] (H A B : Matrix n n ℂ)
    (P : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (t : ℝ) : ℂ :=
  tr (P * (evol (op H) (-t) * op A * evol (op H) t * op B)) / tr P

/-- **Theorem 4 (gapped discrete baths, error bound).** Let `P₀` project onto the ground space of
    the full Hamiltonian, with many-body gap `g`. Let `Ph` be the spectral projection of the
    truncated Hamiltonian for energies below its lowest eigenvalue `l` plus `g/2`. With
    `K = ⌈C ℓ / log ℓ⌉` the truncated correlator has error at most `δ/2`, uniformly in the bath. -/
theorem gapped_discrete {D : DiscreteModel m L} {Δ W Λ v : ℝ} (h : D.Bounds Δ W Λ v)
    {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1) (hχ0 : op D.Himp χ = 0)
    {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)} {e₀ g : ℝ}
    (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0)
    {A B : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) {K : ℕ}
    (hK : K = ⌈cutoffConst Δ W Λ v * (ellStar v t g δ / Real.log (ellStar v t g δ))⌉₊)
    {l : ℝ} (hl : IsLowest (op (keep K D.Ham)) l)
    {Ph : EuclideanSpace ℂ (Kept m L K) →L[ℂ] EuclideanSpace ℂ (Kept m L K)}
    (hP : IsSpectralBelow (op (keep K D.Ham)) Ph (l + g / 2)) :
    ‖corr D.Ham (imp A) (imp B) P₀ t -
      corr (keep K D.Ham) (keep K (imp A)) (keep K (imp B)) Ph t‖ ≤ δ / 2 := by
  set M := DiscreteModel.gapped h with hM
  set Q := DiscreteModel.cutoff h K with hQ
  set T := DiscreteModel.trunc h K with hT
  have hΔ := h.Δ_pos
  have hW : 0 < W := hΔ.trans_le h.Δ_le
  have hv := h.v_pos
  -- impurity operators
  have himp : ∀ {X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ}, ‖X‖ ≤ 1 →
      ‖op (imp X : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := by
    intro X hX; exact (norm_op_imp_le X).trans hX
  have hcomN : ∀ X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ,
      Commute M.N (op (imp X)) := by
    intro X
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, DiscreteModel.num, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  have hBP : Commute (op (imp B)) Q.P := by
    have e : (diagonal fun x : Occ m L => ((if K ≤ x.2.card then 1 else 0 : ℝ) : ℂ)) =
        (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ
          diagonal fun S => ((if K ≤ S.card then 1 else 0 : ℝ) : ℂ) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
    show op _ * op _ = op _ * op _
    rw [← map_mul, ← map_mul, e, imp, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  -- remove the constant
  rw [DiscreteModel.gapped_H h] at hG
  have hG' := hG.shift
  have hl' : IsLowest T.HK (l - D.eb) := by
    rw [DiscreteModel.keep_Ham h] at hl; exact hl.shift
  have hP' : IsSpectralBelow T.HK Ph (l - D.eb + g / 2) := by
    rw [DiscreteModel.keep_Ham h] at hP
    have := hP.shift
    rwa [show l + g / 2 - D.eb = l - D.eb + g / 2 by ring] at this
  -- the ground energy is not positive
  have he : e₀ - D.eb ≤ 0 := by
    obtain ⟨φ, h1, h2⟩ := DiscreteModel.exists_vacuum h hχ hχ0
    have := hG'.energy_ge M.H_sa hg.le φ
    rw [h1, h2] at this; linarith
  -- the cutoff
  set ℓ := ellStar v t g δ with hℓ
  set X := 1 + v * |t| + v / g with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ v * |t| := by positivity
    have : 0 ≤ v / g := by positivity
    linarith
  have hℓ4 : 4 ≤ ℓ := by
    have : 0 ≤ Real.log (X / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
    rw [hℓ, ellStar]; linarith
  set C := cutoffConst Δ W Λ v with hC
  have hKC : C * (ℓ / Real.log ℓ) ≤ Q.K := by
    show _ ≤ ((K : ℕ) : ℝ)
    rw [hK]; exact Nat.le_ceil _
  have hr := one_le_div_log hℓ4
  have p1 : 0 < W / Δ := by positivity
  have p2 : 0 < Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by positivity
  have p3 : 0 ≤ |Λ| / Δ := by positivity
  have hCdef : C = 4 * (W / Δ) + 2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ)) + 2 * (|Λ| / Δ) := by
    rw [hC, cutoffConst]; ring
  have hC0 : 0 < C := by linarith
  have hKC' : C ≤ Q.K := by nlinarith
  have hexp : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
  have hK1 : 2 * Λ / Δ ≤ Q.K := by
    have : Λ / Δ ≤ |Λ| / Δ := by gcongr; exact le_abs_self _
    rw [mul_div_assoc]; linarith
  have hK2 : 2 * v * W / Δ ^ 2 ≤ Q.K := by
    have e : 2 * v * W / Δ ^ 2 = 2 * ((v / Δ) * (W / Δ)) := by field_simp
    have : (v / Δ) * (W / Δ) ≤ Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hexp
    rw [e]; linarith
  set τ := Real.exp (-(Δ * Q.K / (2 * W) *
    Real.log (Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * v * W)))) with hτ
  have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
  have hτle : τ ≤ Real.exp (-4) * (δ / X) := by
    have h1 := cutoff_choice (a := 2 * (W / Δ)) (c := 2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ)))
      (C := C) (l := ℓ) (K := Q.K) (by positivity) (by positivity) (by linarith) (by linarith)
      hℓ4 hKC
    have e1 : Q.K / (2 * (W / Δ)) = Δ * Q.K / (2 * W) := by field_simp
    have e2 : Q.K / (2 * (Real.exp 1 ^ 2 * (v / Δ) * (W / Δ))) =
        Δ ^ 2 * Q.K / (2 * Real.exp 1 ^ 2 * v * W) := by field_simp
    rw [e1, e2] at h1
    have e3 : Real.exp (-4) * (δ / X) = Real.exp (-ℓ) := by
      rw [hℓ, ellStar, neg_add, Real.exp_add, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
    rw [e3, hτ]
    exact Real.exp_le_exp.mpr (neg_le_neg h1)
  have hτX : 16 * (τ * X) ≤ δ := by
    have h16 : 16 * Real.exp (-4) ≤ 1 := by
      have : (16 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := by gcongr
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact this
    have h1 : τ * X ≤ Real.exp (-4) * δ := by
      have := mul_le_mul_of_nonneg_right hτle (show 0 ≤ X by linarith)
      have e : Real.exp (-4) * (δ / X) * X = Real.exp (-4) * δ := by
        have : X ≠ 0 := by linarith
        field_simp
      linarith
    nlinarith
  -- tails of the evolved ground states
  have htail : ∀ {Y : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)}, ‖Y‖ ≤ 1 →
      Commute M.N Y → ∀ s ψ, ‖Q.P (M.U s (Y (P₀ ψ)))‖ ≤ τ * ‖P₀ ψ‖ := by
    intro Y hY hYN s ψ
    rcases eq_or_ne (P₀ ψ) 0 with hz | hz
    · rw [hz]; simp
    have hn : 0 < ‖P₀ ψ‖ := norm_pos_iff.mpr hz
    have hn' : (‖P₀ ψ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set Φ := (‖P₀ ψ‖⁻¹ : ℂ) • P₀ ψ with hΦ
    have h1 : ‖Φ‖ = 1 := by rw [hΦ, norm_smul]; simp [hn.ne']
    have h2 : M.H Φ = ((e₀ - D.eb : ℝ) : ℂ) • Φ := by
      rw [hΦ, map_smul, hG'.eig, smul_comm]
    have h3 := ground_tail Q hv hY hYN h1 h2 he hK1 hK2 s
    have h4 : P₀ ψ = (‖P₀ ψ‖ : ℂ) • Φ := by rw [hΦ, smul_smul, mul_inv_cancel₀ hn', one_smul]
    rw [h4, map_smul, map_smul, map_smul, norm_smul, norm_smul, h1, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hvg : v * τ ≤ g / 8 ∧ τ ≤ 1 / 2 := by
    have h1 : τ * (v / g) ≤ τ * X := by
      have : 0 ≤ v * |t| := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hτ0
      linarith
    have h2 : τ * 1 ≤ τ * X := mul_le_mul_of_nonneg_left hX1 hτ0
    have e : v * τ = τ * (v / g) * g := by field_simp
    constructor
    · rw [e]; nlinarith
    · linarith
  have hmain := Truncation.correlator_compare (T := T) (M := M) hG' hg h0 (himp hA) (himp hB) hBP hτ0
    (fun s ψ => htail (Y := 1) ContinuousLinearMap.norm_id_le (Commute.one_right _) s ψ)
    (fun s ψ => htail (himp hB) (hcomN B) s ψ) hvg.2 hvg.1 hl' hP' t
  have e1 : corr D.Ham (imp A) (imp B) P₀ t =
      tr (P₀ * (M.U (-t) * op (imp A) * M.U t * op (imp B))) / tr P₀ := by
    rw [corr, DiscreteModel.gapped_H h, evol_conj_shift]; rfl
  have e2 : corr (keep K D.Ham) (keep K (imp A)) (keep K (imp B)) Ph t =
      tr (Ph * (evol T.HK (-t) * T.cut (op (imp A)) * evol T.HK t * T.cut (op (imp B)))) / tr Ph := by
    rw [corr, DiscreteModel.keep_Ham h, evol_conj_shift, DiscreteModel.cut_eq, DiscreteModel.cut_eq]
  rw [e1, e2]
  refine hmain.trans ?_
  show 2 * τ * (2 + v * |t| + 2 * v / g) ≤ δ / 2
  have h1 : 2 + v * |t| + 2 * v / g ≤ 2 * X := by
    have : 0 ≤ v * |t| := by positivity
    rw [hX, mul_div_assoc]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hτ0]

/-- The quantities that `gapped_discrete` takes as given always exist: the truncated Hamiltonian has
    a lowest eigenvalue and a low-energy projection, and the ground space has a positive gap. -/
theorem gapped_discrete_data {D : DiscreteModel m L} {Δ W Λ v : ℝ} (h : D.Bounds Δ W Λ v) {K : ℕ}
    (hK : 0 < K) (g : ℝ) :
    (∃ l Ph, IsLowest (op (keep K D.Ham)) l ∧ IsSpectralBelow (op (keep K D.Ham)) Ph (l + g / 2)) ∧
      ∃ P₀ e₀ g, IsGround (op D.Ham) P₀ e₀ g ∧ 0 < g ∧ P₀ ≠ 0 := by
  have hs : star (op D.Ham) = op D.Ham := by
    rw [DiscreteModel.gapped_H h]; exact star_shift (gapped h).H_sa
  have hs' : star (op (keep K D.Ham)) = op (keep K D.Ham) := by
    rw [← cut_eq h]; exact (trunc h K).cut_sa hs
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK⟩⟩
  obtain ⟨l, hl⟩ := exists_isLowest hs'
  obtain ⟨Ph, hP⟩ := exists_isSpectralBelow hs' (l + g / 2)
  exact ⟨⟨l, Ph, hl, hP⟩, exists_isGround hs⟩

end ImpurityComplexity
