import ImpurityComplexity.GroundCluster
import ImpurityComplexity.StaticMatrix

/-!
# The bath quanta of a cluster lie in few orbitals

`orbital_weight`: Lemma `lem:orbitals` for approximate eigenvectors. If `‖(H - λ) ψ‖ ≤ r ‖ψ‖` and no
energy of `H` lies below `λ - κ`, `κ < Δ`, the quanta of `ψ` lie in the orbitals `conj (f c) ξ^j` up
to an error that is linear in `r`. The coefficients that approximate the resolvent are arbitrary, so
the lemma also covers excited states up to `Δ` above the ground energy.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix hiding ext
open Finset hiding sum_apply
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker ComplexOrder

section abstract
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F]

/-- An operator with energies at least `c > 0` has an inverse of norm at most `1/c`. -/
lemma exists_solve {T : F →L[ℂ] F} {c : ℝ} (hc : 0 < c)
    (hT : ∀ φ, c * ‖φ‖ ^ 2 ≤ (⟪φ, T φ⟫_ℂ).re) (y : F) : ∃ z, T z = y ∧ ‖z‖ ≤ c⁻¹ * ‖y‖ := by
  have h1 : ∀ z, c * ‖z‖ ≤ ‖T z‖ := fun z => by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · have h2 := (hT z).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm z (T z)))
      refine le_of_mul_le_mul_right ?_ h
      nlinarith
  have hinj : Function.Injective (T : F →ₗ[ℂ] F) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h2 := h1 z
    rw [show T z = 0 from hz, norm_zero] at h2
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h2 hc)
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) y
  refine ⟨z, hz, ?_⟩
  have h2 := h1 z
  rw [show T z = y from hz] at h2
  rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]

/-- `orbital_approx` for any coefficients `a` of the resolvent, a lower bound `lam - κ` of the
    energies, and an inhomogeneity `y`. -/
lemma orbital_approx_gen {H : F →L[ℂ] F} (hH : star H = H) {L n n₀ : ℕ} {e : Fin L → ℝ}
    {Δ E lam κ η : ℝ} (hκΔ : κ < Δ) (he : ∀ p, Δ ≤ e p) (he' : ∀ p, e p ≤ E)
    (hlow : ∀ φ, (lam - κ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re) {a : Fin (n₀ + 1) → ℝ → ℂ}
    {C : Fin (n₀ + 1) → ℝ} (hC0 : ∀ j, 0 ≤ C j) (hC : ∀ j x, -κ ≤ x → ‖a j x‖ ≤ C j) (hη0 : 0 ≤ η)
    (ha : ∀ x ω : ℝ, -κ ≤ x → Δ ≤ ω → ω ≤ E →
      ‖(1 : ℂ) / ((ω + x : ℝ) : ℂ) - ∑ j, a j x * poleFun E ω ^ (j : ℕ)‖ ≤ η)
    (g : Fin n → Fin L → ℂ) {x : Fin n → F} (hx : ∀ c, ‖x c‖ ≤ 1) {B y : Fin L → F}
    (hB : ∀ p, H (B p) - (lam : ℂ) • B p + (e p : ℂ) • B p = -∑ c, g c p • x c + y p) :
    ∃ φ : Fin n → Fin (n₀ + 1) → F, (∀ c j, ‖φ c j‖ ≤ C j) ∧
      √(∑ p, ‖B p - ∑ c, ∑ j : Fin (n₀ + 1),
          (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j‖ ^ 2) ≤
        (∑ c, √(∑ p, ‖g c p‖ ^ 2)) * η + (Δ - κ)⁻¹ * √(∑ p, ‖y p‖ ^ 2) := by
  have hdk : 0 < Δ - κ := by linarith
  -- the part driven by `y`
  have hz : ∀ p, ∃ z, (H + ((e p - lam : ℝ) : ℂ) • 1) z = y p ∧ ‖z‖ ≤ (Δ - κ)⁻¹ * ‖y p‖ :=
    fun p => exists_solve hdk (fun φ => by
      rw [form_shift]
      nlinarith [hlow φ, he p, sq_nonneg ‖φ‖]) (y p)
  choose z hz1 hz2 using hz
  obtain ⟨b, l, hb⟩ := GappedHam.exists_eigenbasis hH
  have hl : ∀ i, -κ ≤ l i - lam := fun i => by
    have := hlow (b i)
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at this
    simp at this; linarith
  let φ : Fin n → Fin (n₀ + 1) → F := fun c j => -∑ i, (a j (l i - lam) * ⟪b i, x c⟫_ℂ) • b i
  have hφ : ∀ c j i, ⟪b i, φ c j⟫_ℂ = -(a j (l i - lam) * ⟪b i, x c⟫_ℂ) := fun c j i => by
    simp only [φ, inner_neg_right, b.orthonormal.inner_right_fintype]
  have hn : ∀ y : F, ‖y‖ ^ 2 = ∑ i, ‖⟪b i, y⟫_ℂ‖ ^ 2 := GappedHam.norm_sq_eq b
  refine ⟨φ, fun c j => ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (hC0 j)
    calc ‖φ c j‖ ^ 2 = ∑ i, ‖a j (l i - lam)‖ ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 := by
          rw [hn]; exact Finset.sum_congr rfl fun i _ => by rw [hφ, norm_neg, norm_mul, mul_pow]
      _ ≤ ∑ i, C j ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hC j _ (hl i)) 2) (sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← hn]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx c))
  -- the error in the eigenbasis
  let r : Fin L → Fin (Module.finrank ℂ F) → ℂ := fun p i =>
    1 / ((e p + (l i - lam) : ℝ) : ℂ) - ∑ j, a j (l i - lam) * poleFun E (e p) ^ (j : ℕ)
  have hr : ∀ p i, ‖r p i‖ ≤ η := fun p i => ha _ _ (hl i) (he p) (he' p)
  have hB' : ∀ p, H (B p - z p) - (lam : ℂ) • (B p - z p) + (e p : ℂ) • (B p - z p) =
      -∑ c, g c p • x c := fun p => by
    have h1 : H (z p) + ((e p - lam : ℝ) : ℂ) • z p = y p := hz1 p
    have h2 : H (B p - z p) - (lam : ℂ) • (B p - z p) + (e p : ℂ) • (B p - z p) =
        (H (B p) - (lam : ℂ) • B p + (e p : ℂ) • B p) -
          (H (z p) + ((e p - lam : ℝ) : ℂ) • z p) := by
      rw [map_sub]; push_cast; module
    rw [h2, hB, h1]; abel
  have hc : ∀ p i, ⟪b i, (B p - z p) -
      ∑ c, ∑ j : Fin (n₀ + 1), (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j⟫_ℂ =
      ∑ c, -(g c p * r p i * ⟪b i, x c⟫_ℂ) := by
    intro p i
    have h3 := congrArg (fun y => ⟪b i, y⟫_ℂ) (hB' p)
    simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right, inner_sum,
      GappedHam.coord_H b hH hb] at h3
    have h4 : ((e p + (l i - lam) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < e p + (l i - lam) := by linarith [he p, hl i]
      exact_mod_cast this.ne'
    have h5 : ⟪b i, B p - z p⟫_ℂ = -(∑ c, g c p * ⟪b i, x c⟫_ℂ) *
        (1 / ((e p + (l i - lam) : ℝ) : ℂ)) := by
      rw [inner_sub_right, ← h3, mul_one_div, eq_div_iff h4]; push_cast; ring
    rw [inner_sub_right, h5, inner_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h6 : ⟪b i, ∑ j : Fin (n₀ + 1), (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j⟫_ℂ =
        -(g c p * (∑ j, a j (l i - lam) * poleFun E (e p) ^ (j : ℕ)) * ⟪b i, x c⟫_ℂ) := by
      rw [inner_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, hφ]; ring
    rw [h6]
    ring
  have e1 : ∀ T : Fin L → Fin (Module.finrank ℂ F) → ℂ,
      ∑ p, ∑ i, ‖T p i‖ ^ 2 = ∑ q : Fin L × Fin (Module.finrank ℂ F), ‖T q.1 q.2‖ ^ 2 := fun T =>
    (Fintype.sum_prod_type fun q : Fin L × Fin (Module.finrank ℂ F) => ‖T q.1 q.2‖ ^ 2).symm
  have main : √(∑ p, ‖(B p - z p) - ∑ c, ∑ j : Fin (n₀ + 1),
      (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j‖ ^ 2) ≤ (∑ c, √(∑ p, ‖g c p‖ ^ 2)) * η := by
    simp only [hn, hc]
    rw [e1 fun p i => ∑ c, -(g c p * r p i * ⟪b i, x c⟫_ℂ), Finset.sum_mul]
    refine (l2_sum_le univ fun c (q : Fin L × Fin (Module.finrank ℂ F)) =>
      -(g c q.1 * r q.1 q.2 * ⟪b q.2, x c⟫_ℂ)).trans (Finset.sum_le_sum fun c _ => ?_)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    calc _ ≤ ∑ i, ‖g c p‖ ^ 2 * η ^ 2 * ‖⟪b i, x c⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_neg, norm_mul, norm_mul, mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hr p i) 2) (sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← hn]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hx c))
  have hzs : √(∑ p, ‖z p‖ ^ 2) ≤ (Δ - κ)⁻¹ * √(∑ p, ‖y p‖ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz2 p) 2
  refine le_trans (le_of_eq ?_) ((l2_add_le (fun p => (B p - z p) - ∑ c, ∑ j : Fin (n₀ + 1),
    (g c p * poleFun E (e p) ^ (j : ℕ)) • φ c j) z).trans (add_le_add main hzs))
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2; abel

end abstract

namespace Quench

open ModeWords hiding sg
open Exchange DiscreteModel GappedHam

variable {m L M n₀ : ℕ} {D : DiscreteModel m L} {Δ E Λ v : ℝ}
  {U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} {Φ : Matrix (Finset (Fin L)) (Finset (Fin M)) ℂ}

/-- `pull_through` for any vector. -/
lemma pull_through_gen {i : Type*} [Fintype i] [DecidableEq i] {n : ℕ} {P : Matrix i i ℂ}
    (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (s : QStep P n) (hP : Par P) (hs : s.on = true)
    (ψ : EuclideanSpace ℂ (St i L)) (lam : ℝ) (p : Fin L) :
    op (HS e f s) (op (ef P p) ψ) - (lam : ℂ) • op (ef P p) ψ + (e p : ℂ) • op (ef P p) ψ =
      -∑ c, conj (f c p) • op (ext (Fin L) (s.O c)) ψ +
        op (ef P p) (op (HS e f s) ψ - (lam : ℂ) • ψ) := by
  have h := congrArg (fun X => op X ψ) (ef_HS e f s hP hs p)
  simp only [op_mul_apply, op_add_apply, op_sum_apply, op_smul_apply, op_one_apply] at h
  rw [map_sub, map_smul, h]
  abel

/-- The bath quanta of a state of bounded energy. -/
lemma quanta_le (h : D.Bounds Δ E Λ v) {φ : EuclideanSpace ℂ (Occ m L)} {b : ℝ}
    (hφ : (⟪φ, op (HQ D) φ⟫_ℂ).re ≤ b * ‖φ‖ ^ 2) :
    ∑ p, ‖op (ef (parity (Fin m)) p) φ‖ ^ 2 ≤ (b + v) / Δ * ‖φ‖ ^ 2 := by
  have h1 : ∑ p, ‖op (ef (parity (Fin m)) p) φ‖ ^ 2 = (⟪φ, (gapped h).N φ⟫_ℂ).re := by
    show _ = (⟪φ, op (num m L) φ⟫_ℂ).re
    rw [num_diag, form_diag]
    simp only [norm_ef_sq (par_parity m)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 := (gapped h).gap φ
  have h3 := (gapped h).imp_nonneg φ
  have h4 := (abs_le.mp ((gapped h).abs_coupling_le φ)).1
  have h5 : (⟪φ, op (HQ D) φ⟫_ℂ).re = (⟪φ, (gapped h).Hi φ⟫_ℂ).re + (⟪φ, (gapped h).Hb φ⟫_ℂ).re +
      (⟪φ, ((gapped h).V + star (gapped h).V) φ⟫_ℂ).re := by
    rw [op_HQ h, ← Complex.add_re, ← Complex.add_re, ← inner_add_right, ← inner_add_right]; rfl
  have hΔ : 0 < Δ := h.Δ_pos
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ hΔ]
  change Δ * _ ≤ _ at h2
  change -(v * _) ≤ _ at h4
  linarith

/-- If `p ↦ b_p ψ` is `∑ c j, orb c j ⊗ φ c j` up to `θ` with `‖φ c j‖ ≤ C`, and the orbitals
    `corb D E U` contain those of the channels up to `ζ`, then `ψ` lies in the range of `orbJ Φ` up
    to `θ + Nch ζ C`. -/
theorem weight_of_orbitals (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ)
    {ζ θ C : ℝ} (hζ0 : 0 ≤ ζ)
    (hC0 : 0 ≤ C) (hθ0 : 0 ≤ θ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ)
    {ψ : EuclideanSpace ℂ (Occ m L)}
    {φ : Fin (m + m) → Fin (n₀ + 1) → EuclideanSpace ℂ (Occ m L)} (hφ : ∀ c j, ‖φ c j‖ ≤ C)
    (hψ : √(∑ p, ‖op (ef (parity (Fin m)) p) ψ - ∑ c, ∑ j : Fin (n₀ + 1),
      orb (fun p => |D.ε p|) (amp1 D) E c j p • φ c j‖ ^ 2) ≤ θ) :
    ‖ψ - op (orbJ Φ * (orbJ Φ)ᴴ) ψ‖ ≤ θ + Nch m n₀ * ζ * C := by
  obtain ⟨Φ', h2, u, I, 𝒰, hu, h3, h4, h5, h6⟩ := exists_orbIso_rotation hU
  obtain rfl := hΦ.unique h2
  let S := Submodule.span ℂ (Set.range (corb D E U))
  have hS : ∀ k ∉ I, u k ∈ Sᗮ := fun k hk => by
    rw [Submodule.mem_orthogonal']
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h3 k hk a
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hζ' : ∀ c (j : Fin (n₀ + 1)), ‖orb (fun p => |D.ε p|) (amp1 D) E c j -
      S.starProjection (orb (fun p => |D.ε p|) (amp1 D) E c j)‖ ≤ ζ := by
    intro c j
    set o := orbV D E n₀ (finProdFinEquiv (c, j))
    have hy : ∑ a, ⟪corb D E U a, o⟫_ℂ • corb D E U a ∈ S :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [orb_eq, S.starProjection_minimal]
    refine le_trans ?_ (hζ (finProdFinEquiv (c, j)))
    change _ ≤ ‖o - ((⟨_, hy⟩ : S) : EuclideanSpace ℂ (Fin L))‖
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ _
  have hu' : Orthonormal ℂ fun k : {k // k ∉ I} => u k :=
    hu.comp (fun k : {k // k ∉ I} => k.1) Subtype.val_injective
  have k1 := outside_le hu' (fun p => op (ef (parity (Fin m)) p) ψ)
    (fun a : Fin (m + m) × Fin (n₀ + 1) => orb (fun p => |D.ε p|) (amp1 D) E a.1 a.2)
    (fun a => φ a.1 a.2) (θ := θ) (ζ := fun _ => ζ)
    (by simpa only [Fintype.sum_prod_type] using hψ) (fun _ => hζ0)
    fun a => sum_inner_orthogonal_le hu' S (fun k => hS k.1 k.2) _ (hζ' _ _)
  have k2 : ∑ a : Fin (m + m) × Fin (n₀ + 1), ζ * ‖φ a.1 a.2‖ ≤ Nch m n₀ * ζ * C := by
    calc _ ≤ ∑ _a : Fin (m + m) × Fin (n₀ + 1), ζ * C :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hφ _ _) hζ0
      _ = _ := by simp [Nch]; ring
  have k3 : ∀ k, op (orbMode (parity (Fin m)) (u k)) ψ =
      ∑ p, conj (u k p) • op (ef (parity (Fin m)) p) ψ := fun k => by
    simp only [orbMode, op_sum_apply, op_smul_apply]
  have hV : (onBath (Finset (Fin m)) 𝒰) * (onBath _ 𝒰)ᴴ = 1 := by
    rw [onBath, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h4, Matrix.one_mul,
      one_kronecker_one]
  have hV' := mul_eq_one_comm.mp hV
  have k4 : ∀ k, ‖op (orbMode (parity (Fin m)) (u k)) ψ‖ ^ 2 =
      ‖op (ef (parity (Fin m)) k) (op (onBath _ 𝒰)ᴴ ψ)‖ ^ 2 := by
    intro k
    have h3 : ‖op (onBath _ 𝒰)ᴴ (op (orbMode (parity (Fin m)) (u k)) ψ)‖ =
        ‖op (orbMode (parity (Fin m)) (u k)) ψ‖ :=
      norm_op_unitary (by rw [conjTranspose_conjTranspose]; exact hV) _
    rw [← h3, ← op_mul_apply, ← op_mul_apply, ← onBath_ef h5, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hV', Matrix.one_mul]
  have k5 : ∑ x : Occ m L, ((x.2 \ I).card : ℝ) * ‖op (onBath _ 𝒰)ᴴ ψ x‖ ^ 2 =
      ∑ k : {k // k ∉ I}, ‖op (orbMode (parity (Fin m)) (u k)) ψ‖ ^ 2 := by
    have h4 : ∀ x : Occ m L,
        ((x.2 \ I).card : ℝ) = ∑ k : {k // k ∉ I}, if k.1 ∈ x.2 then 1 else 0 := by
      intro x
      rw [← Finset.sum_subtype (univ.filter (· ∉ I)) (by simp)
        fun k => if k ∈ x.2 then (1 : ℝ) else 0, Finset.sum_boole]
      congr 2; ext k; simp [and_comm]
    simp only [k4, norm_ef_sq (par_parity m)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [h4, Finset.sum_mul]
  have k6 : 0 ≤ θ + Nch m n₀ * ζ * C := by positivity
  refine le_of_sq_le_sq ?_ k6
  rw [orbJ_proj, h6, norm_sub_rotated h4]
  refine (weight_outside_le I _).trans ?_
  rw [k5]
  simp only [k3]
  exact (Real.sqrt_le_left k6).mp (k1.trans (add_le_add_right k2 _))

/-- **Approximate eigenvectors live on the ancilla modes.** Let `‖(H - lam) ψ‖ ≤ r ‖ψ‖`, let the
    energy of `(H - lam) ψ` be at most `b`, and let no energy lie below `lam - κ`, `κ < Δ`. For
    coefficients `a`, bounded by `C`, of polynomials in `ξ` that approximate `1/(ω + x)` for
    `x ≥ -κ` up to `η`, the vector `ψ` lies in the range of `orbJ Φ` up to
    `2 v η + √((b + v)/Δ) r / (Δ - κ) + Nch ζ C`. -/
theorem orbital_weight (hh : HasPar (parity (Fin m)) D.Himp false) (h : D.Bounds Δ E Λ v)
    (hU : Orthonormal ℂ (corb D E U)) (hΦ : OrbIso (corb D E U) Φ) {ζ lam κ η b r C : ℝ}
    (hκΔ : κ < Δ) (hlow : ∀ φ, (lam - κ) * ‖φ‖ ^ 2 ≤ (⟪φ, op (HQ D) φ⟫_ℂ).re)
    {a : Fin (n₀ + 1) → ℝ → ℂ} (hC0 : 0 ≤ C) (hC : ∀ j x, -κ ≤ x → ‖a j x‖ ≤ C) (hη0 : 0 ≤ η)
    (ha : ∀ x ω : ℝ, -κ ≤ x → Δ ≤ ω → ω ≤ E →
      ‖(1 : ℂ) / ((ω + x : ℝ) : ℂ) - ∑ j, a j x * poleFun E ω ^ (j : ℕ)‖ ≤ η)
    (hζ0 : 0 ≤ ζ)
    (hζ : ∀ c, ‖orbV D E n₀ c - ∑ a, ⟪corb D E U a, orbV D E n₀ c⟫_ℂ • corb D E U a‖ ≤ ζ)
    (hr0 : 0 ≤ r) {ψ : EuclideanSpace ℂ (Occ m L)}
    (hr : ‖op (HQ D) ψ - (lam : ℂ) • ψ‖ ≤ r * ‖ψ‖)
    (hb : (⟪op (HQ D) ψ - (lam : ℂ) • ψ, op (HQ D) (op (HQ D) ψ - (lam : ℂ) • ψ)⟫_ℂ).re ≤
      b * ‖op (HQ D) ψ - (lam : ℂ) • ψ‖ ^ 2) :
    ‖ψ - op (orbJ Φ * (orbJ Φ)ᴴ) ψ‖ ≤
      ((∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2)) * η + (Δ - κ)⁻¹ * √((b + v) / Δ) * r +
        Nch m n₀ * ζ * C) * ‖ψ‖ := by
  rcases eq_or_ne ψ 0 with rfl | h0
  · simp
  have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
  have hdk : 0 < Δ - κ := by linarith
  set c₁ : ℂ := ((‖ψ‖⁻¹ : ℝ) : ℂ) with hc₁
  have ha1 : ‖c₁‖ = ‖ψ‖⁻¹ := by rw [hc₁, Complex.norm_real, norm_inv, norm_norm]
  set χ := c₁ • ψ with hχ
  have hχ1 : ‖χ‖ ≤ 1 := by rw [hχ, norm_smul, ha1, inv_mul_cancel₀ hn.ne']
  set y := op (HQ D) ψ - (lam : ℂ) • ψ with hy
  have hyχ : op (HQ D) χ - (lam : ℂ) • χ = c₁ • y := by
    rw [hχ, map_smul, hy, smul_sub, smul_comm]
  let s := mstep D.Himp hh 0 le_rfl 1 false (by simp [HasPar, Exchange.sg])
  have hs : HS (fun p => |D.ε p|) (amp1 D) s = HQ D := HS_eq s rfl rfl rfl
  have hH : star (op (HQ D)) = op (HQ D) := by rw [op_star, (HQ_herm h).eq]
  obtain ⟨φ, h1, h2⟩ := orbital_approx_gen (n₀ := n₀) hH hκΔ h.gap h.band hlow (fun _ => hC0) hC hη0
    ha (fun c p => conj (amp1 D c p)) (x := fun c => op (ext (Fin L) (s.O c)) χ)
    (fun c => (norm_op_ext_le s c χ).trans hχ1)
    (B := fun p => op (ef (parity (Fin m)) p) χ)
    (y := fun p => op (ef (parity (Fin m)) p) (c₁ • y)) (fun p => by
      have := pull_through_gen (fun p => |D.ε p|) (amp1 D) s (par_parity m) rfl χ lam p
      rw [hs, hyχ] at this
      exact this)
  simp only [Complex.norm_conj] at h2
  have h3 : √(∑ p, ‖op (ef (parity (Fin m)) p) (c₁ • y)‖ ^ 2) ≤ √((b + v) / Δ) * r := by
    have h4 : ∑ p, ‖op (ef (parity (Fin m)) p) (c₁ • y)‖ ^ 2 =
        ‖ψ‖⁻¹ ^ 2 * ∑ p, ‖op (ef (parity (Fin m)) p) y‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, norm_smul, ha1, mul_pow]
    have h5 := quanta_le h hb
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h6 : √(∑ p, ‖op (ef (parity (Fin m)) p) y‖ ^ 2) ≤ √((b + v) / Δ) * ‖y‖ := by
      refine (Real.sqrt_le_sqrt h5).trans (le_of_eq ?_)
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc _ ≤ ‖ψ‖⁻¹ * (√((b + v) / Δ) * (r * ‖ψ‖)) := by gcongr; exact h6.trans (by gcongr)
      _ = _ := by field_simp
  have h4 := weight_of_orbitals hU hΦ hζ0 hC0
    (θ := (∑ c, √(∑ p, ‖amp1 D c p‖ ^ 2)) * η + (Δ - κ)⁻¹ * √((b + v) / Δ) * r)
    (by have := hdk.le; positivity) hζ (ψ := χ) h1
    (h2.trans (by
      have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hdk.le)
      rw [mul_assoc]; linarith))
  rw [hχ, map_smul, ← smul_sub, norm_smul, ha1, inv_mul_le_iff₀ hn] at h4
  rwa [mul_comm]

/-- `orbital_weight` for the part with fewer than `K` quanta. -/
theorem orbital_weight_keep (hΦ : OrbIso (corb D E U) Φ) {ψ : EuclideanSpace ℂ (Occ m L)} {θ : ℝ}
    (hψ : ‖ψ - op (orbJ Φ * (orbJ Φ)ᴴ) ψ‖ ≤ θ * ‖ψ‖) (K : ℕ) :
    ‖ContinuousLinearMap.adjoint (embed m L K) ψ - op (orbK K Φ * (orbK K Φ)ᴴ)
      (ContinuousLinearMap.adjoint (embed m L K) ψ)‖ ≤ θ * ‖ψ‖ := by
  rw [orbK_proj hΦ, ← map_sub]
  exact (norm_adjoint_embed_le K _).trans hψ

end Quench

end ImpurityComplexity
