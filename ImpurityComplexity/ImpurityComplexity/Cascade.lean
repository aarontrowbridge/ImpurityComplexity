import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The cascade of damped modes and the single-jump realization of rational spectra

Equation `eq:cascade` and Proposition `prop:lyapunov` (Physical pseudomodes) of the paper. From
points `p_1, …, p_n` in the open lower half plane one builds an upper triangular matrix `𝒜` with
`i (𝒜 - 𝒜ᴴ) = νᴴ ν` for a single row `ν`. Its transfer functions `ν (ω - 𝒜)⁻¹ y` are exactly the
rational functions `q / ∏ (ω - p_j)`, `deg q < n`. Hence every strictly proper rational function
with poles in the open lower half plane is the transfer function of damped modes with a single
jump operator. No minimal realization and no Lyapunov equation is needed.
-/

namespace ImpurityComplexity

open Matrix Polynomial Finset
open Complex (I)
open scoped ComplexConjugate

/-- The row `ν_j = √(-2 Im p_j)`. -/
noncomputable def cascadeRow {n : ℕ} (p : Fin n → ℂ) (j : Fin n) : ℂ :=
  ((Real.sqrt (-2 * (p j).im) : ℝ) : ℂ)

/-- The cascade `𝒜_jj = p_j`, `𝒜_jk = -i ν_j ν_k` for `j < k`, and `0` below the diagonal. -/
noncomputable def cascade {n : ℕ} (p : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => if j = k then p j else
    if j < k then -I * cascadeRow p j * cascadeRow p k else 0

section
variable {n : ℕ}

lemma cascadeRow_conj (p : Fin n → ℂ) (j : Fin n) : conj (cascadeRow p j) = cascadeRow p j :=
  Complex.conj_ofReal _

lemma star_cascadeRow (p : Fin n → ℂ) : star (cascadeRow p) = cascadeRow p :=
  funext fun j => cascadeRow_conj p j

lemma cascadeRow_ne_zero {p : Fin n → ℂ} {j : Fin n} (h : (p j).im < 0) :
    cascadeRow p j ≠ 0 := by
  have : 0 < Real.sqrt (-2 * (p j).im) := Real.sqrt_pos.2 (by linarith)
  exact Complex.ofReal_ne_zero.2 this.ne'

lemma cascadeRow_mul_self {p : Fin n → ℂ} {j : Fin n} (h : (p j).im < 0) :
    cascadeRow p j * cascadeRow p j = I * (p j - conj (p j)) := by
  rw [cascadeRow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.sub_conj]
  push_cast
  linear_combination (-2 * ((p j).im : ℂ)) * Complex.I_mul_I

/-- **The cascade has a single jump operator**: `i (𝒜 - 𝒜ᴴ) = νᴴ ν`. -/
theorem cascade_rank_one {p : Fin n → ℂ} (hp : ∀ j, (p j).im < 0) :
    I • (cascade p - (cascade p)ᴴ) = vecMulVec (star (cascadeRow p)) (cascadeRow p) := by
  ext j k
  rw [star_cascadeRow]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, vecMulVec_apply,
    cascade, Matrix.of_apply, smul_eq_mul, Complex.star_def]
  rcases lt_trichotomy j k with h | h | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_right h.le.not_gt, map_zero]
    linear_combination (-cascadeRow p j * cascadeRow p k) * Complex.I_mul_I
  · subst h
    simp only [ite_true]
    exact (cascadeRow_mul_self (hp j)).symm
  · rw [ite_eq_right h.ne', ite_eq_right h.le.not_gt, ite_eq_right h.ne, ite_eq_left h]
    simp only [map_mul, map_neg, Complex.conj_I, cascadeRow_conj]
    linear_combination (-cascadeRow p j * cascadeRow p k) * Complex.I_mul_I

/-- A matrix with `i (A - Aᴴ) = rᴴ r` is `h - (i/2) rᴴ r` with `h = (A + Aᴴ)/2` Hermitian. -/
theorem eq_hermitian_sub_jump {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin n → ℂ}
    (h : I • (A - Aᴴ) = vecMulVec (star r) r) :
    ((1 / 2 : ℂ) • (A + Aᴴ)).IsHermitian ∧
      A = (1 / 2 : ℂ) • (A + Aᴴ) - (I / 2) • vecMulVec (star r) r := by
  constructor
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm]
    simp
  · rw [← h, smul_smul]
    have : I / 2 * I = -(1 / 2 : ℂ) := by linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    rw [this]
    module

lemma cascade_isUpperTriangular (p : Fin n → ℂ) : (cascade p).IsUpperTriangular := by
  intro i j hij
  have h : j < i := hij
  simp [cascade, h.ne', h.le.not_gt]

/-- The characteristic polynomial of the cascade is `∏ (X - p_j)`. -/
theorem cascade_charpoly (p : Fin n → ℂ) : (cascade p).charpoly = ∏ j, (X - C (p j)) := by
  rw [charpoly_of_isUpperTriangular _ (cascade_isUpperTriangular p)]
  simp [cascade]

lemma det_smul_one_sub (A : Matrix (Fin n) (Fin n) ℂ) (ω : ℂ) :
    (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = A.charpoly.eval ω := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- `det (ω - 𝒜) = ∏ (ω - p_j)`. -/
theorem cascade_det (p : Fin n → ℂ) (ω : ℂ) :
    (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p).det = ∏ j, (ω - p j) := by
  rw [det_smul_one_sub, cascade_charpoly, eval_prod]
  simp

/-- `ω - 𝒜` is invertible for real `ω`. -/
theorem cascade_isUnit_det {p : Fin n → ℂ} (hp : ∀ j, (p j).im < 0) (ω : ℝ) :
    IsUnit ((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p).det := by
  rw [cascade_det, isUnit_iff_ne_zero, prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.im h
  simp at this
  exact (hp j).ne this

end

/-! ### The row `ν (ω - 𝒜)⁻¹` in closed form -/

/-- The entries of `ν (ω - 𝒜)⁻¹`: a pole at `p_k` times the phase factors of the earlier modes. -/
noncomputable def cascadeSolution {n : ℕ} (p : Fin n → ℂ) (ω : ℂ) (k : Fin n) : ℂ :=
  cascadeRow p k * ∏ j, if j < k then (ω - conj (p j)) / (ω - p j) else
    if j = k then (ω - p j)⁻¹ else 1

lemma cascadeSolution_castSucc {n : ℕ} (p : Fin (n + 1) → ℂ) (ω : ℂ) (k : Fin n) :
    cascadeSolution p ω k.castSucc = cascadeSolution (fun j => p j.castSucc) ω k := by
  have h : ¬ Fin.last n < k.castSucc := (Fin.castSucc_lt_last k).le.not_gt
  simp [cascadeSolution, Fin.prod_univ_castSucc, cascadeRow, h, (Fin.castSucc_lt_last k).ne']

lemma cascadeSolution_last {n : ℕ} (p : Fin (n + 1) → ℂ) (ω : ℂ) :
    cascadeSolution p ω (Fin.last n) = cascadeRow p (Fin.last n) *
      ((∏ j : Fin n, (ω - conj (p j.castSucc)) / (ω - p j.castSucc)) *
        (ω - p (Fin.last n))⁻¹) := by
  simp [cascadeSolution, Fin.prod_univ_castSucc, Fin.castSucc_lt_last]

/-- Each mode multiplies the transmitted field by a phase factor. -/
lemma cascade_transmission : ∀ {n : ℕ} (p : Fin n → ℂ) (_ : ∀ j, (p j).im < 0) (ω : ℂ)
    (_ : ∀ j, ω - p j ≠ 0),
    1 - I * ∑ j, cascadeSolution p ω j * cascadeRow p j =
      ∏ j, (ω - conj (p j)) / (ω - p j)
  | 0, _, _, _, _ => by simp
  | n + 1, p, hp, ω, hω => by
    have ih := cascade_transmission (fun j => p j.castSucc) (fun j => hp _) ω (fun j => hω _)
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, cascadeSolution_last]
    simp only [cascadeSolution_castSucc]
    have e : ∀ j : Fin n, cascadeRow p j.castSucc = cascadeRow (fun j => p j.castSucc) j :=
      fun j => rfl
    simp only [e]
    rw [mul_add, ← sub_sub, ih]
    have h1 := cascadeRow_mul_self (hp (Fin.last n))
    have h2 := hω (Fin.last n)
    set T := ∏ j : Fin n, (ω - conj (p j.castSucc)) / (ω - p j.castSucc)
    set v := cascadeRow p (Fin.last n)
    have h3 : (ω - conj (p (Fin.last n))) / (ω - p (Fin.last n)) =
        1 - I * (v * v) * (ω - p (Fin.last n))⁻¹ := by
      rw [h1, div_eq_iff h2, sub_mul, mul_assoc _ _⁻¹, inv_mul_cancel₀ h2]
      linear_combination (p (Fin.last n) - conj (p (Fin.last n))) * Complex.I_mul_I
    rw [h3]; ring

/-- The closed form solves `u (ω - 𝒜) = ν`. -/
lemma cascadeSolution_vecMul : ∀ {n : ℕ} (p : Fin n → ℂ) (_ : ∀ j, (p j).im < 0) (ω : ℂ)
    (_ : ∀ j, ω - p j ≠ 0),
    cascadeSolution p ω ᵥ* (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p) = cascadeRow p
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, p, hp, ω, hω => by
    have ih := cascadeSolution_vecMul (fun j => p j.castSucc) (fun j => hp _) ω (fun j => hω _)
    funext k
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have hS := cascade_transmission (fun j => p j.castSucc) (fun j => hp _) ω (fun j => hω _)
      have h2 := hω (Fin.last n)
      have e : ∀ j : Fin n, cascadeSolution p ω j.castSucc *
          (ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - cascade p) j.castSucc (Fin.last n) =
          I * (cascadeSolution (fun j => p j.castSucc) ω j *
            cascadeRow (fun j => p j.castSucc) j) * cascadeRow p (Fin.last n) := by
        intro j
        rw [cascadeSolution_castSucc]
        have h : cascadeRow p j.castSucc = cascadeRow (fun j => p j.castSucc) j := rfl
        simp [cascade, (Fin.castSucc_lt_last j).ne, Fin.castSucc_lt_last, h]
        ring
      have e2 : (ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - cascade p)
          (Fin.last n) (Fin.last n) = ω - p (Fin.last n) := by simp [cascade]
      simp only [e]
      rw [e2, ← sum_mul, ← mul_sum, cascadeSolution_last, ← hS]
      field_simp
      ring
    · have e : (ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - cascade p)
          (Fin.last n) k.castSucc = 0 := by
        simp [cascade, (Fin.castSucc_lt_last k).ne',
          (Fin.castSucc_lt_last k).le.not_gt]
      rw [e, mul_zero, add_zero]
      have := congrFun ih k
      rw [Matrix.vecMul, dotProduct] at this
      refine Eq.trans (sum_congr rfl fun j _ => ?_) this
      rw [cascadeSolution_castSucc]
      simp [cascade, Matrix.one_apply, cascadeRow]

/-! ### All strictly proper rational functions occur -/

lemma degree_C_mul_le' (a : ℂ) (q : ℂ[X]) : (C a * q).degree ≤ q.degree := by
  rw [← smul_eq_C_mul]; exact degree_smul_le a q

/-- The numerators `∏_{j<k} (X - p̄_j) ∏_{j>k} (X - p_j)` span the polynomials of degree `< n`. -/
lemma exists_coeff_cascade : ∀ {n : ℕ} (p : Fin n → ℂ) (_ : ∀ j, (p j).im < 0) (q : ℂ[X])
    (_ : q.degree < n), ∃ a : Fin n → ℂ, q = ∑ k, C (a k) *
      ∏ j, if j < k then X - C (conj (p j)) else if j = k then 1 else X - C (p j)
  | 0, _, _, q, hq => ⟨0, by
      have : q = 0 := by
        rw [← degree_eq_bot]
        exact Nat.WithBot.lt_zero_iff.1 (by simpa using hq)
      simp [this]⟩
  | n + 1, p, hp, q, hq => by
    set z := p (Fin.last n)
    set T : ℂ[X] := ∏ j : Fin n, (X - C (conj (p j.castSucc))) with hT
    have hTz : T.eval z ≠ 0 := by
      rw [hT, eval_prod, prod_ne_zero_iff]
      intro j _ h
      have h1 := congrArg Complex.im h
      have h2 := hp (Fin.last n)
      have h3 := hp j.castSucc
      simp at h1
      change z.im < 0 at h2
      linarith
    have hTd : T.degree = n := by simp [hT, degree_prod]
    obtain ⟨s, hs⟩ : X - C z ∣ q - C (q.eval z / T.eval z) * T := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp [div_mul_cancel₀ _ hTz]
    have hsd : s.degree < n := by
      have h1 : (q - C (q.eval z / T.eval z) * T).degree < (n + 1 : ℕ) := by
        refine (degree_sub_le _ _).trans_lt (max_lt hq ?_)
        refine (degree_C_mul_le' _ _).trans_lt ?_
        rw [hTd]; exact_mod_cast Nat.lt_succ_self n
      rw [hs, degree_mul, degree_X_sub_C] at h1
      by_cases h0 : s = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree h0] at h1 ⊢
        have h2 : 1 + s.natDegree < n + 1 := by exact_mod_cast h1
        exact_mod_cast (by omega : s.natDegree < n)
    obtain ⟨a, ha⟩ := exists_coeff_cascade (fun j => p j.castSucc) (fun j => hp _) s hsd
    refine ⟨Fin.snoc a (q.eval z / T.eval z), ?_⟩
    rw [Fin.sum_univ_castSucc]
    have e : ∀ k : Fin n, ¬ Fin.last n < k.castSucc := fun k =>
      (Fin.castSucc_lt_last k).le.not_gt
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last,
      ite_true, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, e, ite_false,
      (Fin.castSucc_lt_last _).ne', lt_irrefl, mul_one]
    simp only [← mul_assoc, ← sum_mul]
    rw [← ha, mul_comm s, ← hs]
    ring

/-- **Image of the cascade.** For every polynomial `q` of degree less than `n` there is a vector
`y` with `ν (ω - 𝒜)⁻¹ y = q(ω) / ∏ (ω - p_j)` at all `ω` that are not one of the `p_j`.
Repeated `p_j` are allowed. -/
theorem cascade_image {n : ℕ} {p : Fin n → ℂ} (hp : ∀ j, (p j).im < 0) (q : ℂ[X])
    (hq : q.degree < n) : ∃ y : Fin n → ℂ, ∀ ω : ℂ, (∏ j, (X - C (p j))).eval ω ≠ 0 →
      cascadeRow p ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p)⁻¹ *ᵥ y) =
        q.eval ω / (∏ j, (X - C (p j))).eval ω := by
  obtain ⟨a, ha⟩ := exists_coeff_cascade p hp q hq
  refine ⟨fun k => a k / cascadeRow p k, fun ω hω => ?_⟩
  have hP : (∏ j, (X - C (p j))).eval ω = ∏ j, (ω - p j) := by simp [eval_prod]
  rw [hP] at hω ⊢
  have hω' : ∀ j, ω - p j ≠ 0 := fun j => (prod_ne_zero_iff.1 hω) j (mem_univ j)
  have hdet : IsUnit (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p).det := by
    rw [cascade_det]; exact isUnit_iff_ne_zero.2 hω
  have hu : cascadeRow p ᵥ* (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p)⁻¹ =
      cascadeSolution p ω := by
    conv_lhs => rw [← cascadeSolution_vecMul p hp ω hω']
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  rw [Matrix.dotProduct_mulVec, hu, dotProduct]
  conv_rhs => rw [ha]
  rw [eval_finsetSum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hν := cascadeRow_ne_zero (hp k)
  rw [eval_mul, eval_C, eval_prod, mul_div_assoc, ← prod_div_distrib, cascadeSolution]
  have : ∀ j, (if j < k then X - C (conj (p j)) else if j = k then 1 else X - C (p j)).eval ω /
      (ω - p j) = if j < k then (ω - conj (p j)) / (ω - p j) else
        if j = k then (ω - p j)⁻¹ else 1 := by
    intro j
    split_ifs
    · simp
    · simp
    · simp [div_self (hω' j)]
  simp only [this]
  field_simp

/-! ### The spectrum of a single-jump realization -/

/-- If `i (A - Aᴴ) = rᴴ r`, then for real `ω` outside the spectrum
`i gᴴ [(ω - A)⁻¹ - (ω - Aᴴ)⁻¹] g = |gᴴ (ω - A)⁻¹ rᴴ|²`. -/
theorem single_jump_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin n → ℂ}
    (h : I • (A - Aᴴ) = vecMulVec (star r) r) (g : Fin n → ℂ) (ω : ℝ)
    (hω : IsUnit ((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det) :
    I * (star g ⬝ᵥ ((((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ -
        ((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ)⁻¹) *ᵥ g)) =
      ((‖star g ⬝ᵥ (((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ star r)‖ ^ 2 : ℝ) : ℂ) := by
  set N := (ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A with hN
  have hNH : (ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ = Nᴴ := by
    rw [hN, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    simp
  have hdH : IsUnit Nᴴ.det := by rw [det_conjTranspose]; exact hω.star
  have h1 : I • (N⁻¹ - Nᴴ⁻¹) = N⁻¹ * vecMulVec (star r) r * N⁻¹ᴴ := by
    rw [← h, conjTranspose_nonsing_inv]
    have h2 : A - Aᴴ = Nᴴ - N := by rw [← hNH, hN]; abel
    rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.nonsing_inv_mul _ hω, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdH,
      Matrix.mul_one, Matrix.one_mul]
  rw [hNH, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h1, ← mulVec_mulVec,
    ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_smul]
  have h3 : r ⬝ᵥ (N⁻¹ᴴ *ᵥ g) = star (star g ⬝ᵥ (N⁻¹ *ᵥ star r)) := by
    rw [star_dotProduct, star_star, star_mulVec, star_star, ← dotProduct_mulVec]
  rw [h3, smul_eq_mul, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Physical pseudomodes -/

/-- **Physical pseudomodes, for every rational function.** Let `P` have degree `n` and all its
roots in the open lower half plane, and let `deg q < n`. Then there are `n` modes with a single
Lindblad jump operator, that is a Hermitian `h` and one row `r` with `A = h - (i/2) rᴴ r`, and a
vector `g`, such that `A` has the characteristic polynomial `P` up to normalization, the transfer
function `gᴴ (ω - A)⁻¹ rᴴ` is `q(ω)/P(ω)`, and the spectrum
`i gᴴ [(ω - A)⁻¹ - (ω - Aᴴ)⁻¹] g` is `|q(ω)/P(ω)|²` for all real `ω`. -/
theorem rational_single_jump_realization {n : ℕ} (P q : ℂ[X]) (hn : P.natDegree = n)
    (hP : ∀ z, P.IsRoot z → z.im < 0) (hq : q.degree < n) :
    ∃ (h A : Matrix (Fin n) (Fin n) ℂ) (r g : Fin n → ℂ),
      h.IsHermitian ∧ A = h - (I / 2) • vecMulVec (star r) r ∧
      I • (A - Aᴴ) = vecMulVec (star r) r ∧
      C P.leadingCoeff * A.charpoly = P ∧
      (∀ ω : ℂ, P.eval ω ≠ 0 → IsUnit (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det ∧
        star g ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ star r) =
          q.eval ω / P.eval ω) ∧
      ∀ ω : ℝ, P.eval (ω : ℂ) ≠ 0 ∧
        I * (star g ⬝ᵥ ((((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ -
          ((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ)⁻¹) *ᵥ g)) =
          ((‖q.eval (ω : ℂ) / P.eval (ω : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := hP 0 (by simp)
    simp at this
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  -- enumerate the roots
  obtain ⟨p, hp, hpP⟩ : ∃ p : Fin n → ℂ, (∀ j, (p j).im < 0) ∧
      C P.leadingCoeff * ∏ j, (X - C (p j)) = P := by
    obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = P.roots := Quot.exists_rep _
    have hc : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hlen : l.length = n := by rw [← hn, ← hc, ← hl, Multiset.coe_card]
    subst hlen
    refine ⟨fun j => l[j], fun j => hP _ ?_, ?_⟩
    · have : l[j] ∈ P.roots := by rw [← hl]; exact Multiset.mem_coe.2 (List.getElem_mem _)
      exact isRoot_of_mem_roots this
    · have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
      rw [← hl, Multiset.map_coe, Multiset.prod_coe] at h1
      exact (congrArg (C P.leadingCoeff * ·)
        (Fin.prod_univ_fun_getElem l fun a => X - C a)).trans h1
  have hq' : (C P.leadingCoeff⁻¹ * q).degree < n := (degree_C_mul_le' _ _).trans_lt hq
  obtain ⟨y, hy⟩ := cascade_image hp _ hq'
  have hr := star_cascadeRow p
  have hjump : I • ((cascade p)ᵀ - (cascade p)ᵀᴴ) =
      vecMulVec (star (cascadeRow p)) (cascadeRow p) := by
    have h1 := congrArg Matrix.transpose (cascade_rank_one hp)
    rw [hr, transpose_smul, transpose_sub, transpose_vecMulVec] at h1
    rw [hr]
    exact h1
  have hchar : C P.leadingCoeff * (cascade p)ᵀ.charpoly = P := by
    rw [charpoly_transpose, cascade_charpoly, hpP]
  have hunit : ∀ ω : ℂ, P.eval ω ≠ 0 →
      IsUnit (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - (cascade p)ᵀ).det := by
    intro ω hω
    rw [det_smul_one_sub, isUnit_iff_ne_zero]
    intro h0
    apply hω
    rw [← hchar, eval_mul, h0, mul_zero]
  have htrans : ∀ ω : ℂ, P.eval ω ≠ 0 → star (star y) ⬝ᵥ
      ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - (cascade p)ᵀ)⁻¹ *ᵥ star (cascadeRow p)) =
        q.eval ω / P.eval ω := by
    intro ω hω
    have h0 : (∏ j, (X - C (p j))).eval ω ≠ 0 := by
      intro h0
      apply hω
      rw [← hpP, eval_mul, h0, mul_zero]
    have e : ω • (1 : Matrix (Fin n) (Fin n) ℂ) - (cascade p)ᵀ =
        (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p)ᵀ := by
      rw [transpose_sub, transpose_smul, transpose_one]
    rw [star_star, hr, e, ← transpose_nonsing_inv, mulVec_transpose, dotProduct_comm,
      ← dotProduct_mulVec, hy ω h0]
    conv_rhs => rw [← hpP]
    rw [eval_mul, eval_mul, eval_C, eval_C]
    field_simp
  obtain ⟨hherm, hsplit⟩ := eq_hermitian_sub_jump hjump
  refine ⟨_, (cascade p)ᵀ, cascadeRow p, star y, hherm, hsplit, hjump, hchar,
    fun ω hω => ⟨hunit ω hω, htrans ω hω⟩, fun ω => ?_⟩
  have hω : P.eval (ω : ℂ) ≠ 0 := fun h0 => by simpa using hP _ h0
  exact ⟨hω, by rw [single_jump_spectrum hjump _ ω (hunit _ hω), htrans _ hω]⟩

/-- Every matrix element of a resolvent is a rational function `q / det(ω - A)` with
`deg q < n` (Cayley-Hamilton). -/
lemma resolvent_rational {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u b : Fin n → ℂ) :
    ∃ q : ℂ[X], q.degree < n ∧ ∀ ω : ℂ, A.charpoly.eval ω ≠ 0 →
      u ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b) =
        q.eval ω / A.charpoly.eval ω := by
  have hd : A.charpoly.natDegree < n + 1 := by simp
  refine ⟨∑ k ∈ range (n + 1), ∑ i ∈ range k,
    C (A.charpoly.coeff k * (u ⬝ᵥ (A ^ (k - 1 - i) *ᵥ b))) * X ^ i, ?_, fun ω hω => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 ?_)
    intro k hk
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 ?_)
    intro i hi
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    have h1 := mem_range.1 hk
    have h2 := mem_range.1 hi
    exact WithBot.coe_lt_coe.2 (Nat.cast_lt.2 (by omega : i < n))
  · have hdet : IsUnit (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
      rw [det_smul_one_sub]; exact isUnit_iff_ne_zero.2 hω
    set G : Matrix (Fin n) (Fin n) ℂ := ∑ k ∈ range (n + 1), A.charpoly.coeff k •
      ∑ i ∈ range k, (ω • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ i * A ^ (k - 1 - i) with hG
    have hGA : G * (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A) =
        A.charpoly.eval ω • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hcomm : Commute (ω • (1 : Matrix (Fin n) (Fin n) ℂ)) A :=
        (Commute.one_left A).smul_left ω
      have hCH := aeval_self_charpoly A
      rw [aeval_eq_sum_range' hd] at hCH
      rw [hG, Finset.sum_mul]
      simp only [Matrix.smul_mul, hcomm.geom_sum₂_mul, smul_sub, sum_sub_distrib]
      rw [hCH, sub_zero, eval_eq_sum_range' hd, Finset.sum_smul]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_pow, one_pow, smul_smul]
    have hinv : (ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ = (A.charpoly.eval ω)⁻¹ • G := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, hGA, smul_smul, inv_mul_cancel₀ hω, one_smul]
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul, hG]
    congr 1
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      eval_finsetSum, smul_eq_mul, mul_sum, smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring

/-- Conversely, every transfer function of the cascade is `q / ∏ (ω - p_j)` with `deg q < n`. -/
theorem cascade_transfer_form {n : ℕ} (p y : Fin n → ℂ) :
    ∃ q : ℂ[X], q.degree < n ∧ ∀ ω : ℂ, (∏ j, (X - C (p j))).eval ω ≠ 0 →
      cascadeRow p ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - cascade p)⁻¹ *ᵥ y) =
        q.eval ω / (∏ j, (X - C (p j))).eval ω := by
  rw [← cascade_charpoly]
  exact resolvent_rational (cascade p) (cascadeRow p) y

/-- **Proposition (Physical pseudomodes)**, `prop:lyapunov`. Let the spectrum of `A` lie in the
open lower half plane and let `q(ω) = √2 cᴴ (ω - A)⁻¹ b`. Then `|q(ω)|²` is the spectrum of `n`
damped modes with a single Lindblad jump operator. The realization need not be minimal. -/
theorem physical_pseudomodes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    (hA : ∀ z ∈ spectrum ℂ A, z.im < 0) :
    ∃ (h A' : Matrix (Fin n) (Fin n) ℂ) (r g : Fin n → ℂ),
      h.IsHermitian ∧ A' = h - (I / 2) • vecMulVec (star r) r ∧
      I • (A' - A'ᴴ) = vecMulVec (star r) r ∧
      A'.charpoly = A.charpoly ∧
      (∀ ω : ℂ, ω ∉ spectrum ℂ A →
        star g ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A')⁻¹ *ᵥ star r) =
          (Real.sqrt 2 : ℂ) * (star c ⬝ᵥ ((ω • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b))) ∧
      ∀ ω : ℝ, I * (star g ⬝ᵥ ((((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A')⁻¹ -
          ((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A'ᴴ)⁻¹) *ᵥ g)) =
        ((‖(Real.sqrt 2 : ℂ) *
          (star c ⬝ᵥ (((ω : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, hq, hqe⟩ := resolvent_rational A ((Real.sqrt 2 : ℂ) • star c) b
  obtain ⟨h, A', r, g, h1, h2, h3, h4, h5, h6⟩ := rational_single_jump_realization A.charpoly q
    (by simp) (fun z hz => hA z (mem_spectrum_iff_isRoot_charpoly.2 hz)) hq
  rw [(charpoly_monic A).leadingCoeff, C_1, one_mul] at h4
  refine ⟨h, A', r, g, h1, h2, h3, h4, fun ω hω => ?_, fun ω => ?_⟩
  · have h0 : A.charpoly.eval ω ≠ 0 := fun h0 => hω (mem_spectrum_iff_isRoot_charpoly.2 h0)
    rw [(h5 ω h0).2, ← hqe ω h0, smul_dotProduct, smul_eq_mul]
  · rw [(h6 ω).2, ← hqe ω (h6 ω).1, smul_dotProduct, smul_eq_mul]

/-! ### Loss of norm -/

/-- The rate of change of `‖v‖²` under `v' = -i A v`, when `i (A - Aᴴ) = rᴴ r`. -/
lemma single_jump_loss_rate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin n → ℂ}
    (h : I • (A - Aᴴ) = vecMulVec (star r) r) (v : Fin n → ℂ) :
    ∑ j, 2 * inner ℝ (v j) (((-I • A) *ᵥ v) j) = -‖r ⬝ᵥ v‖ ^ 2 := by
  have h1 : ((‖r ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (vecMulVec (star r) r *ᵥ v) := by
    have h0 : star v ⬝ᵥ star r = star (r ⬝ᵥ v) := star_dotProduct_star _ _
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, h0, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : star v ⬝ᵥ (Aᴴ *ᵥ v) = conj (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [← Complex.star_def, star_dotProduct, star_mulVec, conjTranspose_conjTranspose,
      ← dotProduct_mulVec]
  have h3 : ∑ j, 2 * inner ℝ (v j) (((-I • A) *ᵥ v) j) =
      2 * (-I * (star v ⬝ᵥ (A *ᵥ v))).re := by
    rw [← mul_sum, ← smul_eq_mul (-I), ← dotProduct_smul, ← smul_mulVec, dotProduct,
      Complex.re_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.inner, mul_comm]; rfl
  rw [← h, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, h2] at h1
  have h4 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h4
  rw [h3, h4]
  simp
  ring

open scoped Matrix.Norms.Operator in
/-- **Loss of norm through the jump operator.** If `i (A - Aᴴ) = rᴴ r`, then
`d/dx ‖e^{-iAx} y‖² = -|r e^{-iAx} y|²`. -/
theorem hasDerivAt_norm_sq_single_jump {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {r : Fin n → ℂ}
    (h : I • (A - Aᴴ) = vecMulVec (star r) r) (y : Fin n → ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j, ‖(NormedSpace.exp (x • (-I • A)) *ᵥ y) j‖ ^ 2)
      (-‖r ⬝ᵥ (NormedSpace.exp (x • (-I • A)) *ᵥ y)‖ ^ 2) x := by
  set v : Fin n → ℂ := NormedSpace.exp (x • (-I • A)) *ᵥ y with hv
  have hexp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-I • A) x
  have hcomp : ∀ j, HasDerivAt (fun x : ℝ => (NormedSpace.exp (x • (-I • A)) *ᵥ y) j)
      (((-I • A) *ᵥ v) j) x := by
    intro j
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => (M *ᵥ y) j
        map_add' := fun M N => by rw [Matrix.add_mulVec]; rfl
        map_smul' := fun a M => by rw [Matrix.smul_mulVec]; rfl }
    have h1 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x hexp
    have h2 : (LinearMap.toContinuousLinearMap L)
        ((-I • A) * NormedSpace.exp (x • (-I • A))) = ((-I • A) *ᵥ v) j := by
      change (((-I • A) * NormedSpace.exp (x • (-I • A))) *ᵥ y) j = _
      rw [hv, Matrix.mulVec_mulVec]
    exact h2 ▸ h1
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => (hcomp j).norm_sq
  convert hsum using 1
  exact (single_jump_loss_rate h v).symm

/-- The cascade loses norm only through its jump operator:
`d/dx ‖e^{-i𝒜x} y‖² = -|ν e^{-i𝒜x} y|²`. -/
theorem cascade_norm_loss {n : ℕ} {p : Fin n → ℂ} (hp : ∀ j, (p j).im < 0) (y : Fin n → ℂ)
    (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j, ‖(NormedSpace.exp (x • (-I • cascade p)) *ᵥ y) j‖ ^ 2)
      (-‖cascadeRow p ⬝ᵥ (NormedSpace.exp (x • (-I • cascade p)) *ᵥ y)‖ ^ 2) x :=
  hasDerivAt_norm_sq_single_jump (cascade_rank_one hp) y x

end ImpurityComplexity
