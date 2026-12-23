import ImpurityComplexity.JiangForm

/-! # Bandwise Krylov form: existence and bounds

Every discrete impurity model has a `KrylovForm` for every threshold `ω` (`exists_krylovForm`),
built from Lemma 3.1 of Jiang et al. (`finrank_shell_le`, `inner_shell_eq_zero`), the bandwise
Krylov basis (`exists_basis`) and the Fock unitary of the sign-preserving rotation (`exists_fock`).
The Hamiltonian is the rotated model (`KrylovForm.ham`), Lemma 3.2 holds on every hard level
(`weighted_pos`, `KrylovForm.pos`), and `ξ_ℓ ≤ 8 m ω_ℓ²`, `Σ_ℓ ξ_ℓ / ω_ℓ² ≤ 8 m (N + 1)`
(`KrylovForm.xi_le`, `KrylovForm.kappa_le`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Submodule
open scoped InnerProductSpace ComplexConjugate Kronecker

section Krylov

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι]

variable (E : V →ₗ[ℂ] V) (μ : ι → V)

lemma pow_mem_kry {i d : ℕ} (h : i ≤ d) (j : ι) : (E ^ i) (μ j) ∈ kry E μ d :=
  subset_span ⟨(j, ⟨i, Nat.lt_succ_of_le h⟩), rfl⟩

lemma kry_mono {d d' : ℕ} (h : d ≤ d') : kry E μ d ≤ kry E μ d' :=
  span_le.mpr (by rintro _ ⟨⟨j, i⟩, rfl⟩; exact pow_mem_kry E μ (by omega) j)

lemma apply_mem_kry {d : ℕ} {x : V} (hx : x ∈ kry E μ d) : E x ∈ kry E μ (d + 1) := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨⟨j, i⟩, rfl⟩ := hx
    have := pow_mem_kry E μ (i := i + 1) (d := d + 1) (by omega) j
    rwa [pow_succ', mul_apply_eq_comp] at this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ _ hx

lemma kry_succ {d : ℕ} : kry E μ (d + 1) = kry E μ 0 ⊔ (kry E μ d).map E := by
  refine le_antisymm (span_le.mpr ?_) (sup_le (kry_mono E μ (Nat.zero_le _)) ?_)
  · rintro _ ⟨⟨j, ⟨i, hi⟩⟩, rfl⟩
    rcases i with _ | i
    · exact mem_sup_left (pow_mem_kry E μ le_rfl j)
    · refine mem_sup_right ⟨(E ^ i) (μ j), pow_mem_kry E μ (by omega) j, ?_⟩
      simp [pow_succ']
  · rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_kry E μ hx

lemma kry_stable {d : ℕ} (h : kry E μ (d + 1) = kry E μ d) :
    ∀ e, kry E μ (d + e) = kry E μ d := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih => rw [← add_assoc, kry_succ, ih, ← kry_succ, h]

/-- The Krylov spaces become stationary by depth `dim V`. -/
lemma kry_finrank_succ : kry E μ (Module.finrank ℂ V + 1) = kry E μ (Module.finrank ℂ V) := by
  set n := Module.finrank ℂ V
  by_contra hne
  have key : ∀ d ≤ n, d ≤ Module.finrank ℂ (kry E μ d) ∧ kry E μ d < kry E μ (d + 1) := by
    intro d hd
    have hlt : ∀ e ≤ n, kry E μ e < kry E μ (e + 1) := by
      intro e he
      refine lt_of_le_of_ne (kry_mono E μ (Nat.le_succ e)) fun heq => hne ?_
      have h1 := kry_stable E μ heq.symm (n - e)
      have h2 := kry_stable E μ heq.symm (n + 1 - e)
      rw [show e + (n - e) = n by omega] at h1
      rw [show e + (n + 1 - e) = n + 1 by omega] at h2
      rw [h1, h2]
    refine ⟨?_, hlt d hd⟩
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have := Submodule.finrank_lt_finrank_of_lt (hlt d (by omega))
      have := ih (by omega)
      omega
  have h1 := (key n le_rfl).2
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  have h3 := (key n le_rfl).1
  have h4 := Submodule.finrank_le (kry E μ (n + 1))
  omega

/-- From depth `dim V` on, the Krylov space is invariant. -/
lemma apply_mem_kry_top {x : V} (hx : x ∈ kry E μ (Module.finrank ℂ V)) :
    E x ∈ kry E μ (Module.finrank ℂ V) := by
  rw [← kry_finrank_succ]; exact apply_mem_kry E μ hx

lemma shell_le_kry : ∀ d, shell E μ d ≤ kry E μ d
  | 0 => le_rfl
  | _ + 1 => inf_le_left

lemma shell_le_orth {d : ℕ} : shell E μ (d + 1) ≤ (kry E μ d)ᗮ := inf_le_right

/-- Shells of different depths are orthogonal. -/
lemma shell_orth {d d' : ℕ} (h : d < d') {x y : V} (hx : x ∈ shell E μ d)
    (hy : y ∈ shell E μ d') : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
  have hx' := kry_mono E μ (by omega : d ≤ e) (shell_le_kry E μ d hx)
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp (shell_le_orth E μ hy) x hx')

/-- The Krylov space of depth `d` is the sum of the shells of depth at most `d`: a vector
    orthogonal to these shells is orthogonal to it. -/
lemma mem_kry_orth {d : ℕ} {x : V} (h : ∀ e ≤ d, x ∈ (shell E μ e)ᗮ) : x ∈ (kry E μ d)ᗮ := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    have e1 : kry E μ (d + 1) = kry E μ d ⊔ (kry E μ d)ᗮ ⊓ kry E μ (d + 1) :=
      (sup_orthogonal_inf_of_hasOrthogonalProjection (kry_mono E μ (Nat.le_succ d))).symm
    rw [e1, ← inf_orthogonal]
    exact ⟨ih fun e he => h e (by omega), by rw [inf_comm]; exact h (d + 1) le_rfl⟩

/-- **Lemma 3.1, dimension.** Every shell has dimension at most the number of vectors. -/
lemma finrank_shell_le (d : ℕ) : Module.finrank ℂ (shell E μ d) ≤ Fintype.card ι := by
  rcases d with _ | d
  · refine (finrank_range_le_card (R := ℂ) _).trans ?_
    simp
  · set A := kry E μ (d + 1)
    set B := kry E μ d
    set C := span ℂ (Set.range fun j => (E ^ (d + 1)) (μ j))
    have hA : A ≤ B ⊔ C := span_le.mpr (by
      rintro _ ⟨⟨j, ⟨i, hi⟩⟩, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact mem_sup_left (pow_mem_kry E μ (i := i) (by omega) j)
      · exact mem_sup_right (subset_span ⟨j, rfl⟩))
    have h1 := Submodule.finrank_mono hA
    have h2 := Submodule.finrank_add_le_finrank_add_finrank B C
    have h3 : Module.finrank ℂ C ≤ Fintype.card ι := finrank_range_le_card (R := ℂ) _
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (shell E μ (d + 1)) B
    have h5 : shell E μ (d + 1) ⊓ B = ⊥ :=
      eq_bot_iff.mpr fun x hx => by
        have := (Submodule.mem_orthogonal' _ _).mp (shell_le_orth E μ hx.1) x hx.2
        simpa using this
    have h6 : shell E μ (d + 1) ⊔ B ≤ A := sup_le (shell_le_kry E μ _) (kry_mono E μ (by omega))
    have h7 := Submodule.finrank_mono h6
    rw [h5, finrank_bot] at h4
    omega

/-- **Lemma 3.1, one-dimensional structure.** `E` maps a shell into the shells of depth at most
    one more. -/
lemma inner_shell_eq_zero {d d' : ℕ} (h : d + 2 ≤ d') {x y : V}
    (hx : x ∈ shell E μ d) (hy : y ∈ shell E μ d') : ⟪y, E x⟫_ℂ = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
  have hx' := kry_mono E μ (by omega : d + 1 ≤ e) (apply_mem_kry E μ (shell_le_kry E μ d hx))
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (shell_le_orth E μ hy) _ hx')

end Krylov

section Weighted

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma cosh_sub_one_le {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t - 1 ≤ t ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq t
  have h2 : |t ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)] at h3
  have h4 := le_abs_self (Real.exp (t ^ 2 / 2) - 1)
  linarith

/-- The restriction of `x` to the modes of depth `d`. -/
def slice (dep : κ → ℕ) (x : κ → ℂ) (d : ℕ) : κ → ℂ := fun j => if dep j = d then x j else 0

lemma form_slices (dep : κ → ℕ) (P : Matrix κ κ ℂ) (x : κ → ℂ) (f : ℕ → ℕ → ℝ) :
    ∑ j, ∑ k, f (dep j) (dep k) * (star (x j) * P j k * x k).re =
      ∑ d ∈ Finset.univ.image dep, ∑ e ∈ Finset.univ.image dep,
        f d e * (star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e)).re := by
  have h : ∀ d e, (star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e)).re =
      ∑ j with dep j = d, ∑ k with dep k = e, (star (x j) * P j k * x k).re := by
    intro d e
    simp only [dotProduct, mulVec, slice, Pi.star_apply, Complex.re_sum, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [mul_assoc]
    · simp
  set S := Finset.univ.image dep
  have hS : ∀ j ∈ (Finset.univ : Finset κ), dep j ∈ S := fun j _ => Finset.mem_image_of_mem dep
    (Finset.mem_univ j)
  simp only [h, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2]

lemma wexp_mul_apply (dep : κ → ℕ) (w : ℕ → ℝ) (s : ℝ) (P : Matrix κ κ ℂ) (j k : κ) :
    (wexp dep w (-s) * P * wexp dep w s) j k =
      (Real.exp (s * (w (dep k) - w (dep j))) : ℂ) * P j k := by
  rw [wexp, wexp, mul_diagonal, diagonal_mul, mul_comm, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 3; ring

lemma form_wexp (dep : κ → ℕ) (w : ℕ → ℝ) (s : ℝ) {P : Matrix κ κ ℂ} (hP : P.IsHermitian)
    (x : κ → ℂ) :
    (star x ⬝ᵥ ((wexp dep w (-s) * P * wexp dep w s) *ᵥ x)).re =
      ∑ j, ∑ k, Real.cosh (s * (w (dep k) - w (dep j))) * (star (x j) * P j k * x k).re := by
  set t : κ → κ → ℝ := fun j k => s * (w (dep k) - w (dep j))
  set r : κ → κ → ℝ := fun j k => (star (x j) * P j k * x k).re
  have h1 : (star x ⬝ᵥ ((wexp dep w (-s) * P * wexp dep w s) *ᵥ x)).re =
      ∑ j, ∑ k, Real.exp (t j k) * r j k := by
    simp only [dotProduct, mulVec, wexp_mul_apply, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [r, t]
    rw [show star (x j) * ((Real.exp (s * (w (dep k) - w (dep j))) : ℂ) * P j k * x k) =
      (Real.exp (s * (w (dep k) - w (dep j))) : ℂ) * (star (x j) * P j k * x k) by ring,
      Complex.re_ofReal_mul]
  have hr : ∀ j k, r k j = r j k := fun j k => by
    simp only [r]
    rw [← hP.apply j k, ← Complex.conj_re]
    congr 1
    simp [mul_comm, mul_left_comm]
  have h2 : (star x ⬝ᵥ ((wexp dep w (-s) * P * wexp dep w s) *ᵥ x)).re =
      ∑ j, ∑ k, Real.exp (-t j k) * r j k := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hr]; congr 2; simp only [t]; ring
  have h4 : ∑ j, ∑ k, Real.cosh (s * (w (dep k) - w (dep j))) * (star (x j) * P j k * x k).re =
      ((∑ j, ∑ k, Real.exp (t j k) * r j k) + ∑ j, ∑ k, Real.exp (-t j k) * r j k) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [t, r]; rw [Real.cosh_eq]; ring
  rw [h4]; linarith [h1, h2]

lemma two_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (√a * √b) ≤ a + b := by
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- **Weighted positivity (Lemma 3.2 of Jiang et al.).** Let `P` be Hermitian and
    block-tridiagonal for a depth function, with `ω ≤ P ≤ 2ω` on the vectors supported in `Q`.
    For weights `w` that change by at most one between neighbouring depths and `|s| ≤ 1/4`, the
    Hermitian part of `e^{-sD} P e^{sD}`, `D = diag (w (dep j))`, is at least `ω / 2` on these
    vectors. -/
theorem weighted_pos {P : Matrix κ κ ℂ} (hP : P.IsHermitian) {dep : κ → ℕ}
    (htri : ∀ j k, P j k ≠ 0 → dep j ≤ dep k + 1 ∧ dep k ≤ dep j + 1) {Q : κ → Prop} {ω : ℝ}
    (hω : 0 ≤ ω)
    (hlo : ∀ x : κ → ℂ, (∀ j, ¬ Q j → x j = 0) → ω * ∑ j, ‖x j‖ ^ 2 ≤ (star x ⬝ᵥ (P *ᵥ x)).re)
    (hhi : ∀ y z : κ → ℂ, (∀ j, ¬ Q j → y j = 0) → (∀ j, ¬ Q j → z j = 0) →
      ‖star y ⬝ᵥ (P *ᵥ z)‖ ≤ 2 * ω * √(∑ j, ‖y j‖ ^ 2) * √(∑ j, ‖z j‖ ^ 2))
    {w : ℕ → ℝ} (hw : ∀ d, |w (d + 1) - w d| ≤ 1) {s : ℝ} (hs : |s| ≤ 1 / 4) {x : κ → ℂ}
    (hx : ∀ j, ¬ Q j → x j = 0) :
    ω / 2 * ∑ j, ‖x j‖ ^ 2 ≤ (star x ⬝ᵥ ((wexp dep w (-s) * P * wexp dep w s) *ᵥ x)).re := by
  rw [form_wexp dep w s hP x]
  set S := Finset.univ.image dep
  set r : κ → κ → ℝ := fun j k => (star (x j) * P j k * x k).re
  set A : ℕ → ℝ := fun d => ∑ j, ‖slice dep x d j‖ ^ 2
  have hA0 : ∀ d, 0 ≤ A d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : ∀ j ∈ (Finset.univ : Finset κ), dep j ∈ S := fun j _ => Finset.mem_image_of_mem dep
    (Finset.mem_univ j)
  have hA : ∑ d ∈ S, A d = ∑ j, ‖x j‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hS]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [A, slice, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hPx : (star x ⬝ᵥ (P *ᵥ x)).re = ∑ j, ∑ k, r j k := by
    simp only [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply, r, mul_assoc]
  have hs2 : s ^ 2 ≤ 1 / 16 := by
    have := sq_abs s; nlinarith [abs_nonneg s]
  set c : ℕ → ℕ → ℝ := fun d e => Real.cosh (s * (w e - w d)) - 1
  have hdec := form_slices dep P x c
  have hterm : ∀ d e, |c d e * (star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e)).re| ≤
      s ^ 2 * ω * ((A d + A e) * if e = d + 1 ∨ d = e + 1 then 1 else 0) := by
    intro d e
    by_cases hde : e = d + 1 ∨ d = e + 1
    · rw [if_pos hde, mul_one, abs_mul]
      have hwde : |w e - w d| ≤ 1 := by
        rcases hde with rfl | rfl
        · exact hw d
        · rw [abs_sub_comm]; exact hw e
      have hc0 : 0 ≤ c d e := by simp only [c]; linarith [Real.one_le_cosh (s * (w e - w d))]
      have hc1 : c d e ≤ s ^ 2 := by
        have h1 : |s * (w e - w d)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (w e - w d)]
        have h2 := cosh_sub_one_le h1
        have h3 : (s * (w e - w d)) ^ 2 ≤ s ^ 2 := by
          rw [mul_pow]
          have : (w e - w d) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (w e - w d)]
          nlinarith [sq_nonneg s]
        simp only [c]; linarith
      have hB : |(star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e)).re| ≤ ω * (A d + A e) := by
        have hsl : ∀ f j, ¬ Q j → slice dep x f j = 0 := fun f j hj => by
          simp only [slice, hx j hj, ite_self]
        refine (Complex.abs_re_le_norm _).trans ((hhi _ _ (hsl d) (hsl e)).trans ?_)
        have := two_sqrt_mul_le (hA0 d) (hA0 e)
        simp only [A] at this ⊢
        nlinarith
      rw [abs_of_nonneg hc0]
      calc c d e * |(star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e)).re|
          ≤ s ^ 2 * (ω * (A d + A e)) := mul_le_mul hc1 hB (abs_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    · rw [if_neg hde, mul_zero, mul_zero]
      by_cases hed : e = d
      · subst hed; simp [c]
      · have hB : star (slice dep x d) ⬝ᵥ (P *ᵥ slice dep x e) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [Pi.star_apply, mulVec, dotProduct, slice]
          split_ifs with hj
          · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
            split_ifs with hk
            · have : P j k = 0 := by
                by_contra h0
                have := htri j k h0
                omega
              simp [this]
            · simp
          · simp
        simp [hB]
  have hcount : ∀ d, ∑ e ∈ S, (if e = d + 1 ∨ d = e + 1 then (1 : ℝ) else 0) ≤ 2 := by
    intro d
    rw [Finset.sum_boole]
    have : (S.filter fun e => e = d + 1 ∨ d = e + 1) ⊆ {d + 1, d - 1} := by
      intro e he
      simp only [Finset.mem_filter] at he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h2 := (Finset.card_le_card this).trans Finset.card_le_two
    exact_mod_cast h2
  have hsum : ∑ d ∈ S, ∑ e ∈ S, (A d + A e) * (if e = d + 1 ∨ d = e + 1 then (1 : ℝ) else 0) ≤
      4 * ∑ d ∈ S, A d := by
    have hsym : ∑ d ∈ S, ∑ e ∈ S, A e * (if e = d + 1 ∨ d = e + 1 then (1 : ℝ) else 0) =
        ∑ d ∈ S, ∑ e ∈ S, A d * (if e = d + 1 ∨ d = e + 1 then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      congr 2; exact propext (by omega)
    simp only [add_mul, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]
    have : ∑ d ∈ S, A d * ∑ e ∈ S, (if e = d + 1 ∨ d = e + 1 then (1 : ℝ) else 0) ≤
        ∑ d ∈ S, A d * 2 :=
      Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hcount d) (hA0 d)
    rw [← Finset.sum_mul] at this
    linarith
  have hcorr : |∑ j, ∑ k, c (dep j) (dep k) * r j k| ≤ ω / 4 * ∑ j, ‖x j‖ ^ 2 := by
    rw [hdec, ← hA]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => hterm d e).trans ?_
    simp only [← Finset.mul_sum]
    have h0 : 0 ≤ ∑ d ∈ S, A d := Finset.sum_nonneg fun d _ => hA0 d
    calc s ^ 2 * ω * ∑ d ∈ S, ∑ e ∈ S, (A d + A e) * (if e = d + 1 ∨ d = e + 1 then 1 else 0)
        ≤ s ^ 2 * ω * (4 * ∑ d ∈ S, A d) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg s) hω)
      _ ≤ 1 / 16 * ω * (4 * ∑ d ∈ S, A d) := by gcongr
      _ = _ := by ring
  have hsplit : ∑ j, ∑ k, Real.cosh (s * (w (dep k) - w (dep j))) * r j k =
      ∑ j, ∑ k, r j k + ∑ j, ∑ k, c (dep j) (dep k) * r j k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]; ring
  have hlx := hlo x hx
  rw [hPx] at hlx
  rw [hsplit]
  have := neg_abs_le (∑ j, ∑ k, c (dep j) (dep k) * r j k)
  have hx0 : 0 ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end Weighted

section Levels

lemma level_eq_none {ω e : ℝ} : level ω e = none ↔ |e| < ω := by
  unfold level; split_ifs with h <;> simp [h]

/-- A hard level `l` lies in `[2^l ω, 2^(l+1) ω)`. -/
lemma level_spec {ω e : ℝ} (hω : 0 < ω) {l : ℕ} (h : level ω e = some l) :
    2 ^ l * ω ≤ |e| ∧ |e| < 2 ^ (l + 1) * ω := by
  unfold level at h
  split_ifs at h with he
  obtain rfl := Option.some_inj.mp h
  push_neg at he
  set r := |e| / ω
  have hr : 1 ≤ r := (one_le_div hω).mpr he
  have hf : ⌊r⌋₊ ≠ 0 := (Nat.floor_pos.mpr hr).ne'
  have h1 := Nat.pow_log_le_self 2 hf
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊r⌋₊
  constructor
  · have : (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ ≤ r := by
      calc (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ = ((2 ^ Nat.log 2 ⌊r⌋₊ : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ r := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hω] at this
  · have : r < (2 : ℝ) ^ (Nat.log 2 ⌊r⌋₊ + 1) := by
      have h3 : ⌊r⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) := h2
      calc r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
        _ ≤ ((2 ^ (Nat.log 2 ⌊r⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
        _ = _ := by push_cast; ring
    rwa [div_lt_iff₀ hω] at this

lemma level_le {ω e J : ℝ} (hω : 0 < ω) (hJ : |e| ≤ J) {l : ℕ} (h : level ω e = some l) :
    l ≤ nlev ω J := by
  have h1 := (level_spec hω h).1
  have h2 : (2 : ℝ) ^ (l : ℝ) ≤ J / ω := by
    rw [Real.rpow_natCast, le_div_iff₀ hω]; linarith
  have hJ0 : 0 < J / ω := by
    have : 0 < (2 : ℝ) ^ (l : ℝ) := by positivity
    linarith
  have h3 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hJ0).mpr h2
  have h4 := Nat.le_ceil (Real.logb 2 (J / ω))
  exact_mod_cast h3.trans h4

variable {L : ℕ}

lemma mem_coord {P : Fin L → Prop} {x : EuclideanSpace ℂ (Fin L)} :
    x ∈ coord P ↔ ∀ p, ¬ P p → x p = 0 := Iff.rfl

lemma inner_coord {P Q : Fin L → Prop} (h : ∀ p, P p → Q p → False) {x y : EuclideanSpace ℂ (Fin L)}
    (hx : x ∈ coord P) (hy : y ∈ coord Q) : ⟪x, y⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : P p
  · have : ¬ Q p := fun hq => h p hp hq
    simp [hy p this]
  · simp [hx p hp]

lemma single_mem_coord {P : Fin L → Prop} {p : Fin L} (hp : P p) :
    EuclideanSpace.single p (1 : ℂ) ∈ coord P := by
  intro q hq
  have : q ≠ p := fun h => hq (h ▸ hp)
  simp [PiLp.single_apply, this]

end Levels

section Bands

variable {m L : ℕ} (D : DiscreteModel m L) (ω : ℝ)

variable {D ω}

lemma hOne_mem_coord {P : Fin L → Prop} {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ coord P) :
    D.hOne x ∈ coord P := fun p hp => by
  rw [show (D.hOne x) p = D.hOne x p from rfl, DiscreteModel.hOne_apply, hx p hp, mul_zero]

lemma opB_mem {b : Bool × Option ℕ} {P : Fin L → Prop} {x : EuclideanSpace ℂ (Fin L)}
    (hx : x ∈ coord P) : opB D b x ∈ coord P := by
  unfold opB; split_ifs
  · exact zero_mem _
  · exact hOne_mem_coord hx

lemma hybB_mem (b : Bool × Option ℕ) (α : Fin m) : hybB D ω b α ∈ bandSp D ω b := fun p hp => by
  simp [hybB, hp]

lemma kry_le_band (b : Bool × Option ℕ) (d : ℕ) : kry (opB D b) (hybB D ω b) d ≤ bandSp D ω b := by
  refine span_le.mpr ?_
  rintro _ ⟨⟨α, i⟩, rfl⟩
  show ((opB D b) ^ (i : ℕ)) (hybB D ω b α) ∈ bandSp D ω b
  generalize (i : ℕ) = k
  induction k with
  | zero => simpa using hybB_mem b α
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact opB_mem ih

lemma hOne_symm : D.hOne.IsSymmetric := fun x y => by
  simp only [PiLp.inner_apply, DiscreteModel.hOne_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma opB_symm (b : Bool × Option ℕ) : (opB D b).IsSymmetric := by
  unfold opB; split_ifs
  · intro x y; simp
  · exact hOne_symm

variable (D ω)

variable {D ω}

lemma piece_le_band (i : Ix D ω) : piece D ω i ≤ bandSp D ω i.1 := by
  rcases i with ⟨b, d | d⟩
  · exact inf_le_left
  · exact (shell_le_kry _ _ _).trans (kry_le_band _ _)

lemma finrank_V : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = L := finrank_euclideanSpace_fin

lemma piece_orth : Pairwise fun i j : Ix D ω => piece D ω i ⟂ piece D ω j := by
  rintro ⟨b, d⟩ ⟨b', d'⟩ hne
  rw [isOrtho_iff_inner_eq]
  intro x hx y hy
  by_cases hb : b = b'
  · subst hb
    have hd : d ≠ d' := fun h => hne (by rw [h])
    rcases d with _ | d <;> rcases d' with _ | d'
    · exact absurd rfl hd
    · have hy' := kry_mono _ _ (Nat.le_of_lt_succ d'.isLt) (shell_le_kry _ _ _ hy)
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hx.2 y hy')
    · have hx' := kry_mono _ _ (Nat.le_of_lt_succ d.isLt) (shell_le_kry _ _ _ hx)
      exact (Submodule.mem_orthogonal _ _).mp hy.2 x hx'
    · have hdd : (d : ℕ) ≠ d' := fun h => hd (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hdd with h | h
      · exact shell_orth _ _ h hx hy
      · exact inner_eq_zero_symm.mp (shell_orth _ _ h hy hx)
  · refine inner_coord (P := fun p => bandOf D ω p = b) (Q := fun p => bandOf D ω p = b') ?_
      (piece_le_band (b, d) hx) (piece_le_band (b', d') hy)
    intro p h1 h2
    exact hb (Subtype.ext (h1.symm.trans h2))

lemma piece_family :
    OrthogonalFamily ℂ (fun i => piece D ω i) fun i => (piece D ω i).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.mpr piece_orth

lemma piece_internal : DirectSum.IsInternal fun i => piece D ω i := by
  refine piece_family.isInternal_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
  have hperp : ∀ i, ∀ y ∈ piece D ω i, ⟪y, x⟫_ℂ = 0 := fun i y hy =>
    (Submodule.mem_orthogonal _ _).mp hx y (le_iSup (fun i => piece D ω i) i hy)
  rw [Submodule.mem_bot]
  ext p
  set b : bands D ω := ⟨bandOf D ω p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have hK : x ∈ (kry (opB D b) (hybB D ω b) L)ᗮ :=
    mem_kry_orth _ _ fun e he => (Submodule.mem_orthogonal _ _).mpr fun y hy =>
      hperp (b, some ⟨e, Nat.lt_succ_of_le he⟩) y hy
  have hs : EuclideanSpace.single p (1 : ℂ) ∈ bandSp D ω b :=
    single_mem_coord (P := fun q => bandOf D ω q = bandOf D ω p) rfl
  rw [← sup_orthogonal_inf_of_hasOrthogonalProjection (kry_le_band (D := D) (ω := ω) b L)] at hs
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hs
  have h1 := (Submodule.mem_orthogonal _ _).mp hK y hy
  have h2 := hperp (b, none) z ⟨hz.2, hz.1⟩
  have h3 : ⟪EuclideanSpace.single p (1 : ℂ), x⟫_ℂ = 0 := by rw [← hyz, inner_add_left, h1, h2,
    add_zero]
  rw [EuclideanSpace.inner_single_left] at h3
  simpa using h3

/-- **The bandwise Krylov basis.** An orthonormal basis of the bath single-particle space whose
    vectors lie in the pieces: the Krylov shells of every band and the dark remainder. -/
theorem exists_basis : ∃ (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))
    (lab : Fin L → Ix D ω), (∀ k, u k ∈ piece D ω (lab k)) ∧
      ∀ i, (Finset.univ.filter (lab · = i)).card = Module.finrank ℂ (piece D ω i) :=
  ⟨piece_internal.subordinateOrthonormalBasis finrank_V piece_family,
    fun k => piece_internal.subordinateOrthonormalBasisIndex finrank_V k piece_family,
    fun k => piece_internal.subordinateOrthonormalBasis_subordinate finrank_V k piece_family,
    fun i => piece_internal.card_filter_subordinateOrthonormalBasisIndex_eq finrank_V
      piece_family i⟩

end Bands

section Rotation

open Matrix DiscreteModel Exchange

variable {m L : ℕ} (D : DiscreteModel m L)
  (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- Every bath mode is a combination of the rotated modes `a(u_k)`. -/
lemma ann_expand (x : EuclideanSpace ℂ (Fin L)) :
    D.ann x = ∑ k, ⟪u k, x⟫_ℂ • D.ann (u k) := by
  conv_lhs => rw [← u.sum_repr' x]
  rw [map_sum]
  simp only [map_smul]

lemma c_eq_ann (p : Fin L) : D.c p = D.ann (EuclideanSpace.single p 1) := by
  rw [ann_apply, Finset.sum_eq_single p (fun q _ hq => by simp [PiLp.single_apply, hq])
    (by simp)]
  simp

lemma c_expand (p : Fin L) : D.c p = ∑ k, conj (u k p) • D.ann (u k) := by
  rw [c_eq_ann, ann_expand D u]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.inner_single_right, one_mul]

/-- The bath Hamiltonian in the rotated modes: `Σ_p ε_p c_p† c_p = Σ_{jk} M_jk f_j† f_k`. -/
lemma Hbath_rot : D.Hbath = ∑ j, ∑ k, bathMat D u j k • ((D.ann (u j))ᴴ * D.ann (u k)) := by
  have h1 : ∀ p, (D.ε p : ℂ) • ((D.c p)ᴴ * D.c p) = ∑ j, ∑ k,
      ((D.ε p : ℂ) * (u j p * conj (u k p))) • ((D.ann (u j))ᴴ * D.ann (u k)) := by
    intro p
    rw [c_expand D u p, conjTranspose_sum, Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_smul]
    simp
  rw [Hbath]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [bathMat, PiLp.inner_apply, hOne_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma B_rot (α : Fin m) : D.B α = ∑ k, hybMat D u α k • D.ann (u k) := by
  rw [← ann_hybV, ann_expand D u]; rfl

end Rotation

section Fock

open Matrix DiscreteModel Exchange

variable {m L : ℕ}

variable (D : DiscreteModel m L) {u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))}
  {s : Fin L → Bool}

lemma qU_mem (hs : ∀ k p, u k p ≠ 0 → decide (0 < D.ε p) = s k) :
    qU s u ∈ unitary (Matrix (Fin L) (Fin L) ℂ) := by
  have h : qU s u * star (qU s u) = 1 := by
    ext k k'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have ho := orthonormal_iff_ite.mp u.orthonormal
    by_cases hkk : s k = s k'
    · by_cases hk : s k
      · have hk' : s k' = true := hkk ▸ hk
        have := ho k' k
        rw [PiLp.inner_apply] at this
        simp only [qU, star_apply, hk, hk', if_true]
        rw [eq_comm] at this ⊢
        convert this using 2
        · exact eq_comm
      · have hk' : s k' = false := by simpa [hk] using hkk.symm
        have := ho k k'
        rw [PiLp.inner_apply] at this
        simp only [qU, star_apply, hk, hk', Bool.false_eq_true, if_false]
        rw [← this]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [mul_comm]
    · have hne : k ≠ k' := fun h => hkk (h ▸ rfl)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : u k p = 0
      · simp [qU, h1]
      · by_cases h2 : u k' p = 0
        · simp [qU, h2]
        · exact absurd ((hs k p h1).symm.trans (hs k' p h2)) hkk
  exact Matrix.mem_unitaryGroup_iff.mpr h

lemma kron_sum {a b : Type*} [Fintype a] [Fintype b] {ι : Type*} (t : Finset ι) (X : Matrix a a ℂ)
    (Y : ι → Matrix b b ℂ) : X ⊗ₖ (∑ i ∈ t, Y i) = ∑ i ∈ t, X ⊗ₖ Y i := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The Fock-space rotation.** For a basis `u` whose vectors respect the sign classes `s`, a
    unitary on the Fock space fixes the impurity and maps the standard mode `k` to the rotated
    mode `a(u_k)`. -/
theorem exists_fock (hs : ∀ k p, u k p ≠ 0 → decide (0 < D.ε p) = s k) :
    ∃ 𝒰 : Op m L, 𝒰ᴴ * 𝒰 = 1 ∧ 𝒰 * 𝒰ᴴ = 1 ∧ (∀ X : IOp m, 𝒰 * imp X * 𝒰ᴴ = imp X) ∧
      ∀ k, 𝒰 * cs s k * 𝒰ᴴ = D.ann (u k) := by
  obtain ⟨V, h1, h2, h3, -, -⟩ := exists_fock_rotation (qU_mem D hs)
  refine ⟨(1 : IOp m) ⊗ₖ V, ?_, ?_, fun X => ?_, fun k => ?_⟩
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h1, Matrix.one_mul,
      one_kronecker_one]
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h2, Matrix.one_mul,
      one_kronecker_one]
  · rw [imp, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, h2]
  · rw [cs, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ann_apply]
    have hc : ∀ q, u k q • D.c q = u k q • (parity (Fin m) ⊗ₖ
        (if s k then jw q else (jw q)ᴴ)) := by
      intro q
      by_cases hq : u k q = 0
      · simp [hq]
      · rw [c, c₀]
        have := hs k q hq
        by_cases hk : s k
        · rw [hk, decide_eq_true_iff] at this; simp [this, hk]
        · rw [Bool.not_eq_true] at hk
          rw [hk, decide_eq_false_iff_not] at this; simp [this, hk]
    simp_rw [hc, ← kronecker_smul, ← kron_sum]
    congr 1
    by_cases hk : s k
    · simp only [hk, if_true]
      rw [h3]
      simp [qU, hk]
    · simp only [hk, Bool.false_eq_true, if_false]
      have := congrArg conjTranspose (h3 k)
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
        at this
      rw [this, conjTranspose_sum]
      simp [qU, hk, conjTranspose_smul]

/-- Conjugation `X ↦ 𝒰 X 𝒰†`. -/
noncomputable def cj (𝒰 : Op m L) : Op m L →ₗ[ℂ] Op m L where
  toFun X := 𝒰 * X * 𝒰ᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma cj_apply (𝒰 X : Op m L) : cj 𝒰 X = 𝒰 * X * 𝒰ᴴ := rfl

lemma cj_mul {𝒰 : Op m L} (h1 : 𝒰ᴴ * 𝒰 = 1) (X Y : Op m L) : cj 𝒰 (X * Y) = cj 𝒰 X * cj 𝒰 Y := by
  simp only [cj_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc 𝒰ᴴ 𝒰, h1, Matrix.one_mul]

lemma cj_H (𝒰 X : Op m L) : cj 𝒰 Xᴴ = (cj 𝒰 X)ᴴ := by
  simp only [cj_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The Hamiltonian in the rotated basis.** If `𝒰` maps the standard modes to the rotated modes
    `a(u_k)` and fixes the impurity, it maps the model with the rotated amplitudes and bath matrix
    to the Hamiltonian. -/
theorem conj_hamStd {𝒰 : Op m L} (h1 : 𝒰ᴴ * 𝒰 = 1)
    (himp : ∀ X : IOp m, 𝒰 * imp X * 𝒰ᴴ = imp X) (hrot : ∀ k, 𝒰 * cs s k * 𝒰ᴴ = D.ann (u k)) :
    𝒰 * hamStd D.Himp (hybMat D u) (bathMat D u) s * 𝒰ᴴ = D.Ham := by
  have hd : ∀ α, cj 𝒰 (d α) = d α := fun α => by rw [cj_apply, d, himp]
  have hc : ∀ k, cj 𝒰 (cs s k) = D.ann (u k) := fun k => by rw [cj_apply, hrot]
  rw [← cj_apply, hamStd, Ham, Hhyb, Hbath_rot D u]
  simp only [map_add, map_sum, map_smul, cj_mul h1, cj_H, hd, hc]
  rw [cj_apply, himp]
  simp only [B_rot D u]

end Fock

section Form

open Matrix DiscreteModel Exchange

variable {m L : ℕ}

section Exist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [Fintype ι]

lemma kry_zero_op (μ : ι → V) (d : ℕ) : kry 0 μ d = kry 0 μ 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [kry_succ, ih, Submodule.map_zero, sup_bot_eq]

lemma shell_zero_op (μ : ι → V) (d : ℕ) : shell 0 μ (d + 1) = ⊥ := by
  show kry 0 μ (d + 1) ⊓ (kry 0 μ d)ᗮ = ⊥
  rw [kry_zero_op, kry_zero_op μ d, inf_orthogonal_eq_bot]

end Exist

variable {D : DiscreteModel m L} {ω : ℝ}

lemma hybB_mem_kry (b : Bool × Option ℕ) (α : Fin m) :
    hybB D ω b α ∈ kry (opB D b) (hybB D ω b) 0 := by
  simpa using pow_mem_kry (opB D b) (hybB D ω b) (le_refl 0) α

lemma kry_orth_inv {b : Bool × Option ℕ} {x : EuclideanSpace ℂ (Fin L)}
    (hx : x ∈ (kry (opB D b) (hybB D ω b) L)ᗮ) : opB D b x ∈ (kry (opB D b) (hybB D ω b) L)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  rw [← opB_symm b w x]
  refine hx _ ?_
  have := apply_mem_kry_top (opB D b) (hybB D ω b) (x := w) (by rwa [finrank_V])
  rwa [finrank_V] at this

lemma shell_le_kry_top (b : Bool × Option ℕ) (e : Fin (L + 1)) :
    shell (opB D b) (hybB D ω b) e ≤ kry (opB D b) (hybB D ω b) L :=
  (shell_le_kry _ _ _).trans (kry_mono _ _ (Nat.le_of_lt_succ e.isLt))

lemma inner_hybB_piece {i : Ix D ω} {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ piece D ω i)
    (hi : i.2.map Fin.val ≠ some 0) (α : Fin m) : ⟪x, hybB D ω i.1 α⟫_ℂ = 0 := by
  obtain ⟨b, _ | e⟩ := i
  · have h1 := kry_mono (opB D b) (hybB D ω b) (Nat.zero_le L) (hybB_mem_kry b α)
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hx.2 _ h1)
  · have he : 0 < (e : ℕ) := Nat.pos_of_ne_zero fun h => hi (by simp [h])
    exact inner_eq_zero_symm.mp (shell_orth _ _ he (hybB_mem_kry b α) hx)

lemma inner_hOne_band {b b' : Bool × Option ℕ} (h : b ≠ b') {x y : EuclideanSpace ℂ (Fin L)}
    (hx : x ∈ bandSp D ω b) (hy : y ∈ bandSp D ω b') : ⟪y, D.hOne x⟫_ℂ = 0 :=
  inner_coord (P := fun p => bandOf D ω p = b') (Q := fun p => bandOf D ω p = b)
    (fun p h1 h2 => h (h2.symm.trans h1)) hy (hOne_mem_coord hx)

lemma inner_hOne_piece {i j : Ix D ω} {x y : EuclideanSpace ℂ (Fin L)} (hx : x ∈ piece D ω i)
    (hy : y ∈ piece D ω j) (hb : i.1 = j.1) (hard : (i.1 : Bool × Option ℕ).2 ≠ none)
    (hne : ⟪y, D.hOne x⟫_ℂ ≠ 0) :
    (i.2 = none ↔ j.2 = none) ∧
      ∀ e e' : Fin (L + 1), i.2 = some e → j.2 = some e' → (e : ℕ) ≤ e' + 1 ∧ (e' : ℕ) ≤ e + 1 := by
  obtain ⟨b, ei⟩ := i
  obtain ⟨b', ej⟩ := j
  obtain rfl : b = b' := hb
  have hop : opB D b = D.hOne := by unfold opB; rw [if_neg hard]
  rcases ei with _ | e <;> rcases ej with _ | e'
  · simp
  · exfalso; apply hne
    have h1 : D.hOne x ∈ (kry (opB D b) (hybB D ω b) L)ᗮ := by rw [← hop]; exact kry_orth_inv hx.2
    exact (Submodule.mem_orthogonal _ _).mp h1 y (shell_le_kry_top b e' hy)
  · exfalso; apply hne
    have h1 : D.hOne x ∈ kry (opB D b) (hybB D ω b) L := by
      rw [← hop]
      have := apply_mem_kry_top (opB D b) (hybB D ω b) (x := x)
        (by rw [finrank_V]; exact shell_le_kry_top b e hx)
      rwa [finrank_V] at this
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy.2 _ h1)
  · refine ⟨by simp, fun f f' hf hf' => ?_⟩
    obtain rfl := Option.some_inj.mp hf
    obtain rfl := Option.some_inj.mp hf'
    by_contra hc
    apply hne
    rcases (by omega : (e : ℕ) + 2 ≤ e' ∨ (e' : ℕ) + 2 ≤ e) with h | h
    · rw [← hop]; exact inner_shell_eq_zero _ _ h hx hy
    · have := inner_shell_eq_zero _ _ h hy hx
      rw [hop] at this
      rw [← hOne_symm, ← inner_conj_symm, this, map_zero]

lemma piece_soft {i : Ix D ω} (hs : (i.1 : Bool × Option ℕ).2 = none) {e : Fin (L + 1)}
    (hi : i.2 = some e) (he : (e : ℕ) ≠ 0) {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ piece D ω i) :
    x = 0 := by
  obtain ⟨b, ei⟩ := i
  obtain rfl := hi
  have hop : opB D b = 0 := by unfold opB; rw [if_pos hs]
  obtain ⟨d, hd⟩ : ∃ d, (e : ℕ) = d + 1 := ⟨(e : ℕ) - 1, by omega⟩
  change x ∈ shell (opB D b) (hybB D ω b) e at hx
  rw [hop, hd, shell_zero_op] at hx
  exact (Submodule.mem_bot ℂ).mp hx

/-- **Existence of the bandwise Krylov form** for every discrete impurity model and every
    threshold `ω`. -/
theorem exists_krylovForm (D : DiscreteModel m L) (ω : ℝ) : Nonempty (KrylovForm D ω) := by
  obtain ⟨u, lab, hu, hcard⟩ := exists_basis (D := D) (ω := ω)
  have hsupp : ∀ k p, u k p ≠ 0 → bandOf D ω p = ((lab k).1 : Bool × Option ℕ) :=
    fun k p hp => by
      by_contra h
      exact hp (piece_le_band (lab k) (hu k) p h)
  have hs : ∀ k p, u k p ≠ 0 → decide (0 < D.ε p) = ((lab k).1 : Bool × Option ℕ).1 :=
    fun k p hp => by rw [← hsupp k p hp]; rfl
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_fock D hs
  have hnz : ∀ k, u k ≠ 0 := fun k h => by
    have := u.orthonormal.1 k
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hblock : ∀ j k, bathMat D u j k ≠ 0 → (lab j).1 = (lab k).1 := fun j k hjk => by
    by_contra hne
    exact hjk (inner_hOne_band (fun h => hne (Subtype.ext h)) (piece_le_band _ (hu j))
      (piece_le_band _ (hu k)))
  refine ⟨⟨u, fun k => (lab k).1, fun k => (lab k).2.map Fin.val, U, h1, h2, h3, h4, hsupp,
    fun j k h => congrArg Subtype.val (hblock j k h), fun α k hk => ?_, fun j k hjk hj => ?_,
    fun k hk => ?_, fun b d => ?_⟩⟩
  · by_contra hd
    apply hk
    have e1 : hybMat D u α k = ⟪u k, hybB D ω (lab k).1 α⟫_ℂ := by
      rw [hybMat, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : u k p = 0
      · simp [hp]
      · simp [hybB, hsupp k p hp, hybV]
    rw [e1]
    exact inner_hybB_piece (hu k) hd α
  · obtain ⟨c1, c2⟩ := inner_hOne_piece (hu j) (hu k) (hblock j k hjk) hj hjk
    refine ⟨by simpa using c1, fun d d' hd hd' => ?_⟩
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hd'
    exact c2 e e' he he'
  · rcases h : (lab k).2 with _ | e
    · left; simp [h]
    · right
      by_contra hne
      have he : (e : ℕ) ≠ 0 := fun h0 => hne (by simp [h, h0])
      exact hnz k (piece_soft hk h he (hu k))
  · by_cases hex : ∃ k, ((lab k).1 : Bool × Option ℕ) = b ∧ (lab k).2.map Fin.val = some d
    · obtain ⟨k₀, hb₀, hd₀⟩ := hex
      obtain ⟨e₀, he₀, hde⟩ := Option.map_eq_some_iff.mp hd₀
      have hsub : (Finset.univ.filter fun k => ((lab k).1 : Bool × Option ℕ) = b ∧
          (lab k).2.map Fin.val = some d) ⊆ Finset.univ.filter (lab · = ((lab k₀).1, some e₀)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        obtain ⟨e, he, hed⟩ := Option.map_eq_some_iff.mp hk.2
        refine Prod.ext (Subtype.ext (hk.1.trans hb₀.symm)) ?_
        rw [he, Fin.ext (hed.trans hde.symm)]
      refine (Finset.card_le_card hsub).trans ?_
      rw [hcard]
      exact (finrank_shell_le _ _ _).trans (by simp)
    · push_neg at hex
      rw [Finset.card_eq_zero.mpr]
      · exact Nat.zero_le _
      · exact Finset.filter_eq_empty_iff.mpr fun k _ h => hex k h.1 h.2

end Form

section Derived

open Matrix DiscreteModel Exchange

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ}

lemma re_inner_hOne (x : EuclideanSpace ℂ (Fin L)) :
    (⟪x, D.hOne x⟫_ℂ).re = ∑ p, D.ε p * ‖x p‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hOne_apply, RCLike.inner_apply', ← mul_assoc, mul_comm _ (D.ε p : ℂ), mul_assoc,
    Complex.re_ofReal_mul]
  congr 1
  rw [RCLike.conj_mul]
  norm_cast

lemma norm_hOne_le {P : Fin L → Prop} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ p, P p → |D.ε p| ≤ c)
    {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ coord P) : ‖D.hOne x‖ ≤ c * ‖x‖ := by
  have h : ‖D.hOne x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [hOne_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hp : P p
    · have := hc p hp
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (D.ε p), sq_abs (D.ε p)])
        (sq_nonneg _)
    · rw [hx p hp]; simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

lemma re_inner_hOne_ge {P : Fin L → Prop} {c : ℝ} (hc : ∀ p, P p → c ≤ D.ε p)
    {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ coord P) : c * ‖x‖ ^ 2 ≤ (⟪x, D.hOne x⟫_ℂ).re := by
  rw [re_inner_hOne, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : P p
  · exact mul_le_mul_of_nonneg_right (hc p hp) (sq_nonneg _)
  · rw [hx p hp]; simp

lemma re_inner_hOne_le {P : Fin L → Prop} {c : ℝ} (hc : ∀ p, P p → D.ε p ≤ c)
    {x : EuclideanSpace ℂ (Fin L)} (hx : x ∈ coord P) : (⟪x, D.hOne x⟫_ℂ).re ≤ c * ‖x‖ ^ 2 := by
  rw [re_inner_hOne, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : P p
  · exact mul_le_mul_of_nonneg_right (hc p hp) (sq_nonneg _)
  · rw [hx p hp]; simp

lemma bandOf_bounds (hω : 0 < ω) {p : Fin L} {s : Bool} {ℓ : ℕ} (h : bandOf D ω p = (s, some ℓ)) :
    2 ^ ℓ * ω ≤ |D.ε p| ∧ |D.ε p| ≤ 2 ^ (ℓ + 1) * ω ∧ (s = true ↔ 0 < D.ε p) := by
  simp only [bandOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := level_spec hω h.2
  refine ⟨h1, h2.le, ?_⟩
  rw [← h.1]; simp

section Vec

variable (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- The single-particle vector `Σ_k x_k u_k`. -/
noncomputable def vl (x : Fin L → ℂ) : EuclideanSpace ℂ (Fin L) := ∑ k, x k • u k

/-- The single-particle vector `Σ_k conj (x_k) u_k`. -/
noncomputable def vc (x : Fin L → ℂ) : EuclideanSpace ℂ (Fin L) := ∑ k, conj (x k) • u k

lemma norm_vl (x : Fin L → ℂ) : ‖vl u x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  have : vl u x = u.repr.symm (WithLp.toLp 2 x) := by rw [← u.sum_repr_symm]; rfl
  rw [this, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]

lemma norm_vc (x : Fin L → ℂ) : ‖vc u x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  have : vc u x = vl u (fun k => conj (x k)) := rfl
  rw [this, norm_vl]
  simp

lemma form_bathMat (y z : Fin L → ℂ) :
    star y ⬝ᵥ (bathMat D u *ᵥ z) = ⟪vc u z, D.hOne (vc u y)⟫_ℂ := by
  simp only [vc, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, mulVec, bathMat, Pi.star_apply, Finset.mul_sum, RCLike.star_def,
    RCLike.conj_conj]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma form_bathMatT (y z : Fin L → ℂ) :
    star y ⬝ᵥ ((bathMat D u)ᵀ *ᵥ z) = ⟪vl u y, D.hOne (vl u z)⟫_ℂ := by
  simp only [vl, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, mulVec, bathMat, transpose_apply, Pi.star_apply, Finset.mul_sum,
    RCLike.star_def]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma bathMat_star (j k : Fin L) : star (bathMat D u k j) = bathMat D u j k := by
  simp only [bathMat, RCLike.star_def, inner_conj_symm]
  exact hOne_symm _ _

end Vec

namespace KrylovForm

variable (K : KrylovForm D ω)

/-- **The Hamiltonian in Krylov form.** The induced Fock unitary maps the model written in the
    standard modes, with the rotated amplitudes and bath matrix, to the Hamiltonian. -/
theorem ham : K.U * hamStd D.Himp (hybMat D K.u) (bathMat D K.u) K.sgn * K.Uᴴ = D.Ham :=
  conj_hamStd D K.U_left K.U_imp K.U_mode

lemma u_mem (k : Fin L) : K.u k ∈ bandSp D ω (K.band k) := fun p hp => by
  by_contra h
  exact hp (K.supp k p h)

lemma u_ne (k : Fin L) : ∃ p, K.u k p ≠ 0 := by
  by_contra h
  push_neg at h
  have h1 : K.u k = 0 := PiLp.ext h
  have := K.u.orthonormal.1 k
  rw [h1, norm_zero] at this
  exact zero_ne_one this

lemma bathMat_eq_zero {j k : Fin L} (h : K.band j ≠ K.band k) : bathMat D K.u j k = 0 := by
  by_contra h0
  exact h (K.block j k h0)

lemma bathMat_sgn {j k : Fin L} (h : K.sgn j ≠ K.sgn k) : bathMat D K.u j k = 0 :=
  K.bathMat_eq_zero fun hb => h (by simp only [sgn, hb])

/-- The bath couples only neighbouring depths. -/
lemma depth_tri {a b : Fin L} (h : bathMat D K.u a b ≠ 0) :
    K.depth a ≤ K.depth b + 1 ∧ K.depth b ≤ K.depth a + 1 := by
  by_cases hs : (K.band a).2 = none
  · have hb : (K.band b).2 = none := by rw [← K.block a b h]; exact hs
    rcases K.soft a hs with ha | ha <;> rcases K.soft b hb with hb' | hb' <;>
      simp [depth, ha, hb']
  · obtain ⟨c1, c2⟩ := K.chain a b h hs
    cases ha : K.dep a with
    | none => have hb := c1.mp ha; simp [depth, ha, hb]
    | some d =>
      cases hb : K.dep b with
      | none => exact absurd (c1.mpr hb) (by simp [ha])
      | some d' =>
        have := c2 d d' ha hb
        simp only [depth, ha, hb, Option.getD_some]
        omega

lemma qmat_herm : K.qmat.IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, qmat]
  by_cases hj : K.sgn j <;> by_cases hk : K.sgn k
  · simp [hj, hk, bathMat_star]
  · simp [hj, hk, K.bathMat_sgn (j := k) (k := j) (by simp [hj, hk]),
      K.bathMat_sgn (j := j) (k := k) (by simp [hj, hk])]
  · simp [hj, hk, K.bathMat_sgn (j := k) (k := j) (by simp [hj, hk]),
      K.bathMat_sgn (j := j) (k := k) (by simp [hj, hk])]
  · simp [hj, hk, bathMat_star]

lemma qmat_tri {j k : Fin L} (h : K.qmat j k ≠ 0) :
    K.depth j ≤ K.depth k + 1 ∧ K.depth k ≤ K.depth j + 1 := by
  unfold qmat at h
  split_ifs at h
  · exact K.depth_tri h
  · exact (K.depth_tri (neg_ne_zero.mp h)).symm

/-- The particle-like part of a coefficient vector. -/
def pp (x : Fin L → ℂ) : Fin L → ℂ := fun k => if K.sgn k then x k else 0

/-- The hole-like part of a coefficient vector. -/
def nn (x : Fin L → ℂ) : Fin L → ℂ := fun k => if K.sgn k then 0 else x k

lemma form_qmat (y z : Fin L → ℂ) :
    star y ⬝ᵥ (K.qmat *ᵥ z) = star (K.pp y) ⬝ᵥ (bathMat D K.u *ᵥ K.pp z) -
      star (K.nn y) ⬝ᵥ ((bathMat D K.u)ᵀ *ᵥ K.nn z) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [qmat, pp, nn, Pi.star_apply, transpose_apply]
  by_cases hj : K.sgn j <;> by_cases hk : K.sgn k
  · simp [hj, hk]
  · simp [hj, hk, K.bathMat_sgn (j := j) (k := k) (by simp [hj, hk])]
  · simp [hj, hk, K.bathMat_sgn (j := k) (k := j) (by simp [hj, hk])]
  · simp [hj, hk]

lemma sum_pp_nn (x : Fin L → ℂ) :
    ∑ k, ‖K.pp x k‖ ^ 2 + ∑ k, ‖K.nn x k‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pp, nn]
  split_ifs <;> simp

lemma vl_mem {P : Fin L → Prop} {x : Fin L → ℂ} (hx : ∀ k, x k ≠ 0 → K.u k ∈ coord P) :
    vl K.u x ∈ coord P :=
  Submodule.sum_mem _ fun k _ => by
    by_cases h : x k = 0
    · simp [h]
    · exact Submodule.smul_mem _ _ (hx k h)

lemma vc_mem {P : Fin L → Prop} {x : Fin L → ℂ} (hx : ∀ k, x k ≠ 0 → K.u k ∈ coord P) :
    vc K.u x ∈ coord P :=
  K.vl_mem (x := fun k => conj (x k)) fun k h => hx k (by simpa using h)

lemma u_mem_coord {k : Fin L} {P : Fin L → Prop}
    (h : ∀ p, K.u k p ≠ 0 → P p) : K.u k ∈ coord P := fun p hp => by
  by_contra h0
  exact hp (h p h0)

lemma two_mul_le_sqrt (a b c d : ℝ) :
    a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a * d - b * c)]

/-- The quasi-particle bath matrix is bounded by `c` on modes whose energies are at most `c` in
    absolute value. -/
theorem form_qmat_le {c : ℝ} (hc0 : 0 ≤ c) {Q : Fin L → Prop}
    (hQ : ∀ k p, Q k → K.u k p ≠ 0 → |D.ε p| ≤ c) {y z : Fin L → ℂ}
    (hy : ∀ k, ¬ Q k → y k = 0) (hz : ∀ k, ¬ Q k → z k = 0) :
    ‖star y ⬝ᵥ (K.qmat *ᵥ z)‖ ≤ c * √(∑ k, ‖y k‖ ^ 2) * √(∑ k, ‖z k‖ ^ 2) := by
  set P : Fin L → Prop := fun p => |D.ε p| ≤ c
  have hmem : ∀ x : Fin L → ℂ, (∀ k, ¬ Q k → x k = 0) → ∀ k, x k ≠ 0 → K.u k ∈ coord P :=
    fun x hx k hk => K.u_mem_coord fun p hp => hQ k p (by by_contra h; exact hk (hx k h)) hp
  have hpp : ∀ x : Fin L → ℂ, (∀ k, ¬ Q k → x k = 0) → ∀ k, K.pp x k ≠ 0 → K.u k ∈ coord P :=
    fun x hx k hk => hmem x hx k (by simp only [pp] at hk; split_ifs at hk <;> simp_all)
  have hnn : ∀ x : Fin L → ℂ, (∀ k, ¬ Q k → x k = 0) → ∀ k, K.nn x k ≠ 0 → K.u k ∈ coord P :=
    fun x hx k hk => hmem x hx k (by simp only [nn] at hk; split_ifs at hk <;> simp_all)
  have hb : ∀ v ∈ coord P, ‖D.hOne v‖ ≤ c * ‖v‖ := fun v hv => norm_hOne_le hc0 (fun p hp => hp) hv
  rw [form_qmat, form_bathMat, form_bathMatT]
  have e1 : ‖⟪vc K.u (K.pp z), D.hOne (vc K.u (K.pp y))⟫_ℂ‖ ≤
      c * (‖vc K.u (K.pp y)‖ * ‖vc K.u (K.pp z)‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := hb _ (K.vc_mem (hpp y hy))
    nlinarith [norm_nonneg (vc K.u (K.pp z)), norm_nonneg (vc K.u (K.pp y))]
  have e2 : ‖⟪vl K.u (K.nn y), D.hOne (vl K.u (K.nn z))⟫_ℂ‖ ≤
      c * (‖vl K.u (K.nn y)‖ * ‖vl K.u (K.nn z)‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := hb _ (K.vl_mem (hnn z hz))
    nlinarith [norm_nonneg (vl K.u (K.nn z)), norm_nonneg (vl K.u (K.nn y))]
  have e3 := two_mul_le_sqrt ‖vc K.u (K.pp y)‖ ‖vc K.u (K.pp z)‖ ‖vl K.u (K.nn y)‖
    ‖vl K.u (K.nn z)‖
  rw [norm_vc, norm_vc, norm_vl, norm_vl, sum_pp_nn, sum_pp_nn] at e3
  calc ‖_ - _‖ ≤ _ := norm_sub_le _ _
    _ ≤ c * (‖vc K.u (K.pp y)‖ * ‖vc K.u (K.pp z)‖ + ‖vl K.u (K.nn y)‖ * ‖vl K.u (K.nn z)‖) := by
        linarith
    _ ≤ c * (√(∑ k, ‖y k‖ ^ 2) * √(∑ k, ‖z k‖ ^ 2)) := mul_le_mul_of_nonneg_left e3 hc0
    _ = _ := by ring

/-- On the modes of a hard level `ℓ`, the quasi-particle bath matrix is at least `2^ℓ ω`. -/
theorem form_qmat_ge (hω : 0 < ω) (ℓ : ℕ) {x : Fin L → ℂ}
    (hx : ∀ k, (K.band k).2 ≠ some ℓ → x k = 0) :
    2 ^ ℓ * ω * ∑ k, ‖x k‖ ^ 2 ≤ (star x ⬝ᵥ (K.qmat *ᵥ x)).re := by
  rw [form_qmat, form_bathMat, form_bathMatT, Complex.sub_re]
  have hband : ∀ k, x k ≠ 0 → (K.band k).2 = some ℓ := fun k hk => by
    by_contra h; exact hk (hx k h)
  have h1 : 2 ^ ℓ * ω * ‖vc K.u (K.pp x)‖ ^ 2 ≤
      (⟪vc K.u (K.pp x), D.hOne (vc K.u (K.pp x))⟫_ℂ).re := by
    refine re_inner_hOne_ge (P := fun p => bandOf D ω p = (true, some ℓ)) ?_ (K.vc_mem ?_)
    · intro p hp
      obtain ⟨h1, -, h3⟩ := bandOf_bounds hω hp
      have := h3.mp rfl
      rwa [abs_of_pos this] at h1
    · intro k hk
      simp only [pp] at hk
      split_ifs at hk with hs
      · refine K.u_mem_coord fun p hp => ?_
        rw [K.supp k p hp]
        exact Prod.ext hs (hband k hk)
      · exact absurd rfl hk
  have h2 : (⟪vl K.u (K.nn x), D.hOne (vl K.u (K.nn x))⟫_ℂ).re ≤
      -(2 ^ ℓ * ω) * ‖vl K.u (K.nn x)‖ ^ 2 := by
    refine re_inner_hOne_le (P := fun p => bandOf D ω p = (false, some ℓ)) ?_ (K.vl_mem ?_)
    · intro p hp
      obtain ⟨h1, -, h3⟩ := bandOf_bounds hω hp
      have : ¬ 0 < D.ε p := fun h => by simpa using h3.mpr h
      rw [abs_of_nonpos (not_lt.mp this)] at h1
      linarith
    · intro k hk
      simp only [nn] at hk
      split_ifs at hk with hs
      · exact absurd rfl hk
      · refine K.u_mem_coord fun p hp => ?_
        rw [K.supp k p hp]
        exact Prod.ext (by simpa [sgn] using hs) (hband k hk)
  rw [norm_vc] at h1
  rw [norm_vl] at h2
  have h3 : 2 ^ ℓ * ω * ∑ k, ‖x k‖ ^ 2 =
      2 ^ ℓ * ω * ∑ k, ‖K.pp x k‖ ^ 2 + 2 ^ ℓ * ω * ∑ k, ‖K.nn x k‖ ^ 2 := by
    rw [← K.sum_pp_nn x]; ring
  linarith

/-- **Lemma 3.2 (weighted positivity) for the Krylov form.** On the modes of a hard level `ℓ`,
    `Re (e^{-tD} Q e^{tD}) ≥ 2^ℓ ω / 2` for `|t| ≤ 1/4` and depth weights that change by at most
    one per shell. -/
theorem pos (hω : 0 < ω) (ℓ : ℕ) {w : ℕ → ℝ} (hw : ∀ d, |w (d + 1) - w d| ≤ 1) {t : ℝ}
    (ht : |t| ≤ 1 / 4) {x : Fin L → ℂ} (hx : ∀ k, (K.band k).2 ≠ some ℓ → x k = 0) :
    2 ^ ℓ * ω / 2 * ∑ k, ‖x k‖ ^ 2 ≤
      (star x ⬝ᵥ ((wexp K.depth w (-t) * K.qmat * wexp K.depth w t) *ᵥ x)).re := by
  refine weighted_pos K.qmat_herm (fun j k h => K.qmat_tri h) (Q := fun k => (K.band k).2 = some ℓ)
    (by positivity) (fun x hx => K.form_qmat_ge hω ℓ hx) (fun y z hy hz => ?_) hw ht hx
  have h := K.form_qmat_le (c := 2 ^ (ℓ + 1) * ω) (by positivity)
    (Q := fun k => (K.band k).2 = some ℓ) (fun k p hk hp => ?_) hy hz
  · rw [pow_succ] at h; linarith
  · have hb := K.supp k p hp
    rw [show K.band k = (K.sgn k, some ℓ) from Prod.ext rfl hk] at hb
    exact (bandOf_bounds hω hb).2.1

/-- The quasi-particle bath matrix is bounded by the bandwidth. -/
theorem form_qmat_le_J {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) (y z : Fin L → ℂ) :
    ‖star y ⬝ᵥ (K.qmat *ᵥ z)‖ ≤ J * √(∑ k, ‖y k‖ ^ 2) * √(∑ k, ‖z k‖ ^ 2) :=
  K.form_qmat_le hJ0 (Q := fun _ => True) (fun _ p _ _ => hJ p) (fun _ h => absurd trivial h)
    (fun _ h => absurd trivial h)

/-- **Eq. (3.9).** Every hard level is at most `⌈log₂ (J / ω)⌉`. -/
theorem level_le_nlev (hω : 0 < ω) {J : ℝ} (hJ : ∀ p, |D.ε p| ≤ J) {k : Fin L} {ℓ : ℕ}
    (h : (K.band k).2 = some ℓ) : ℓ ≤ nlev ω J := by
  obtain ⟨p, hp⟩ := K.u_ne k
  have : level ω (D.ε p) = some ℓ := (congrArg Prod.snd (K.supp k p hp)).trans h
  exact level_le hω (hJ p) this

/-- **Appendix A.2.** If the soft levels are exactly zero, the soft modes decouple from the bath. -/
theorem bathMat_soft (h0 : ∀ p, |D.ε p| < ω → D.ε p = 0) {j : Fin L} (hj : (K.band j).2 = none)
    (k : Fin L) : bathMat D K.u j k = 0 := by
  have : D.hOne (K.u j) = 0 := by
    ext p
    rw [hOne_apply]
    by_cases hp : K.u j p = 0
    · simp [hp]
    · have : level ω (D.ε p) = none := (congrArg Prod.snd (K.supp j p hp)).trans hj
      rw [h0 p (level_eq_none.mp this)]; simp
  simp [bathMat, this]

/-- The soft modes have energies below `ω`. -/
theorem norm_hOne_soft {j : Fin L} (hj : (K.band j).2 = none) : ‖D.hOne (K.u j)‖ ≤ ω := by
  have hω : 0 ≤ ω := by
    obtain ⟨p, hp⟩ := K.u_ne j
    have : level ω (D.ε p) = none := (congrArg Prod.snd (K.supp j p hp)).trans hj
    exact (abs_nonneg _).trans (level_eq_none.mp this).le
  have := norm_hOne_le (P := fun p => (bandOf D ω p).2 = none) hω
    (fun p hp => (level_eq_none.mp hp).le)
    (K.u_mem_coord fun p hp => by rw [K.supp j p hp]; exact hj)
  rwa [K.u.orthonormal.1 j, mul_one] at this

lemma depth_one {i j : Fin L} (hi : 2 ≤ K.depth i) (hj : K.depth j = 0) :
    bathMat D K.u i j = 0 := by
  by_contra h
  have := K.depth_tri h
  omega

/-- **Eq. (3.16).** `ξ_ℓ ≤ 8 m ω_ℓ²`. -/
theorem xi_le (hω : 0 < ω) (ℓ : ℕ) : K.xi ℓ ≤ 8 * m * (2 ^ ℓ * ω) ^ 2 := by
  set F := Finset.univ.filter fun i => (K.band i).2 = some ℓ ∧ 1 ≤ K.depth i
  set G := Finset.univ.filter fun j => K.depth j = 0
  set F1 := Finset.univ.filter fun i => (K.band i).2 = some ℓ ∧ K.dep i = some 1
  have hF1 : F1 ⊆ F := fun i hi => by
    simp only [F1, F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, by simp [depth, hi.2]⟩
  have hzero : ∀ i ∈ F, i ∉ F1 → ∑ j ∈ G, ‖bathMat D K.u i j‖ ^ 2 = 0 := by
    intro i hi hi1
    simp only [F1, F, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi hi1
    have h2 : 2 ≤ K.depth i := by
      have := hi1 hi.1
      cases hd : K.dep i with
      | none => simp [depth, hd] at hi
      | some d =>
        simp only [depth, hd, Option.getD_some] at hi ⊢
        rw [hd] at this
        have : d ≠ 1 := fun h => this (by rw [h])
        omega
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [K.depth_one h2 hj]
  have hrow : ∀ i, ∑ j ∈ G, ‖bathMat D K.u i j‖ ^ 2 ≤ ‖D.hOne (K.u i)‖ ^ 2 := by
    intro i
    rw [← K.u.sum_sq_norm_inner_right (D.hOne (K.u i))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have hnorm : ∀ i ∈ F1, ‖D.hOne (K.u i)‖ ^ 2 ≤ 4 * (2 ^ ℓ * ω) ^ 2 := by
    intro i hi
    simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := norm_hOne_le (P := fun p => (bandOf D ω p).2 = some ℓ) (c := 2 ^ (ℓ + 1) * ω)
      (by positivity) (fun p hp => (bandOf_bounds hω (s := (bandOf D ω p).1)
        (Prod.ext rfl hp)).2.1)
      (K.u_mem_coord fun p hp => by rw [K.supp i p hp]; exact hi.1)
    rw [K.u.orthonormal.1 i, mul_one] at this
    have h0 := norm_nonneg (D.hOne (K.u i))
    calc ‖D.hOne (K.u i)‖ ^ 2 ≤ (2 ^ (ℓ + 1) * ω) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = _ := by ring
  have hcard : F1.card ≤ 2 * m := by
    have hsub : F1 ⊆ (Finset.univ.filter fun k => K.band k = (true, some ℓ) ∧ K.dep k = some 1) ∪
        (Finset.univ.filter fun k => K.band k = (false, some ℓ) ∧ K.dep k = some 1) := by
      intro i hi
      simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      cases hs : (K.band i).1
      · right; exact ⟨Prod.ext hs hi.1, hi.2⟩
      · left; exact ⟨Prod.ext hs hi.1, hi.2⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := K.shell_card (true, some ℓ) 1
    have h2 := K.shell_card (false, some ℓ) 1
    omega
  calc K.xi ℓ = ∑ i ∈ F1, ∑ j ∈ G, ‖bathMat D K.u i j‖ ^ 2 :=
        (Finset.sum_subset hF1 hzero).symm
    _ ≤ ∑ i ∈ F1, 4 * (2 ^ ℓ * ω) ^ 2 :=
        Finset.sum_le_sum fun i hi => (hrow i).trans (hnorm i hi)
    _ = F1.card * (4 * (2 ^ ℓ * ω) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * m : ℕ) * (4 * (2 ^ ℓ * ω) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by push_cast; ring

/-- **Eq. (3.17).** `κ = Σ_ℓ ξ_ℓ / ω_ℓ² ≤ 8 m (N + 1)` over the levels `ℓ ≤ N`. -/
theorem kappa_le (hω : 0 < ω) (N : ℕ) :
    ∑ ℓ ∈ Finset.range (N + 1), K.xi ℓ / (2 ^ ℓ * ω) ^ 2 ≤ 8 * m * ((N : ℝ) + 1) := by
  have h : ∀ ℓ ∈ Finset.range (N + 1), K.xi ℓ / (2 ^ ℓ * ω) ^ 2 ≤ (8 * m : ℝ) := fun ℓ _ =>
    (div_le_iff₀ (by positivity)).mpr (K.xi_le hω ℓ)
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end KrylovForm

end Derived

end ImpurityComplexity.Jiang
