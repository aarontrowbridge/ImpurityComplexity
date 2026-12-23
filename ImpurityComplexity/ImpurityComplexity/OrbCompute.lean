import ImpurityComplexity.OrbData
import ImpurityComplexity.ArithmeticCost
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Chebyshev

/-!
# Orthonormal orbitals by arithmetic

`exists_pivots`: greedy complete pivoting on overlaps `G ≥ 0` picks `M ≤ N` channels `p` whose
overlaps `G_II` are at least `ϑ / ((N + 1) 4^N)`; every `T` with `T G_II Tᴴ = 1` gives rows `T E_I`
with remainder at most `ϑ`. `orb_compute`: for overlaps `Gt` close to `G` the rows `nsRows`, where a
Newton–Schulz iteration replaces `G̃_II^{-1/2}`, are close to such rows. `cost_nsRows`: they take at
most `(k + 2) 8 (N + 1)³` operations, with products and rational constants only.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ComplexConjugate
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace MatrixOrder

variable {N M : ℕ}

/-! ## Selected channels -/

/-- The rows `E_I` that select the channels `p`. -/
def sel (p : Fin M → Fin N) : Matrix (Fin M) (Fin N) ℂ := fun j c => if p j = c then 1 else 0

lemma sel_mul (p : Fin M → Fin N) {α : Type*} (X : Matrix (Fin N) α ℂ) :
    sel p * X = X.submatrix p id := by
  ext j a; simp [sel, Matrix.mul_apply]

lemma mul_sel_H (p : Fin M → Fin N) {α : Type*} (X : Matrix α (Fin N) ℂ) :
    X * (sel p)ᴴ = X.submatrix id p := by
  ext a j; simp [sel, Matrix.mul_apply, conjTranspose_apply, apply_ite]

lemma sel_gram (p : Fin M → Fin N) (G : Matrix (Fin N) (Fin N) ℂ) :
    sel p * G * (sel p)ᴴ = G.submatrix p p := by
  rw [sel_mul, mul_sel_H]; rfl

/-! ## Greedy pivots -/

section piv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : Matrix (Fin N) (Fin N) ℂ} {ϑ : ℝ}

/-- A partial Cholesky factorization with pivots `p`: `G = L Lᴴ + ⟪w c, w c'⟫`, the residuals
    `w` vanish at the pivots, `L` is triangular on the pivots and each column is largest at its
    pivot. -/
structure Piv (G : Matrix (Fin N) (Fin N) ℂ) (ϑ : ℝ) (p : Fin M → Fin N)
    (L : Matrix (Fin N) (Fin M) ℂ) (w : Fin N → E) : Prop where
  eq : ∀ c c', G c c' = (L * Lᴴ) c c' + ⟪w c, w c'⟫_ℂ
  zero : ∀ j, w (p j) = 0
  tri : ∀ j l, j < l → L (p j) l = 0
  big : ∀ l, ϑ < ‖L (p l) l‖ ^ 2
  max : ∀ c l, ‖L c l‖ ≤ ‖L (p l) l‖

variable {p : Fin M → Fin N} {L : Matrix (Fin N) (Fin M) ℂ} {w : Fin N → E}

lemma Piv.inj (h : Piv G ϑ p L w) (hϑ : 0 ≤ ϑ) : Function.Injective p := by
  have key : ∀ j l, j < l → p j ≠ p l := fun j l hjl he => by
    have h1 := h.big l
    rw [← he, h.tri j l hjl, norm_zero] at h1
    nlinarith
  intro j l he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key j l h1 he
  · exact key l j h1 he.symm

lemma Piv.le (h : Piv G ϑ p L w) (hϑ : 0 ≤ ϑ) : M ≤ N := by
  simpa using Fintype.card_le_of_injective p (h.inj hϑ)

lemma inner_deflate {e : E} (he : ⟪e, e⟫_ℂ = 1) (x y : E) :
    ⟪x - ⟪e, x⟫_ℂ • e, y - ⟪e, y⟫_ℂ • e⟫_ℂ = ⟪x, y⟫_ℂ - ⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, he, inner_conj_symm]
  ring

/-- One more pivot: the channel with the largest residual. -/
lemma Piv.step (h : Piv G ϑ p L w) (hϑ : 0 ≤ ϑ) (hc : ∃ c, ϑ < ‖w c‖ ^ 2) :
    ∃ (p' : Fin (M + 1) → Fin N) (L' : Matrix (Fin N) (Fin (M + 1)) ℂ) (w' : Fin N → E),
      Piv G ϑ p' L' w' := by
  obtain ⟨c₀, hc₀⟩ := hc
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ (fun c => ‖w c‖) ⟨c₀, Finset.mem_univ _⟩
  have hq' : ∀ c, ‖w c‖ ≤ ‖w q‖ := fun c => hq c (Finset.mem_univ _)
  have hϑq : ϑ < ‖w q‖ ^ 2 := hc₀.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hq' c₀) 2)
  set r := ‖w q‖ with hr
  have hr0 : 0 < r := by
    by_contra hneg
    have h1 : r = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
    rw [h1] at hϑq; nlinarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  obtain ⟨e, he⟩ : ∃ e : E, e = ((r : ℂ)⁻¹) • w q := ⟨_, rfl⟩
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [he, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← hr]
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
    rfl
  have hqe : ⟪w q, e⟫_ℂ = r := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, ← hr]
    field_simp
    rfl
  have heq : ⟪e, w q⟫_ℂ = r := by
    rw [← inner_conj_symm, hqe, Complex.conj_ofReal]
  set ℓ : Fin N → ℂ := fun c => ⟪w c, e⟫_ℂ with hℓ
  refine ⟨Fin.snoc p q, Matrix.of fun c => Fin.snoc (L c) (ℓ c),
    fun c => w c - ⟪e, w c⟫_ℂ • e, ⟨fun c c' => ?_, fun j => ?_, fun j l hjl => ?_, fun l => ?_,
      fun c l => ?_⟩⟩
  · rw [h.eq c c', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, conjTranspose_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [inner_deflate hee]
    simp only [hℓ, Complex.star_def, inner_conj_symm]
    ring
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      rw [heq, he, smul_smul, mul_inv_cancel₀ hrc, one_smul, sub_self]
    · simp only [Fin.snoc_castSucc, h.zero j, inner_zero_right, zero_smul, sub_zero]
  · induction l using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hjl (lt_irrefl _)
      | cast j =>
        simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, hℓ, h.zero j,
          inner_zero_left]
    | cast l =>
      induction j using Fin.lastCases with
      | last => exact absurd hjl (not_lt.mpr (Fin.castSucc_lt_last l).le)
      | cast j =>
        simp only [Matrix.of_apply, Fin.snoc_castSucc]
        exact h.tri j l (Fin.castSucc_lt_castSucc_iff.mp hjl)
  · induction l using Fin.lastCases with
    | last => simpa [Matrix.of_apply, Fin.snoc_last, hℓ, hqe] using hϑq
    | cast l => simpa [Matrix.of_apply, Fin.snoc_castSucc] using h.big l
  · induction l using Fin.lastCases with
    | last =>
      simp only [Matrix.of_apply, Fin.snoc_last, hℓ, hqe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0]
      refine (norm_inner_le_norm _ _).trans ?_
      have : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, ← hr,
          inv_mul_cancel₀ hr0.ne']
      rw [this, mul_one]; exact hq' c
    | cast l => simpa [Matrix.of_apply, Fin.snoc_castSucc] using h.max c l

/-- **Greedy pivots**: pivot until every residual is at most `ϑ`. -/
theorem exists_piv (hϑ : 0 ≤ ϑ) (v : Fin N → E) (hv : ∀ c c', G c c' = ⟪v c, v c'⟫_ℂ) :
    ∃ (M : ℕ) (p : Fin M → Fin N) (L : Matrix (Fin N) (Fin M) ℂ) (w : Fin N → E),
      Piv G ϑ p L w ∧ ∀ c, ‖w c‖ ^ 2 ≤ ϑ := by
  have key : ∀ k : ℕ, ∃ (M : ℕ) (p : Fin M → Fin N) (L : Matrix (Fin N) (Fin M) ℂ)
      (w : Fin N → E), Piv G ϑ p L w ∧ (k ≤ M ∨ ∀ c, ‖w c‖ ^ 2 ≤ ϑ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, Fin.elim0, 0, v, ⟨fun c c' => ?_, fun j => j.elim0, fun j => j.elim0,
        fun l => l.elim0, fun _ l => l.elim0⟩, .inl le_rfl⟩
      simp [hv]
    | succ k ih =>
      obtain ⟨M, p, L, w, h, hk⟩ := ih
      by_cases hc : ∃ c, ϑ < ‖w c‖ ^ 2
      · obtain ⟨p', L', w', h'⟩ := h.step hϑ hc
        refine ⟨M + 1, p', L', w', h', .inl ?_⟩
        rcases hk with hk | hk
        · omega
        · obtain ⟨c, hc⟩ := hc; exact absurd (hk c) (not_le.mpr hc)
      · push Not at hc
        exact ⟨M, p, L, w, h, .inr hc⟩
  obtain ⟨M, p, L, w, h, hk⟩ := key (N + 1)
  rcases hk with hk | hk
  · have := h.le hϑ; omega
  · exact ⟨M, p, L, w, h, hk⟩

/-! ## The pivots are well conditioned -/

lemma Piv.col (h : Piv G ϑ p L w) : G.submatrix id p = L * (L.submatrix p id)ᴴ := by
  ext c j
  rw [submatrix_apply, h.eq, h.zero, inner_zero_right, add_zero]
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]

lemma Piv.row (h : Piv G ϑ p L w) : G.submatrix p id = L.submatrix p id * Lᴴ := by
  ext j c
  rw [submatrix_apply, h.eq, h.zero, inner_zero_left, add_zero]
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]

lemma Piv.sub (h : Piv G ϑ p L w) :
    G.submatrix p p = L.submatrix p id * (L.submatrix p id)ᴴ := by
  ext j l
  rw [submatrix_apply, h.eq, h.zero, inner_zero_left, add_zero]
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]

/-- Back substitution: `f l ≤ a + Σ_{j > l} f j` gives `f l ≤ 2^M a`. -/
lemma tri_bound {f : Fin M → ℝ} {a : ℝ} (ha : 0 ≤ a) (h0 : ∀ j, 0 ≤ f j)
    (h : ∀ l, f l ≤ a + ∑ j ∈ Finset.univ.filter (l < ·), f j) (l : Fin M) : f l ≤ 2 ^ M * a := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.univ.filter (fun j : Fin M => M ≤ j.val + n), f j ≤
      (2 ^ n - 1) * a := by
    intro n
    induction n with
    | zero =>
      have e : Finset.univ.filter (fun j : Fin M => M ≤ j.val + 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; omega
      rw [e, Finset.sum_empty]; simp
    | succ n ih =>
      by_cases hn : n < M
      · set j₀ : Fin M := ⟨M - n - 1, by omega⟩ with hj₀
        have e1 : Finset.univ.filter (fun j : Fin M => M ≤ j.val + (n + 1)) =
            insert j₀ (Finset.univ.filter (fun j : Fin M => M ≤ j.val + n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hj₀,
            Fin.ext_iff]
          omega
        have e2 : j₀ ∉ Finset.univ.filter (fun j : Fin M => M ≤ j.val + n) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj₀, not_le]; omega
        have e3 : Finset.univ.filter (j₀ < ·) =
            Finset.univ.filter (fun j : Fin M => M ≤ j.val + n) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj₀, Fin.lt_def]
          omega
        rw [e1, Finset.sum_insert e2]
        have h1 := h j₀
        rw [e3] at h1
        have h2 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        rw [h2]; nlinarith
      · have e1 : Finset.univ.filter (fun j : Fin M => M ≤ j.val + (n + 1)) =
            Finset.univ.filter (fun j : Fin M => M ≤ j.val + n) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [e1]
        refine ih.trans (mul_le_mul_of_nonneg_right ?_ ha)
        have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith
  have h1 : f l ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => M ≤ j.val + M), f j :=
    Finset.single_le_sum (fun j _ => h0 j) (by simp)
  have h2 := h1.trans (key M)
  nlinarith

/-- **The pivots are well conditioned**: `ϑ ‖x‖² ≤ M 4^M xᴴ G_II x`. -/
theorem Piv.lower (h : Piv G ϑ p L w) (hϑ : 0 ≤ ϑ) (x : Fin M → ℂ) :
    ϑ * ∑ j, ‖x j‖ ^ 2 ≤ M * 4 ^ M * (star x ⬝ᵥ (G.submatrix p p *ᵥ x)).re := by
  set K := L.submatrix p id with hK
  set y := Kᴴ *ᵥ x with hy
  have hQ : (star x ⬝ᵥ (G.submatrix p p *ᵥ x)).re = ∑ l, ‖y l‖ ^ 2 := by
    rw [h.sub, ← mulVec_mulVec, dotProduct_mulVec, ← hy]
    have : star x ᵥ* K = star y := by rw [hy, star_mulVec, conjTranspose_conjTranspose]
    rw [this, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hQ]
  set Q := ∑ l, ‖y l‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  rcases hϑ.lt_or_eq with hϑ | hϑ
  swap
  · rw [← hϑ, zero_mul]; positivity
  set a := √Q / √ϑ with ha
  have hyl : ∀ l, ‖y l‖ ≤ √Q := fun l => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun l => ‖y l‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ l))
  have hb : ∀ l, ‖x l‖ ≤ a + ∑ j ∈ Finset.univ.filter (l < ·), ‖x j‖ := by
    intro l
    set r := ‖L (p l) l‖ with hr
    have hr' : √ϑ < r := by
      rw [show r = √(r ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.sqrt_lt_sqrt hϑ.le (h.big l)
    have hr0 : 0 < r := (Real.sqrt_pos.mpr hϑ).trans hr'
    have e1 : y l = ∑ j, star (L (p j) l) * x j := by
      simp only [hy, mulVec, dotProduct, conjTranspose_apply, hK, submatrix_apply, id]
    have e2 : ∑ j, star (L (p j) l) * x j = star (L (p l) l) * x l +
        ∑ j ∈ Finset.univ.erase l, star (L (p j) l) * x j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ l)).symm
    have e3 : ‖∑ j ∈ Finset.univ.erase l, star (L (p j) l) * x j‖ ≤
        r * ∑ j ∈ Finset.univ.filter (l < ·), ‖x j‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.erase l, ‖star (L (p j) l) * x j‖ ≤
            ∑ j ∈ Finset.univ.erase l, (if l < j then r * ‖x j‖ else 0) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_star]
            split_ifs with hlj
            · exact mul_le_mul_of_nonneg_right (h.max _ l) (norm_nonneg _)
            · have hjl : j < l := lt_of_le_of_ne (not_lt.mp hlj) (Finset.ne_of_mem_erase hj)
              rw [h.tri j l hjl, norm_zero, zero_mul]
        _ ≤ ∑ j, (if l < j then r * ‖x j‖ else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun j _ _ => by split_ifs <;> positivity
        _ = ∑ j ∈ Finset.univ.filter (l < ·), r * ‖x j‖ := (Finset.sum_filter _ _).symm
    have e4 : r * ‖x l‖ ≤ ‖y l‖ + r * ∑ j ∈ Finset.univ.filter (l < ·), ‖x j‖ := by
      have : star (L (p l) l) * x l = y l - ∑ j ∈ Finset.univ.erase l, star (L (p j) l) * x j := by
        rw [e1, e2]; ring
      calc r * ‖x l‖ = ‖star (L (p l) l) * x l‖ := by rw [norm_mul, norm_star]
        _ ≤ ‖y l‖ + ‖∑ j ∈ Finset.univ.erase l, star (L (p j) l) * x j‖ := by
          rw [this]; exact norm_sub_le _ _
        _ ≤ _ := by linarith [e3]
    have e5 : ‖y l‖ / r ≤ a :=
      div_le_div₀ (Real.sqrt_nonneg _) (hyl l) (Real.sqrt_pos.mpr hϑ) hr'.le
    have e6 : ‖x l‖ ≤ ‖y l‖ / r + ∑ j ∈ Finset.univ.filter (l < ·), ‖x j‖ := by
      rw [div_add' _ _ _ hr0.ne', le_div_iff₀ hr0]; linarith
    linarith
  have hx := fun l => tri_bound (by positivity) (fun j => norm_nonneg _) hb l
  have ha2 : a ^ 2 = Q / ϑ := by rw [ha, div_pow, Real.sq_sqrt hQ0, Real.sq_sqrt hϑ.le]
  calc ϑ * ∑ j, ‖x j‖ ^ 2 ≤ ϑ * ∑ _j : Fin M, (2 ^ M * a) ^ 2 := by
        gcongr with j; exact hx j
    _ = M * 4 ^ M * (ϑ * a ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          show ((2 : ℝ) ^ M) ^ 2 = 4 ^ M by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
    _ = M * 4 ^ M * Q := by rw [ha2, mul_div_cancel₀ _ hϑ.ne']

/-- **Orbitals from the pivots.** Every `T` with `T G_II Tᴴ = 1` gives rows `T E_I` with remainder
    at most `ϑ` and entries at most `√(M 4^M / ϑ)`. -/
theorem Piv.orbData (h : Piv G ϑ p L w) (hw : ∀ c, ‖w c‖ ^ 2 ≤ ϑ) (hϑ : 0 < ϑ)
    {T : Matrix (Fin M) (Fin M) ℂ} (hT : T * G.submatrix p p * Tᴴ = 1) :
    OrbData G (T * sel p) ϑ (√(M * 4 ^ M / ϑ)) := by
  have hTK : (T * L.submatrix p id)ᴴ * (T * L.submatrix p id) = 1 := by
    refine mul_eq_one_comm.mp ?_
    rw [conjTranspose_mul, ← hT, h.sub]; simp only [Matrix.mul_assoc]
  refine ⟨?_, fun c => ?_, fun a c => ?_⟩
  · rw [conjTranspose_mul, ← hT, ← sel_gram]; simp only [Matrix.mul_assoc]
  · have e1 : G * (T * sel p)ᴴ * (T * sel p) * G = L * Lᴴ := by
      calc G * (T * sel p)ᴴ * (T * sel p) * G = (G * (sel p)ᴴ) * (Tᴴ * T) * (sel p * G) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = L * ((T * L.submatrix p id)ᴴ * (T * L.submatrix p id)) * Lᴴ := by
            rw [mul_sel_H, sel_mul, h.col, h.row, conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = L * Lᴴ := by rw [hTK, Matrix.mul_one]
    rw [e1, Matrix.sub_apply, h.eq, add_sub_cancel_left, inner_self_eq_norm_sq_to_K]
    have : (((‖w c‖ : ℂ)) ^ 2).re = ‖w c‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact this.trans_le (hw c)
  · have hrow : ∀ j, ‖T a j‖ ≤ √(M * 4 ^ M / ϑ) := by
      have h1 := h.lower hϑ.le (star (T a))
      have h2 : star (star (T a)) ⬝ᵥ (G.submatrix p p *ᵥ star (T a)) = 1 := by
        rw [star_star]
        have := congrFun (congrFun hT a) a
        rw [Matrix.mul_mul_apply, Matrix.one_apply_eq] at this
        convert this using 3
        funext l; simp [conjTranspose_apply]
      rw [h2, Complex.one_re, mul_one] at h1
      intro j
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hϑ]
      refine le_trans ?_ h1
      rw [mul_comm]
      gcongr
      have := Finset.single_le_sum (f := fun j => ‖star (T a) j‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ j)
      simpa using this
    have e : (T * sel p) a c = ∑ j, T a j * (if p j = c then 1 else 0) := Matrix.mul_apply
    rw [e]
    by_cases hc : ∃ j, p j = c
    · obtain ⟨j, rfl⟩ := hc
      rw [Finset.sum_eq_single j (fun l _ hl => by
        simp [show p l ≠ p j from fun h' => hl (h.inj hϑ.le h')]) (by simp)]
      simpa using hrow j
    · push Not at hc
      rw [Finset.sum_eq_zero fun j _ => by simp [hc j], norm_zero]
      exact Real.sqrt_nonneg _

end piv

lemma OrbData.mono {G : Matrix (Fin N) (Fin N) ℂ} {U : Matrix (Fin M) (Fin N) ℂ} {ϑ u u' : ℝ}
    (h : OrbData G U ϑ u) (hu : u ≤ u') : OrbData G U ϑ u' :=
  ⟨h.orth, h.rest, fun a c => (h.bound a c).trans hu⟩

/-- **Greedy pivots for the overlaps.** For `G ≥ 0` there are `M ≤ N` distinct channels `p` such
    that `G_II` is bounded below by `ϑ / ((N + 1) 4^N)`, and every `T` with `T G_II Tᴴ = 1` gives
    rows `T E_I` with remainder at most `ϑ` and entries at most `2^N √((N + 1)/ϑ)`. -/
theorem exists_pivots {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosSemidef) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ (M : ℕ) (p : Fin M → Fin N), M ≤ N ∧ Function.Injective p ∧
      (∀ x : Fin M → ℂ, ϑ * ∑ j, ‖x j‖ ^ 2 ≤
        (N + 1) * 4 ^ N * (star x ⬝ᵥ (G.submatrix p p *ᵥ x)).re) ∧
      ∀ T : Matrix (Fin M) (Fin M) ℂ, T * G.submatrix p p * Tᴴ = 1 →
        OrbData G (T * sel p) ϑ (2 ^ N * √((N + 1) / ϑ)) := by
  obtain ⟨K, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hG
  let u : Fin N → EuclideanSpace ℂ (Fin K) := fun c => WithLp.toLp 2 fun i => star (v i c)
  have hu : ∀ c c', G c c' = ⟪u c, u c'⟫_ℂ := by
    intro c c'
    rw [hv, EuclideanSpace.inner_eq_star_dotProduct, Matrix.sum_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [u, vecMulVec_apply, mul_comm]
  obtain ⟨M, p, L, w, h, hw⟩ := exists_piv hϑ.le u hu
  have hMN := h.le hϑ.le
  have hM : (M : ℝ) * 4 ^ M ≤ (N + 1) * 4 ^ N := by
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    have : (4 : ℝ) ^ M ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hMN
    gcongr; linarith
  refine ⟨M, p, hMN, h.inj hϑ.le, fun x => ?_, fun T hT => (h.orbData hw hϑ hT).mono ?_⟩
  · refine (h.lower hϑ.le x).trans (mul_le_mul_of_nonneg_right hM ?_)
    have := hG.submatrix p
    have h0 := this.dotProduct_mulVec_nonneg x
    exact (Complex.nonneg_iff.mp h0).1
  · rw [show (2 : ℝ) ^ N * √((N + 1) / ϑ) = √((N + 1) * 4 ^ N / ϑ) by
      rw [mul_comm, mul_div_right_comm, Real.sqrt_mul (by positivity),
        show (4 : ℝ) ^ N = (2 ^ N) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM hϑ.le)


/-! ## Newton–Schulz iteration -/

/-- The scalar iteration `y ↦ y (3 - u y²) / 2` for `u^{-1/2}`, from `y = 1`. -/
noncomputable def nsy (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => nsy u k * (3 - u * nsy u k ^ 2) / 2

lemma nsy_cont (κ : ℝ) (k : ℕ) : Continuous fun t : ℝ => nsy (κ * t) k := by
  induction k with
  | zero => simp only [nsy]; fun_prop
  | succ k ih => simp only [nsy]; fun_prop

/-- The error `e = 1 - u y²` obeys `e' = e² (3 + e) / 4`, so it is squared at each step. -/
lemma nsy_bound {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) (k : ℕ) :
    0 ≤ 1 - u * nsy u k ^ 2 ∧ 1 - u * nsy u k ^ 2 ≤ (1 - u) ^ 2 ^ k := by
  induction k with
  | zero => simp only [nsy, one_pow, mul_one, pow_zero, pow_one]; exact ⟨by linarith, le_rfl⟩
  | succ k ih =>
    have e : 1 - u * nsy u (k + 1) ^ 2 =
        (1 - u * nsy u k ^ 2) ^ 2 * (3 + (1 - u * nsy u k ^ 2)) / 4 := by
      simp only [nsy]; ring
    rw [e]
    obtain ⟨he0, he1⟩ := ih
    have he2 : 1 - u * nsy u k ^ 2 ≤ 1 := he1.trans (pow_le_one₀ (by linarith) (by linarith))
    refine ⟨by positivity, ?_⟩
    calc (1 - u * nsy u k ^ 2) ^ 2 * (3 + (1 - u * nsy u k ^ 2)) / 4 ≤
          (1 - u * nsy u k ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (1 - u * nsy u k ^ 2)]
      _ ≤ ((1 - u) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ he0 he1 2
      _ = (1 - u) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]

/-- Bernoulli: `(1 - β)^n n β ≤ 1`. -/
lemma pow_mul_le_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (n : ℕ) : (1 - β) ^ n * (n * β) ≤ 1 := by
  have a1 : 1 + n * β ≤ (1 + β) ^ n := one_add_mul_le_pow (by linarith) n
  have a2 : (1 - β) ^ n * (1 + β) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have a3 : 0 ≤ (1 - β) ^ n := pow_nonneg (by linarith) n
  nlinarith

section ns
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Newton–Schulz iteration** for `(κ A)^{-1/2}`: `Y ↦ Y (3 - κ A Y²) / 2` from `Y = 1`. It uses
    products only. -/
noncomputable def nsIter (A : Matrix n n ℂ) (κ : ℝ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => (1 / 2 : ℝ) • (nsIter A κ k * ((3 : ℝ) • 1 - κ • (A * (nsIter A κ k * nsIter A κ k))))

lemma nsIter_eq {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (κ : ℝ) (k : ℕ) :
    nsIter A κ k = cfc (fun t : ℝ => nsy (κ * t) k) A := by
  induction k with
  | zero => simp only [nsIter, nsy]; rw [cfc_const_one ℝ A]
  | succ k ih =>
    set g : ℝ → ℝ := fun t => nsy (κ * t) k with hg
    have hc : Continuous g := nsy_cont κ k
    have e : (fun t : ℝ => nsy (κ * t) (k + 1)) = fun t => (1 / 2 : ℝ) * (g t *
        ((fun _ => (3 : ℝ)) t - κ * (t * (g t * g t)))) := by
      funext t; simp only [hg, nsy]; ring
    have h1 : cfc (fun t => t * (g t * g t)) A = A * (cfc g A * cfc g A) := by
      rw [cfc_mul (fun t => t) (fun t => g t * g t) A, cfc_mul g g A, cfc_id' ℝ A]
    have h2 : cfc (fun t => (fun _ => (3 : ℝ)) t - κ * (t * (g t * g t))) A =
        (3 : ℝ) • 1 - κ • (A * (cfc g A * cfc g A)) := by
      rw [cfc_sub (fun _ => (3 : ℝ)) (fun t => κ * (t * (g t * g t))) A,
        cfc_const_mul κ (fun t => t * (g t * g t)) A, h1, cfc_const (3 : ℝ) A,
        Algebra.algebraMap_eq_smul_one]
    rw [e, cfc_const_mul (1 / 2 : ℝ) _ A, cfc_mul g _ A, h2, ← ih]
    rfl

/-- **Convergence of Newton–Schulz.** If the spectrum of `A` lies in `[μ, r²]`, then
    `Z = r⁻¹ Y_k` is Hermitian, `‖Z A Z - 1‖ ≤ (1 - μ/r²)^(2^k)` and `‖Z‖ ≤ 1/√μ`. -/
theorem ns_close {A : Matrix n n ℂ} (hA : A.IsHermitian) {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hμr : μ ≤ r ^ 2) (hlow : ∀ x ∈ spectrum ℝ A, μ ≤ x) (hup : ‖A‖ ≤ r ^ 2) (k : ℕ) :
    IsSelfAdjoint (r⁻¹ • nsIter A (r⁻¹ ^ 2) k) ∧
      ‖r⁻¹ • nsIter A (r⁻¹ ^ 2) k * A * (r⁻¹ • nsIter A (r⁻¹ ^ 2) k) - 1‖ ≤
        (1 - μ / r ^ 2) ^ 2 ^ k ∧
      ‖r⁻¹ • nsIter A (r⁻¹ ^ 2) k‖ ≤ 1 / √μ := by
  have hs : IsSelfAdjoint A := hA
  set κ := r⁻¹ ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκr : κ * r ^ 2 = 1 := by rw [hκ, inv_pow, inv_mul_cancel₀ (by positivity)]
  set g : ℝ → ℝ := fun t => nsy (κ * t) k with hg
  have hgc : Continuous g := nsy_cont κ k
  have hZ : r⁻¹ • nsIter A κ k = cfc (fun t => r⁻¹ * g t) A := by
    rw [nsIter_eq hs, cfc_const_mul r⁻¹ g A]
  have hspec : ∀ t ∈ spectrum ℝ A, 0 < κ * t ∧ κ * t ≤ 1 ∧ μ ≤ t := by
    intro t ht
    have h1 := hlow t ht
    have h2 := norm_apply_le_norm_cfc (fun x : ℝ => x) A ht (by fun_prop) hs
    rw [cfc_id' ℝ A, Real.norm_eq_abs] at h2
    have h3 : t ≤ r ^ 2 := (le_abs_self t).trans (h2.trans hup)
    refine ⟨by nlinarith, ?_, h1⟩
    calc κ * t ≤ κ * r ^ 2 := by gcongr
      _ = 1 := hκr
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ]; exact cfc_predicate _ A
  · have e : r⁻¹ • nsIter A κ k * A * (r⁻¹ • nsIter A κ k) - 1 =
        cfc (fun t => (r⁻¹ * g t) * t * (r⁻¹ * g t) - 1) A := by
      rw [hZ, cfc_sub (fun t => (r⁻¹ * g t) * t * (r⁻¹ * g t)) (fun _ => 1) A,
        cfc_mul (fun t => (r⁻¹ * g t) * t) (fun t => r⁻¹ * g t) A,
        cfc_mul (fun t => r⁻¹ * g t) (fun t => t) A, cfc_id' ℝ A, cfc_const_one ℝ A]
    rw [e]
    have hμ1 : 0 ≤ 1 - μ / r ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hμr
    refine norm_cfc_le (by positivity) fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hspec t ht
    have hb := nsy_bound h1 h2 k
    have eq : (r⁻¹ * g t) * t * (r⁻¹ * g t) - 1 = -(1 - κ * t * nsy (κ * t) k ^ 2) := by
      simp only [hg, hκ]; ring
    rw [eq, norm_neg, Real.norm_eq_abs, abs_of_nonneg hb.1]
    refine hb.2.trans (pow_le_pow_left₀ (by linarith) ?_ _)
    have : μ / r ^ 2 ≤ κ * t := by
      rw [div_eq_mul_inv, ← inv_pow, ← hκ, mul_comm]; gcongr
    linarith
  · rw [hZ]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hspec t ht
    have hb := nsy_bound h1 h2 k
    have ht0 : 0 < t := hμ.trans_le h3
    have h4 : (r⁻¹ * g t) ^ 2 * t ≤ 1 := by
      have : (r⁻¹ * g t) ^ 2 * t = κ * t * nsy (κ * t) k ^ 2 := by simp only [hg, hκ]; ring
      rw [this]; linarith [hb.1]
    have h5 : (r⁻¹ * g t) ^ 2 ≤ μ⁻¹ := by
      have h6 : (r⁻¹ * g t) ^ 2 * μ ≤ 1 :=
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans h4
      calc (r⁻¹ * g t) ^ 2 = ((r⁻¹ * g t) ^ 2 * μ) * μ⁻¹ := by field_simp
        _ ≤ 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := one_mul _
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt h5

end ns

/-! ## Rows from approximate overlaps -/

/-- The Hermitian part. -/
noncomputable def herm {n : Type*} (X : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℝ) • (X + Xᴴ)

lemma herm_isHermitian {n : Type*} (X : Matrix n n ℂ) : (herm X).IsHermitian := by
  unfold herm IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm, star_trivial]

/-- **Rows from approximate overlaps `Gt`**: `r⁻¹ Y_k E_I`, with `Y_k` the Newton–Schulz iterate for
    the Hermitian part of `Gt_II / r²`. -/
noncomputable def nsRows (p : Fin M → Fin N) (r k : ℕ) (Gt : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  ((r : ℝ)⁻¹ • nsIter (herm (Gt.submatrix p p)) ((r : ℝ)⁻¹ ^ 2) k) * sel p

/-- Half the lower bound `ϑ / ((N + 1) 4^N)` of the overlaps of the pivots. -/
noncomputable def orbμ (N : ℕ) (ϑ : ℝ) : ℝ := ϑ / (2 * (N + 1) * 4 ^ N)

lemma re_dot_self {n : Type*} [Fintype n] (x : n → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma quad_le {n : Type*} [Fintype n] {D : Matrix n n ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ i j, ‖D i j‖ ≤ ε) (x : n → ℂ) :
    ‖star x ⬝ᵥ (D *ᵥ x)‖ ≤ Fintype.card n * ε * ∑ i, ‖x i‖ ^ 2 := by
  calc ‖star x ⬝ᵥ (D *ᵥ x)‖ ≤ ∑ i, ‖x i‖ * ∑ j, ε * ‖x j‖ := by
        unfold dotProduct mulVec dotProduct
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hD i j) (norm_nonneg _)
    _ = ε * (∑ i, ‖x i‖) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ ε * (Fintype.card n * ∑ i, ‖x i‖ ^ 2) := by
        gcongr; exact sq_sum_le_card_mul_sum_sq
    _ = _ := by ring

lemma norm_mul_sel_le {K : ℕ} {p : Fin M → Fin N} (hp : Function.Injective p)
    (X : Matrix (Fin K) (Fin M) ℂ) (a : Fin K) (c : Fin N) : ‖(X * sel p) a c‖ ≤ ‖X‖ := by
  have e : (X * sel p) a c = ∑ j, X a j * (if p j = c then 1 else 0) := Matrix.mul_apply
  rw [e]
  by_cases hc : ∃ j, p j = c
  · obtain ⟨j, rfl⟩ := hc
    rw [Finset.sum_eq_single j (fun l _ hl => by
      simp [show p l ≠ p j from fun h' => hl (hp h')]) (by simp)]
    simpa using norm_apply_le_l2_opNorm X a j
  · push Not at hc
    rw [Finset.sum_eq_zero fun j _ => by simp [hc j], norm_zero]
    exact norm_nonneg _

/-- **Orthonormal orbitals by arithmetic.** For `G ≥ 0` and `0 < ϑ ≤ 1` there are pivots `p`,
    `M ≤ N`, chosen from `G`, such that for all `Gt` with entries within `ε` of `G` the computed
    rows `nsRows p r k Gt` are within `εU` of rows `U` with `OrbData G U ϑ (2^N √((N + 1)/ϑ))`,
    provided `ε ≤ εU μ² / (4 (N + 1)²)`, `(N + 1)² (γ + 1) ≤ r²`, `4 r² ≤ 2^k εU μ²`, where
    `μ = orbμ N ϑ` and `γ` bounds the entries of `G`. -/
theorem orb_compute {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosSemidef) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1) :
    ∃ (M : ℕ) (p : Fin M → Fin N), M ≤ N ∧ Function.Injective p ∧
      ∀ (Gt : Matrix (Fin N) (Fin N) ℂ) (γ ε εU : ℝ) (r k : ℕ),
      (∀ c c', ‖G c c'‖ ≤ γ) → (∀ c c', ‖Gt c c' - G c c'‖ ≤ ε) → 0 < εU → εU ≤ 1 →
      ε ≤ εU * orbμ N ϑ ^ 2 / (4 * (N + 1) ^ 2) → ((N : ℝ) + 1) ^ 2 * (γ + 1) ≤ r ^ 2 →
      4 * (r : ℝ) ^ 2 ≤ 2 ^ k * εU * orbμ N ϑ ^ 2 →
      ∃ U : Matrix (Fin M) (Fin N) ℂ, OrbData G U ϑ (2 ^ N * √((N + 1) / ϑ)) ∧
        ∀ a c, ‖nsRows p r k Gt a c - U a c‖ ≤ εU := by
  obtain ⟨M, p, hMN, hp, hlow, horb⟩ := exists_pivots hG hϑ
  refine ⟨M, p, hMN, hp, fun Gt γ ε εU r k hγ hε hεU0 hεU1 hε1 hr hk => ?_⟩
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · subst hM0
    exact ⟨_, horb 1 (Subsingleton.elim _ _), fun a => a.elim0⟩
  have hN0 : 0 < N := hM0.trans_le hMN
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ ⟨0, hN0⟩ ⟨0, hN0⟩)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε ⟨0, hN0⟩ ⟨0, hN0⟩)
  set μ := orbμ N ϑ with hμ
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h4 : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have hμ0 : 0 < μ := by rw [hμ, orbμ]; positivity
  have hμ2 : μ ≤ 1 / 2 := by
    rw [hμ, orbμ, div_le_iff₀ (by positivity)]
    nlinarith
  have hM : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hMN1 : (M : ℝ) ≤ N + 1 := by linarith
  set Gs := G.submatrix p p with hGs
  set A := herm (Gt.submatrix p p) with hAdef
  have hA : A.IsHermitian := herm_isHermitian _
  have hGsh : Gs.IsHermitian := (hG.submatrix p).1
  -- the entries of `A - Gs`
  have hD : ∀ i j, ‖(A - Gs) i j‖ ≤ ε := by
    intro i j
    have h1 : star (G (p j) (p i)) = G (p i) (p j) := hG.1.apply (p i) (p j)
    have e : (A - Gs) i j = (1 / 2 : ℂ) * (Gt (p i) (p j) - G (p i) (p j)) +
        (1 / 2 : ℂ) * star (Gt (p j) (p i) - G (p j) (p i)) := by
      rw [star_sub, h1]
      simp only [hAdef, hGs, herm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        conjTranspose_apply, submatrix_apply, Complex.real_smul]
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    linarith [hε (p i) (p j), hε (p j) (p i)]
  have hD' : ∀ i j, ‖(Gs - A) i j‖ ≤ ε := fun i j => by
    rw [← norm_neg, ← Matrix.neg_apply, neg_sub]; exact hD i j
  have hεμ : (N : ℝ) * ε ≤ μ := by
    have : εU * μ ^ 2 / (4 * (N + 1) ^ 2) ≤ μ / (N + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : εU * μ ≤ 1 := by nlinarith
      have h6 : εU * μ * (μ * (N + 1)) ≤ 1 * (μ * (N + 1)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      have h7 : μ * (N + 1) * 1 ≤ μ * (N + 1) * (4 * (N + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    calc (N : ℝ) * ε ≤ (N + 1) * (μ / (N + 1)) := by gcongr; linarith; exact hε1.trans this
      _ = μ := by field_simp
  -- the spectrum of `A` is at least `μ`
  have hspec : ∀ x ∈ spectrum ℝ A, μ ≤ x := by
    have hpos : (A - μ • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
      have hH : (A - μ • (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian := by
        refine hA.sub ?_
        unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, star_trivial]
      refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
      have him : (star x ⬝ᵥ ((A - μ • 1) *ᵥ x)).im = 0 := by
        have := hH.star_dotProduct_mulVec_comm x x
        rw [Complex.star_def] at this
        exact Complex.conj_eq_iff_im.mp this
      refine Complex.nonneg_iff.mpr ⟨?_, him.symm⟩
      have e : star x ⬝ᵥ ((A - μ • 1) *ᵥ x) = star x ⬝ᵥ (Gs *ᵥ x) +
          star x ⬝ᵥ ((A - Gs) *ᵥ x) - (μ : ℂ) * (star x ⬝ᵥ x) := by
        rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, smul_mulVec, one_mulVec,
          dotProduct_smul, Complex.real_smul]
        ring
      have h1 := hlow x
      have h2 := quad_le hε0 hD x
      rw [Fintype.card_fin] at h2
      have h3 := Complex.re_le_norm (star x ⬝ᵥ ((A - Gs) *ᵥ x))
      have h3' := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h2)
      rw [e, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, re_dot_self]
      set s := ∑ i, ‖x i‖ ^ 2
      have hs : 0 ≤ s := by positivity
      have h5 : 2 * μ * s ≤ (star x ⬝ᵥ (Gs *ᵥ x)).re := by
        have : 2 * μ * ((N + 1) * 4 ^ N) = ϑ := by
          rw [hμ, orbμ]; field_simp
        have h6 := h1
        rw [← this] at h6
        have : 0 < ((N : ℝ) + 1) * 4 ^ N := by positivity
        nlinarith
      have h7 : (M : ℝ) * ε * s ≤ μ * s := by
        gcongr
        calc (M : ℝ) * ε ≤ N * ε := by gcongr
          _ ≤ μ := hεμ
      linarith
    have := (Matrix.le_iff).mpr hpos
    rw [← Algebra.algebraMap_eq_smul_one] at this
    exact (algebraMap_le_iff_le_spectrum (A := Matrix (Fin M) (Fin M) ℂ) hA.isSelfAdjoint).mp this
  -- the norm of `A`
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hr0 : (0 : ℝ) < r := by
    rcases (Nat.cast_nonneg r : (0 : ℝ) ≤ r).lt_or_eq with h | h
    · exact h
    · rw [← h] at hr1; norm_num at hr1
  have hAn : ‖A‖ ≤ (r : ℝ) ^ 2 := by
    have hAe : ∀ i j, ‖A i j‖ ≤ γ + ε := fun i j => by
      have e : A i j = Gs i j + (A - Gs) i j := by rw [Matrix.sub_apply]; ring
      rw [e]; exact norm_add_le_of_le (hγ _ _) (hD i j)
    refine (norm_le_entries hAe).trans ?_
    rw [Fintype.card_fin]
    have hε1' : ε ≤ 1 := by
      have : εU * μ ^ 2 / (4 * (N + 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : εU * μ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    calc (M : ℝ) ^ 2 * (γ + ε) ≤ (N + 1) ^ 2 * (γ + 1) := by gcongr
      _ ≤ _ := hr
  have hμr : μ ≤ (r : ℝ) ^ 2 := by linarith
  obtain ⟨hZs, hZA, hZn⟩ := ns_close hA hμ0 hr0 hμr hspec hAn k
  set Z := (r : ℝ)⁻¹ • nsIter A ((r : ℝ)⁻¹ ^ 2) k with hZ
  have hZH : Zᴴ = Z := hZs
  -- the error of Newton–Schulz
  have hη : (1 - μ / (r : ℝ) ^ 2) ^ 2 ^ k ≤ εU * μ / 4 := by
    have hβ0 : 0 ≤ μ / (r : ℝ) ^ 2 := by positivity
    have hβ1 : μ / (r : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hμr
    have h1 := pow_mul_le_one hβ0 hβ1 (2 ^ k)
    push_cast at h1
    have h2 : 0 < (2 : ℝ) ^ k * (μ / (r : ℝ) ^ 2) := by positivity
    have h3 : (1 - μ / (r : ℝ) ^ 2) ^ 2 ^ k ≤ 1 / ((2 : ℝ) ^ k * (μ / (r : ℝ) ^ 2)) := by
      rw [le_div_iff₀ h2]; exact h1
    refine h3.trans ?_
    rw [div_le_iff₀ h2]
    have : εU * μ / 4 * (2 ^ k * (μ / (r : ℝ) ^ 2)) = (2 ^ k * εU * μ ^ 2) / (4 * (r : ℝ) ^ 2) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hH : ‖Z * Gs * Zᴴ - 1‖ ≤ εU * μ / 2 := by
    have e : Z * Gs * Zᴴ - 1 = (Z * A * Z - 1) + Z * (Gs - A) * Z := by
      rw [hZH, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Z * (Gs - A) * Z‖ ≤ εU * μ / 4 := by
      have h2 : ‖Gs - A‖ ≤ (M : ℝ) ^ 2 * ε := by
        have := norm_le_entries hD'; rwa [Fintype.card_fin] at this
      have h3 : ‖Z‖ ^ 2 ≤ 1 / μ := by
        calc ‖Z‖ ^ 2 ≤ (1 / √μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZn 2
          _ = 1 / μ := by rw [div_pow, Real.sq_sqrt hμ0.le, one_pow]
      have h4 : (M : ℝ) ^ 2 * ε ≤ εU * μ ^ 2 / 4 := by
        calc (M : ℝ) ^ 2 * ε ≤ (N + 1) ^ 2 * (εU * μ ^ 2 / (4 * (N + 1) ^ 2)) := by gcongr
          _ = εU * μ ^ 2 / 4 := by field_simp
      calc ‖Z * (Gs - A) * Z‖ ≤ ‖Z‖ * ‖Gs - A‖ * ‖Z‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖Z‖ ^ 2 * ‖Gs - A‖ := by ring
        _ ≤ (1 / μ) * (εU * μ ^ 2 / 4) := by gcongr; exact h2.trans h4
        _ = εU * μ / 4 := by field_simp
    have := hZA.trans hη
    linarith
  have hδ : εU * μ / 2 ≤ 1 / 2 := by nlinarith
  obtain ⟨T, hT1, hT2, hT3⟩ :=
    exists_inv_sqrt (isHermitian_mul_mul_conjTranspose Z hGsh) hH hδ
  refine ⟨(T * Z) * sel p, horb (T * Z) ?_, fun a c => ?_⟩
  · calc T * Z * Gs * (T * Z)ᴴ = T * (Z * Gs * Zᴴ) * T := by
          rw [conjTranspose_mul, hT1]; simp only [Matrix.mul_assoc]
      _ = 1 := hT2
  · have e : nsRows p r k Gt a c - (T * Z * sel p) a c =
        (((1 : Matrix (Fin M) (Fin M) ℂ) - T) * Z * sel p) a c := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]; rfl
    rw [e]
    refine (norm_mul_sel_le hp _ a c).trans ?_
    have h1 : ‖1 - T‖ ≤ εU * μ / 2 := by rw [← norm_neg, neg_sub]; exact hT3
    calc ‖(1 - T) * Z‖ ≤ ‖1 - T‖ * ‖Z‖ := norm_mul_le _ _
      _ ≤ (εU * μ / 2) * (1 / √μ) := by gcongr
      _ = εU * √μ / 2 := by
          have : √μ * √μ = μ := Real.mul_self_sqrt hμ0.le
          have : 0 < √μ := Real.sqrt_pos.mpr hμ0
          field_simp; linarith
      _ ≤ εU := by
          have : √μ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
          nlinarith

/-! ## Number of operations -/

section cost
open Arith

variable {Ω : Type*} {S : Set (Ω → ℂ)}

lemma comp_mem {a : Ω → ℂ} (h : a ∈ S) : Computes S {a} 0 := .of_subset (sub_single.mpr h) 0

lemma comp_add {a b : Ω → ℂ} {k k' : ℕ} (ha : Computes S {a} k) (hb : Computes S {b} k') :
    Computes S {fun ω => a ω + b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl).bind fun _ h3 h4 =>
    cost_add (h3 (sub_single.mp h2)) (sub_single.mp h4)

lemma comp_sub {a b : Ω → ℂ} {k k' : ℕ} (ha : Computes S {a} k) (hb : Computes S {b} k') :
    Computes S {fun ω => a ω - b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl).bind fun _ h3 h4 =>
    .op (.sub (h3 (sub_single.mp h2)) (sub_single.mp h4))

lemma rat_gauss (q : ℚ) : ((q : ℝ) : ℂ) ∈ gauss := ⟨q, 0, by push_cast; ring⟩

lemma one_gauss {n : Type*} [DecidableEq n] (i j : n) : (1 : Matrix n n ℂ) i j ∈ gauss := by
  rw [Matrix.one_apply]; split_ifs
  exacts [gauss.one_mem, gauss.zero_mem]

/-- Entries computed one at a time. -/
lemma cost_ent {α β : Type*} [Fintype α] [Fintype β] {X : Ω → Matrix α β ℂ} {c : ℕ}
    (h : ∀ i j, Computes S {fun ω => X ω i j} c) :
    Computes S (mEnt X) (Fintype.card α * Fintype.card β * c) := by
  have := Computes.range (S := S) fun p : α × β => h p.1 p.2
  rwa [Fintype.card_prod] at this

/-- A product of matrices. -/
lemma cost_mmul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {X : Ω → Matrix α β ℂ}
    {Y : Ω → Matrix β γ ℂ} (hX : mEnt X ⊆ S) (hY : mEnt Y ⊆ S) :
    Computes S (mEnt fun ω => X ω * Y ω)
      (Fintype.card α * Fintype.card γ * (2 * Fintype.card β + 1)) :=
  cost_ent fun i j => cost_dot (v := fun ω => X ω i) (w := fun ω k => Y ω k j)
    (vEnt_sub.mpr fun k => mEnt_sub.mp hX i k) (vEnt_sub.mpr fun k => mEnt_sub.mp hY k j)

/-- One step of Newton–Schulz. -/
lemma cost_nsStep {A Y : Ω → Matrix (Fin M) (Fin M) ℂ} (κ : ℚ) (hA : mEnt A ⊆ S)
    (hY : mEnt Y ⊆ S) :
    Computes S (mEnt fun ω => (1 / 2 : ℝ) • (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) • (A ω * (Y ω * Y ω)))))
      (6 * M ^ 3 + 9 * M ^ 2) := by
  refine ((cost_mmul hY hY).bind fun S₁ s1 g1 => (cost_mmul (hA.trans s1) g1).bind
    fun S₂ s2 g2 => (cost_ent (X := fun ω => (3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (κ : ℝ) • (A ω * (Y ω * Y ω))) (c := 4) fun i j => ?_).bind
    fun S₃ s3 g3 => (cost_mmul ((hY.trans s1).trans (s2.trans s3)) g3).bind
    fun S₄ s4 g4 => cost_ent (c := 2) fun i j => ?_).le ?_
  · have e : (fun ω => ((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        (κ : ℝ) • (A ω * (Y ω * Y ω))) i j) =
        fun ω => (fun _ => ((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) i j) ω -
          (fun _ => (((κ : ℝ) : ℂ))) ω * (A ω * (Y ω * Y ω)) i j := by
      funext ω; simp [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    rw [e]
    refine comp_sub (cost_gauss ?_) ((cost_gauss (rat_gauss κ)).mul (comp_mem (mEnt_sub.mp g2 i j)))
    rw [Matrix.smul_apply, Complex.real_smul]
    exact gauss.mul_mem ⟨3, 0, by push_cast; ring⟩ (one_gauss i j)
  · have e : (fun ω => ((1 / 2 : ℝ) • (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) • (A ω * (Y ω * Y ω))))) i j) =
        fun ω => (fun _ => (((1 / 2 : ℚ) : ℝ) : ℂ)) ω *
          (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) • (A ω * (Y ω * Y ω)))) i j := by
      funext ω; rw [Matrix.smul_apply, Complex.real_smul]; push_cast; ring
    rw [e]
    exact ((cost_gauss (rat_gauss _)).mul (comp_mem (mEnt_sub.mp g4 i j))).le (by norm_num)
  · simp only [Fintype.card_fin]; ring_nf; omega

lemma cost_herm (p : Fin M → Fin N) {Gt : Ω → Matrix (Fin N) (Fin N) ℂ} (hS : mEnt Gt ⊆ S) :
    Computes S (mEnt fun ω => herm ((Gt ω).submatrix p p)) (M * M * 4) := by
  have := cost_ent (S := S) (X := fun ω => herm ((Gt ω).submatrix p p)) (c := 4) fun i j => by
    have e : (fun ω => herm ((Gt ω).submatrix p p) i j) = fun ω =>
        (fun _ => (((1 / 2 : ℚ) : ℝ) : ℂ)) ω * (Gt ω (p i) (p j) + star (Gt ω (p j) (p i))) := by
      funext ω
      simp only [herm, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, submatrix_apply,
        Complex.real_smul]
      push_cast; ring
    rw [e]
    exact ((cost_gauss (rat_gauss _)).mul (comp_add (comp_mem (mEnt_sub.mp hS _ _))
      (comp_mem (mEnt_sub.mp hS _ _)).star)).le (by norm_num)
  rwa [Fintype.card_fin] at this

/-- **Number of operations for the rows**: from the entries of `Gt` a program computes the entries
    of `nsRows p r k Gt` in at most `(k + 2) · 8 (N + 1)³` operations. -/
theorem cost_nsRows (p : Fin M → Fin N) (hMN : M ≤ N) (r k : ℕ)
    {Gt : Ω → Matrix (Fin N) (Fin N) ℂ} (hS : mEnt Gt ⊆ S) :
    Computes S (mEnt fun ω => nsRows p r k (Gt ω)) ((k + 2) * (8 * (N + 1) ^ 3)) := by
  set A : Ω → Matrix (Fin M) (Fin M) ℂ := fun ω => herm ((Gt ω).submatrix p p) with hA
  set κ : ℚ := (r : ℚ)⁻¹ ^ 2 with hκ
  have e : (fun ω => nsRows p r k (Gt ω)) =
      fun ω => (((r : ℚ)⁻¹ : ℚ) : ℝ) • nsIter (A ω) (κ : ℝ) k * sel p := by
    funext ω; simp only [nsRows, hA, hκ]; push_cast; rfl
  rw [e]
  set T : ℕ → Set (Ω → ℂ) := fun j => mEnt fun ω => nsIter (A ω) (κ : ℝ) j with hT
  refine ((cost_herm p hS).bind fun S₁ s1 g1 =>
    (cost_ent (X := fun _ : Ω => (1 : Matrix (Fin M) (Fin M) ℂ)) (c := 1) fun i j =>
      cost_gauss (one_gauss i j)).bind fun S₂ s2 g2 =>
    (Computes.loop (T := T) k g2 fun j _ S₃ s3 g3 =>
      cost_nsStep κ ((g1.trans s2).trans s3) g3).bind fun S₄ s4 g4 =>
    (cost_ent (c := 2) fun i j => ?_).bind fun S₅ s5 g5 =>
    (cost_ent (X := fun _ : Ω => sel p) (c := 1) fun i j => cost_gauss ?_).bind fun S₆ s6 g6 =>
    cost_mmul (g5.trans s6) g6).le ?_
  · have e : (fun ω => ((((r : ℚ)⁻¹ : ℚ) : ℝ) • nsIter (A ω) (κ : ℝ) k) i j) =
        fun ω => (fun _ => ((((r : ℚ)⁻¹ : ℚ) : ℝ) : ℂ)) ω * nsIter (A ω) (κ : ℝ) k i j := by
      funext ω; rw [Matrix.smul_apply, Complex.real_smul]
    rw [e]
    exact (cost_gauss (rat_gauss _)).mul (comp_mem (mEnt_sub.mp g4 i j))
  · unfold sel; split_ifs
    exacts [gauss.one_mem, gauss.zero_mem]
  · simp only [Fintype.card_fin]
    have h1 : 6 * M ^ 3 + 9 * M ^ 2 ≤ 8 * (N + 1) ^ 3 := by
      have : M ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hMN 2
      have : M ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hMN 3
      have e : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
      omega
    have h2 : k * (6 * M ^ 3 + 9 * M ^ 2) ≤ k * (8 * (N + 1) ^ 3) := Nat.mul_le_mul_left k h1
    have h3 : M * M * 4 + M * M * 1 + M * M * 2 + M * N * 1 + M * N * (2 * M + 1) ≤
        16 * (N + 1) ^ 3 := by
      have : M * M ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : M * N ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : M * N * M ≤ (N + 1) * (N + 1) * (N + 1) := Nat.mul_le_mul this (by omega)
      have e3 : (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by ring
      have : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have e : (k + 2) * (8 * (N + 1) ^ 3) = k * (8 * (N + 1) ^ 3) + 16 * (N + 1) ^ 3 := by ring
    rw [e]
    nlinarith

end cost
end ImpurityComplexity.Quench
