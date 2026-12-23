import ImpurityComplexity.DMFTStability

/-!
# Exact iterates on a sliced contour need not be bath kernels

`dmft_finite` assumes that the exact iterates are kernels of real baths. On a time-sliced contour
this fails in general: on one slice with phase `i` and `t² = 2π`, the first step from the atomic
limit has partition function `1 + e^{iπ} = 0` (`not_isBathKernel_step`), and the estimate of
`dmft_finite` itself fails (`dmft_finite_fails`). Without the assumption the estimate holds for
small kernels: once `q (1 + 4ρ) ≤ 4ρ` the ball `c ‖Δ‖ ≤ ρ` is invariant and receives the next
iterate of every bath kernel, and around it the correlators are Lipschitz with constant `4`
(`dmft_finite_small`, `dmft_finite_zero`).
-/

namespace ImpurityComplexity

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Error propagation with a general guard -/

section Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable {J : F →ₗ[ℝ] E} {t c L : ℝ} {G : E → F} (hJ : ∀ g, ‖J g‖ ≤ L ^ 2 * ‖g‖)

include hJ in
/-- `dmft_error_propagation` with the guard `g` in place of `1/4`. -/
theorem dmft_error_propagation_guard {Phys : E → Prop} (hc : 0 ≤ c) {g : ℝ}
    (hstab : ∀ Δ, Phys Δ → ∀ Δ', c * ‖Δ' - Δ‖ ≤ g → ‖G Δ' - G Δ‖ ≤ 4 * c * ‖Δ' - Δ‖)
    {Δ Δt : ℕ → E} {Gt : ℕ → F} {R : ℕ} {η : ℝ} (hP : ∀ r ≤ R, Phys (Δ r))
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap J t G (Δ r))
    (hGt : ∀ r < R, ‖Gt r - G (Δt r)‖ ≤ η) (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • J (Gt r))
    (h0 : c * ‖Δt 0 - Δ 0‖ ≤ g) (hR : c * dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1) ≤ g) :
    (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t L ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ g → ‖G (Δt R) - G (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) := by
  refine ⟨fun r => ?_, hstab _ (hP R le_rfl) _⟩
  induction r with
  | zero => intro _; simp [dmftError]
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have hsmall : c * ‖Δt r - Δ r‖ ≤ g := by
      have h := ih.trans (dmftError_le_max (t := t) (L := L) hc ‖Δt 0 - Δ 0‖ η
        (show r ≤ R - 1 by omega))
      refine (mul_le_mul_of_nonneg_left h hc).trans ?_
      rcases max_choice ‖Δt 0 - Δ 0‖ (dmftError c t L ‖Δt 0 - Δ 0‖ η (R - 1)) with h | h <;>
        rw [h] <;> assumption
    have h1 := dmft_lipschitz (t := t) hJ (hstab _ (hP r (by omega)) _ hsmall)
    have h2 : ‖t ^ 2 • J (Gt r) - dmftMap J t G (Δt r)‖ ≤ t ^ 2 * L ^ 2 * η :=
      (norm_step_le hJ _ _).trans (mul_le_mul_of_nonneg_left (hGt r (by omega)) (by positivity))
    rw [hΔt r (by omega), hΔ r (by omega), dmftError_succ]
    have h3 := norm_add_le (t ^ 2 • J (Gt r) - dmftMap J t G (Δt r))
      (dmftMap J t G (Δt r) - dmftMap J t G (Δ r))
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left ih (dmftRate_nonneg (t := t) (L := L) hc)
    linarith

end Iteration

/-! ### Bath kernels and small kernels -/

namespace Sliced

variable {n : Type*} [Fintype n] [DecidableEq n] {P : Type*} [Fintype P] (S : Sliced n P)

/-- The partition function of a bath kernel is not zero. -/
lemma IsBathKernel.den_ne_zero {K : P × P → ℂ} (hK : S.IsBathKernel K) : S.den K ≠ 0 := by
  obtain ⟨N, _, _, _, S', z, hz, hS⟩ := hK
  obtain ⟨Z, hZ, hnil, -⟩ := S'.atomic
  have h := (hS 0).1
  rw [add_zero] at h
  rw [h, den, perturbed_zero, hnil]
  exact mul_ne_zero hz (by exact_mod_cast hZ.ne')

/-- Around a bath kernel the normalized correlators are bounded by one. -/
lemma IsBathKernel.norm_le_one {K : P × P → ℂ} (hK : S.IsBathKernel K) (q : P × P) :
    ‖S.num K q / S.den K‖ ≤ 1 := by
  obtain ⟨N, _, _, _, S', z, hz, hS⟩ := hK
  obtain ⟨Z, hZ, hnil, hY⟩ := S'.atomic
  have h := hS 0
  rw [add_zero] at h
  rw [h.1, h.2, num, den, perturbed_zero, perturbed_zero, hnil, mul_div_mul_left _ _ hz]
  simpa [bilinears] using (hY (S'.X q) (S'.X_le q)).1 0 Fin.elim0

section Small

variable {κ : P × P → ℂ} {c : ℝ} (hκ : ∀ q, ‖κ q‖ ≤ c)
include hκ

/-- Small kernels stay small: from `c ‖Δ‖ ≤ ρ ≤ 1/8` one exact step gives `c ‖Δ'‖ ≤ ρ` once
    `q (1 + 4ρ) ≤ 4ρ`. -/
lemma dmftMap_small [Nonempty n] (hc : 0 ≤ c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t ρ : ℝ}
    (hρ : ρ ≤ 1 / 8) (hq : dmftRate c t (∑ a, w a) * (1 + 4 * ρ) ≤ 4 * ρ)
    {Δ : PiLp 1 fun _ : P × P => ℂ} (hΔ : c * ‖Δ‖ ≤ ρ) :
    c * ‖dmftMap (cells w) t (S.green κ) Δ‖ ≤ ρ := by
  have h1 := S.green_small hκ hc Δ 0 (hΔ.trans hρ) (by simp)
  rw [sub_zero] at h1
  have h2 : ‖S.green κ Δ‖ ≤ 1 + 4 * ρ := by
    have h3 := norm_sub_norm_le (S.green κ Δ) (S.green κ 0)
    have h4 := S.norm_green_zero_le (κ := κ)
    nlinarith
  have h5 := norm_step_le (t := t) (norm_cells_le hw) (S.green κ Δ) 0
  rw [map_zero, smul_zero, sub_zero, sub_zero] at h5
  calc c * ‖dmftMap (cells w) t (S.green κ) Δ‖
      ≤ c * (t ^ 2 * (∑ a, w a) ^ 2 * (1 + 4 * ρ)) := by
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) hc
        gcongr
    _ = dmftRate c t (∑ a, w a) * (1 + 4 * ρ) / 4 := by rw [dmftRate]; ring
    _ ≤ ρ := by linarith

omit hκ in
/-- The correlators of a bath kernel are bounded by one. -/
lemma norm_green_le_of_bath {Δ : PiLp 1 fun _ : P × P => ℂ}
    (hΔ : S.IsBathKernel fun q => κ q * Δ q) : ‖S.green κ Δ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q => IsBathKernel.norm_le_one S hΔ q

omit hκ in
/-- One exact step from a bath kernel gives `c ‖Δ'‖ ≤ q / 4`. -/
lemma dmftMap_of_bath (hc : 0 ≤ c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t ρ : ℝ}
    (hq : dmftRate c t (∑ a, w a) ≤ 4 * ρ) {Δ : PiLp 1 fun _ : P × P => ℂ}
    (hΔ : S.IsBathKernel fun q => κ q * Δ q) :
    c * ‖dmftMap (cells w) t (S.green κ) Δ‖ ≤ ρ := by
  have h5 := norm_step_le (t := t) (norm_cells_le hw) (S.green κ Δ) 0
  rw [map_zero, smul_zero, sub_zero, sub_zero] at h5
  calc c * ‖dmftMap (cells w) t (S.green κ) Δ‖ ≤ c * (t ^ 2 * (∑ a, w a) ^ 2 * 1) := by
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) hc
        gcongr
        exact S.norm_green_le_of_bath hΔ
    _ = dmftRate c t (∑ a, w a) / 4 := by rw [dmftRate]; ring
    _ ≤ ρ := by linarith

/-- **Finite iterations for small kernels**, with no assumption on the later iterates. Let the
    exact iteration start at a bath kernel, for example `0`, or in the ball `c ‖Δ‖ ≤ ρ`. If
    `q (1 + 4ρ) ≤ 4ρ`, all later exact iterates lie in the ball, and the estimate of `dmft_finite`
    holds with a guard `g ≤ 1/8 - ρ` in place of `1/4`. -/
theorem dmft_finite_small [Nonempty n] (hc : 0 ≤ c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a)
    {t η ρ g : ℝ} {R : ℕ} (hρ : 0 ≤ ρ) (hρg : ρ + g ≤ 1 / 8)
    (hq : dmftRate c t (∑ a, w a) * (1 + 4 * ρ) ≤ 4 * ρ)
    {Δ Δt : ℕ → PiLp 1 fun _ : P × P => ℂ} {Gt : ℕ → P × P → ℂ}
    (hΔ0 : S.IsBathKernel (fun q => κ q * Δ 0 q) ∨ c * ‖Δ 0‖ ≤ ρ)
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap (cells w) t (S.green κ) (Δ r))
    (hGt : ∀ r < R, ‖Gt r - S.green κ (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • cells w (Gt r)) (h0 : c * ‖Δt 0 - Δ 0‖ ≤ g)
    (hR : c * dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η (R - 1) ≤ g) :
    (∀ r ≤ R, r ≠ 0 → c * ‖Δ r‖ ≤ ρ) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ g → ‖S.green κ (Δt R) - S.green κ (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) := by
  have hg : 0 ≤ g := (mul_nonneg hc (norm_nonneg _)).trans h0
  have hρ8 : ρ ≤ 1 / 8 := by linarith
  have hq4 : dmftRate c t (∑ a, w a) ≤ 4 * ρ := by
    have := dmftRate_nonneg (t := t) (L := ∑ a, w a) hc
    nlinarith
  set Phys : (PiLp 1 fun _ : P × P => ℂ) → Prop :=
    fun Δ => S.IsBathKernel (fun q => κ q * Δ q) ∨ c * ‖Δ‖ ≤ ρ
  have hstep : ∀ Δ, Phys Δ → c * ‖dmftMap (cells w) t (S.green κ) Δ‖ ≤ ρ := by
    rintro Δ (h | h)
    · exact S.dmftMap_of_bath hc hw hq4 h
    · exact S.dmftMap_small hκ hc hw hρ8 hq h
  have hP : ∀ r ≤ R, Phys (Δ r) ∧ (r ≠ 0 → c * ‖Δ r‖ ≤ ρ) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨hΔ0, fun h => absurd rfl h⟩
    | succ r ih =>
      intro hr
      rw [hΔ r (by omega)]
      have h := hstep _ (ih (by omega)).1
      exact ⟨Or.inr h, fun _ => h⟩
  have hstab : ∀ Δ, Phys Δ → ∀ Δ', c * ‖Δ' - Δ‖ ≤ g →
      ‖S.green κ Δ' - S.green κ Δ‖ ≤ 4 * c * ‖Δ' - Δ‖ := by
    rintro Δ (hΔ | hΔ) Δ' h
    · exact S.green_phys hκ hc Δ hΔ Δ' (by linarith)
    · have h1 : c * ‖Δ'‖ ≤ 1 / 8 := by
        have := norm_sub_norm_le Δ' Δ
        nlinarith
      exact S.green_small hκ hc Δ' Δ h1 (hΔ.trans hρ8)
  exact ⟨fun r hr => (hP r hr).2, dmft_error_propagation_guard (norm_cells_le hw) hc hstab
    (fun r hr => (hP r hr).1) hΔ hGt hΔt h0 hR⟩

/-- **Finite iterations from the atomic limit.** For `4 c t² L² ≤ 1/5` the exact iterates from
    `Δ₀ = 0` stay in the ball `c ‖Δ‖ ≤ 1/16`, and the estimate of `dmft_finite` holds with the guard
    `1/16`. -/
theorem dmft_finite_zero [Nonempty n] (hc : 0 ≤ c) {w : P → ℝ} (hw : ∀ a, 0 ≤ w a) {t η : ℝ}
    {R : ℕ} (hq : dmftRate c t (∑ a, w a) ≤ 1 / 5)
    {Δ Δt : ℕ → PiLp 1 fun _ : P × P => ℂ} {Gt : ℕ → P × P → ℂ} (hΔ0 : Δ 0 = 0)
    (hΔ : ∀ r < R, Δ (r + 1) = dmftMap (cells w) t (S.green κ) (Δ r))
    (hGt : ∀ r < R, ‖Gt r - S.green κ (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • cells w (Gt r)) (h0 : c * ‖Δt 0 - Δ 0‖ ≤ 1 / 16)
    (hR : c * dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η (R - 1) ≤ 1 / 16) :
    (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ dmftError c t (∑ a, w a) ‖Δt 0 - Δ 0‖ η r) ∧
      (c * ‖Δt R - Δ R‖ ≤ 1 / 16 →
        ‖S.green κ (Δt R) - S.green κ (Δ R)‖ ≤ 4 * c * ‖Δt R - Δ R‖) :=
  (S.dmft_finite_small hκ hc hw (ρ := 1 / 16) (by norm_num) (by norm_num) (by linarith)
    (Or.inr (by rw [hΔ0, norm_zero, mul_zero]; norm_num)) hΔ hGt hΔt h0 hR).2

end Small

end Sliced

/-! ### One level on one slice -/

namespace OneSlice

/-- The annihilator of one fermion level. -/
def d : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

lemma norm_le_one_of_proj {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (h1 : Aᴴ = A) (h2 : A * A = A) : ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h1, h2] at h
  nlinarith [norm_nonneg A]

lemma dH_mul_d : dᴴ * d = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]

lemma d_mul_dH : d * dᴴ = !![1, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]

lemma norm_d_le : ‖d‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self d
  have hn : ‖dᴴ * d‖ ≤ 1 := by
    refine norm_le_one_of_proj ?_ ?_ <;> rw [dH_mul_d]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [norm_nonneg d]

lemma norm_dH_le : ‖dᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact norm_d_le

lemma contour : IsContour (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 [(0, 1)] where
  ne_nil := by simp
  slice p hp := by
    rw [List.mem_singleton.mp hp]; exact ⟨le_rfl, norm_one_matrix_le⟩
  length := by simp
  closed := by simp [word, heat_zero]

/-- An insertion at the only slice. -/
def at0 (A : Matrix (Fin 2) (Fin 2) ℂ) : Insertion 1 (Fin 2) := ⟨⟨0, Nat.one_pos⟩, A, true⟩

/-- One level at infinite temperature, on a contour with one slice; `G = ⟨d d†⟩`. -/
noncomputable def S : Sliced (Fin 2) Unit where
  H := 0
  β := 0
  l := [(0, 1)]
  dag _ := at0 dᴴ
  ann _ := at0 d
  X _ := [at0 d, at0 dᴴ]
  herm := isHermitian_zero
  contour := contour
  dag_le _ := norm_dH_le
  ann_le _ := norm_d_le
  X_le _ x hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact norm_d_le
    · exact norm_dH_le

lemma inversions_eq_zero (s : List (Insertion 1 (Fin 2))) : Insertion.inversions s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [Insertion.inversions, ih, add_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro y _
    simp [Subsingleton.elim y.site x.site]

lemma ordered_one (s : List (Insertion 1 (Fin 2))) :
    ordered (0 : Matrix (Fin 2) (Fin 2) ℂ) [(0, 1)] s = (s.map Insertion.op).prod.trace := by
  have h : (s.filter fun x => decide (x.site = 0)) = s :=
    List.filter_eq_self.mpr fun x _ => by simp [Subsingleton.elim x.site 0]
  simp [ordered, inversions_eq_zero, word, heat_zero, Insertion.at_, h]

lemma ordered_eq (s : List (Insertion S.l.length (Fin 2))) :
    ordered S.H S.l s = (s.map Insertion.op).prod.trace :=
  ordered_one s

lemma prod_bilinears {k : ℕ} (p : Fin k → Unit × Unit) :
    ((bilinears S.dag S.ann p).map Insertion.op).prod = (dᴴ * d) ^ k := by
  induction k with
  | zero => simp [bilinears]
  | succ k ih =>
    have e : bilinears S.dag S.ann p = [S.dag (p 0).1, S.ann (p 0).2] ++
        bilinears S.dag S.ann (fun i => p i.succ) := by
      simp [bilinears, List.ofFn_succ]
    rw [e, List.map_append, List.prod_append, ih, pow_succ']
    simp [S, at0, Matrix.mul_assoc]

lemma proj_pow (k : ℕ) :
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ (k + 1) = !![0, 0; 0, 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma taylorTerm_unit (K : Unit × Unit → ℂ) (c : (k : ℕ) → (Fin k → Unit × Unit) → ℂ) (k : ℕ) :
    taylorTerm K c k = K ((), ()) ^ k / k.factorial * c k (fun _ => ((), ())) := by
  let _ : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  rw [taylorTerm, Fintype.sum_unique]
  show (k.factorial : ℂ)⁻¹ * ((∏ _j : Fin k, K ((), ())) * c k default) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The partition function with kernel `K` is `1 + e^K`. -/
lemma den_eq (K : Unit × Unit → ℂ) : S.den K = 1 + Complex.exp (K ((), ())) := by
  have hc : ∀ k, ordered S.H S.l ([] ++ bilinears S.dag S.ann (fun _ : Fin k => ((), ()))) =
      1 + if k = 0 then 1 else 0 := by
    intro k
    rw [List.nil_append, ordered_eq, prod_bilinears, dH_mul_d]
    rcases k with _ | k
    · simp [Matrix.trace]; norm_num
    · rw [proj_pow]; simp [Matrix.trace, Fin.sum_univ_two]
  have h : HasSum (fun k => K ((), ()) ^ k / k.factorial * (1 + if k = 0 then 1 else 0))
      (Complex.exp (K ((), ())) + 1) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (K ((), ()))
    rw [← Complex.exp_eq_exp_ℂ] at h1
    have h2 := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    convert h1.add h2 using 1
    funext k
    split_ifs with hk
    · subst hk; simp
    · simp
  rw [Sliced.den, perturbed, add_comm]
  refine (HasSum.tsum_eq ?_)
  convert h using 1
  funext k
  rw [taylorTerm_unit, hc]

/-- The correlator `⟨d d†⟩` is `1` for every kernel. -/
lemma num_eq (K : Unit × Unit → ℂ) (q : Unit × Unit) : S.num K q = 1 := by
  have hc : ∀ k, ordered S.H S.l (S.X q ++ bilinears S.dag S.ann (fun _ : Fin k => ((), ()))) =
      if k = 0 then 1 else 0 := by
    intro k
    rw [ordered_eq, List.map_append, List.prod_append, prod_bilinears, dH_mul_d]
    have e : ((S.X q).map Insertion.op).prod = d * dᴴ := by simp [S, at0]
    rw [e, d_mul_dH]
    rcases k with _ | k
    · simp [Matrix.trace, Fin.sum_univ_two]
    · rw [proj_pow]; simp [Matrix.trace, Fin.sum_univ_two]
  rw [Sliced.num, perturbed, tsum_eq_single 0]
  · rw [taylorTerm_unit, hc]; simp
  · intro k hk
    rw [taylorTerm_unit, hc, ite_eq_right_iff.mpr (fun h => absurd h hk), mul_zero]

lemma green_eq (κ : Unit × Unit → ℂ) (Δ : PiLp 1 fun _ : Unit × Unit => ℂ) (q : Unit × Unit) :
    S.green κ Δ q = 1 / (1 + Complex.exp (κ ((), ()) * Δ ((), ()))) := by
  rw [Sliced.green, num_eq, den_eq]

/-- Cells of length one. -/
def w₁ : Unit → ℝ := fun _ => 1

/-- The phase `i` on the only pair of cells. -/
def κ₁ : Unit × Unit → ℂ := fun _ => Complex.I

lemma dmftMap_apply (t : ℝ) (G : (PiLp 1 fun _ : Unit × Unit => ℂ) → Unit × Unit → ℂ)
    (Δ : PiLp 1 fun _ : Unit × Unit => ℂ) :
    dmftMap (Sliced.cells w₁) t G Δ ((), ()) = (t ^ 2 : ℝ) * G Δ ((), ()) := by
  simp [dmftMap, Sliced.cells, Complex.real_smul, w₁]

/-- The hopping `t = √(2π)`. -/
noncomputable def t₁ : ℝ := Real.sqrt (2 * Real.pi)

lemma t₁_sq : t₁ ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)

/-- The first exact iterate from the atomic limit. -/
noncomputable def Δ₁ : PiLp 1 fun _ : Unit × Unit => ℂ :=
  dmftMap (Sliced.cells w₁) t₁ (S.green κ₁) 0

lemma Δ₁_apply : Δ₁ ((), ()) = Real.pi := by
  rw [Δ₁, dmftMap_apply, green_eq, t₁_sq]
  simp only [PiLp.zero_apply, mul_zero, Complex.exp_zero]
  push_cast; ring

lemma den_Δ₁ : S.den (fun q => κ₁ q * Δ₁ q) = 0 := by
  rw [den_eq, Δ₁_apply, κ₁, mul_comm, Complex.exp_pi_mul_I]; ring

/-- **The exact iterate need not be a bath kernel.** On a contour with one slice, with the phase
    `i` and `t² = 2π`, the first step from the atomic limit has partition function
    `1 + e^{iπ} = 0`. -/
theorem not_isBathKernel_step :
    S.IsBathKernel (fun q => κ₁ q * (0 : PiLp 1 fun _ : Unit × Unit => ℂ) q) ∧
      ¬ S.IsBathKernel fun q => κ₁ q * dmftMap (Sliced.cells w₁) t₁ (S.green κ₁) 0 q := by
  refine ⟨?_, fun h => (Sliced.IsBathKernel.den_ne_zero S h) den_Δ₁⟩
  have e : (fun q => κ₁ q * (0 : PiLp 1 fun _ : Unit × Unit => ℂ) q) = 0 := by ext; simp
  rw [e]; exact S.isBathKernel_zero

lemma exp_ne_one : Complex.exp (Complex.I * (Real.pi / 50 : ℝ)) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have h1 := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at h1
  have h2 : (m : ℝ) * 100 = 1 := by
    have := Real.pi_pos
    field_simp at h1
    linarith
  have h3 : m * 100 = 1 := by exact_mod_cast h2
  omega

/-- **The estimate of `dmft_finite` fails without its hypothesis.** Here `c = 1`, the cells have
    length one, and every other hypothesis holds: the exact iteration starts in the atomic limit,
    the solver errs by `η = 1/100` at the first step, and the guards hold. The exact iterate `Δ₁`
    is not a bath kernel, and the correlators near it are not Lipschitz with constant `4`. -/
theorem dmft_finite_fails :
    ∃ (Δ Δt : ℕ → PiLp 1 fun _ : Unit × Unit => ℂ) (Gt : ℕ → Unit × Unit → ℂ) (η : ℝ),
      (∀ q, ‖κ₁ q‖ ≤ 1) ∧ Δ 0 = 0 ∧
      (∀ r < 1, Δ (r + 1) = dmftMap (Sliced.cells w₁) t₁ (S.green κ₁) (Δ r)) ∧
      (∀ r < 1, ‖Gt r - S.green κ₁ (Δt r)‖ ≤ η) ∧
      (∀ r < 1, Δt (r + 1) = t₁ ^ 2 • Sliced.cells w₁ (Gt r)) ∧
      1 * ‖Δt 0 - Δ 0‖ ≤ 1 / 4 ∧
      1 * dmftError 1 t₁ (∑ a, w₁ a) ‖Δt 0 - Δ 0‖ η (1 - 1) ≤ 1 / 4 ∧
      1 * ‖Δt 1 - Δ 1‖ ≤ 1 / 4 ∧
      4 * 1 * ‖Δt 1 - Δ 1‖ < ‖S.green κ₁ (Δt 1) - S.green κ₁ (Δ 1)‖ := by
  set ε : Unit × Unit → ℂ := fun _ => ((1 / 100 : ℝ) : ℂ)
  set Gt : ℕ → Unit × Unit → ℂ := fun _ => S.green κ₁ 0 + ε
  set Δ : ℕ → PiLp 1 fun _ : Unit × Unit => ℂ := fun r => if r = 0 then 0 else Δ₁
  set Δt : ℕ → PiLp 1 fun _ : Unit × Unit => ℂ :=
    fun r => if r = 0 then 0 else t₁ ^ 2 • Sliced.cells w₁ (Gt 0)
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hd : Δt 1 - Δ 1 = WithLp.toLp 1 fun _ => ((Real.pi / 50 : ℝ) : ℂ) := by
    ext q
    simp only [Δt, Δ, one_ne_zero, ite_false, Gt, Δ₁, PiLp.sub_apply]
    rw [show q = ((), ()) from rfl, dmftMap_apply]
    simp only [Sliced.cells, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, Pi.add_apply, ε]
    simp only [Complex.real_smul, t₁_sq, w₁]
    push_cast; ring
  have hn : ‖Δt 1 - Δ 1‖ = Real.pi / 50 := by
    rw [hd, PiLp.norm_eq_of_L1]
    simp [abs_of_pos hpi]
  have hΔt : Δt 1 ((), ()) = Real.pi + Real.pi / 50 := by
    have h := congrArg (fun f : PiLp 1 (fun _ : Unit × Unit => ℂ) => f ((), ())) hd
    simp only [PiLp.sub_apply] at h
    have h1 : Δ 1 ((), ()) = Real.pi := Δ₁_apply
    rw [h1] at h
    push_cast at h
    linear_combination h
  have hG1 : S.green κ₁ (Δ 1) = 0 := by
    funext q
    rw [green_eq]
    show 1 / (1 + Complex.exp (κ₁ ((), ()) * Δ₁ ((), ()))) = 0
    rw [Δ₁_apply, κ₁, mul_comm, Complex.exp_pi_mul_I]; simp
  have hGt : S.green κ₁ (Δt 1) ((), ()) =
      1 / (1 - Complex.exp (Complex.I * (Real.pi / 50 : ℝ))) := by
    rw [green_eq, hΔt]
    congr 2
    rw [show κ₁ ((), ()) * ((Real.pi : ℂ) + (Real.pi : ℂ) / 50) =
      Real.pi * Complex.I + Complex.I * (Real.pi / 50 : ℝ) by simp [κ₁]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hsmall : ‖Complex.exp (Complex.I * (Real.pi / 50 : ℝ)) - 1‖ ≤ 2 * (Real.pi / 50) := by
    have h : ‖Complex.I * ((Real.pi / 50 : ℝ) : ℂ)‖ = Real.pi / 50 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := Complex.norm_exp_sub_one_le (x := Complex.I * ((Real.pi / 50 : ℝ) : ℂ)) (by
      rw [h]; linarith)
    rwa [h] at this
  have hne : 1 - Complex.exp (Complex.I * (Real.pi / 50 : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm exp_ne_one)
  have hbig : 25 / Real.pi ≤
      ‖S.green κ₁ (Δt 1) - S.green κ₁ (Δ 1)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ ((), ()))
    rw [hG1, Pi.sub_apply, Pi.zero_apply, sub_zero, hGt, norm_div, norm_one]
    rw [norm_sub_rev] at hsmall
    have hpos : 0 < ‖1 - Complex.exp (Complex.I * (Real.pi / 50 : ℝ))‖ := norm_pos_iff.mpr hne
    rw [div_le_div_iff₀ hpi hpos]
    nlinarith
  refine ⟨Δ, Δt, fun r => S.green κ₁ (Δt r) + ε, 1 / 100, fun q => by simp [κ₁], rfl,
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · obtain rfl : r = 0 := by omega
    rfl
  · rw [add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun q => ?_
    simp [ε]
  · obtain rfl : r = 0 := by omega
    simp [Δt, Gt]
  · simp [Δt, Δ]
  · simp [Δt, Δ, dmftError]
  · rw [hn]; linarith
  · rw [hn]
    refine lt_of_lt_of_le ?_ hbig
    rw [lt_div_iff₀ hpi]
    nlinarith

end OneSlice

end ImpurityComplexity
