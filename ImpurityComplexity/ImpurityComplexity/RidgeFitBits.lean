import ImpurityComplexity.RidgeFit
import ImpurityComplexity.RidgeFitElim

/-!
# Cost of the regularized fit

The program for `fit A v P mu y = (Aᴴ V A + μ P²)⁻¹ Aᴴ V y`, for a family of instances with `N` rows
and `M` columns. Its inputs are the entries of `A`, the row weights `v_j`, the numbers `P_k²`, `μ`
and the data `y_j` (`fitIn`). It forms the normal equations, with sums as trees, and solves them by
elimination without pivoting. `fit_cost`: at most `16 (M³ + N M²)` operations. `fit_bits`: for
bounded data, in the model with levels, `O((M + log N) log(M Q/(μ₀ ε)))` bits give the error `ε`.
`dcost_fit` is the program itself, for composition with other programs.
-/

namespace ImpurityComplexity.Ridge

set_option linter.unusedSectionVars false

open Matrix Arith

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-- The inputs of the fit: the entries of `A`, the row weights `v_j`, the squares `P_k²`, the
    parameter `μ` and the data `y_j`, as functions on the family `Ω` of instances. -/
def fitIn (A : Ω → Matrix ι (Fin M) ℂ) (v : Ω → ι → ℝ) (P : Ω → Fin M → ℝ) (mu : Ω → ℝ)
    (y : Ω → ι → ℂ) : Set (Ω → ℂ) :=
  (mEnt A ∪ vEnt fun ω j => (v ω j : ℂ)) ∪
    ((vEnt fun ω k => ((P ω k ^ 2 : ℝ) : ℂ)) ∪ ({fun ω => (mu ω : ℂ)} ∪ vEnt y))

/-- Bounds for a family of fits: `|A_jk| ≤ 2`, row weights `v_j ≥ 0` with sum at most `1`,
    `1 ≤ P_k ≤ Q`, `μ₀ ≤ μ ≤ Q` with `0 < μ₀ ≤ 1`, and `|y_j| ≤ Q`. -/
structure FitData (A : Ω → Matrix ι (Fin M) ℂ) (v : Ω → ι → ℝ) (P : Ω → Fin M → ℝ) (mu : Ω → ℝ)
    (y : Ω → ι → ℂ) (Q mu₀ : ℝ) : Prop where
  one_le : 1 ≤ Q
  mu₀_pos : 0 < mu₀
  mu₀_le : mu₀ ≤ 1
  A_le : ∀ ω j k, ‖A ω j k‖ ≤ 2
  v_nonneg : ∀ ω j, 0 ≤ v ω j
  v_sum : ∀ ω, ∑ j, v ω j ≤ 1
  one_le_P : ∀ ω k, 1 ≤ P ω k
  P_le : ∀ ω k, P ω k ≤ Q
  le_mu : ∀ ω, mu₀ ≤ mu ω
  mu_le : ∀ ω, mu ω ≤ Q
  y_le : ∀ ω j, ‖y ω j‖ ≤ Q

/-! ## The normal equations in coordinates -/

lemma normalM_entry (A : Matrix ι (Fin M) ℂ) (v : ι → ℝ) (P : Fin M → ℝ) (mu : ℝ) (k l : Fin M) :
    normalM A v P mu k l = (fun j => star ((v j : ℂ) * A j k)) ⬝ᵥ (fun j => A j l) +
      if k = l then (mu : ℂ) * ((P k ^ 2 : ℝ) : ℂ) else 0 := by
  rw [normalM, Matrix.add_apply, diagonal_apply, Matrix.mul_apply, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, diagonal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · split_ifs
    · push_cast; ring
    · rfl

lemma normalV_entry (A : Matrix ι (Fin M) ℂ) (v : ι → ℝ) (y : ι → ℂ) (k : Fin M) :
    normalV A v y k = (fun j => star ((v j : ℂ) * A j k)) ⬝ᵥ y := by
  rw [normalV, mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- The quadratic form of the normal equations is at least `μ`. -/
lemma normalM_pos {A : Matrix ι (Fin M) ℂ} {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) {P : Fin M → ℝ}
    {p mu₀ mu : ℝ} (hp : 0 ≤ p) (hP : ∀ k, p ≤ P k) (h0 : 0 ≤ mu₀) (hm : mu₀ ≤ mu)
    (u : Fin M → ℂ) :
    mu₀ * p ^ 2 * ∑ k, ‖u k‖ ^ 2 ≤ (star u ⬝ᵥ (normalM A v P mu *ᵥ u)).re := by
  rw [normalM_form A hv, Complex.ofReal_re]
  have h1 : 0 ≤ ∑ j, v j * ‖(A *ᵥ u) j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)
  have h2 : p ^ 2 * ∑ k, ‖u k‖ ^ 2 ≤ ∑ k, (P k * ‖u k‖) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    have := hP k
    gcongr
  have h3 : mu₀ * (p ^ 2 * ∑ k, ‖u k‖ ^ 2) ≤ mu * ∑ k, (P k * ‖u k‖) ^ 2 :=
    mul_le_mul hm h2 (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (h0.trans hm)
  rw [mul_assoc]
  linarith

/-! ## The number of operations -/

variable {A : Ω → Matrix ι (Fin M) ℂ} {v : Ω → ι → ℝ} {P : Ω → Fin M → ℝ} {mu : Ω → ℝ}
  {y : Ω → ι → ℂ}

lemma ops_le (N : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    N * M + M + (N * M + (M * M * (2 * N + 1) + M * (2 * N + 1) + (M * M + 1 + 1 +
      M * (4 * M ^ 2 + 5 * M + 1)))) ≤ 16 * (M ^ 3 + N * M ^ 2) := by
  have h1 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  have h2 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
  have h3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have h4 : N * M ≤ N * M ^ 2 := Nat.mul_le_mul_left N (Nat.le_self_pow (by norm_num) M)
  nlinarith

/-- **Cost of the fit.** For all families `Ω` of matrices `A` with `N` rows and `M` columns, row
    weights `v_j ≥ 0`, numbers `P_k > 0`, `μ > 0` and data `y`, one program computes all components
    of `fit A v P μ y = (Aᴴ V A + μ P²)⁻¹ Aᴴ V y` by at most `16 (M³ + N M²)` operations, from the
    inputs `fitIn`: the entries of `A`, the `v_j`, the `P_k²`, `μ` and the `y_j`. -/
theorem fit_cost (hv : ∀ ω j, 0 ≤ v ω j) (hP : ∀ ω k, 0 < P ω k) (hm : ∀ ω, 0 < mu ω) :
    Computes (fitIn A v P mu y) (vEnt fun ω => fit (A ω) (v ω) (P ω) (mu ω) (y ω))
      (16 * (M ^ 3 + Fintype.card ι * M ^ 2)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact .of_subset (by rintro _ ⟨i, _⟩; exact i.elim0) _
  refine Computes.le ?_ (ops_le (Fintype.card ι) hM)
  have hc : Fintype.card (ι × Fin M) = Fintype.card ι * M := by simp
  have hc' : Fintype.card (Fin M × Fin M) = M * M := by simp
  have g1 := Computes.range (S := fitIn A v P mu y) (k := 1)
    (f := fun (q : ι × Fin M) ω => (v ω q.1 : ℂ) * A ω q.1 q.2) fun q =>
      cost_mul (.inl (.inr ⟨q.1, rfl⟩)) (.inl (.inl ⟨q, rfl⟩))
  have g2 := Computes.range (S := fitIn A v P mu y) (k := 1)
    (f := fun (k : Fin M) ω => (mu ω : ℂ) * ((P ω k ^ 2 : ℝ) : ℂ)) fun k =>
      cost_mul (.inr (.inr (.inl rfl))) (.inr (.inl ⟨k, rfl⟩))
  rw [hc, mul_one] at g1
  rw [Fintype.card_fin, mul_one] at g2
  refine (g1.union g2).bind fun S₁ s1 t1 => ?_
  have g3 := Computes.range (S := S₁) (k := 1)
    (f := fun (q : ι × Fin M) ω => star ((v ω q.1 : ℂ) * A ω q.1 q.2)) fun q =>
      .op (.conj (t1 (.inl ⟨q, rfl⟩)))
  rw [hc, mul_one] at g3
  refine g3.bind fun S₂ s2 t2 => ?_
  have hB : ∀ k, vEnt (fun ω j => star ((v ω j : ℂ) * A ω j k)) ⊆ S₂ := fun k =>
    vEnt_sub.mpr fun j => t2 ⟨(j, k), rfl⟩
  have g4 := Computes.range (S := S₂) (f := fun (q : Fin M × Fin M) ω =>
    (fun j => star ((v ω j : ℂ) * A ω j q.1)) ⬝ᵥ fun j => A ω j q.2) fun q =>
      cost_dot (hB q.1) (vEnt_sub.mpr fun j => s2 (s1 (.inl (.inl ⟨(j, q.2), rfl⟩))))
  have g5 := Computes.range (S := S₂) (f := fun (k : Fin M) ω =>
    (fun j => star ((v ω j : ℂ) * A ω j k)) ⬝ᵥ y ω) fun k =>
      cost_dot (hB k) (vEnt_sub.mpr fun j => s2 (s1 (.inr (.inr (.inr ⟨j, rfl⟩)))))
  rw [hc'] at g4
  rw [Fintype.card_fin] at g5
  refine (g4.union g5).bind fun S₃ s3 t3 => ?_
  have g6 : Computes S₃ (mEnt fun ω => normalM (A ω) (v ω) (P ω) (mu ω)) (M * M) := by
    have := Computes.range (S := S₃) (k := 1)
      (f := fun (q : Fin M × Fin M) ω => normalM (A ω) (v ω) (P ω) (mu ω) q.1 q.2) fun q => by
        simp only [normalM_entry]
        by_cases h : q.1 = q.2
        · simp only [h, ite_true]
          exact cost_add (t3 (.inl ⟨(q.2, q.2), rfl⟩)) (s3 (s2 (t1 (.inr ⟨q.2, rfl⟩))))
        · simp only [h, ite_false, add_zero]
          exact .of_subset (sub_single.mpr (t3 (.inl ⟨q, rfl⟩))) _
    rwa [hc', mul_one] at this
  refine ((g6.union (cost_rat 0)).union (cost_rat 1)).bind fun S₄ s4 t4 => ?_
  exact cost_solve (lam := fun ω => mu ω * (⨅ k, P ω k) ^ 2)
    (fun ω => by
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := P ω)
      have := hP ω k
      have := hm ω
      rw [← hk]; positivity)
    (fun ω => normalM_isHermitian _ (hv ω) _ _)
    (fun ω u => normalM_pos (hv ω) (Real.iInf_nonneg fun k => (hP ω k).le)
      (fun k => ciInf_le (Set.finite_range _).bddBelow k) (hm ω).le le_rfl u)
    (fun _ h => t4 (.inl (.inl h)))
    (vEnt_sub.mpr fun k => by
      simp only [normalV_entry]
      exact s4 (t3 (.inr ⟨k, rfl⟩)))
    (by simpa using t4 (.inl (.inr rfl))) (by simpa using t4 (.inr rfl))

/-! ## The program with bounds -/

/-- The sums of the normal equations. -/
lemma dot_le {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j ≤ 1) {a c : ι → ℂ} {q : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ 2) (hq : 0 ≤ q) (hc : ∀ j, ‖c j‖ ≤ q) :
    ∑ j, ‖star ((v j : ℂ) * a j) * c j‖ ≤ 2 * q := by
  have h1 : ∀ j ∈ Finset.univ, ‖star ((v j : ℂ) * a j) * c j‖ ≤ v j * (2 * q) := fun j _ => by
    rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha j) (hc j) (norm_nonneg _) zero_le_two) (hv j)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) hv1

lemma size_le {M : ℕ} {Q mu₀ : ℝ} (hQ : 1 ≤ Q) (h0 : 0 < mu₀) (h1 : mu₀ ≤ 1) :
    4 ≤ 4 * (M + 1) * Q / mu₀ ∧ 1 / mu₀ ≤ 4 * (M + 1) * Q / mu₀ ∧
      (M + 1) * (5 * Q ^ 3) * (2 * Q) * (1 + M * (5 * Q ^ 3) / mu₀) ≤
        (4 * (M + 1) * Q / mu₀) ^ 7 := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set c := 1 / mu₀ with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ h0]; linarith
  have e1 : 4 * (M + 1) * Q / mu₀ = 4 * ((M + 1) * (Q * c)) := by rw [hc]; ring
  have e2 : (M : ℝ) * (5 * Q ^ 3) / mu₀ = 5 * (M * Q ^ 3 * c) := by rw [hc]; ring
  have hQc : 1 ≤ Q * c := one_le_mul_of_one_le_of_one_le hQ hc1
  have hm1 : (1 : ℝ) ≤ M + 1 := by linarith
  have h3 : 1 ≤ ((M : ℝ) + 1) * (Q * c) := one_le_mul_of_one_le_of_one_le hm1 hQc
  rw [e1, e2]
  refine ⟨by linarith, ?_, ?_⟩
  · have : c ≤ Q * c := le_mul_of_one_le_left (by linarith) hQ
    nlinarith
  · have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ
    have h4 : 1 + 5 * (M * Q ^ 3 * c) ≤ 6 * ((M + 1) * Q ^ 3 * c) := by
      have h5 : 1 ≤ (M + 1) * Q ^ 3 * c :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm1 hQ3) hc1
      have h6 : M * Q ^ 3 * c ≤ (M + 1) * Q ^ 3 * c := by gcongr; linarith
      linarith
    calc _ ≤ (M + 1) * (5 * Q ^ 3) * (2 * Q) * (6 * ((M + 1) * Q ^ 3 * c)) := by gcongr
      _ = 60 * ((M + 1) ^ 2 * (Q ^ 7 * c ^ 1)) := by ring
      _ ≤ 4 ^ 7 * ((M + 1) ^ 7 * (Q ^ 7 * c ^ 7)) := by
        gcongr <;> norm_num
      _ = _ := by ring

/-- **The program of the fit, with levels.** For data bounded as in `FitData`, and any set `S` of
    known numbers that contains the inputs `fitIn`, one program computes the fit from `S` by at most
    `16 (M³ + N M²)` operations on `3 M + ⌈log₂ N⌉ + 4` levels. Its divisors are at least `μ₀`, its
    values at most `(4 (M + 1) Q/μ₀)^16`. -/
theorem dcost_fit {Q mu₀ : ℝ} (h : FitData A v P mu y Q mu₀) {S : Set (Ω → ℂ)}
    (hS : fitIn A v P mu y ⊆ S) :
    DComputes ((4 * (M + 1) * Q / mu₀) ^ 16) mu₀ S
      (vEnt fun ω => fit (A ω) (v ω) (P ω) (mu ω) (y ω))
      (16 * (M ^ 3 + Fintype.card ι * M ^ 2)) (3 * M + Nat.clog 2 (Fintype.card ι) + 4) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    exact .of_subset (by rintro _ ⟨i, _⟩; exact i.elim0) _ _
  obtain ⟨hQ, h0, h01, hA, hv, hv1, hP, hPQ, hm, hmQ, hy⟩ := h
  obtain ⟨z1, z2, z3⟩ := size_le (M := M) hQ h0 h01
  set Y := 4 * (M + 1) * Q / mu₀ with hY
  set R := Y ^ 16 with hRdef
  set D := Nat.clog 2 (Fintype.card ι) with hD
  have hND : Fintype.card ι ≤ 2 ^ D := Nat.le_pow_clog one_lt_two _
  have hR : Y ^ 7 + (Y ^ 7) ^ 2 / mu₀ ≤ R := by
    have h1 : (Y ^ 7) ^ 2 / mu₀ ≤ Y ^ 15 := by
      calc (Y ^ 7) ^ 2 / mu₀ = Y ^ 14 * (1 / mu₀) := by ring
        _ ≤ Y ^ 14 * Y := by gcongr
        _ = _ := by ring
    have h2 : Y ^ 7 ≤ Y ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : Y ^ 16 = Y ^ 15 * Y := by ring
    have h4 : 0 ≤ Y ^ 15 := by positivity
    rw [hRdef, h3]; nlinarith
  have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ
  have hR10 : 10 * Q ^ 4 ≤ R := by
    have h1 : (Y ^ 7) ≤ R := by
      refine le_trans ?_ hR
      have : 0 ≤ (Y ^ 7) ^ 2 / mu₀ := by positivity
      linarith
    refine le_trans ?_ (z3.trans h1)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc 10 * Q ^ 4 = (0 + 1) * (5 * Q ^ 3) * (2 * Q) * (1 + 0) := by ring
      _ ≤ _ := by gcongr; positivity
  have hQ4 : Q ≤ Q ^ 4 := le_self_pow₀ hQ (by norm_num)
  have hQ34 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  have hdiag : ∀ ω k, ‖(mu ω : ℂ) * ((P ω k ^ 2 : ℝ) : ℂ)‖ ≤ Q ^ 3 := fun ω k => by
    have h1 := hP ω k
    have h2 := hPQ ω k
    have h3 := hm ω
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity)]
    calc mu ω * P ω k ^ 2 ≤ Q * Q ^ 2 := by gcongr; exact hmQ ω
      _ = Q ^ 3 := by ring
  have hG : ∀ ω k l, ∑ j, ‖star ((v ω j : ℂ) * A ω j k) * A ω j l‖ ≤ 4 := fun ω k l =>
    (dot_le (hv ω) (hv1 ω) (fun j => hA ω j k) zero_le_two fun j => hA ω j l).trans (by norm_num)
  have hb : ∀ ω k, ∑ j, ‖star ((v ω j : ℂ) * A ω j k) * y ω j‖ ≤ 2 * Q := fun ω k =>
    dot_le (hv ω) (hv1 ω) (fun j => hA ω j k) (by linarith) (hy ω)
  have hH : ∀ ω k l, ‖normalM (A ω) (v ω) (P ω) (mu ω) k l‖ ≤ 5 * Q ^ 3 := fun ω k l => by
    rw [normalM_entry]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (hG ω k l))
      (show _ ≤ Q ^ 3 from ?_)).trans (by linarith))
    split_ifs
    · exact hdiag ω k
    · rw [norm_zero]; linarith
  have hB : ∀ ω j k, ‖(v ω j : ℂ) * A ω j k‖ ≤ R := fun ω j k => by
    have h1 : v ω j ≤ 1 := (Finset.single_le_sum (f := v ω) (fun i _ => hv ω i)
      (Finset.mem_univ j)).trans (hv1 ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv ω j)]
    have h2 := mul_le_mul h1 (hA ω j k) (norm_nonneg _) zero_le_one
    linarith
  refine DComputes.le ?_ (ops_le (Fintype.card ι) hM)
    (show 1 + (1 + (1 + D + (1 + M * 3))) ≤ _ by omega)
  have hc : Fintype.card (ι × Fin M) = Fintype.card ι * M := by simp
  have hc' : Fintype.card (Fin M × Fin M) = M * M := by simp
  have g1 := DComputes.range (R := R) (μ := mu₀) (S := S) (k := 1) (d := 1)
    (f := fun (q : ι × Fin M) ω => (v ω q.1 : ℂ) * A ω q.1 q.2) fun q =>
      dcost_mul (hS (.inl (.inr ⟨q.1, rfl⟩))) (hS (.inl (.inl ⟨q, rfl⟩))) fun ω => hB ω q.1 q.2
  have g2 := DComputes.range (R := R) (μ := mu₀) (S := S) (k := 1) (d := 1)
    (f := fun (k : Fin M) ω => (mu ω : ℂ) * ((P ω k ^ 2 : ℝ) : ℂ)) fun k =>
      dcost_mul (hS (.inr (.inr (.inl rfl)))) (hS (.inr (.inl ⟨k, rfl⟩))) fun ω =>
        (hdiag ω k).trans (by linarith)
  rw [hc, mul_one] at g1
  rw [Fintype.card_fin, mul_one] at g2
  refine (g1.union g2).bind fun S₁ s1 t1 => ?_
  have g3 := DComputes.range (R := R) (μ := mu₀) (S := S₁) (k := 1) (d := 1)
    (f := fun (q : ι × Fin M) ω => star ((v ω q.1 : ℂ) * A ω q.1 q.2)) fun q =>
      dcost_conj (t1 (.inl ⟨q, rfl⟩)) fun ω => hB ω q.1 q.2
  rw [hc, mul_one] at g3
  refine g3.bind fun S₂ s2 t2 => ?_
  have hBS : ∀ k, vEnt (fun ω j => star ((v ω j : ℂ) * A ω j k)) ⊆ S₂ := fun k =>
    vEnt_sub.mpr fun j => t2 ⟨(j, k), rfl⟩
  have hR0 : 0 ≤ R := by linarith [show 0 ≤ Q ^ 4 by positivity]
  have g4 := DComputes.range (R := R) (μ := mu₀) (S := S₂) (f := fun (q : Fin M × Fin M) ω =>
    (fun j => star ((v ω j : ℂ) * A ω j q.1)) ⬝ᵥ fun j => A ω j q.2) fun q =>
      dcost_dot hND (hBS q.1) (vEnt_sub.mpr fun j => s2 (s1 (hS (.inl (.inl ⟨(j, q.2), rfl⟩)))))
        hR0 fun ω => (hG ω q.1 q.2).trans (by linarith)
  have g5 := DComputes.range (R := R) (μ := mu₀) (S := S₂) (f := fun (k : Fin M) ω =>
    (fun j => star ((v ω j : ℂ) * A ω j k)) ⬝ᵥ y ω) fun k =>
      dcost_dot hND (hBS k) (vEnt_sub.mpr fun j => s2 (s1 (hS (.inr (.inr (.inr ⟨j, rfl⟩))))))
        hR0 fun ω => (hb ω k).trans (by linarith)
  rw [hc'] at g4
  rw [Fintype.card_fin] at g5
  refine (g4.union g5).bind fun S₃ s3 t3 => ?_
  have g6 : DComputes R mu₀ S₃ (mEnt fun ω => normalM (A ω) (v ω) (P ω) (mu ω)) (M * M) 1 := by
    have := DComputes.range (R := R) (μ := mu₀) (S := S₃) (k := 1) (d := 1)
      (f := fun (q : Fin M × Fin M) ω => normalM (A ω) (v ω) (P ω) (mu ω) q.1 q.2) fun q => by
        have hb1 : ∀ ω, ‖normalM (A ω) (v ω) (P ω) (mu ω) q.1 q.2‖ ≤ R := fun ω =>
          (hH ω q.1 q.2).trans (by linarith)
        simp only [normalM_entry] at hb1 ⊢
        by_cases h : q.1 = q.2
        · simp only [h, ite_true] at hb1 ⊢
          exact dcost_add (t3 (.inl ⟨(q.2, q.2), rfl⟩)) (s3 (s2 (t1 (.inr ⟨q.2, rfl⟩)))) hb1
        · simp only [h, ite_false, add_zero]
          exact .of_subset (sub_single.mpr (t3 (.inl ⟨q, rfl⟩))) _ _
    rwa [hc', mul_one] at this
  refine ((g6.union ((dcost_rat 0 (by simpa using hR0)).le le_rfl zero_le_one)).union
    ((dcost_rat 1 (by simp; linarith)).le le_rfl zero_le_one)).bind fun S₄ s4 t4 => ?_
  exact dcost_solve (h := 5 * Q ^ 3) (β := 2 * Q) h0
    (fun ω => normalM_isHermitian _ (hv ω) _ _)
    (fun ω u => by simpa using normalM_pos (hv ω) zero_le_one (hP ω) h0.le (hm ω) u)
    (by linarith) (by linarith) hH
    (fun ω k => by rw [normalV_entry]; exact (norm_sum_le _ _).trans (hb ω k)) z3 hR
    (fun _ h => t4 (.inl (.inl h)))
    (vEnt_sub.mpr fun k => by
      simp only [normalV_entry]
      exact s4 (t3 (.inr ⟨k, rfl⟩)))
    (by simpa using t4 (.inl (.inr rfl))) (by simpa using t4 (.inr rfl))

/-! ## Bits -/

lemma fitIn_le {Q mu₀ : ℝ} (h : FitData A v P mu y Q mu₀) :
    ∀ x ∈ fitIn A v P mu y, ∀ ω, ‖x ω‖ ≤ (4 * (M + 1) * Q / mu₀) ^ 16 := by
  obtain ⟨z1, z2, z3⟩ := size_le (M := M) h.one_le h.mu₀_pos h.mu₀_le
  have hQ := h.one_le
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hQY : 4 * Q ≤ 4 * (M + 1) * Q / mu₀ := by
    rw [le_div_iff₀ h.mu₀_pos]
    calc 4 * Q * mu₀ ≤ 4 * Q * 1 := by gcongr; exact h.mu₀_le
      _ = 4 * (0 + 1) * Q := by ring
      _ ≤ _ := by gcongr
  set Y := 4 * (M + 1) * Q / mu₀ with hY
  have h2 : Y ^ 2 ≤ Y ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : Y ≤ Y ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ2 : Q ^ 2 ≤ Y ^ 2 := by gcongr; linarith
  rintro x ((⟨q, rfl⟩ | ⟨j, rfl⟩) | (⟨k, rfl⟩ | (hx | ⟨j, rfl⟩))) ω
  · have := h.A_le ω q.1 q.2
    simp only; linarith
  · have h3 : v ω j ≤ 1 := (Finset.single_le_sum (f := v ω) (fun i _ => h.v_nonneg ω i)
      (Finset.mem_univ j)).trans (h.v_sum ω)
    simp only
    rw [Complex.norm_real, Real.norm_of_nonneg (h.v_nonneg ω j)]; linarith
  · simp only
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h3 := h.one_le_P ω k
    have h4 : P ω k ^ 2 ≤ Q ^ 2 := by gcongr; exact h.P_le ω k
    linarith
  · rw [Set.mem_singleton_iff.mp hx]
    have h3 := h.le_mu ω
    have h4 := h.mu_le ω
    have h5 := h.mu₀_pos
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · have := h.y_le ω j
    simp only; linarith

/-- **Bits of the fit.** For every family `Ω` of matrices `A` with `N` rows and `M` columns,
    row weights `v_j`, numbers `P_k`, `μ` and data `y`, bounded as in `FitData`, and for
    `0 < ε ≤ 1`, one program computes all components of `fit A v P μ y = (Aᴴ V A + μ P²)⁻¹ Aᴴ V y`
    from the inputs `fitIn`: the entries of `A`, the `v_j`, the `P_k²`, `μ` and the `y_j`. It takes
    at most `16 (M³ + N M²)` operations, and every run rounded to `2^{-b}`, from inputs rounded to
    `2^{-b}`, has error at most `ε`, for a number of bits
    `b ≤ 200 (M + ⌈log₂ N⌉ + 1) log(4 (M + 1) Q/(μ₀ ε))`. All inputs and values are at most
    `2^b`. -/
theorem fit_bits {Q mu₀ ε : ℝ} (h : FitData A v P mu y Q mu₀) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ b : ℕ, LevelBits (fitIn A v P mu y) (vEnt fun ω => fit (A ω) (v ω) (P ω) (mu ω) (y ω))
        (16 * (M ^ 3 + Fintype.card ι * M ^ 2)) b ε ∧
      (∀ x ∈ fitIn A v P mu y, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
      (b : ℝ) ≤ 200 * (M + Nat.clog 2 (Fintype.card ι) + 1) *
        Real.log (4 * (M + 1) * Q / (mu₀ * ε)) := by
  obtain ⟨z1, z2, -⟩ := size_le (M := M) h.one_le h.mu₀_pos h.mu₀_le
  have hin := fitIn_le h
  have hprog := dcost_fit h subset_rfl
  have h0 := h.mu₀_pos
  have h01 := h.mu₀_le
  set D := Nat.clog 2 (Fintype.card ι) with hD
  set Y := 4 * (M + 1) * Q / mu₀ with hY
  set Z := 4 * (M + 1) * Q / (mu₀ * ε) with hZ
  set d := 3 * M + D + 4 with hd
  have hR1 : 1 ≤ Y ^ 16 := one_le_pow₀ (by linarith)
  have hZY : Z = Y * (1 / ε) := by rw [hZ, hY]; field_simp
  have hε2 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hYZ : Y ≤ Z := by rw [hZY]; exact le_mul_of_one_le_right (by linarith) hε2
  have hd0 : d ≠ 0 := by omega
  refine ⟨bits d (Y ^ 16) mu₀ ε, hprog.levelBits hin hR1 h0 h01 hε hε1 hd0,
    fun x hx ω => (hin x hx ω).trans ((bits_spec d hR1 h0 h01 hε hε1).2 hd0), ?_⟩
  refine (bits_le d hR1 h0 h01 hε hε1).trans ?_
  have hlog1 : Real.log (5 * Y ^ 16 / mu₀ ^ 2) ≤ 20 * Real.log Z := by
    have e : (20 : ℝ) * Real.log Z = Real.log (Z ^ 20) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    calc 5 * Y ^ 16 / mu₀ ^ 2 = 5 * Y ^ 16 * (1 / mu₀) ^ 2 := by ring
      _ ≤ Y ^ 2 * Y ^ 16 * Y ^ 2 := by gcongr; nlinarith
      _ = Y ^ 20 := by ring
      _ ≤ Z ^ 20 := by gcongr
  have hlog2 : Real.log (2 / (mu₀ * ε)) ≤ Real.log Z := by
    refine Real.log_le_log (by positivity) ?_
    rw [hZ]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    gcongr
    calc (2 : ℝ) ≤ 4 * (0 + 1) * 1 := by norm_num
      _ ≤ _ := by gcongr; exact h.one_le
  have hlog3 : 1 ≤ Real.log Z := by
    have h4 : Real.log 4 ≤ Real.log Z := Real.log_le_log (by norm_num) (by linarith)
    have h6 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h7 := Real.log_two_gt_d9
    rw [h6, Real.log_pow] at h4
    push_cast at h4
    linarith
  have hd' : (d : ℝ) = 3 * M + D + 4 := by rw [hd]; push_cast; ring
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc _ ≤ 2 * ((d : ℝ) * (20 * Real.log Z) + Real.log Z) + Real.log Z := by gcongr
    _ = (40 * d + 3) * Real.log Z := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [hd']; linarith

/-- The number of bits of `fit_bits` is at most `X^6`, `X = 4 (M + 1) (N + 1) Q/(μ₀ ε)`. -/
lemma fit_bits_poly {M N : ℕ} {Q mu₀ ε : ℝ} (hQ : 1 ≤ Q) (h0 : 0 < mu₀) (h01 : mu₀ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    200 * (M + Nat.clog 2 N + 1) * Real.log (4 * (M + 1) * Q / (mu₀ * ε)) ≤
      (4 * (M + 1) * (N + 1) * Q / (mu₀ * ε)) ^ 6 := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : (Nat.clog 2 N : ℝ) ≤ N := by
    exact_mod_cast Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hq : 1 ≤ Q / (mu₀ * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  set q := Q / (mu₀ * ε) with hqdef
  have e1 : 4 * (M + 1) * Q / (mu₀ * ε) = 4 * (M + 1) * q := by rw [hqdef]; ring
  have e2 : 4 * (M + 1) * (N + 1) * Q / (mu₀ * ε) = 4 * (M + 1) * (N + 1) * q := by
    rw [hqdef]; ring
  rw [e1, e2]
  set X := 4 * ((M : ℝ) + 1) * (N + 1) * q with hX
  have hmn : 1 ≤ ((M : ℝ) + 1) * (N + 1) := by nlinarith
  have h1 : (M : ℝ) + Nat.clog 2 N + 1 ≤ X := by
    have h2 : ((M : ℝ) + 1) * (N + 1) ≤ X := by
      rw [hX]
      calc ((M : ℝ) + 1) * (N + 1) = 1 * (M + 1) * (N + 1) * 1 := by ring
        _ ≤ _ := by gcongr; norm_num
    nlinarith
  have hX4 : 4 ≤ X := by
    calc (4 : ℝ) = 4 * (0 + 1) * (0 + 1) * 1 := by norm_num
      _ ≤ X := by rw [hX]; gcongr
  have h2 : Real.log (4 * (M + 1) * q) ≤ X := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 4 * ((M : ℝ) + 1) * q by positivity)
    have h4 : 4 * ((M : ℝ) + 1) * q ≤ X := by
      calc 4 * ((M : ℝ) + 1) * q = 4 * (M + 1) * (0 + 1) * q := by ring
        _ ≤ X := by rw [hX]; gcongr
    linarith
  have h3 : (200 : ℝ) ≤ X ^ 4 := by
    calc (200 : ℝ) ≤ 4 ^ 4 := by norm_num
      _ ≤ X ^ 4 := by gcongr
  have h4 : 0 ≤ Real.log (4 * (M + 1) * q) := Real.log_nonneg (by nlinarith)
  calc _ ≤ X ^ 4 * X * X := by gcongr
    _ = X ^ 6 := by ring

end ImpurityComplexity.Ridge
