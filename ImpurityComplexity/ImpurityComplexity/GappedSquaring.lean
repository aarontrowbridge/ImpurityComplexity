import ImpurityComplexity.GappedCost

/-!
# Evolution, energy and low-energy projection by squarings

Three quantities of a Hermitian matrix `T` from a number of matrix products that is logarithmic in
`‖T‖ |t|`, `‖T‖/g` and the inverse error. `sqExp_close`: `e^{-iTt}` by repeated squaring of a Taylor
polynomial; all powers have norm at most `2`. `energy_estimate`: the energy of the power state is
within `2κ(c - l)` of the lowest eigenvalue `l`. `sign_state`: the iteration `X ↦ (3X - X³)/2`,
started from a multiple of `θ - T` with `θ` in the gap, converges to the sign of `θ - T`, so
`(1 + X)/Tr (1 + X)` is close to the normalized projection onto the energies below `θ`, however
the low energies are spread.
-/

namespace ImpurityComplexity.Power

set_option linter.unusedSectionVars false

open Matrix GappedHam ContinuousLinearMap Arith
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Repeated squaring -/

lemma sq_error {V U : Matrix n n ℂ} (hU : ‖U‖ ≤ 1) {e : ℝ} (he : ‖V - U‖ ≤ e) (he1 : e ≤ 1) :
    ‖V * V - U * U‖ ≤ 3 * e := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  have hV : ‖V‖ ≤ 2 := by
    have := norm_add_le (V - U) U
    rw [sub_add_cancel] at this; linarith
  have e1 : V * V - U * U = V * (V - U) + (V - U) * U := by noncomm_ring
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  have a1 := mul_le_mul hV he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have a2 := mul_le_mul he hU (norm_nonneg _) h0
  linarith

/-- The error of `V` at most triples with each squaring while it is at most `1`. -/
lemma pow_two_pow_error {V U : Matrix n n ℂ} (hU : ‖U‖ ≤ 1) {e : ℝ} (he : ‖V - U‖ ≤ e) {s : ℕ}
    (hs : 3 ^ s * e ≤ 1) : ∀ j ≤ s, ‖U ^ 2 ^ j‖ ≤ 1 ∧ ‖V ^ 2 ^ j - U ^ 2 ^ j‖ ≤ 3 ^ j * e := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans he
  intro j
  induction j with
  | zero => intro _; simpa using ⟨hU, he⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : (3 : ℝ) ^ j * e ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) h0).trans hs
    have e1 : ∀ X : Matrix n n ℂ, X ^ 2 ^ (j + 1) = X ^ 2 ^ j * X ^ 2 ^ j := fun X => by
      rw [pow_succ, pow_mul, sq]
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact (norm_mul_le _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans
        (one_mul 1).le)
    · rw [e1, e1, pow_succ, mul_right_comm, mul_comm]
      exact sq_error h1 h2 h3

/-- `s` squarings of a Taylor polynomial of order `R` for `e^{z H}`, after `j` of them. -/
noncomputable def sqExp (H : Matrix n n ℂ) (z : ℂ) (s R j : ℕ) : Matrix n n ℂ :=
  tay R ((z / ((2 ^ s : ℕ) : ℂ)) • H) ^ 2 ^ j

lemma sqExp_succ (H : Matrix n n ℂ) (z : ℂ) (s R j : ℕ) :
    sqExp H z s R (j + 1) = sqExp H z s R j * sqExp H z s R j := by
  rw [sqExp, sqExp, pow_succ, pow_mul, sq]

/-- The scaled generator has norm at most `1`. -/
lemma norm_scaled_le {H : Matrix n n ℂ} {t : ℝ} {s : ℕ} (hs : |t| * ‖H‖ ≤ 2 ^ s) :
    ‖(-(Complex.I * (t : ℂ)) / ((2 ^ s : ℕ) : ℂ)) • H‖ ≤ 1 := by
  rw [norm_smul, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, div_mul_eq_mul_div, div_le_one (by positivity)]
  push_cast; exact hs

/-- **Evolution by repeated squaring.** With `2^s ≥ |t| ‖H‖` and `2^R ≥ 2 · 3^{s+1}/ε`, `s`
    squarings give `e^{-iHt}` up to `ε`, and all intermediate powers have norm at most `2`. -/
theorem sqExp_close [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {t : ℝ} {s R : ℕ}
    (hs : |t| * ‖H‖ ≤ 2 ^ s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : 2 * 3 ^ (s + 1) ≤ ε * 2 ^ R) :
    (∀ j ≤ s, ‖sqExp H (-(Complex.I * (t : ℂ))) s R j‖ ≤ 2) ∧
      ‖sqExp H (-(Complex.I * (t : ℂ))) s R s - NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)‖
        ≤ ε := by
  set x : Matrix n n ℂ := (-(Complex.I * (t : ℂ)) / ((2 ^ s : ℕ) : ℂ)) • H with hx
  have hx1 : ‖x‖ ≤ 1 := norm_scaled_le hs
  set U := NormedSpace.exp x with hU
  have hUn : ‖U‖ ≤ 1 := by
    have h := Quench.norm_unitary hH (-t / 2 ^ s)
    have e : (Complex.I * ((-t / 2 ^ s : ℝ) : ℂ)) • H = x := by
      rw [hx]; congr 1; push_cast; ring
    rwa [e] at h
  have he : ‖tay R x - U‖ ≤ 3 / R.factorial := by
    rw [norm_sub_rev]
    refine (norm_exp_sub_tay R x).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a1 : ‖x‖ ^ R ≤ 1 := pow_le_one₀ (norm_nonneg _) hx1
    have a2 : Real.exp ‖x‖ ≤ 3 :=
      (Real.exp_le_exp.mpr hx1).trans Real.exp_one_lt_three.le
    calc _ ≤ 1 * 3 := mul_le_mul a1 a2 (Real.exp_pos _).le zero_le_one
      _ = 3 := one_mul 3
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have hsm : 3 ^ s * (3 / (R.factorial : ℝ)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hf]
    have := two_pow_le_factorial R
    have h2 : ε * 2 ^ R ≤ ε * (2 * R.factorial) := mul_le_mul_of_nonneg_left this hε.le
    rw [pow_succ] at hR
    nlinarith
  have h := pow_two_pow_error hUn he (hsm.trans hε1)
  have eU : U ^ 2 ^ s = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
    rw [hU, ← NormedSpace.exp_nsmul, hx, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h j hj
    have h3 : (3 : ℝ) ^ j * (3 / R.factorial) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)).trans
        (hsm.trans hε1)
    have := norm_add_le (tay R x ^ 2 ^ j - U ^ 2 ^ j) (U ^ 2 ^ j)
    rw [sub_add_cancel] at this
    show ‖tay R x ^ 2 ^ j‖ ≤ 2
    linarith
  · rw [← eU]; exact (h s le_rfl).2.trans hsm

/-! ## The lowest energy -/

/-- Weights `x^r` concentrate at the largest `x`. -/
lemma soft_max {ι : Type*} [Fintype ι] {x : ι → ℝ} {a κ : ℝ} (h0 : ∀ i, 0 ≤ x i)
    (h1 : ∀ i, x i ≤ a) (hi : ∃ i, x i = a) (ha : 0 < a) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {r : ℕ}
    (hr : Fintype.card ι * (1 - κ) ^ r ≤ κ) :
    a * (1 - 2 * κ) * ∑ i, x i ^ r ≤ ∑ i, x i ^ (r + 1) ∧
      ∑ i, x i ^ (r + 1) ≤ a * ∑ i, x i ^ r := by
  obtain ⟨i₀, hi₀⟩ := hi
  have hk : 0 ≤ 1 - κ := by linarith
  set Z := ∑ i, x i ^ r with hZ
  have hZa : a ^ r ≤ Z := by
    rw [← hi₀]; exact Finset.single_le_sum (fun j _ => pow_nonneg (h0 j) r) (Finset.mem_univ i₀)
  have hZ0 : 0 < Z := (pow_pos ha r).trans_le hZa
  refine ⟨?_, ?_⟩
  · have hp : ∀ i, a * (1 - κ) * x i ^ r - a * (1 - κ) * (a * (1 - κ)) ^ r ≤ x i ^ (r + 1) := by
      intro i
      have hxr := pow_nonneg (h0 i) r
      have hb : 0 ≤ a * (1 - κ) := mul_nonneg ha.le hk
      rcases le_or_gt (a * (1 - κ)) (x i) with h | h
      · have := mul_le_mul_of_nonneg_right h hxr
        have : 0 ≤ a * (1 - κ) * (a * (1 - κ)) ^ r := by positivity
        rw [pow_succ]; linarith
      · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) h.le r) hb
        have := pow_nonneg (h0 i) (r + 1)
        linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hp i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hZ, mul_pow] at hs
    have e1 : (Fintype.card ι : ℝ) * (a * (1 - κ) * (a ^ r * (1 - κ) ^ r)) ≤
        a * (1 - κ) * (κ * Z) := by
      have : (Fintype.card ι * (1 - κ) ^ r) * a ^ r ≤ κ * Z :=
        mul_le_mul hr hZa (pow_nonneg ha.le r) hκ0
      calc _ = a * (1 - κ) * ((Fintype.card ι * (1 - κ) ^ r) * a ^ r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg ha.le hk)
    have e2 : 0 ≤ a * Z * κ ^ 2 := by positivity
    nlinarith
  · rw [hZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 i) (pow_nonneg (h0 i) r)

/-- **The lowest energy.** The energy of the power state is real and within `2κ(c - l)` of the
    lowest eigenvalue `l` if `d (1 - κ)^r ≤ κ`. Nothing is assumed about the spectrum. -/
theorem energy_estimate {T : Matrix n n ℂ} (hT : T.IsHermitian) {l c κ : ℝ}
    (hl : IsLowest (op T) l) (hc : ‖T‖ ≤ c) (hlc : l < c) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {r : ℕ}
    (hr : Fintype.card n * (1 - κ) ^ r ≤ κ) :
    ∃ e : ℝ, (T * powState c T r).trace = (e : ℂ) ∧ l ≤ e ∧ e ≤ l + 2 * κ * (c - l) := by
  obtain ⟨k, b, lam, hk, hb, hle, hM, htr⟩ := eig_data hT hc
  obtain ⟨hge, i₀, hi₀⟩ := lowest_eig b hT hb hl
  set Z : ℝ := ∑ i, (c - lam i) ^ r with hZ
  set Z' : ℝ := ∑ i, (c - lam i) ^ (r + 1) with hZ'
  obtain ⟨h1, h2⟩ := soft_max (x := fun i => c - lam i) (a := c - l) (κ := κ) (r := r)
    (fun i => sub_nonneg.mpr (hle i)) (fun i => by linarith [hge i]) ⟨i₀, by rw [hi₀]⟩
    (by linarith) hκ0 hκ1 (by rw [Fintype.card_fin, hk]; exact hr)
  have hZ0 : 0 < Z := by
    have : (c - lam i₀) ^ r ≤ Z := Finset.single_le_sum
      (fun j _ => pow_nonneg (sub_nonneg.mpr (hle j)) r) (Finset.mem_univ i₀)
    rw [hi₀] at this; exact (pow_pos (by linarith) r).trans_le this
  have e1 : (T * ((c : ℂ) • 1 - T) ^ r).trace = ((c * Z - Z' : ℝ) : ℂ) := by
    rw [trace_eq_sum b, hZ, hZ', Finset.mul_sum, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have : op (T * ((c : ℂ) • 1 - T) ^ r) (b i) =
        ((lam i * (c - lam i) ^ r : ℝ) : ℂ) • b i := by
      rw [op, map_mul]
      show op T (op (((c : ℂ) • 1 - T) ^ r) (b i)) = _
      rw [hM, map_smul, hb, smul_smul, mul_comm (lam i)]; push_cast; rfl
    rw [this, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    push_cast; ring
  refine ⟨(c * Z - Z') / Z, ?_, ?_, ?_⟩
  · have hZr : (((c : ℂ) • 1 - T) ^ r).trace = (Z : ℂ) := htr r
    rw [powState, hZr, Matrix.mul_smul, trace_smul, e1, smul_eq_mul]; push_cast; ring
  · rw [le_div_iff₀ hZ0]; linarith
  · rw [div_le_iff₀ hZ0]; linarith

/-! ## The sign iteration -/

/-- One step `x ↦ (3x - x³)/2` towards the sign of `x`. -/
noncomputable def sgnStep (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

lemma sgnStep_neg (x : ℝ) : sgnStep (-x) = -sgnStep x := by unfold sgnStep; ring

lemma sgnStep_iter_neg (x : ℝ) (j : ℕ) : sgnStep^[j] (-x) = -sgnStep^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, sgnStep_neg, Function.iterate_succ_apply']

/-- The distance `1 - x²` from the signs is at least squared in each step. -/
lemma sgnStep_spec {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    0 < sgnStep x ∧ sgnStep x ≤ 1 ∧ 1 - sgnStep x ^ 2 ≤ (1 - x ^ 2) ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have e1 : sgnStep x = x * (3 - x ^ 2) / 2 := by unfold sgnStep; ring
  have e2 : 1 - sgnStep x = (1 - x) ^ 2 * (2 + x) / 2 := by unfold sgnStep; ring
  have e3 : 1 - sgnStep x ^ 2 = (1 - x ^ 2) ^ 2 * (4 - x ^ 2) / 4 := by unfold sgnStep; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; have : 0 < 3 - x ^ 2 := by linarith
    positivity
  · have : 0 ≤ (1 - x) ^ 2 * (2 + x) / 2 := by positivity
    linarith
  · rw [e3]; nlinarith [sq_nonneg (1 - x ^ 2), sq_nonneg x, mul_nonneg (sq_nonneg (1 - x ^ 2))
      (sq_nonneg x)]

lemma sgnStep_iter {x ε : ℝ} (hε : 0 < ε) (h0 : ε ≤ x) (h1 : x ≤ 1) (j : ℕ) :
    0 < sgnStep^[j] x ∧ sgnStep^[j] x ≤ 1 ∧
      1 - sgnStep^[j] x ≤ Real.exp (-((2 : ℝ) ^ j * ε ^ 2)) := by
  have h : 0 < sgnStep^[j] x ∧ sgnStep^[j] x ≤ 1 ∧
      1 - sgnStep^[j] x ^ 2 ≤ (1 - ε ^ 2) ^ 2 ^ j := by
    induction j with
    | zero =>
      refine ⟨hε.trans_le h0, h1, ?_⟩
      have := pow_le_pow_left₀ hε.le h0 2
      simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]; linarith
    | succ j ih =>
      obtain ⟨a1, a2, a3⟩ := ih
      obtain ⟨b1, b2, b3⟩ := sgnStep_spec a1 a2
      rw [Function.iterate_succ_apply']
      refine ⟨b1, b2, b3.trans ?_⟩
      rw [pow_succ 2 j, pow_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ a1.le a2)) a3 2
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨a1, a2, ?_⟩
  have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le (h0.trans h1)
  have h3 := pow_le_exp h2 (2 ^ j)
  have h4 : sgnStep^[j] x ^ 2 ≤ sgnStep^[j] x := by nlinarith
  push_cast at h3
  linarith

lemma sgnStep_abs_le {x : ℝ} (h : |x| ≤ 1) (j : ℕ) : |sgnStep^[j] x| ≤ 1 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set y := sgnStep^[j] x
    obtain ⟨h1, h2⟩ := abs_le.mp ih
    have e1 : 1 - sgnStep y = (1 - y) ^ 2 * (2 + y) / 2 := by unfold sgnStep; ring
    have e2 : 1 + sgnStep y = (1 + y) ^ 2 * (2 - y) / 2 := by unfold sgnStep; ring
    have a1 : 0 ≤ (1 - y) ^ 2 * (2 + y) / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    have a2 : 0 ≤ (1 + y) ^ 2 * (2 - y) / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    rw [abs_le]; constructor <;> linarith

/-- The iteration for matrices. -/
noncomputable def sgnMat (X : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => X
  | j + 1 => (1 / 2 : ℂ) • ((3 : ℂ) • sgnMat X j - sgnMat X j * sgnMat X j * sgnMat X j)

lemma sgnMat_herm {X : Matrix n n ℂ} (hX : X.IsHermitian) (j : ℕ) : (sgnMat X j).IsHermitian := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    rw [sgnMat, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_mul, conjTranspose_mul, ih.eq, Matrix.mul_assoc]
    simp

lemma sgnMat_eig {X : Matrix n n ℂ} {b : EuclideanSpace ℂ n} {x : ℝ}
    (h : op X b = (x : ℂ) • b) (j : ℕ) : op (sgnMat X j) b = ((sgnStep^[j] x : ℝ) : ℂ) • b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [sgnMat, op, map_smul, map_sub, map_smul, map_mul, map_mul]
    show (1 / 2 : ℂ) • ((3 : ℂ) • op (sgnMat X j) b -
      op (sgnMat X j) (op (sgnMat X j) (op (sgnMat X j) b))) = _
    rw [ih, map_smul, ih, map_smul, map_smul, ih, smul_smul, smul_smul, smul_smul, ← sub_smul,
      smul_smul, Function.iterate_succ_apply']
    congr 1
    unfold sgnStep; push_cast; ring

/-- Normalized weights `u` close to the indicator of `L`. -/
lemma sum_proj_le {ι : Type*} [Fintype ι] (u : ι → ℝ) (L : ι → Prop) [DecidablePred L] {η : ℝ}
    (hL : ∀ i, L i → |u i - 1| ≤ η / 2) (hH : ∀ i, ¬ L i → |u i| ≤ η / 2) (hi : ∃ i, L i)
    (hS : 1 / 2 ≤ ∑ i, u i) :
    ∑ i, |u i / ∑ j, u j - (if L i then 1 else 0) / (Finset.univ.filter L).card| ≤
      2 * Fintype.card ι * η := by
  classical
  set S := ∑ j, u j with hSdef
  set p : ℕ := (Finset.univ.filter L).card with hp
  set o : ι → ℝ := fun i => if L i then 1 else 0 with ho
  obtain ⟨i₀, hi₀⟩ := hi
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hS0 : 0 < S := by linarith
  have hd : ∀ i, |u i - o i| ≤ η / 2 := by
    intro i
    simp only [ho]
    split_ifs with h
    · exact hL i h
    · rw [sub_zero]; exact hH i h
  have hop : ∑ i, o i = p := by simp [ho, hp]
  have h1 : ∑ i, |u i - o i| ≤ Fintype.card ι * (η / 2) :=
    (Finset.sum_le_sum fun i _ => hd i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have h2 : |S - p| ≤ Fintype.card ι * (η / 2) := by
    rw [← hop, hSdef, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans h1
  have ho0 : ∀ i, 0 ≤ o i := fun i => by simp only [ho]; split_ifs <;> norm_num
  have h3 : ∀ i, |u i / S - o i / p| ≤ |u i - o i| / S + o i * (|S - p| / (S * p)) := by
    intro i
    have e : u i / S - o i / p = (u i - o i) / S + o i * ((p - S) / (S * p)) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hS0, abs_mul, abs_of_nonneg (ho0 i), abs_div, abs_sub_comm (p : ℝ) S,
      abs_of_pos (mul_pos hS0 hp0)]
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hop]
  have e : (p : ℝ) * (|S - p| / (S * p)) = |S - p| / S := by field_simp
  rw [e, ← add_div, div_le_iff₀ hS0]
  have h4 : 0 ≤ (Fintype.card ι : ℝ) * (η / 2) := (abs_nonneg _).trans h2
  nlinarith

/-- The state `(1 + X)/Tr (1 + X)`. -/
noncomputable def sgnState (X : Matrix n n ℂ) : Matrix n n ℂ := (1 + X).trace⁻¹ • (1 + X)

/-- **Bounds for the sign iteration.** From `q (θ - T)` with `q (|θ| + ‖T‖) ≤ 1` and `θ` above the
    lowest eigenvalue, all iterates `X` have norm at most `1`, `Tr (1 + X) ≥ 1`, and
    `(1 + X)/Tr (1 + X)` is a state. -/
theorem sign_bounds {T : Matrix n n ℂ} (hT : T.IsHermitian) {l θ q : ℝ} (hl : IsLowest (op T) l)
    (hq : 0 < q) (hθ : l < θ) (hn : q * (|θ| + ‖T‖) ≤ 1) (j : ℕ) {X : Matrix n n ℂ}
    (hX : X = sgnMat ((q : ℂ) • ((θ : ℂ) • 1 - T)) j) :
    ‖X‖ ≤ 1 ∧ 1 ≤ ‖(1 + X).trace‖ ∧ ∀ Y, ‖(sgnState X * Y).trace‖ ≤ ‖Y‖ := by
  obtain ⟨k, b, lam, hk, hb, hle, -, -⟩ := eig_data hT le_rfl
  obtain ⟨hge, i₀, hi₀⟩ := lowest_eig b hT hb hl
  have hlo := (abs_le.mp (Quench.abs_lowest_le hl)).1
  set x : Fin k → ℝ := fun i => q * (θ - lam i) with hx
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => by
    rw [hx, abs_mul, abs_of_pos hq]
    refine (mul_le_mul_of_nonneg_left ?_ hq.le).trans hn
    rw [abs_le]
    constructor <;> linarith [hle i, hge i, neg_abs_le θ, le_abs_self θ]
  have hX0 : ∀ i, op ((q : ℂ) • ((θ : ℂ) • 1 - T)) (b i) = (x i : ℂ) • b i := fun i => by
    rw [op, map_smul, map_sub, map_smul, map_one]
    show (q : ℂ) • ((θ : ℂ) • b i - op T (b i)) = _
    rw [hb, ← sub_smul, smul_smul]; simp only [hx]; push_cast; rfl
  set y : Fin k → ℝ := fun i => sgnStep^[j] (x i) with hy
  have hXb : ∀ i, op X (b i) = (y i : ℂ) • b i := fun i => by rw [hX]; exact sgnMat_eig (hX0 i) j
  have hXh : X.IsHermitian := by
    rw [hX]; refine sgnMat_herm ?_ j
    rw [IsHermitian, conjTranspose_smul, (shift_herm hT θ).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hyabs : ∀ i, |y i| ≤ 1 := fun i => sgnStep_abs_le (hx1 i) j
  have hy0 : ∀ i, 0 ≤ 1 + y i := fun i => by linarith [(abs_le.mp (hyabs i)).1]
  set S : ℝ := ∑ i, (1 + y i) with hS
  have hS1 : 1 ≤ S := by
    have h3 : 1 + y i₀ ≤ S := Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ i₀)
    have h5 : 0 < x i₀ := by simp only [hx, hi₀]; exact mul_pos hq (by linarith)
    have h4 := (sgnStep_iter h5 le_rfl ((le_abs_self _).trans (hx1 i₀)) j).1
    have h6 : 0 < y i₀ := h4
    linarith
  have hQb : ∀ i, op (1 + X) (b i) = ((1 + y i : ℝ) : ℂ) • b i := fun i => by
    rw [op, map_add, map_one]
    show b i + op X (b i) = _
    rw [hXb]; push_cast; rw [add_smul, one_smul]
  have hQtr : (1 + X).trace = (S : ℂ) := by
    rw [trace_eq_sum b, hS]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; push_cast; ring
  have hS0 : 0 < S := by linarith
  have hσb : ∀ i, op (sgnState X) (b i) = (((1 + y i) / S : ℝ) : ℂ) • b i := fun i => by
    rw [sgnState, hQtr, op, map_smul]
    show ((S : ℂ))⁻¹ • op (1 + X) (b i) = _
    rw [hQb, smul_smul]; congr 1; push_cast; ring
  refine ⟨norm_le_of_eig b (op_sa hXh) hXb zero_le_one hyabs, ?_, fun Y => ?_⟩
  · rw [hQtr, Complex.norm_real, Real.norm_of_nonneg hS0.le]; exact hS1
  · have h3 := norm_tr_diag_le b hσb (op Y)
    rw [← map_mul, Quench.tr_op] at h3
    refine h3.trans (le_of_eq ?_)
    have : ∑ i, ‖(((1 + y i) / S : ℝ) : ℂ)‖ = 1 := by
      have e : ∀ i, ‖(((1 + y i) / S : ℝ) : ℂ)‖ = (1 + y i) / S := fun i => by
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hy0 i) hS0.le)]
      simp only [e]; rw [← Finset.sum_div, ← hS, div_self hS0.ne']
    rw [this, one_mul]; rfl

/-- **The low-energy state from the sign iteration.** Let `Ph` be the spectral projection of `T`
    below `l + g/2`, with energies in `[l, l + w]`, and let `θ` keep the distance `γ` from the
    energies on both sides. After `j` steps from `q (θ - T)`, with `q (|θ| + ‖T‖) ≤ 1`, the state
    `(1 + X)/Tr (1 + X)` pairs with every `Y` as `Ph/Tr Ph` does up to
    `2 d exp(-2^j (qγ)²) ‖Y‖`. -/
theorem sign_state {T Ph : Matrix n n ℂ} (hT : T.IsHermitian) {l g w θ q γ : ℝ}
    (hl : IsLowest (op T) l) (hP : IsSpectralBelow (op T) (op Ph) (l + g / 2))
    (hw : ∀ ψ, op Ph ψ = ψ → (⟪ψ, op T ψ⟫_ℂ).re ≤ (l + w) * ‖ψ‖ ^ 2) (hg : 0 < g)
    (hq : 0 < q) (hγ : 0 < γ) (h1 : l + w + γ ≤ θ) (h2 : θ + γ ≤ l + g / 2)
    (hn : q * (|θ| + ‖T‖) ≤ 1) (j : ℕ) {X : Matrix n n ℂ}
    (hX : X = sgnMat ((q : ℂ) • ((θ : ℂ) • 1 - T)) j) (Y : Matrix n n ℂ) :
    ‖((sgnState X - Ph.trace⁻¹ • Ph) * Y).trace‖ ≤
      2 * Fintype.card n * Real.exp (-(2 ^ j * (q * γ) ^ 2)) * ‖Y‖ := by
  classical
  obtain ⟨k, b, lam, hk, hb, hle, -, -⟩ := eig_data hT le_rfl
  subst hk
  obtain ⟨hge, i₀, hi₀⟩ := lowest_eig b hT hb hl
  set η := Real.exp (-(2 ^ j * (q * γ) ^ 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hlo := (abs_le.mp (Quench.abs_lowest_le hl)).1
  set x : Fin (Fintype.card n) → ℝ := fun i => q * (θ - lam i) with hx
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => by
    rw [hx, abs_mul, abs_of_pos hq]
    refine (mul_le_mul_of_nonneg_left ?_ hq.le).trans hn
    rw [abs_le]
    constructor <;> linarith [hle i, hge i, neg_abs_le θ, le_abs_self θ]
  have hX0 : ∀ i, op ((q : ℂ) • ((θ : ℂ) • 1 - T)) (b i) = (x i : ℂ) • b i := fun i => by
    rw [op, map_smul, map_sub, map_smul, map_one]
    show (q : ℂ) • ((θ : ℂ) • b i - op T (b i)) = _
    rw [hb, ← sub_smul, smul_smul]; simp only [hx]; push_cast; rfl
  set y : Fin (Fintype.card n) → ℝ := fun i => sgnStep^[j] (x i) with hy
  have hXb : ∀ i, op X (b i) = (y i : ℂ) • b i := fun i => by rw [hX]; exact sgnMat_eig (hX0 i) j
  have hqγ : 0 < q * γ := mul_pos hq hγ
  have hPb : ∀ i, op Ph (b i) = if lam i < l + g / 2 then b i else 0 :=
    fun i => spec_apply hP (hb i)
  have hylow : ∀ i, lam i < l + g / 2 → 0 < y i ∧ y i ≤ 1 ∧ 1 - y i ≤ η := by
    intro i hi
    have h3 := hw (b i) (by rw [hPb, ite_eq_left_iff.mpr (fun h => absurd hi h)])
    rw [hb, re_inner_smul_self, b.orthonormal.1 i, one_pow, mul_one, mul_one] at h3
    exact sgnStep_iter hqγ (mul_le_mul_of_nonneg_left (by linarith) hq.le)
      ((le_abs_self _).trans (hx1 i)) j
  have hyhigh : ∀ i, ¬ lam i < l + g / 2 → -1 ≤ y i ∧ y i < 0 ∧ 1 + y i ≤ η := by
    intro i hi
    push Not at hi
    have h3 := sgnStep_iter (x := -x i) hqγ (by
      rw [show -x i = q * (lam i - θ) by simp only [hx]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hq.le)
      ((neg_le_abs _).trans (hx1 i)) j
    rw [sgnStep_iter_neg] at h3
    exact ⟨by linarith [h3.2.1], by linarith [h3.1], by linarith [h3.2.2]⟩
  have hyabs : ∀ i, |y i| ≤ 1 := fun i => by
    rw [abs_le]
    by_cases h : lam i < l + g / 2
    · have := hylow i h; constructor <;> linarith
    · have := hyhigh i h; constructor <;> linarith
  have hy0 : ∀ i, 0 ≤ 1 + y i := fun i => by linarith [(abs_le.mp (hyabs i)).1]
  set S : ℝ := ∑ i, (1 + y i) with hS
  have hS1 : 1 ≤ S := by
    have h3 : 1 + y i₀ ≤ S := Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ i₀)
    have h4 := (hylow i₀ (by rw [hi₀]; linarith)).1
    linarith
  have hQb : ∀ i, op (1 + X) (b i) = ((1 + y i : ℝ) : ℂ) • b i := fun i => by
    rw [op, map_add, map_one]
    show b i + op X (b i) = _
    rw [hXb]; push_cast; rw [add_smul, one_smul]
  have hQtr : (1 + X).trace = (S : ℂ) := by
    rw [trace_eq_sum b, hS]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; push_cast; ring
  have hS0 : 0 < S := by linarith
  have hσb : ∀ i, op (sgnState X) (b i) = (((1 + y i) / S : ℝ) : ℂ) • b i := fun i => by
    rw [sgnState, hQtr, op, map_smul]
    show ((S : ℂ))⁻¹ • op (1 + X) (b i) = _
    rw [hQb, smul_smul]; congr 1; push_cast; ring
  set p : ℕ := (Finset.univ.filter fun i => lam i < l + g / 2).card with hp
  have hPtr : Ph.trace = (p : ℂ) := by
    rw [trace_eq_sum b]
    have : ∀ i, ⟪b i, op Ph (b i)⟫_ℂ = if lam i < l + g / 2 then 1 else 0 := by
      intro i; rw [hPb]; split_ifs
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · simp
    simp only [this, Finset.sum_boole, p]
  set u : Fin (Fintype.card n) → ℝ := fun i => (1 + y i) / 2 with hu
  have huS : ∑ i, u i = S / 2 := by simp only [hu]; rw [← Finset.sum_div]
  have hA : ∀ i, op (sgnState X - Ph.trace⁻¹ • Ph) (b i) =
      ((u i / ∑ j, u j - (if lam i < l + g / 2 then 1 else 0) / p : ℝ) : ℂ) • b i := fun i => by
    have e : op (sgnState X - Ph.trace⁻¹ • Ph) (b i) =
        op (sgnState X) (b i) - Ph.trace⁻¹ • op Ph (b i) := by
      rw [op, map_sub, map_smul]; rfl
    rw [e, hσb, hPb, hPtr, huS]
    simp only [hu]
    split_ifs
    · rw [← sub_smul]; congr 1; push_cast; field_simp
    · rw [smul_zero, sub_zero]; congr 1; push_cast; field_simp; ring
  have h3 := norm_tr_diag_le b hA (op Y)
  rw [← map_mul, Quench.tr_op] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h4 := sum_proj_le u (fun i => lam i < l + g / 2) (η := η) (fun i hi => ?_)
    (fun i hi => ?_) ⟨i₀, by rw [hi₀]; linarith⟩ (by rw [huS]; linarith)
  · rw [Fintype.card_fin] at h4
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h4
    rw [Complex.norm_real, Real.norm_eq_abs]
  · have := hylow i hi
    simp only [hu]; rw [abs_le]; constructor <;> linarith
  · have := hyhigh i hi
    simp only [hu]; rw [abs_le]; constructor <;> linarith

end ImpurityComplexity.Power
