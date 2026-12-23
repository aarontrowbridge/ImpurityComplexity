import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Positive rational functions on the real line are squares

`pos_factor`: a polynomial that is positive on `ℝ` equals `|q|²` there. `rational_square`: a sum of
simple fractions with poles off the axis, made positive by a constant and divided by `1 + ω²`,
equals `|q/P|²`.
-/

namespace ImpurityComplexity.Rational

open Complex Polynomial

/-- A polynomial that is real on `ℝ` has real coefficients. -/
lemma map_conj_eq {N : ℂ[X]} (h : ∀ x : ℝ, ∃ y : ℝ, 0 < y ∧ N.eval (x : ℂ) = y) :
    N.map (starRingEnd ℂ) = N := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, _, hy⟩ := h x
  show (N.map (starRingEnd ℂ)).eval (x : ℂ) = N.eval (x : ℂ)
  have : (N.map (starRingEnd ℂ)).eval (starRingEnd ℂ (x : ℂ)) = starRingEnd ℂ (N.eval (x : ℂ)) := by
    rw [eval_map, eval₂_at_apply]
  rw [conj_ofReal, hy, conj_ofReal] at this
  rw [this, hy]

/-- **Factorization.** A polynomial that is positive on `ℝ` is `|q|²` on `ℝ`, and `q` has at most
    half its degree. -/
theorem pos_factor : ∀ (n : ℕ) (N : ℂ[X]), N.natDegree = n →
    (∀ x : ℝ, ∃ y : ℝ, 0 < y ∧ N.eval (x : ℂ) = y) →
    ∃ q : ℂ[X], 2 * q.natDegree ≤ n ∧
      ∀ x : ℝ, ((‖q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = N.eval (x : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (hn.trans h0)
      obtain ⟨y, hy0, hy⟩ := hN 0
      refine ⟨C (Real.sqrt y : ℂ), by simp, fun x => ?_⟩
      rw [← hc, eval_C] at hy
      rw [← hc, eval_C, eval_C, hy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hy0.le]
    · have hN0 : N ≠ 0 := by rintro rfl; simp at hn; omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root N (by
        rw [degree_eq_natDegree hN0, hn]; exact_mod_cast h0.ne')
      have hz' : N.IsRoot (starRingEnd ℂ z) := by
        have : (N.map (starRingEnd ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ (N.eval z) := by
          rw [eval_map, eval₂_at_apply]
        rw [map_conj_eq hN, show N.eval z = 0 from hz, map_zero] at this
        exact this
      have hne : starRingEnd ℂ z ≠ z := by
        intro h
        obtain ⟨x, hx⟩ := conj_eq_iff_real.mp h
        obtain ⟨y, hy0, hy⟩ := hN x
        rw [← hx, show N.eval z = 0 from hz] at hy
        exact hy0.ne (by exact_mod_cast hy)
      obtain ⟨N1, rfl⟩ := dvd_iff_isRoot.mpr hz
      have hz1 : N1.IsRoot (starRingEnd ℂ z) := by
        have h1 : (starRingEnd ℂ z - z) * N1.eval (starRingEnd ℂ z) = 0 := by
          simpa [IsRoot.def] using hz'
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
      obtain ⟨N2, rfl⟩ := dvd_iff_isRoot.mpr hz1
      have hN2 : N2 ≠ 0 := by rintro rfl; simp at hN0
      have hd : n = N2.natDegree + 2 := by
        rw [← hn, natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (X_sub_C_ne_zero _) hN2),
          natDegree_mul (X_sub_C_ne_zero _) hN2, natDegree_X_sub_C, natDegree_X_sub_C]; ring
      have hev : ∀ x : ℝ, ((X - C z) * ((X - C (starRingEnd ℂ z)) * N2)).eval (x : ℂ) =
          ((‖(x : ℂ) - z‖ ^ 2 : ℝ) : ℂ) * N2.eval (x : ℂ) := by
        intro x
        have h1 : ((‖(x : ℂ) - z‖ ^ 2 : ℝ) : ℂ) = ((x : ℂ) - z) * ((x : ℂ) - starRingEnd ℂ z) := by
          have := mul_conj' ((x : ℂ) - z)
          rw [map_sub, conj_ofReal] at this
          rw [this]; push_cast; rfl
        rw [h1]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
      obtain ⟨q, hq1, hq2⟩ := ih N2.natDegree (by omega) N2 rfl (fun x => by
        obtain ⟨y, hy0, hy⟩ := hN x
        rw [hev x] at hy
        have h1 : ‖(x : ℂ) - z‖ ^ 2 ≠ 0 := by
          intro h
          rw [h, ofReal_zero, zero_mul] at hy
          exact hy0.ne (by exact_mod_cast hy)
        have h2 : 0 < ‖(x : ℂ) - z‖ ^ 2 := lt_of_le_of_ne (by positivity) h1.symm
        refine ⟨y / ‖(x : ℂ) - z‖ ^ 2, by positivity, ?_⟩
        rw [ofReal_div, ← hy, mul_div_cancel_left₀ _ (by exact_mod_cast h1)])
      refine ⟨(X - C z) * q, ?_, fun x => ?_⟩
      · have := natDegree_mul_le (p := X - C z) (q := q)
        rw [natDegree_X_sub_C] at this
        omega
      · rw [hev x, ← hq2 x, eval_mul, norm_mul, eval_sub, eval_X, eval_C]
        push_cast; ring

/-- The polynomial with the given zeros. -/
noncomputable def den (l : List (ℂ × ℂ)) : ℂ[X] := (l.map fun p => X - C p.1).prod

/-- `∑ c / (ζ - ω)`. -/
noncomputable def frac (l : List (ℂ × ℂ)) (ω : ℂ) : ℂ := (l.map fun p => p.2 / (p.1 - ω)).sum

lemma den_cons (p : ℂ × ℂ) (l : List (ℂ × ℂ)) : den (p :: l) = (X - C p.1) * den l := by
  simp [den]

lemma den_monic (l : List (ℂ × ℂ)) : (den l).Monic := by
  induction l with
  | nil => simp [den]
  | cons p l ih => rw [den_cons]; exact (monic_X_sub_C _).mul ih

lemma den_natDegree (l : List (ℂ × ℂ)) : (den l).natDegree = l.length := by
  induction l with
  | nil => simp [den]
  | cons p l ih =>
    rw [den_cons, natDegree_mul (X_sub_C_ne_zero _) (den_monic l).ne_zero, natDegree_X_sub_C, ih,
      List.length_cons, add_comm]

lemma den_root {l : List (ℂ × ℂ)} {z : ℂ} (h : (den l).eval z = 0) : ∃ p ∈ l, p.1 = z := by
  induction l with
  | nil => simp [den] at h
  | cons p l ih =>
    rw [den_cons, eval_mul, mul_eq_zero] at h
    rcases h with h | h
    · refine ⟨p, by simp, ?_⟩
      simp only [eval_sub, eval_X, eval_C] at h
      exact (sub_eq_zero.mp h).symm
    · obtain ⟨q, h1, h2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ h1, h2⟩

lemma frac_num (l : List (ℂ × ℂ)) : ∃ A : ℂ[X], A.natDegree ≤ l.length ∧
    ∀ ω : ℂ, (∀ p ∈ l, p.1 ≠ ω) → frac l ω * (den l).eval ω = A.eval ω := by
  induction l with
  | nil => exact ⟨0, by simp, by simp [frac]⟩
  | cons p l ih =>
    obtain ⟨A, h1, h2⟩ := ih
    refine ⟨(X - C p.1) * A - C p.2 * den l, ?_, fun ω hω => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_mul_le (p := X - C p.1) (q := A)
        rw [natDegree_X_sub_C] at this
        rw [List.length_cons]; omega
      · refine (natDegree_C_mul_le _ _).trans ?_
        rw [den_natDegree, List.length_cons]; omega
    · have h3 := h2 ω fun q hq => hω q (List.mem_cons_of_mem _ hq)
      have h4 : p.1 - ω ≠ 0 := sub_ne_zero.mpr (hω p (by simp))
      have h5 : frac (p :: l) ω = p.2 / (p.1 - ω) + frac l ω := by simp [frac]
      rw [h5, den_cons]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      rw [← h3]
      field_simp
      ring

/-- **A positive rational density is a square.** -/
theorem rational_square (l : List (ℂ × ℂ)) (hl : ∀ p ∈ l, p.1.im < 0) (δ : ℝ)
    (hpos : ∀ ω : ℝ, 0 < (frac l ω).im / Real.pi + δ) :
    ∃ q : ℂ[X], q.natDegree ≤ l.length ∧ ∀ ω : ℝ,
      ‖q.eval (ω : ℂ) / (den l * (X + C I)).eval (ω : ℂ)‖ ^ 2 =
        ((frac l ω).im / Real.pi + δ) / (1 + ω ^ 2) := by
  obtain ⟨A, hA1, hA2⟩ := frac_num l
  have hreal : ∀ (B : ℂ[X]) (ω : ℝ), (B.map (starRingEnd ℂ)).eval (ω : ℂ) =
      starRingEnd ℂ (B.eval (ω : ℂ)) := fun B ω => by
    have : (B.map (starRingEnd ℂ)).eval (starRingEnd ℂ (ω : ℂ)) =
        starRingEnd ℂ (B.eval (ω : ℂ)) := by rw [eval_map, eval₂_at_apply]
    rwa [conj_ofReal] at this
  set Q := den l with hQ
  set B := A * Q.map (starRingEnd ℂ) with hB
  set N := C ((2 * I * Real.pi)⁻¹) * (B - B.map (starRingEnd ℂ)) +
    C (δ : ℂ) * (Q * Q.map (starRingEnd ℂ)) with hN
  have hne : ∀ ω : ℝ, ∀ p ∈ l, p.1 ≠ (ω : ℂ) := fun ω p hp h => by
    have := hl p hp; rw [h, ofReal_im] at this; exact lt_irrefl _ this
  have hQ0 : ∀ ω : ℝ, Q.eval (ω : ℂ) ≠ 0 := fun ω h => by
    obtain ⟨p, hp, h1⟩ := den_root h
    exact hne ω p hp h1
  have hNe : ∀ ω : ℝ, N.eval (ω : ℂ) =
      ((((frac l ω).im / Real.pi + δ) * ‖Q.eval (ω : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    have h1 : B.eval (ω : ℂ) = frac l ω * ((‖Q.eval (ω : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hB, eval_mul, hreal, ← hA2 ω (hne ω), mul_assoc, mul_conj']; push_cast; rfl
    have h2 := sub_conj (frac l ω)
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hN]
    simp only [eval_add, eval_mul, eval_sub, eval_C]
    rw [hreal, hreal, h1, map_mul, conj_ofReal, ← sub_mul, h2, mul_conj']
    push_cast
    field_simp
  have hdN : N.natDegree ≤ 2 * l.length := by
    have hc : ∀ p : ℂ[X], (p.map (starRingEnd ℂ)).natDegree ≤ p.natDegree := fun p =>
      natDegree_map_le
    have hQd := den_natDegree l
    have h1 : B.natDegree ≤ 2 * l.length := by
      refine natDegree_mul_le.trans ?_
      have := hc Q; rw [hQ] at this ⊢; omega
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le h1 ?_))
      exact (hc B).trans h1
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have := hc Q; rw [hQ] at this ⊢; omega
  obtain ⟨q, hq1, hq2⟩ := pos_factor _ N rfl fun ω =>
    ⟨_, mul_pos (hpos ω) (pow_pos (norm_pos_iff.mpr (hQ0 ω)) 2), hNe ω⟩
  refine ⟨q, by omega, fun ω => ?_⟩
  have h1 : ‖q.eval (ω : ℂ)‖ ^ 2 = ((frac l ω).im / Real.pi + δ) * ‖Q.eval (ω : ℂ)‖ ^ 2 := by
    have := hq2 ω
    rw [hNe ω] at this
    exact_mod_cast this
  have h2 : ‖(ω : ℂ) + I‖ ^ 2 = 1 + ω ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h3 : ‖Q.eval (ω : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hQ0 ω))
  rw [norm_div, div_pow, h1, eval_mul, norm_mul, mul_pow]
  simp only [eval_add, eval_X, eval_C]
  rw [h2, mul_comm (‖Q.eval (ω : ℂ)‖ ^ 2) (1 + ω ^ 2), mul_div_mul_right _ _ h3]

end ImpurityComplexity.Rational
