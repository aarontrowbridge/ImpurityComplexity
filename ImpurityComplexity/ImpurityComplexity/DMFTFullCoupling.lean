import ImpurityComplexity.DMFTFullClock

/-!
# Kernels with driven couplings

`cplK l K` is the kernel `l_α(z) K_αα'(z, z') l̄_α'(z')`, the kernel of a bath whose coupling to the
channel `α` is driven by `l_α`. `clock_K` realizes piecewise constant couplings with a clock, and
`DB.couple` shows that `DB` is stable under continuous couplings with `|l_α| ≤ 1`, with any value
on the imaginary leg, for `β > 0`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {N m : ℕ} {T β δ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β)

/-! ### Traces of the clock -/

/-- At large energy the thermal trace of the clock is the value in the state `0`. -/
lemma clock_trace (E : ℝ) {X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} {r : ℂ} (hX : ‖X‖ ≤ 1)
    (h0 : X *ᵥ ek N 0 = r • ek N 0) :
    ‖(heat (clH N E) (β : ℂ) * X).trace - r‖ ≤ N * Real.exp (-(β * E)) := by
  have h1 : X 0 0 = r := by
    have h := congrFun h0 0
    rw [mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (N + 1))] at h
    · simpa [ek] using h
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [ek, this]
    · simp
  have h2 : (heat (clH N E) (β : ℂ) * X).trace - r =
      ∑ a : Fin N, exp (-((β : ℂ) * E)) * X a.succ a.succ := by
    rw [heat_clH, trace]
    simp only [diag_apply, diagonal_mul]
    rw [Fin.sum_univ_succ, h1]
    simp [en]
  rw [h2]
  refine (norm_sum_le_of_le _ (n := fun _ => Real.exp (-(β * E))) fun a _ => ?_).trans_eq (by simp)
  rw [norm_mul]
  have h3 : ‖exp (-((β : ℂ) * E))‖ = Real.exp (-(β * E)) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [h3]
  calc _ ≤ Real.exp (-(β * E)) * 1 := mul_le_mul_of_nonneg_left
        ((Matrix.norm_apply_le_l2_opNorm X _ _).trans hX) (Real.exp_pos _).le
    _ = _ := mul_one _

lemma norm_mk {μ : ℕ → ℂ} (h : ∀ j, ‖μ j‖ ≤ 1) : ‖mk N μ‖ ≤ 1 := by
  rw [mk, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun a => h _

lemma mk_conj (μ : ℕ → ℂ) : (mk N μ)ᴴ = mk N fun j => conj (μ j) := by
  rw [mk, mk, diagonal_conjTranspose]; rfl

/-- The twisted operators of the clock are contractions along the contour. -/
lemma clock_norm (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E : ℝ) {μ : ℕ → ℂ}
    (h : ∀ j, ‖μ j‖ ≤ 1) (t : ℝ) :
    ‖heis (clH N E) (kz T β t)
      ((acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t)ᴴ * mk N μ *
        acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t)‖ ≤ 1 := by
  set w := acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t
  have hw : ‖w‖ ≤ 1 := Sys.norm_of_unit (acc_clH_unit hT hβ hN hδ hδ1 E t)
  have hwH : ‖wᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  by_cases ht : t ≤ 2 * T
  · have hz := Drive.kz_mid hβ ht
    rw [hz]
    have hu : ∀ x : ℝ, ‖heat (clH N E) (I * x)‖ ≤ 1 := fun x => by
      rw [mul_comm]; exact heat_unitary (clH_herm E) _
    have hu' : ‖heat (clH N E) (-(I * ((kz T β t).re : ℂ)))‖ ≤ 1 := by
      have := hu (-(kz T β t).re)
      rwa [Complex.ofReal_neg, mul_neg] at this
    exact Sys.norm_mul_one (Sys.norm_mul_one hu'
      (Sys.norm_mul_one (Sys.norm_mul_one hwH (norm_mk h)) hw)) (hu _)
  · have h1 : w = 1 := acc_out _ _ _ fun p hp h => by
      obtain ⟨j, -, -, rfl⟩ := mem_jsR hp
      simp only [trp] at h
      linarith [h.2, xg_pos hT hN hδ (T := T) j]
    rw [h1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have h2 : heis (clH N E) (kz T β t) (mk N μ) = mk N μ := by
      have hc : Commute (heat (clH N E) (-(I * kz T β t))) (mk N μ) := by
        rw [heat_clH, mk]
        unfold Commute SemiconjBy
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1; funext a; ring
      rw [heis, hc.eq, Matrix.mul_assoc, ← heat_add, neg_add_cancel, heat_zero, Matrix.mul_one]
    rw [h2]
    exact norm_mk h

variable (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The kicks on the fold. -/
abbrev fk : Kicks (kel hT hβ) := foldKicks hT hβ N δ hN hδ hδ1

/-- The clock as a system. -/
def clk (m : ℕ) (E : ℝ) : Sys (fk hT hβ hN hδ hδ1) m where
  N := Fin (N + 1)
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := clH N E
  P := 1
  V i := sw N i
  a _ := 0
  H_herm := clH_herm E
  P_herm := isHermitian_one
  P_sq := Matrix.one_mul _
  PH := by rw [Matrix.one_mul, Matrix.mul_one]
  V_unit i := sw_unit i
  PV i := by rw [Matrix.one_mul, Matrix.mul_one]
  a_norm _ := by simp
  Pa _ := by simp

lemma clk_Z (E : ℝ) : (clk hT hβ hN hδ hδ1 m E).Z = 1 + N * Real.exp (-(β * E)) := by
  change (heat (clH N E) (β : ℂ)).trace.re = _
  rw [heat_clH, trace_diagonal, Fin.sum_univ_succ]
  have h3 : exp (-((β : ℂ) * E)) = ((Real.exp (-(β * E)) : ℝ) : ℂ) := by push_cast; rfl
  simp [en]
  left
  rw [h3, Complex.ofReal_re]

/-- The kicks of the clock. -/
def clkE (T : ℝ) (N : ℕ) (δ : ℝ) : List (Ins (Fin (N + 1))) :=
  kickList (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j)
    (Fin.append id id) (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true) (sw N)

lemma clkE_eq (E : ℝ) : (clk hT hβ hN hδ hδ1 m E).E = clkE T N δ := rfl

lemma inv_clkE : inv (clkE T N δ) = 0 := by
  have h := inv_even_left (clkE T N δ) [] (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; rfl)
  simpa [inv] using h

include hN hδ hδ1 in
/-- **The clock multiplies by numbers** up to `N e^{-βE}`. -/
lemma clk_utr (E : ℝ) {μ μ' : ℕ → ℂ} (h : ∀ j, ‖μ j‖ ≤ 1) (h' : ∀ j, ‖μ' j‖ ≤ 1) {τ τ' : ℝ}
    (hd : Dis (clkE T N δ ++ [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩])) (hne : τ ≠ τ') :
    ‖utr (kel hT hβ).toContour (clH N E)
        (clkE T N δ ++ [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) -
      μ (st T N δ τ) * μ' (st T N δ τ')‖ ≤ N * Real.exp (-(β * E)) := by
  have hf : ctr (kel hT hβ).toContour (clH N E)
      (clkE T N δ ++ [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) =
      ctr (kel hT hβ).toContour (clH N E) (List.map (tw (acc (kel hT hβ).toContour (clH N E)
        (jsR (trp T N δ (ext1 (sw N))) 0 N))) [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) :=
    ctr_fold hT hβ N δ hN hδ hδ1 (clH_herm E) (V := sw N) sw_unit
      [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩] hd
  rw [ctr_eq_utr, inv_even_right _ _ (by simp), inv_clkE, pow_zero, one_mul, ctr_eq_utr,
    show inv (List.map (tw (acc (kel hT hβ).toContour (clH N E)
    (jsR (trp T N δ (ext1 (sw N))) 0 N))) [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) = 0 by
      simp [inv, tw], pow_zero, one_mul] at hf
  rw [hf]
  set w := acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) with hw
  set Y := heis (clH N E) (kz T β τ) ((w τ)ᴴ * mk N μ * w τ)
  set Y' := heis (clH N E) (kz T β τ') ((w τ')ᴴ * mk N μ' * w τ')
  have hY : ‖Y‖ ≤ 1 := clock_norm hT hβ hN hδ hδ1 E h τ
  have hY' : ‖Y'‖ ≤ 1 := clock_norm hT hβ hN hδ hδ1 E h' τ'
  have e0 : Y *ᵥ ek N 0 = μ (st T N δ τ) • ek N 0 := clock_eigen hT hβ hN hδ hδ1 E μ τ _
  have e0' : Y' *ᵥ ek N 0 = μ' (st T N δ τ') • ek N 0 := clock_eigen hT hβ hN hδ hδ1 E μ' τ' _
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have ht : utr (kel hT hβ).toContour (clH N E) (List.map (tw w)
        [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) =
          (heat (clH N E) (β : ℂ) * (Y' * Y)).trace := by
      simp only [List.map_cons, List.map_nil]
      rw [utr, tsort_eq (s := [tw w ⟨τ', mk N μ', false⟩, tw w ⟨τ, mk N μ, false⟩])
        (List.Perm.swap _ _ _) (by simpa [SSorted, tw] using hlt)]
      simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
      rfl
    rw [ht]
    refine clock_trace E (Sys.norm_mul_one hY' hY) ?_
    rw [← mulVec_mulVec, e0, mulVec_smul, e0', smul_smul]
  · have ht : utr (kel hT hβ).toContour (clH N E) (List.map (tw w)
        [⟨τ, mk N μ, false⟩, ⟨τ', mk N μ', false⟩]) =
          (heat (clH N E) (β : ℂ) * (Y * Y')).trace := by
      simp only [List.map_cons, List.map_nil]
      rw [utr, tsort_eq (s := [tw w ⟨τ, mk N μ, false⟩, tw w ⟨τ', mk N μ', false⟩])
        (List.Perm.refl _) (by simpa [SSorted, tw] using hlt)]
      simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
      rfl
    rw [ht]
    refine clock_trace E (Sys.norm_mul_one hY hY') ?_
    rw [← mulVec_mulVec, e0', mulVec_smul, e0, smul_smul, mul_comm]

end

end ImpurityComplexity.Hyb
