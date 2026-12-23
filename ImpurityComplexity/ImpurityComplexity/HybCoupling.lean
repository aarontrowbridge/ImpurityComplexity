import ImpurityComplexity.HybEOM

/-!
# Bounds for the coupling derivative

`norm_ctr_le'` bounds contour-ordered traces of operators of any norm by
`Tr e^{-βH} ∏ max(1, ‖A_i‖)`. For `H(u) = H₀ + u B`, `dctr` is the derivative of a contour-ordered
trace in `u` given by `hasDerivAt_ctr`; `norm_dctr_le` bounds it, and `ae_times` places all
insertion points of a pair expansion in the contour interval almost everywhere.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Bounds for operators of any norm -/

/-- `max 1 ‖A‖`. -/
def nrm (A : Matrix n n ℂ) : ℝ := max 1 ‖A‖

lemma one_le_nrm (A : Matrix n n ℂ) : 1 ≤ nrm A := le_max_left _ _

lemma norm_smul_nrm_le (A : Matrix n n ℂ) : ‖((nrm A)⁻¹ : ℂ) • A‖ ≤ 1 := by
  have h0 : 0 < nrm A := lt_of_lt_of_le one_pos (one_le_nrm A)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0,
    mul_one]
  exact le_max_right _ _

lemma prod_smul_list (l : List (Ins n)) (f : Ins n → Matrix n n ℂ) (r : Ins n → ℝ) :
    (l.map fun x => ((r x : ℂ)) • f x).prod = ((l.map r).prod : ℂ) • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
    push_cast
    rfl

/-- **Contour-ordered traces of operators of any norm.** -/
theorem norm_ctr_le' (C : Contour) {H : Matrix n n ℂ} (hH : H.IsHermitian) (l : List (Ins n)) :
    ‖ctr C H l‖ ≤ (heat H C.β).trace.re * (l.map fun x => nrm x.op).prod := by
  set s := tsort l
  set s' : List (Ins n) := s.map fun x => ⟨x.t, ((nrm x.op)⁻¹ : ℂ) • x.op, x.odd⟩
  have hs' : Sorted s' := by
    simp only [s', Sorted, List.pairwise_map]
    exact sorted_tsort l
  have hop : ∀ x ∈ s', ‖x.op‖ ≤ 1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact norm_smul_nrm_le _
  have hb := norm_trace_sorted_le C hH s' hs' hop
  have he : (s.map fun x => heis H (C.z x.t) x.op) =
      s.map fun x => ((nrm x.op : ℝ) : ℂ) • heis H (C.z x.t) (((nrm x.op)⁻¹ : ℂ) • x.op) := by
    refine List.map_congr_left fun x _ => ?_
    have h0 : (nrm x.op : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le one_pos (one_le_nrm x.op)).ne'
    rw [heis_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hperm : (s.map fun x => nrm x.op).prod = (l.map fun x => nrm x.op).prod :=
    ((List.perm_insertionSort Ins.le l).map _).prod_eq
  rw [ctr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, he, prod_smul_list,
    mul_smul_comm, trace_smul, smul_eq_mul, norm_mul, hperm, mul_comm]
  have hpos : 0 ≤ (l.map fun x => nrm x.op).prod :=
    List.prod_nonneg fun r hr => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
      exact (zero_le_one.trans (one_le_nrm _))
  rw [Complex.norm_real, Real.norm_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  simpa [s', List.map_map, Function.comp_def] using hb

lemma prod_nrm_append_one {L : List (Ins n)} (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1) (y : Ins n) :
    ((L ++ [y]).map fun x => nrm x.op).prod = nrm y.op := by
  have h : ∀ x ∈ L, nrm x.op = 1 := fun x hx => max_eq_left (hL x hx)
  rw [List.map_append, List.prod_append, List.map_congr_left h, List.map_const',
    List.prod_replicate, one_pow, one_mul]
  simp

/-! ### The derivative of a term -/

variable (Cl : Closed) (H₀ B : Matrix n n ℂ)

/-- Lebesgue measure on the parameter interval `(a, b]` of a closed contour. -/
abbrev cm : Measure ℝ := volume.restrict (Set.Ioc Cl.a Cl.b)

lemma isHermitian_hl (hH₀ : H₀.IsHermitian) (hB : B.IsHermitian) (u : ℝ) :
    (Hl H₀ B u).IsHermitian := by
  unfold Hl Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hB.eq, Complex.star_def, Complex.conj_ofReal]

/-- The partition function `Tr e^{-βH(u)}`. -/
def zf (u : ℝ) : ℝ := (heat (Hl H₀ B u) Cl.β).trace.re

lemma continuous_zf : Continuous (zf Cl H₀ B) :=
  Complex.continuous_re.comp ((continuous_trace (n := n)).comp (continuous_heatl H₀ B _))

/-- The derivative of a contour-ordered trace in the coupling. -/
def dctr (u : ℝ) (L : List (Ins n)) : ℂ :=
  -I * ∫ τ in Cl.a..Cl.b, Cl.dz τ * ctr Cl.toContour (Hl H₀ B u) (L ++ [⟨τ, B, false⟩])

lemma norm_dctr_le (hH₀ : H₀.IsHermitian) (hB : B.IsHermitian) (u : ℝ) {L : List (Ins n)}
    (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1) :
    ‖dctr Cl H₀ B u L‖ ≤ zf Cl H₀ B u * nrm B * (Cl.M * (Cl.b - Cl.a)) := by
  have hM : 0 ≤ Cl.M := (norm_nonneg _).trans (Cl.dz_le 0)
  rw [dctr, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Cl.M * (zf Cl H₀ B u * nrm B))
    fun τ _ => ?_).trans ?_
  · rw [norm_mul]
    refine mul_le_mul (Cl.dz_le τ) ?_ (norm_nonneg _) hM
    have h := norm_ctr_le' Cl.toContour (isHermitian_hl H₀ B hH₀ hB u) (L ++ [⟨τ, B, false⟩])
    rwa [prod_nrm_append_one hL] at h
  · rw [abs_of_pos (sub_pos.2 Cl.hab)]
    exact le_of_eq (by ring)

lemma ae_times {X : List (Ins n)} (hXt : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) (d : Matrix n n ℂ)
    (m : ℕ) : ∀ᵐ p ∂pm (cm Cl) m, ∀ x ∈ X ++ pairs d p, x.t ∈ Set.Icc Cl.a Cl.b := by
  have h1 : ∀ j : Fin m, ∀ᵐ p ∂pm (cm Cl) m, p j ∈ Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b := by
    intro j
    have h0 : ((cm Cl).prod (cm Cl)) (Set.Ioc Cl.a Cl.b ×ˢ Set.Ioc Cl.a Cl.b)ᶜ = 0 := by
      rw [Measure.prod_restrict, Measure.restrict_apply'
        (measurableSet_Ioc.prod measurableSet_Ioc), Set.compl_inter_self, measure_empty]
    have h2 := Measure.pi_eval_preimage_null (fun _ : Fin m => (cm Cl).prod (cm Cl)) (i := j) h0
    exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun p hp => by
      simp only [Set.mem_preimage, Function.eval, Set.mem_compl_iff, not_not] at hp
      exact hp
  filter_upwards [ae_all_iff.2 h1] with p hp x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hXt x hx
  · simp only [pairs, pblock, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨q, hq, rfl | rfl⟩ := hx
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact ⟨(hp j).1.1.le, (hp j).1.2⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact ⟨(hp j).2.1.le, (hp j).2.2⟩

end

end ImpurityComplexity.Hyb
