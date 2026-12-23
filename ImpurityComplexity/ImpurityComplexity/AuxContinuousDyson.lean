import ImpurityComplexity.AuxContinuousPairings
import ImpurityComplexity.KernelZero

/-!
# The Dyson series of a contour with modes

`cut l τ` is the part of the contour `l` before the time `τ`, `late l τ` the part after it. The
evolution with modes satisfies the integral equation `full l = bareB l + ∫ bareB(late l τ) V(τ)
full(cut l τ) dτ` (`full_eq`), where `bareB` is the evolution without the couplings `V`. Its
iteration converges (`hasSum_dyson`): `full l` is the sum over `n` of the integrals over `n` ordered
times `τ₁ > ⋯ > τ_n` of the product of the couplings at these times and the evolutions between them.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace MeasureTheory Filter Topology Set

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-! ## Parts of a contour -/

/-- The couplings of a segment. -/
noncomputable def cpl (s : Seg M) : R := ∑ c, s.D c * (ann M (s.α c) + cre M (s.β c))

lemma gen_cpl (s : Seg M) : gen s = s.L + free M s.z + cpl s := rfl

/-- The first part of a segment, of duration `u`, without the external operator. -/
def cutS (s : Seg M) (u : ℝ) : Seg M :=
  { s with
    t := max u 0
    X := 1
    σ := 1
    t_nonneg := le_max_right _ _
    fX := by simp
    Xfd := by simp }

/-- The rest of a segment after the time `u`, with the external operator. -/
def lateS (s : Seg M) (u : ℝ) : Seg M :=
  { s with
    t := max (s.t - u) 0
    t_nonneg := le_max_right _ _ }

/-- Length of a contour. -/
noncomputable def len : List (Seg M) → ℝ
  | [] => 0
  | s :: r => len r + s.t

lemma len_nonneg : ∀ l : List (Seg M), 0 ≤ len l
  | [] => le_rfl
  | s :: r => add_nonneg (len_nonneg r) s.t_nonneg

/-- The contour before the time `τ`. -/
noncomputable def cut : List (Seg M) → ℝ → List (Seg M)
  | [], _ => []
  | s :: r, τ => if τ ≤ len r then cut r τ else cutS s (τ - len r) :: r

/-- The contour after the time `τ`. -/
noncomputable def late : List (Seg M) → ℝ → List (Seg M)
  | [], _ => []
  | s :: r, τ => if τ ≤ len r then s :: late r τ else [lateS s (τ - len r)]

/-- The couplings at the time `τ`. -/
noncomputable def cplAt : List (Seg M) → ℝ → R
  | [], _ => 0
  | s :: r, τ => if τ ≤ len r then cplAt r τ else cpl s

/-- The evolution without couplings. -/
noncomputable def bareB : List (Seg M) → R
  | [] => 1
  | s :: r => s.X * prop s s.t * bareB r

lemma len_cut : ∀ (l : List (Seg M)) {τ : ℝ}, 0 ≤ τ → τ ≤ len l → len (cut l τ) = τ
  | [], τ, h0, h1 => by rw [len] at h1; simp [cut, len]; linarith
  | s :: r, τ, h0, h1 => by
    rw [cut]
    split_ifs with h
    · exact len_cut r h0 h
    · show len r + max (τ - len r) 0 = τ
      rw [max_eq_left (by linarith)]; ring

/-! ## Duhamel's formula -/

lemma int_mul_left (c : R) {f : ℝ → R} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  (ContinuousLinearMap.mul ℂ R c).intervalIntegral_comp_comm hf

lemma int_mul_right (c : R) {f : ℝ → R} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  ((ContinuousLinearMap.mul ℂ R).flip c).intervalIntegral_comp_comm hf

lemma hasDerivAt_exp_ofReal (A : R) (u : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((u : ℂ) • A)) (exp ((u : ℂ) • A) * A) u := by
  have h4 := hasDerivAt_exp_smul_const (𝕂 := ℂ) A ((u : ℝ) : ℂ)
  have h5 := h4.scomp (u : ℝ) Complex.ofRealCLM.hasDerivAt
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h5
  exact h5

lemma continuous_exp_ofReal (A : R) : Continuous fun u : ℝ => exp ((u : ℂ) • A) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_ofReal A u).continuousAt

lemma exp_comm_self (A : R) (c : ℂ) : exp (c • A) * A = A * exp (c • A) :=
  ((Commute.refl A).smul_left c).exp_left.eq

/-- **Duhamel's formula.** -/
lemma duhamel_exp (B V : R) (t : ℝ) : exp ((t : ℂ) • (B + V)) = exp ((t : ℂ) • B) +
    ∫ u in (0 : ℝ)..t, exp (((t - u : ℝ) : ℂ) • B) * (V * exp ((u : ℂ) • (B + V))) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ => exp (((t - u : ℝ) : ℂ) • B) * exp ((u : ℂ) • (B + V)))
      (exp (((t - u : ℝ) : ℂ) • B) * (V * exp ((u : ℂ) • (B + V)))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => exp (((t - u : ℝ) : ℂ) • B))
        (-(exp (((t - u : ℝ) : ℂ) • B) * B)) u :=
      (hasDerivAt_exp_ofReal B (t - u)).comp_const_sub t u
    have h3 := h1.mul (hasDerivAt_exp_ofReal (B + V) u)
    refine h3.congr_deriv ?_
    rw [exp_comm_self (B + V)]
    noncomm_ring
  have hc : Continuous fun u : ℝ =>
      exp (((t - u : ℝ) : ℂ) • B) * (V * exp ((u : ℂ) • (B + V))) :=
    ((continuous_exp_ofReal B).comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (continuous_exp_ofReal (B + V)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => hd u)
    (hc.intervalIntegrable _ _)
  rw [h]
  simp

lemma prop_continuous (s : Seg M) : Continuous (prop s) := continuous_exp_ofReal _

lemma prop_add (s : Seg M) (u v : ℝ) : prop s (u + v) = prop s u * prop s v := by
  rw [prop, prop, prop, ← exp_add_commute (((Commute.refl _).smul_left _).smul_right _),
    ← add_smul]
  push_cast; rfl

/-! ## The integral over the time of one coupling -/

/-- The integrand of one coupling at the time `τ`. -/
noncomputable def volF (F : List (Seg M) → R) (l : List (Seg M)) (τ : ℝ) : R :=
  bareB (late l τ) * (cplAt l τ * F (cut l τ))

/-- One coupling, integrated over its time. -/
noncomputable def vol (F : List (Seg M) → R) (l : List (Seg M)) : R :=
  ∫ τ in (0 : ℝ)..len l, volF F l τ

/-- `F` is continuous in the end of the contour. -/
def Nice (F : List (Seg M) → R) : Prop := ∀ s r, Continuous fun u => F (cutS s u :: r)

lemma volF_early (F : List (Seg M) → R) (s : Seg M) (r : List (Seg M)) {τ : ℝ} (h : τ ≤ len r) :
    volF F (s :: r) τ = s.X * prop s s.t * volF F r τ := by
  simp only [volF, late, cplAt, cut, h, ite_true, bareB, mul_assoc]

lemma volF_late (F : List (Seg M) → R) (s : Seg M) (r : List (Seg M)) {τ : ℝ} (h : len r < τ)
    (h' : τ ≤ len r + s.t) : volF F (s :: r) τ =
      s.X * (prop s (s.t - (τ - len r)) * (cpl s * F (cutS s (τ - len r) :: r))) := by
  have h1 : ¬ τ ≤ len r := not_le.mpr h
  simp only [volF, late, cplAt, cut, h1, ite_false, bareB, mul_one]
  show s.X * prop s (max (s.t - (τ - len r)) 0) * _ = _
  rw [max_eq_left (by linarith), mul_assoc]

section split
variable {F : List (Seg M) → R} (hF : Nice F)
include hF

lemma cont_late (s : Seg M) (r : List (Seg M)) : Continuous fun v : ℝ =>
    s.X * (prop s (s.t - v) * (cpl s * F (cutS s v :: r))) :=
  continuous_const.mul (((prop_continuous s).comp (continuous_const.sub continuous_id)).mul
    (continuous_const.mul (hF s r)))

lemma vol_integrable : ∀ l : List (Seg M), IntervalIntegrable (volF F l) volume 0 (len l)
  | [] => by simp [len]
  | s :: r => by
    have h0 := len_nonneg r
    have h1 := s.t_nonneg
    have i1 : IntervalIntegrable (volF F (s :: r)) volume 0 (len r) := by
      refine ((vol_integrable r).const_mul (s.X * prop s s.t)).congr ?_
      intro τ hτ
      rw [uIoc_of_le h0] at hτ
      exact (volF_early F s r hτ.2).symm
    have i2 : IntervalIntegrable (volF F (s :: r)) volume (len r) (len r + s.t) := by
      have hc : Continuous fun τ : ℝ => s.X * (prop s (s.t - (τ - len r)) *
          (cpl s * F (cutS s (τ - len r) :: r))) :=
        (cont_late hF s r).comp (continuous_id.sub (continuous_const (y := len r)))
      refine (hc.intervalIntegrable (len r) (len r + s.t)).congr ?_
      intro τ hτ
      rw [uIoc_of_le (by linarith)] at hτ
      exact (volF_late F s r hτ.1 hτ.2).symm
    exact i1.trans i2

/-- The integral over a contour, split at the start of its last segment. -/
lemma vol_cons (s : Seg M) (r : List (Seg M)) : vol F (s :: r) = s.X * (prop s s.t * vol F r +
    ∫ v in (0 : ℝ)..s.t, prop s (s.t - v) * (cpl s * F (cutS s v :: r))) := by
  have h0 := len_nonneg r
  have h1 := s.t_nonneg
  have i := vol_integrable hF (s :: r)
  have hle : len r ≤ len (s :: r) := by rw [len]; linarith
  have i1 : IntervalIntegrable (volF F (s :: r)) volume 0 (len r) :=
    i.mono_set (by rw [uIcc_of_le h0, uIcc_of_le (h0.trans hle)]; exact Icc_subset_Icc_right hle)
  have i2 : IntervalIntegrable (volF F (s :: r)) volume (len r) (len (s :: r)) :=
    i.mono_set (by rw [uIcc_of_le hle, uIcc_of_le (h0.trans hle)]; exact Icc_subset_Icc_left h0)
  rw [vol, ← intervalIntegral.integral_add_adjacent_intervals i1 i2, mul_add]
  congr 1
  · rw [vol, ← mul_assoc, ← int_mul_left _ (vol_integrable hF r)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le h0] at hτ
    exact volF_early F s r hτ.2
  · have hc : Continuous fun v : ℝ => prop s (s.t - v) * (cpl s * F (cutS s v :: r)) :=
      ((prop_continuous s).comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul (hF s r))
    rw [← int_mul_left _ (hc.intervalIntegrable _ _)]
    have e : ∫ τ in len r..len (s :: r), volF F (s :: r) τ = ∫ τ in len r..len (s :: r),
        (fun v => s.X * (prop s (s.t - v) * (cpl s * F (cutS s v :: r)))) (τ - len r) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
      rw [uIoc_of_le hle] at hτ
      exact volF_late F s r hτ.1 (by have := hτ.2; rwa [len] at this)
    rw [e, intervalIntegral.integral_comp_sub_right
      (fun v => s.X * (prop s (s.t - v) * (cpl s * F (cutS s v :: r)))) (len r), len]
    simp

lemma nice_vol : Nice (vol F) := by
  intro s r
  have hc : Continuous fun v : ℝ => prop s (-v) * (cpl s * F (cutS s v :: r)) :=
    ((prop_continuous s).comp continuous_neg).mul (continuous_const.mul (hF s r))
  have h : ∀ u : ℝ, vol F (cutS s u :: r) = prop s (max u 0) * (vol F r +
      ∫ v in (0 : ℝ)..max u 0, prop s (-v) * (cpl s * F (cutS s v :: r))) := by
    intro u
    rw [vol_cons hF]
    show (1 : R) * (prop s (max u 0) * vol F r + ∫ v in (0 : ℝ)..max u 0,
      prop s (max u 0 - v) * (cpl s * F (cutS s v :: r))) = _
    rw [one_mul, mul_add, ← int_mul_left _ (hc.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    show prop s (max u 0 - v) * _ = prop s (max u 0) * (prop s (-v) * _)
    rw [sub_eq_add_neg, prop_add, mul_assoc]
  have hp : Continuous fun w : ℝ => ∫ v in (0 : ℝ)..w,
      prop s (-v) * (cpl s * F (cutS s v :: r)) :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hm : Continuous fun u : ℝ => max u 0 := continuous_id.max continuous_const
  simp only [h]
  exact ((prop_continuous s).comp hm).mul (continuous_const.add (hp.comp hm))

end split

lemma nice_bareB : Nice (M := M) bareB := by
  intro s r
  show Continuous fun u : ℝ => (1 : R) * prop s (max u 0) * bareB r
  exact (continuous_const.mul ((prop_continuous s).comp (continuous_id.max continuous_const))).mul
    continuous_const

lemma nice_full : Nice (M := M) full := by
  intro s r
  show Continuous fun u : ℝ => (1 : R) * exp (((max u 0 : ℝ) : ℂ) • gen s) * full r
  exact (continuous_const.mul ((continuous_exp_ofReal (gen s)).comp
    (continuous_id.max continuous_const))).mul continuous_const

/-- **The integral equation** of the evolution with modes. -/
theorem full_eq : ∀ l : List (Seg M), full l = bareB l + vol full l
  | [] => by simp [full, bareB, vol, len]
  | s :: r => by
    have ih := full_eq r
    have h1 : full (s :: r) = s.X * exp ((s.t : ℂ) • gen s) * full r := rfl
    have h2 : bareB (s :: r) = s.X * prop s s.t * bareB r := rfl
    have hc : Continuous fun u : ℝ => prop s (s.t - u) * (cpl s * exp ((u : ℂ) • gen s)) :=
      ((prop_continuous s).comp (continuous_const.sub continuous_id)).mul
        (continuous_const.mul (continuous_exp_ofReal _))
    have h3 : ∫ v in (0 : ℝ)..s.t, prop s (s.t - v) * (cpl s * full (cutS s v :: r)) =
        (∫ u in (0 : ℝ)..s.t, prop s (s.t - u) * (cpl s * exp ((u : ℂ) • gen s))) * full r := by
      rw [← int_mul_right _ (hc.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
      rw [uIoc_of_le s.t_nonneg] at hv
      show prop s (s.t - v) * (cpl s * (1 * exp (((max v 0 : ℝ) : ℂ) • gen s) * full r)) = _
      rw [max_eq_left hv.1.le, one_mul]; simp only [mul_assoc]
    have h4 : exp ((s.t : ℂ) • gen s) = prop s s.t +
        ∫ u in (0 : ℝ)..s.t, prop s (s.t - u) * (cpl s * exp ((u : ℂ) • gen s)) :=
      duhamel_exp (s.L + free M s.z) (cpl s) s.t
    rw [h1, h2, vol_cons nice_full, h3, h4]
    have h5 : vol full r = full r - bareB r := by rw [ih]; abel
    rw [h5]
    noncomm_ring

/-! ## The series -/

/-- The term with `n` couplings. -/
noncomputable def dyson (M : Modes R κ) : ℕ → List (Seg M) → R
  | 0 => bareB
  | n + 1 => vol (dyson M n)

/-- The rest after `n` terms. -/
noncomputable def drest (M : Modes R κ) : ℕ → List (Seg M) → R
  | 0 => full
  | n + 1 => vol (drest M n)

lemma nice_dyson : ∀ n, Nice (dyson M n)
  | 0 => nice_bareB
  | n + 1 => nice_vol (nice_dyson n)
lemma nice_drest : ∀ n, Nice (drest M n)
  | 0 => nice_full
  | n + 1 => nice_vol (nice_drest n)

lemma vol_add {F G : List (Seg M) → R} (hF : Nice F) (hG : Nice G) (l : List (Seg M)) :
    vol (fun l => F l + G l) l = vol F l + vol G l := by
  rw [vol, vol, vol, ← intervalIntegral.integral_add (vol_integrable hF l) (vol_integrable hG l)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [volF, mul_add]

lemma drest_succ : ∀ (n : ℕ) (l : List (Seg M)), drest M n l = dyson M n l + drest M (n + 1) l
  | 0, l => full_eq l
  | n + 1, l => by
    have h : drest M n = fun l => dyson M n l + drest M (n + 1) l :=
      funext fun l => drest_succ n l
    show vol (drest M n) l = _
    rw [h, vol_add (nice_dyson n) (nice_drest (n + 1))]; rfl

lemma full_partial (l : List (Seg M)) : ∀ n : ℕ,
    full l = ∑ j ∈ Finset.range n, dyson M j l + drest M n l
  | 0 => by simp [drest]
  | n + 1 => by
    rw [Finset.sum_range_succ, add_assoc, ← drest_succ, ← full_partial l n]

variable [NormOneClass R]

/-- Growth of a segment. -/
noncomputable def gs (s : Seg M) : ℝ := ‖s.L + free M s.z‖ + ‖cpl s‖
/-- Growth of a contour. -/
noncomputable def Ag : List (Seg M) → ℝ
  | [] => 1
  | s :: r => max 1 ‖s.X‖ * Real.exp (gs s * s.t) * Ag r

lemma Ag_nonneg : ∀ l : List (Seg M), 0 ≤ Ag l
  | [] => zero_le_one
  | _ :: r => mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.exp_pos _).le) (Ag_nonneg r)

lemma norm_exp_seg {s : Seg M} {A : R} (hA : ‖A‖ ≤ gs s) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ Real.exp (gs s * t) := by
  refine (norm_exp_le' _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht, mul_comm]
  gcongr

lemma norm_bareB_le : ∀ l : List (Seg M), ‖bareB l‖ ≤ Ag l
  | [] => by simp [bareB, Ag]
  | s :: r => by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      (le_max_right _ _) (norm_exp_seg (le_add_of_nonneg_right (norm_nonneg _)) s.t_nonneg)
        (norm_nonneg _) ?_)) (norm_bareB_le r) (norm_nonneg _) ?_)
    · exact le_trans zero_le_one (le_max_left _ _)
    · have : (0 : ℝ) ≤ max 1 ‖s.X‖ := le_trans zero_le_one (le_max_left _ _)
      positivity

lemma norm_full_le : ∀ l : List (Seg M), ‖full l‖ ≤ Ag l
  | [] => by simp [full, Ag]
  | s :: r => by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      (le_max_right _ _) (norm_exp_seg (norm_add_le _ _) s.t_nonneg)
        (norm_nonneg _) ?_)) (norm_full_le r) (norm_nonneg _) ?_)
    · exact le_trans zero_le_one (le_max_left _ _)
    · have : (0 : ℝ) ≤ max 1 ‖s.X‖ := le_trans zero_le_one (le_max_left _ _)
      positivity

lemma Ag_split : ∀ (l : List (Seg M)) {τ : ℝ}, τ ≤ len l → Ag (late l τ) * Ag (cut l τ) = Ag l
  | [], τ, _ => by simp [late, cut, Ag]
  | s :: r, τ, h => by
    rw [late, cut]
    split_ifs with h1
    · rw [Ag, Ag, ← Ag_split r h1]; ring
    · have h2 : 0 ≤ τ - len r := by linarith
      have h3 : 0 ≤ s.t - (τ - len r) := by rw [len] at h; linarith
      show max 1 ‖s.X‖ * Real.exp (gs s * max (s.t - (τ - len r)) 0) * 1 *
        (max 1 ‖(1 : R)‖ * Real.exp (gs s * max (τ - len r) 0) * Ag r) = _
      rw [max_eq_left h2, max_eq_left h3, norm_one, max_self, Ag]
      have : Real.exp (gs s * s.t) = Real.exp (gs s * (s.t - (τ - len r))) *
          Real.exp (gs s * (τ - len r)) := by rw [← Real.exp_add]; ring_nf
      rw [this]; ring

lemma cpl_cut {v : ℝ} : ∀ (l : List (Seg M)) (τ : ℝ), (∀ s ∈ l, ‖cpl s‖ ≤ v) →
    ∀ s ∈ cut l τ, ‖cpl s‖ ≤ v
  | [], τ, _, s, hs => by simp [cut] at hs
  | s' :: r, τ, h, s, hs => by
    rw [cut] at hs
    split_ifs at hs
    · exact cpl_cut r τ (fun s hs => h s (List.mem_cons_of_mem _ hs)) s hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact h s' List.mem_cons_self
      · exact h s (List.mem_cons_of_mem _ hs)

lemma norm_cplAt_le {v : ℝ} (hv : 0 ≤ v) : ∀ (l : List (Seg M)) (τ : ℝ),
    (∀ s ∈ l, ‖cpl s‖ ≤ v) → ‖cplAt l τ‖ ≤ v
  | [], τ, _ => by simpa [cplAt] using hv
  | s :: r, τ, h => by
    rw [cplAt]
    split_ifs
    · exact norm_cplAt_le hv r τ fun s hs => h s (List.mem_cons_of_mem _ hs)
    · exact h s List.mem_cons_self

/-- One integration improves the bound by `v len / (n + 1)`. -/
lemma norm_vol_le {F : List (Seg M) → R} {v : ℝ} (hv : 0 ≤ v) {n : ℕ}
    (h : ∀ l, (∀ s ∈ l, ‖cpl s‖ ≤ v) → ‖F l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial))
    (l : List (Seg M)) (hl : ∀ s ∈ l, ‖cpl s‖ ≤ v) :
    ‖vol F l‖ ≤ Ag l * (v ^ (n + 1) * len l ^ (n + 1) / (n + 1).factorial) := by
  have h0 := len_nonneg l
  have hb : ∀ τ ∈ Ioc 0 (len l), ‖volF F l τ‖ ≤
      Ag l * v ^ (n + 1) / n.factorial * τ ^ n := by
    intro τ hτ
    have h1 := h (cut l τ) (cpl_cut l τ hl)
    rw [len_cut l hτ.1.le hτ.2] at h1
    have hτ0 := hτ.1.le
    have h2 : ‖cplAt l τ * F (cut l τ)‖ ≤ v * (Ag (cut l τ) * (v ^ n * τ ^ n / n.factorial)) :=
      (norm_mul_le _ _).trans (mul_le_mul (norm_cplAt_le hv l τ hl) h1 (norm_nonneg _) hv)
    have h3 := Ag_nonneg (cut l τ)
    calc ‖volF F l τ‖ ≤ Ag (late l τ) * (v * (Ag (cut l τ) * (v ^ n * τ ^ n / n.factorial))) :=
          (norm_mul_le _ _).trans (mul_le_mul (norm_bareB_le _) h2 (norm_nonneg _) (Ag_nonneg _))
      _ = Ag (late l τ) * Ag (cut l τ) * v ^ (n + 1) / n.factorial * τ ^ n := by ring
      _ = _ := by rw [Ag_split l hτ.2]
  have hi : IntervalIntegrable (fun τ : ℝ => Ag l * v ^ (n + 1) / n.factorial * τ ^ n) volume 0
      (len l) := (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le h0
    (Filter.Eventually.of_forall hb) hi).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  simp

lemma norm_dyson_le {v : ℝ} (hv : 0 ≤ v) : ∀ (n : ℕ) (l : List (Seg M)),
    (∀ s ∈ l, ‖cpl s‖ ≤ v) → ‖dyson M n l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial)
  | 0, l, _ => by simpa [dyson] using norm_bareB_le l
  | n + 1, l, hl => norm_vol_le hv (norm_dyson_le hv n) l hl

lemma norm_drest_le {v : ℝ} (hv : 0 ≤ v) : ∀ (n : ℕ) (l : List (Seg M)),
    (∀ s ∈ l, ‖cpl s‖ ≤ v) → ‖drest M n l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial)
  | 0, l, _ => by simpa [drest] using norm_full_le l
  | n + 1, l, hl => norm_vol_le hv (norm_drest_le hv n) l hl

lemma exists_cpl_bound (l : List (Seg M)) : ∃ v : ℝ, 0 ≤ v ∧ ∀ s ∈ l, ‖cpl s‖ ≤ v := by
  refine ⟨(l.map fun s => ‖cpl s‖).sum, List.sum_nonneg (by
    intro x hx; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _), fun s hs => ?_⟩
  exact List.single_le_sum (fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _) _
    (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- **The Dyson series converges** to the evolution with modes. -/
theorem hasSum_dyson (l : List (Seg M)) : HasSum (fun n => dyson M n l) (full l) := by
  obtain ⟨v, hv, hl⟩ := exists_cpl_bound l
  have hs : Summable fun n : ℕ => Ag l * (v ^ n * len l ^ n / n.factorial) := by
    refine Summable.mul_left _ ?_
    have := Real.summable_pow_div_factorial (v * len l)
    simpa only [mul_pow] using this
  have h1 : Summable fun n => dyson M n l :=
    .of_norm_bounded hs fun n => norm_dyson_le hv n l hl
  rw [h1.hasSum_iff_tendsto_nat]
  have h2 : Tendsto (fun n => drest M n l) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_drest_le hv n l hl) hs.tendsto_atTop_zero
  have h3 : (fun n => ∑ j ∈ Finset.range n, dyson M j l) = fun n => full l - drest M n l := by
    funext n; rw [full_partial l n]; abel
  rw [h3]
  simpa using h2.const_sub (full l)

end ImpurityComplexity.ModeWords
