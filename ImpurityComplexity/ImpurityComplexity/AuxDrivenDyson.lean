import ImpurityComplexity.AuxDrivenEvo

/-!
# The Dyson series of a driven contour with modes

In a driven segment (`DSeg`) the generator `L(u)` of the system and the couplings `D_c(u)` depend
on time; the frequencies and amplitudes of the modes do not. `full` is the evolution with modes, by
ordered exponentials, and `bareB` the evolution without the couplings. As for constant segments,
`full l = bareB l + ∫ bareB(late l τ) V(τ) full(cut l τ) dτ` (`full_eq`), and the iteration
converges (`hasSum_dyson`).
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace MeasureTheory Filter Topology Set

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-- `∑ z_m f_m† f_m` commutes with what commutes with the modes. -/
lemma free_comm_of {x : R} (h1 : ∀ m, Commute (M.f m) x) (h2 : ∀ m, Commute x (M.fd m))
    (z : κ → ℂ) : Commute (free M z) x :=
  Commute.sum_left _ _ _ fun m _ => Commute.smul_left ((h2 m).symm.mul_left (h1 m)) _

/-- **A driven segment.** The modes, their amplitudes, the duration and the external operator are
    those of `b`; the segment starts at the time `a` of the drive. `e` and `g` are the propagators
    of the system and of system and modes, `G` bounds the generators. -/
structure DSeg (M : Modes R κ) where
  b : Seg M
  a : ℝ
  L : ℝ → R
  D : Fin b.C → ℝ → R
  G : ℝ
  e : Evo L
  g : Evo fun u => L u + free M b.z + ∑ c, D c u * (ann M (b.α c) + cre M (b.β c))
  cD : ∀ c, Continuous (D c)
  fL : ∀ u m, Commute (M.f m) (L u)
  Lfd : ∀ u m, Commute (L u) (M.fd m)
  fD : ∀ c u m, M.f m * D c u = -(D c u * M.f m)
  Dfd : ∀ c u m, D c u * M.fd m = -(M.fd m * D c u)
  bare_le : ∀ u, ‖L u + free M b.z‖ ≤ G
  cpl_le : ∀ u, ‖∑ c, D c u * (ann M (b.α c) + cre M (b.β c))‖ ≤ G

namespace DSeg

/-- The propagators without the couplings. -/
noncomputable def eB (s : DSeg M) : Evo fun u => s.L u + free M s.b.z :=
  s.e.addConst (free M s.b.z) fun u => free_comm_of (s.fL u) (s.Lfd u) _

/-- The propagator without the couplings between the times `u` and `v` of the segment. -/
noncomputable def pB (s : DSeg M) (u v : ℝ) : R := s.eB.p (s.a + u) (s.a + v)
/-- The propagator of the system. -/
noncomputable def pC (s : DSeg M) (u v : ℝ) : R := s.e.p (s.a + u) (s.a + v)
/-- The propagator with the couplings. -/
noncomputable def pF (s : DSeg M) (u v : ℝ) : R := s.g.p (s.a + u) (s.a + v)
/-- The couplings at the time `u` of the segment. -/
noncomputable def cpl (s : DSeg M) (u : ℝ) : R :=
  ∑ c, s.D c (s.a + u) * (ann M (s.b.α c) + cre M (s.b.β c))

/-- The first part of a segment, of duration `u`, without the external operator. -/
def cutS (s : DSeg M) (u : ℝ) : DSeg M := { s with b := ModeWords.cutS s.b u }
/-- The rest of a segment after the time `u`, with the external operator. -/
def lateS (s : DSeg M) (u : ℝ) : DSeg M := { s with b := ModeWords.lateS s.b u, a := s.a + u }

/-- Length of a contour. -/
noncomputable def len : List (DSeg M) → ℝ
  | [] => 0
  | s :: r => len r + s.b.t

lemma len_map : ∀ l : List (DSeg M), ModeWords.len (l.map b) = len l
  | [] => rfl
  | s :: r => by rw [List.map_cons, ModeWords.len, len, len_map r]

lemma len_nonneg (l : List (DSeg M)) : 0 ≤ len l := by
  rw [← len_map]; exact ModeWords.len_nonneg _

/-- The contour before the time `τ`. -/
noncomputable def cut : List (DSeg M) → ℝ → List (DSeg M)
  | [], _ => []
  | s :: r, τ => if τ ≤ len r then cut r τ else cutS s (τ - len r) :: r

/-- The contour after the time `τ`. -/
noncomputable def late : List (DSeg M) → ℝ → List (DSeg M)
  | [], _ => []
  | s :: r, τ => if τ ≤ len r then s :: late r τ else [lateS s (τ - len r)]

lemma map_cut : ∀ (l : List (DSeg M)) (τ : ℝ), (cut l τ).map b = ModeWords.cut (l.map b) τ
  | [], _ => rfl
  | s :: r, τ => by
    rw [cut, List.map_cons, ModeWords.cut, len_map]
    split_ifs
    · exact map_cut r τ
    · rfl

lemma map_late : ∀ (l : List (DSeg M)) (τ : ℝ), (late l τ).map b = ModeWords.late (l.map b) τ
  | [], _ => rfl
  | s :: r, τ => by
    rw [late, List.map_cons, ModeWords.late, len_map]
    split_ifs
    · rw [List.map_cons, map_late r τ]
    · rfl

/-- The couplings at the time `τ`. -/
noncomputable def cplAt : List (DSeg M) → ℝ → R
  | [], _ => 0
  | s :: r, τ => if τ ≤ len r then cplAt r τ else cpl s (τ - len r)

/-- The evolution without couplings. -/
noncomputable def bareB : List (DSeg M) → R
  | [] => 1
  | s :: r => s.b.X * pB s 0 s.b.t * bareB r

/-- **The evolution with modes**, by ordered exponentials. -/
noncomputable def full : List (DSeg M) → R
  | [] => 1
  | s :: r => s.b.X * pF s 0 s.b.t * full r

lemma len_cut (l : List (DSeg M)) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ len l) : len (cut l τ) = τ := by
  rw [← len_map, map_cut]
  exact ModeWords.len_cut _ h0 (by rwa [len_map])

/-! ## Duhamel's formula on a segment -/

section seg
variable (s : DSeg M)

lemma cont_pB {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => pB s (f x) (g x) :=
  s.eB.cont_p (continuous_const.add hf) (continuous_const.add hg)
lemma cont_pF {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => pF s (f x) (g x) :=
  s.g.cont_p (continuous_const.add hf) (continuous_const.add hg)
lemma cont_cpl : Continuous (cpl s) :=
  continuous_finsetSum _ fun c _ =>
    ((s.cD c).comp (continuous_const.add continuous_id)).mul continuous_const

lemma pB_mul (u v w : ℝ) : pB s v w * pB s u v = pB s u w := s.eB.p_mul _ _ _

lemma duhamel (t : ℝ) :
    pF s 0 t = pB s 0 t + ∫ u in (0 : ℝ)..t, pB s u t * (cpl s u * pF s 0 u) := by
  have h := s.eB.duhamel s.g (W := fun u => ∑ c, s.D c u * (ann M (s.b.α c) + cre M (s.b.β c)))
    (fun u => rfl) (continuous_finsetSum _ fun c _ => (s.cD c).mul continuous_const)
    (s.a + 0) (s.a + t)
  rw [← intervalIntegral.integral_comp_add_left (a := 0) (b := t)
    (fun u => s.eB.p u (s.a + t) * ((∑ c, s.D c u * (ann M (s.b.α c) + cre M (s.b.β c))) *
      s.g.p (s.a + 0) u)) s.a] at h
  exact h

lemma norm_pB_le [NormOneClass R] {u v : ℝ} (h : u ≤ v) :
    ‖pB s u v‖ ≤ Real.exp (s.G * (v - u)) := by
  refine (s.eB.norm_p_le s.bare_le (by linarith)).trans (le_of_eq ?_)
  congr 1; ring

lemma norm_pF_le [NormOneClass R] {u v : ℝ} (h : u ≤ v) :
    ‖pF s u v‖ ≤ Real.exp (2 * s.G * (v - u)) := by
  refine (s.g.norm_p_le (G := 2 * s.G) (fun u => ?_) (by linarith)).trans (le_of_eq ?_)
  · exact (norm_add_le_of_le (s.bare_le u) (s.cpl_le u)).trans_eq (by ring)
  · congr 1; ring

lemma G_nonneg : 0 ≤ s.G := (norm_nonneg _).trans (s.bare_le 0)

end seg

/-! ## The integral over the time of one coupling -/

/-- The integrand of one coupling at the time `τ`. -/
noncomputable def volF (F : List (DSeg M) → R) (l : List (DSeg M)) (τ : ℝ) : R :=
  bareB (late l τ) * (cplAt l τ * F (cut l τ))

/-- One coupling, integrated over its time. -/
noncomputable def vol (F : List (DSeg M) → R) (l : List (DSeg M)) : R :=
  ∫ τ in (0 : ℝ)..len l, volF F l τ

/-- `F` is continuous in the end of the contour. -/
def Nice (F : List (DSeg M) → R) : Prop := ∀ s r, Continuous fun u => F (cutS s u :: r)

lemma volF_early (F : List (DSeg M) → R) (s : DSeg M) (r : List (DSeg M)) {τ : ℝ}
    (h : τ ≤ len r) : volF F (s :: r) τ = s.b.X * pB s 0 s.b.t * volF F r τ := by
  simp only [volF, late, cplAt, cut, h, ite_true, bareB, mul_assoc]

lemma volF_late (F : List (DSeg M) → R) (s : DSeg M) (r : List (DSeg M)) {τ : ℝ} (h : len r < τ)
    (h' : τ ≤ len r + s.b.t) : volF F (s :: r) τ =
      s.b.X * (pB s (τ - len r) s.b.t * (cpl s (τ - len r) * F (cutS s (τ - len r) :: r))) := by
  have h1 : ¬ τ ≤ len r := not_le.mpr h
  simp only [volF, late, cplAt, cut, h1, ite_false, bareB, mul_one]
  have e : pB (lateS s (τ - len r)) 0 (lateS s (τ - len r)).b.t = pB s (τ - len r) s.b.t := by
    show s.eB.p (s.a + (τ - len r) + 0) (s.a + (τ - len r) + max (s.b.t - (τ - len r)) 0) =
      s.eB.p (s.a + (τ - len r)) (s.a + s.b.t)
    rw [max_eq_left (by linarith)]; congr 1 <;> ring
  rw [e]
  show s.b.X * _ * _ = _
  rw [mul_assoc]

section split
variable {F : List (DSeg M) → R} (hF : Nice F)
include hF

lemma cont_late (s : DSeg M) (r : List (DSeg M)) : Continuous fun v : ℝ =>
    s.b.X * (pB s v s.b.t * (cpl s v * F (cutS s v :: r))) :=
  continuous_const.mul ((cont_pB s continuous_id continuous_const).mul
    ((cont_cpl s).mul (hF s r)))

lemma vol_integrable : ∀ l : List (DSeg M), IntervalIntegrable (volF F l) volume 0 (len l)
  | [] => by simp [len]
  | s :: r => by
    have h0 := len_nonneg r
    have h1 := s.b.t_nonneg
    have i1 : IntervalIntegrable (volF F (s :: r)) volume 0 (len r) := by
      refine ((vol_integrable r).const_mul (s.b.X * pB s 0 s.b.t)).congr ?_
      intro τ hτ
      rw [uIoc_of_le h0] at hτ
      exact (volF_early F s r hτ.2).symm
    have i2 : IntervalIntegrable (volF F (s :: r)) volume (len r) (len r + s.b.t) := by
      have hc : Continuous fun τ : ℝ => s.b.X * (pB s (τ - len r) s.b.t *
          (cpl s (τ - len r) * F (cutS s (τ - len r) :: r))) :=
        (cont_late hF s r).comp (continuous_id.sub (continuous_const (y := len r)))
      refine (hc.intervalIntegrable (len r) (len r + s.b.t)).congr ?_
      intro τ hτ
      rw [uIoc_of_le (by linarith)] at hτ
      exact (volF_late F s r hτ.1 hτ.2).symm
    exact i1.trans i2

/-- The integral over a contour, split at the start of its last segment. -/
lemma vol_cons (s : DSeg M) (r : List (DSeg M)) : vol F (s :: r) =
    s.b.X * (pB s 0 s.b.t * vol F r +
      ∫ v in (0 : ℝ)..s.b.t, pB s v s.b.t * (cpl s v * F (cutS s v :: r))) := by
  have h0 := len_nonneg r
  have h1 := s.b.t_nonneg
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
  · have hc : Continuous fun v : ℝ => pB s v s.b.t * (cpl s v * F (cutS s v :: r)) :=
      (cont_pB s continuous_id continuous_const).mul ((cont_cpl s).mul (hF s r))
    rw [← int_mul_left _ (hc.intervalIntegrable _ _)]
    have e : ∫ τ in len r..len (s :: r), volF F (s :: r) τ = ∫ τ in len r..len (s :: r),
        (fun v => s.b.X * (pB s v s.b.t * (cpl s v * F (cutS s v :: r)))) (τ - len r) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
      rw [uIoc_of_le hle] at hτ
      exact volF_late F s r hτ.1 (by have := hτ.2; rwa [len] at this)
    rw [e, intervalIntegral.integral_comp_sub_right
      (fun v => s.b.X * (pB s v s.b.t * (cpl s v * F (cutS s v :: r)))) (len r), len]
    simp

lemma nice_vol : Nice (vol F) := by
  intro s r
  have hc : Continuous fun v : ℝ => pB s v 0 * (cpl s v * F (cutS s v :: r)) :=
    (cont_pB s continuous_id continuous_const).mul ((cont_cpl s).mul (hF s r))
  have h : ∀ u : ℝ, vol F (cutS s u :: r) = pB s 0 (max u 0) * (vol F r +
      ∫ v in (0 : ℝ)..max u 0, pB s v 0 * (cpl s v * F (cutS s v :: r))) := by
    intro u
    rw [vol_cons hF]
    show (1 : R) * (pB s 0 (max u 0) * vol F r + ∫ v in (0 : ℝ)..max u 0,
      pB s v (max u 0) * (cpl s v * F (cutS s v :: r))) = _
    rw [one_mul, mul_add, ← int_mul_left _ (hc.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    show pB s v (max u 0) * _ = pB s 0 (max u 0) * (pB s v 0 * _)
    rw [← pB_mul s v 0 (max u 0), mul_assoc]
  have hp : Continuous fun w : ℝ => ∫ v in (0 : ℝ)..w, pB s v 0 * (cpl s v * F (cutS s v :: r)) :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hm : Continuous fun u : ℝ => max u 0 := continuous_id.max continuous_const
  simp only [h]
  exact (cont_pB s continuous_const hm).mul (continuous_const.add (hp.comp hm))

end split

lemma nice_bareB : Nice (M := M) bareB := by
  intro s r
  show Continuous fun u : ℝ => (1 : R) * pB s 0 (max u 0) * bareB r
  exact (continuous_const.mul (cont_pB s continuous_const (continuous_id.max continuous_const))).mul
    continuous_const

lemma nice_full : Nice (M := M) full := by
  intro s r
  show Continuous fun u : ℝ => (1 : R) * pF s 0 (max u 0) * full r
  exact (continuous_const.mul (cont_pF s continuous_const (continuous_id.max continuous_const))).mul
    continuous_const

/-- **The integral equation** of the driven evolution with modes. -/
theorem full_eq : ∀ l : List (DSeg M), full l = bareB l + vol full l
  | [] => by simp [full, bareB, vol, len]
  | s :: r => by
    have ih := full_eq r
    have h1 : full (s :: r) = s.b.X * pF s 0 s.b.t * full r := rfl
    have h2 : bareB (s :: r) = s.b.X * pB s 0 s.b.t * bareB r := rfl
    have hc : Continuous fun u : ℝ => pB s u s.b.t * (cpl s u * pF s 0 u) :=
      (cont_pB s continuous_id continuous_const).mul
        ((cont_cpl s).mul (cont_pF s continuous_const continuous_id))
    have h3 : ∫ v in (0 : ℝ)..s.b.t, pB s v s.b.t * (cpl s v * full (cutS s v :: r)) =
        (∫ u in (0 : ℝ)..s.b.t, pB s u s.b.t * (cpl s u * pF s 0 u)) * full r := by
      rw [← int_mul_right _ (hc.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv => ?_)
      rw [uIoc_of_le s.b.t_nonneg] at hv
      show pB s v s.b.t * (cpl s v * (1 * pF s 0 (max v 0) * full r)) = _
      rw [max_eq_left hv.1.le, one_mul]; simp only [mul_assoc]
    rw [h1, h2, vol_cons nice_full, h3, duhamel s s.b.t]
    have h5 : vol full r = full r - bareB r := by rw [ih]; abel
    rw [h5]
    noncomm_ring

/-! ## The series -/

/-- The term with `n` couplings. -/
noncomputable def dyson (M : Modes R κ) : ℕ → List (DSeg M) → R
  | 0 => bareB
  | n + 1 => vol (dyson M n)

/-- The rest after `n` terms. -/
noncomputable def drest (M : Modes R κ) : ℕ → List (DSeg M) → R
  | 0 => full
  | n + 1 => vol (drest M n)

lemma nice_dyson : ∀ n, Nice (dyson M n)
  | 0 => nice_bareB
  | n + 1 => nice_vol (nice_dyson n)
lemma nice_drest : ∀ n, Nice (drest M n)
  | 0 => nice_full
  | n + 1 => nice_vol (nice_drest n)

lemma vol_add {F G : List (DSeg M) → R} (hF : Nice F) (hG : Nice G) (l : List (DSeg M)) :
    vol (fun l => F l + G l) l = vol F l + vol G l := by
  rw [vol, vol, vol, ← intervalIntegral.integral_add (vol_integrable hF l) (vol_integrable hG l)]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [volF, mul_add]

lemma drest_succ : ∀ (n : ℕ) (l : List (DSeg M)), drest M n l = dyson M n l + drest M (n + 1) l
  | 0, l => full_eq l
  | n + 1, l => by
    have h : drest M n = fun l => dyson M n l + drest M (n + 1) l :=
      funext fun l => drest_succ n l
    show vol (drest M n) l = _
    rw [h, vol_add (nice_dyson n) (nice_drest (n + 1))]; rfl

lemma full_partial (l : List (DSeg M)) : ∀ n : ℕ,
    full l = ∑ j ∈ Finset.range n, dyson M j l + drest M n l
  | 0 => by simp [drest]
  | n + 1 => by
    rw [Finset.sum_range_succ, add_assoc, ← drest_succ, ← full_partial l n]

variable [NormOneClass R]

/-- Growth of a contour. -/
noncomputable def Ag : List (DSeg M) → ℝ
  | [] => 1
  | s :: r => max 1 ‖s.b.X‖ * Real.exp (2 * s.G * s.b.t) * Ag r

lemma Ag_nonneg : ∀ l : List (DSeg M), 0 ≤ Ag l
  | [] => zero_le_one
  | _ :: r => mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.exp_pos _).le) (Ag_nonneg r)

lemma norm_bareB_le : ∀ l : List (DSeg M), ‖bareB l‖ ≤ Ag l
  | [] => by simp [bareB, Ag]
  | s :: r => by
    have h1 : ‖pB s 0 s.b.t‖ ≤ Real.exp (2 * s.G * s.b.t) := by
      refine (norm_pB_le s s.b.t_nonneg).trans (Real.exp_le_exp.mpr ?_)
      have := mul_nonneg (G_nonneg s) s.b.t_nonneg
      linarith
    have h2 : (0 : ℝ) ≤ max 1 ‖s.b.X‖ := le_trans zero_le_one (le_max_left _ _)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      (le_max_right _ _) h1 (norm_nonneg _) h2)) (norm_bareB_le r) (norm_nonneg _) (by positivity))

lemma norm_full_le : ∀ l : List (DSeg M), ‖full l‖ ≤ Ag l
  | [] => by simp [full, Ag]
  | s :: r => by
    have h1 : ‖pF s 0 s.b.t‖ ≤ Real.exp (2 * s.G * s.b.t) := by
      simpa using norm_pF_le s s.b.t_nonneg
    have h2 : (0 : ℝ) ≤ max 1 ‖s.b.X‖ := le_trans zero_le_one (le_max_left _ _)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      (le_max_right _ _) h1 (norm_nonneg _) h2)) (norm_full_le r) (norm_nonneg _) (by positivity))

lemma Ag_split : ∀ (l : List (DSeg M)) {τ : ℝ}, τ ≤ len l → Ag (late l τ) * Ag (cut l τ) = Ag l
  | [], τ, _ => by simp [late, cut, Ag]
  | s :: r, τ, h => by
    rw [late, cut]
    split_ifs with h1
    · rw [Ag, Ag, ← Ag_split r h1]; ring
    · have h2 : 0 ≤ τ - len r := by linarith
      have h3 : 0 ≤ s.b.t - (τ - len r) := by rw [len] at h; linarith
      show max 1 ‖s.b.X‖ * Real.exp (2 * s.G * max (s.b.t - (τ - len r)) 0) * 1 *
        (max 1 ‖(1 : R)‖ * Real.exp (2 * s.G * max (τ - len r) 0) * Ag r) = _
      rw [max_eq_left h2, max_eq_left h3, norm_one, max_self, Ag]
      have : Real.exp (2 * s.G * s.b.t) = Real.exp (2 * s.G * (s.b.t - (τ - len r))) *
          Real.exp (2 * s.G * (τ - len r)) := by rw [← Real.exp_add]; ring_nf
      rw [this]; ring

lemma G_cut {v : ℝ} : ∀ (l : List (DSeg M)) (τ : ℝ), (∀ s ∈ l, s.G ≤ v) → ∀ s ∈ cut l τ, s.G ≤ v
  | [], τ, _, s, hs => by simp [cut] at hs
  | s' :: r, τ, h, s, hs => by
    rw [cut] at hs
    split_ifs at hs
    · exact G_cut r τ (fun s hs => h s (List.mem_cons_of_mem _ hs)) s hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact h s' List.mem_cons_self
      · exact h s (List.mem_cons_of_mem _ hs)

lemma norm_cplAt_le {v : ℝ} (hv : 0 ≤ v) : ∀ (l : List (DSeg M)) (τ : ℝ),
    (∀ s ∈ l, s.G ≤ v) → ‖cplAt l τ‖ ≤ v
  | [], τ, _ => by simpa [cplAt] using hv
  | s :: r, τ, h => by
    rw [cplAt]
    split_ifs
    · exact norm_cplAt_le hv r τ fun s hs => h s (List.mem_cons_of_mem _ hs)
    · exact (s.cpl_le _).trans (h s List.mem_cons_self)

/-- One integration improves the bound by `v len / (n + 1)`. -/
lemma norm_vol_le {F : List (DSeg M) → R} {v : ℝ} (hv : 0 ≤ v) {n : ℕ}
    (h : ∀ l, (∀ s ∈ l, s.G ≤ v) → ‖F l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial))
    (l : List (DSeg M)) (hl : ∀ s ∈ l, s.G ≤ v) :
    ‖vol F l‖ ≤ Ag l * (v ^ (n + 1) * len l ^ (n + 1) / (n + 1).factorial) := by
  have h0 := len_nonneg l
  have hb : ∀ τ ∈ Ioc 0 (len l), ‖volF F l τ‖ ≤
      Ag l * v ^ (n + 1) / n.factorial * τ ^ n := by
    intro τ hτ
    have h1 := h (cut l τ) (G_cut l τ hl)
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

lemma norm_dyson_le {v : ℝ} (hv : 0 ≤ v) : ∀ (n : ℕ) (l : List (DSeg M)),
    (∀ s ∈ l, s.G ≤ v) → ‖dyson M n l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial)
  | 0, l, _ => by simpa [dyson] using norm_bareB_le l
  | n + 1, l, hl => norm_vol_le hv (norm_dyson_le hv n) l hl

lemma norm_drest_le {v : ℝ} (hv : 0 ≤ v) : ∀ (n : ℕ) (l : List (DSeg M)),
    (∀ s ∈ l, s.G ≤ v) → ‖drest M n l‖ ≤ Ag l * (v ^ n * len l ^ n / n.factorial)
  | 0, l, _ => by simpa [drest] using norm_full_le l
  | n + 1, l, hl => norm_vol_le hv (norm_drest_le hv n) l hl

lemma exists_G_bound (l : List (DSeg M)) : ∃ v : ℝ, 0 ≤ v ∧ ∀ s ∈ l, s.G ≤ v := by
  refine ⟨(l.map fun s => s.G).sum, List.sum_nonneg (by
    intro x hx; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact G_nonneg s), fun s hs => ?_⟩
  exact List.single_le_sum (fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact G_nonneg s) _
    (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- **The Dyson series converges** to the driven evolution with modes. -/
theorem hasSum_dyson (l : List (DSeg M)) : HasSum (fun n => dyson M n l) (full l) := by
  obtain ⟨v, hv, hl⟩ := exists_G_bound l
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

end DSeg

end ImpurityComplexity.ModeWords
