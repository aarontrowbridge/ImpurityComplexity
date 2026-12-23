import ImpurityComplexity.AuxDrivenExact

/-!
# The auxiliary model with a drive

`auxValD` is the value of the auxiliary model when `H_imp(s)` and `λ(s)` are continuous on each leg:
the ordered exponential `𝒯 exp ∫ G_R(s) ds` replaces `e^{t G_R}`. `hybTermD` is the hybridization
expansion with the drive: between the vertices the impurity evolves by its own ordered exponentials,
the vertices carry `λ` at their time, and the kernel is that of the undriven contour.
`aux_exact_driven`: the value is the sum of the expansion for the kernel of the modes, for arbitrary
complex frequencies and couplings. `aux_representation_driven` is the quotient, eq. `eq:algorithm`
with a drive. A list of legs gives a drive that is piecewise continuous.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate Set
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## Legs with continuous drives -/

/-- A leg whose Hamiltonian `h(s)` and couplings `λ(s)` are continuous for `0 ≤ s ≤ t`. -/
structure CLeg (m P : ℕ) extends FLeg m P where
  h_cont : ContinuousOn h (Icc 0 t)
  lam_cont : ContinuousOn lam (Icc 0 t)

/-- The leg with the drive frozen at the time `s`. -/
def FLeg.at (g : FLeg m P) (s : ℝ) : FStep m P where
  h := g.h s
  lam := g.lam s
  t := g.t
  A := g.A
  left := g.left
  o := g.o
  h_even := g.h_even s
  lam_le := g.lam_le s
  t_nonneg := g.t_nonneg
  A_par := g.A_par
  fold := g.fold

/-- A leg with a Lipschitz drive is continuous. -/
def CLeg.ofGood (g : FLeg m P) {ℓ : ℝ} (hg : g.toLeg.Good ℓ) : CLeg m P where
  toFLeg := g
  h_cont := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ℓ.toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [dist_eq_norm, Real.dist_eq]
    exact (hg.2.2 s hs s' hs').1.trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal ℓ) (abs_nonneg _))
  lam_cont := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ℓ.toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [Real.dist_eq]
    refine (dist_pi_le_iff (by positivity)).mpr fun α => ?_
    rw [dist_eq_norm]
    exact ((hg.2.2 s hs s' hs').2 α).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal ℓ) (abs_nonneg _))

/-- Constant steps are legs. -/
def CLeg.ofStep (s : FStep m P) : CLeg m P where
  toFLeg := s.leg
  h_cont := continuousOn_const
  lam_cont := continuousOn_const

/-! ## Continuity of the generators -/

lemma continuous_LF (P m : ℕ) :
    Continuous fun h : IOp m => LF P (sp (pp m)) true (lgen true h) := by
  refine continuous_matrix fun x y => ?_
  have h1 := (LinearMap.continuous_of_finiteDimensional (impPart P m (Fin 0) true)).matrix_elem
    (x, ∅) (y, ∅)
  refine h1.congr fun h => ?_
  show LF P (sp (pp m)) true (lgen true h) x y *
    (1 : Matrix (Finset (Fin 0)) (Finset (Fin 0)) ℂ) ∅ ∅ = _
  rw [Matrix.one_apply_eq, mul_one]

lemma continuous_clF (k : Fin (P + 1)) (q : Fin 4 × Fin m) :
    Continuous fun lam : Fin m → ℂ => clF lam true k q := by
  unfold clF cl
  refine continuous_const.mul (continuous_const.mul ?_)
  split_ifs
  · exact continuous_apply _
  · exact Complex.continuous_conj.comp (continuous_apply _)

section value
variable (G' : Fam J m) (β : ℝ)

lemma continuousOn_gen (g : CLeg m P) :
    ContinuousOn (fun s => auxGenF G' P β true (g.h s) (g.lam s)) (Icc 0 g.t) := by
  unfold auxGenF
  simp only [ext_smul]
  refine ((((LinearMap.continuous_of_finiteDimensional
    (impPart P m (Mode P J) true)).comp_continuousOn g.h_cont).add continuousOn_const).add
      (continuousOn_finsetSum _ fun c _ => ?_))
  exact (((continuous_clF (decF c).1 (dec (decF c).2)).comp_continuousOn g.lam_cont).smul
    continuousOn_const).mul continuousOn_const

/-! ## The value of the driven auxiliary model -/

/-- **Evolution along the driven contour**: on every leg the ordered exponential of the real-time
    generator `G_R(s)`, then the external operator; before that the preparation. -/
noncomputable def auxProdD (h₀ : IOp m) (l : List (FLeg m P)) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  l.foldr (fun g Y => ext _ (dr (sp (pp m)) g.o g.fold (eo g.A g.left g.o)) *
      ordExp (fun s => auxGenF G' P β true (g.h s) (g.lam s)) g.t * Y)
    (auxProdF G' β h₀ ([] : List (FStep m P)))

/-- The unnormalized value of the driven auxiliary model, vacuum to vacuum. -/
noncomputable def auxValD (h₀ : IOp m) (l : List (FLeg m P)) : ℂ :=
  fn (vac _ (rr (Finset (Fin m)) (P + 1))) (vac _ (gg (1 : IOp m) fun _ => 1)) (auxProdD G' β h₀ l)

/-- **The driven auxiliary correlator**, with the sign that restores contour order. The denominator
    has no legs, because real-time evolution conserves it (`auxValF_idle`). -/
noncomputable def auxCorrD (h₀ : IOp m) (l : List (FLeg m P)) : ℂ :=
  sgnF (l.map fun g => g.at 0) *
    (auxValD G' β h₀ l / auxValF G' β h₀ ([] : List (FStep m P)))

/-- For constant drives the value is that of the constant steps. -/
theorem auxValD_const (h₀ : IOp m) (l : List (FStep m P)) :
    auxValD G' β h₀ (l.map FStep.leg) = auxValF G' β h₀ l := by
  have e : auxProdD G' β h₀ (l.map FStep.leg) = auxProdF G' β h₀ l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have h1 := ordExp_const (auxGenF G' P β true s.h s.lam) s.t_nonneg
      show _ * ordExp (fun _ => auxGenF G' P β true s.h s.lam) s.t *
        auxProdD G' β h₀ (l.map FStep.leg) = _
      rw [h1, ih]; rfl
  rw [auxValD, e, auxValF]

end value

/-! ## The contour of the impurity -/

lemma exists_bound {E : Type*} [SeminormedAddCommGroup E] {A : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn A (Icc 0 t)) : ∃ G, ∀ u, ‖A (clamp t u)‖ ≤ G := by
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨G, fun u => hG _ (clamp_mem ht u)⟩

/-- The drive of the impurity on all folds. -/
noncomputable def evoI (g : CLeg m P) :
    Evo fun u => LF P (sp (pp m)) true (lgen true (g.h (clamp g.t u))) :=
  evoC g.t_nonneg ((continuous_LF P m).comp_continuousOn g.h_cont)

lemma cont_drive (g : CLeg m P) (k : Fin (P + 1)) (q : Fin 4 × Fin m) :
    Continuous fun u => clF (g.lam (clamp g.t u)) true k q :=
  (continuous_clF k q).comp (g.lam_cont.comp_continuous (continuous_clamp g.t)
    (clamp_mem g.t_nonneg))

/-- The generator without modes. -/
lemma gen_noModes (s : Seg (noModes m P)) (z : PEmpty.{1} → ℂ)
    (D : Fin s.C → Matrix (IF m P) (IF m P) ℂ) : free (noModes m P) z = 0 ∧
      ∑ c, D c * (ann (noModes m P) (s.α c) + cre (noModes m P) (s.β c)) = 0 := by
  constructor
  · exact Finset.sum_of_isEmpty _
  · refine Finset.sum_eq_zero fun c _ => ?_
    have h1 : ann (noModes m P) (s.α c) = 0 := Finset.sum_of_isEmpty _
    have h2 : cre (noModes m P) (s.β c) = 0 := Finset.sum_of_isEmpty _
    rw [h1, h2, add_zero, mul_zero]

/-- A leg of the contour of the impurity: the drive `-i[h(s), ·]` on all folds, and the couplings
    `λ(s) d†`, `λ̄(s) d` from the left and from the right on every fold. -/
noncomputable def segID (g : CLeg m P) : DSeg (noModes m P) where
  b := segI true (g.at 0)
  a := 0
  L u := LF P (sp (pp m)) true (lgen true (g.h (clamp g.t u)))
  D c u := clF (g.lam (clamp g.t u)) true (decF c).1 (dec (decF c).2) •
    dr (sp (pp m)) true (decF c).1
      (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)
  G := max 0 (exists_bound g.t_nonneg ((continuous_LF P m).comp_continuousOn g.h_cont)).choose
  e := evoI g
  g := (evoI g).congr fun u => by
    rw [(gen_noModes (segI true (g.at 0)) _ fun _ => 0).1,
      (gen_noModes (segI true (g.at 0)) (segI true (g.at 0)).z _).2, add_zero, add_zero]
  cD c := (cont_drive g _ _).smul continuous_const
  fL := fun _ k => k.elim
  Lfd := fun _ k => k.elim
  fD := fun _ _ k => k.elim
  Dfd := fun _ _ k => k.elim
  bare_le u := by
    rw [(gen_noModes (segI true (g.at 0)) _ fun _ => 0).1, add_zero]
    exact ((exists_bound g.t_nonneg
      ((continuous_LF P m).comp_continuousOn g.h_cont)).choose_spec u).trans (le_max_right _ _)
  cpl_le u := by
    rw [(gen_noModes (segI true (g.at 0)) (segI true (g.at 0)).z _).2, norm_zero]
    exact le_max_left _ _

/-- The driven contour of the impurity: the legs, latest first, after the preparation. -/
noncomputable def impContourD (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) {β : ℝ} (hβ : 0 ≤ β)
    (l : List (CLeg m P)) : List (DSeg (noModes m P)) :=
  l.map segID ++ [DSeg.ofSeg (segI false (prepF h₀ H hβ))]

/-- **The contour-ordered correlator of the driven impurity alone** with the couplings `D(x)`
    inserted at the vertices `x = (τ, c)`; between the vertices the impurity evolves by the ordered
    exponentials of its own generator. -/
noncomputable def impValD (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) {β : ℝ} (hβ : 0 ≤ β)
    (l : List (CLeg m P)) (vs : List (ℝ × ℕ)) : ℂ :=
  (noModes m P).φ (DSeg.sysW vs (impContourD h₀ H hβ l))

/-- The legs with the drive frozen at their beginning. Only their times and the parities of their
    operators enter the kernel. -/
def froz (l : List (CLeg m P)) : List (FStep m P) := l.map fun g => g.at 0

/-- **The term of order `n` of the hybridization expansion with a drive**, for the kernel `K`. -/
noncomputable def hybTermD (K : Fin m → Fin m → ℝ → ℝ → ℂ) (h₀ : IOp m)
    (H : pp m * h₀ = h₀ * pp m) {β : ℝ} (hβ : 0 ≤ β) (l : List (CLeg m P)) (n : ℕ) : ℂ :=
  oint ((P + 1) * (4 * m)) n (lenF β (froz l)) fun vs =>
    pairings (foldKer K β (froz l)) vs * impValD h₀ H hβ l vs

/-- **For constant drives the terms are those of `hybTerm`.** -/
theorem hybTermD_const (K : Fin m → Fin m → ℝ → ℝ → ℂ) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m)
    {β : ℝ} (hβ : 0 ≤ β) (l : List (FStep m P)) (n : ℕ) :
    hybTermD K h₀ H hβ (l.map CLeg.ofStep) n = hybTerm K h₀ H hβ l n := by
  have e1 : froz (l.map CLeg.ofStep) = l := by
    rw [froz, List.map_map]; exact List.map_id l
  have e2 : List.Forall₂ DSeg.IsConst (impContourD h₀ H hβ (l.map CLeg.ofStep))
      (impContour h₀ H hβ l) := by
    unfold impContourD impContour
    refine List.rel_append ?_ (.cons (DSeg.isConst_ofSeg _) .nil)
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun s _ => ⟨rfl, rfl, fun u v => ?_, fun c u => rfl⟩
    let X := LF P (sp (pp m)) true (lgen true s.h)
    have h1 : (evoI (CLeg.ofStep s)).p (0 + u) (0 + v) = (Evo.const X).p (0 + u) (0 + v) :=
      Evo.p_unique (A := fun _ => X) (evoI (CLeg.ofStep s)) (Evo.const X) _ _
    rw [Evo.const_p, add_sub_add_left_eq_sub] at h1
    exact h1
  unfold hybTermD hybTerm impValD impVal
  rw [e1]
  simp only [DSeg.isConst_sysW _ e2]

/-! ## The contour of the auxiliary model -/

section big
variable (D : DiscreteModel m L) (G' : Fam J m) (β : ℝ)

lemma gen_sS (re : Bool) (s : FStep m P) :
    gen (sS D G' β re s) = auxGenF G' P β re s.h s.lam := rfl

/-- The drive of the impurity in the auxiliary model. -/
noncomputable def LD (J : Type*) [Fintype J] [LinearOrder J] (g : CLeg m P) (s : ℝ) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ := impPart P m (Mode P J) true (g.h s)
/-- The driven couplings in the auxiliary model. -/
noncomputable def DD (J : Type*) [Fintype J] [LinearOrder J] (g : CLeg m P)
    (c : Fin ((P + 1) * (4 * m))) (s : ℝ) : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  clF (g.lam s) true (decF c).1 (dec (decF c).2) • cplOp P m (Mode P J) c

/-- The modes at a coupling. -/
noncomputable def thD (c : Fin ((P + 1) * (4 * m))) : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  ann (MS (setupF D β P) (Mode P J)) (ampX G' c) +
    cre (MS (setupF D β P) (Mode P J)) (ampY G' β true c)

lemma gen_split (g : CLeg m P) (s : ℝ) :
    LD J g s + free (MS (setupF D β P) (Mode P J)) (fz G' P true) +
      ∑ c, DD J g c s * thD D G' β c = auxGenF G' P β true (g.h s) (g.lam s) :=
  congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => congrArg₂ (· * ·) (ext_smul _ _).symm rfl)

lemma continuousOn_LD (g : CLeg m P) : ContinuousOn (LD J g) (Icc 0 g.t) :=
  (LinearMap.continuous_of_finiteDimensional
    (impPart P m (Mode P J) true)).comp_continuousOn g.h_cont

lemma continuousOn_DD (g : CLeg m P) (c : Fin ((P + 1) * (4 * m))) :
    ContinuousOn (DD J g c) (Icc 0 g.t) :=
  ((continuous_clF (decF c).1 (dec (decF c).2)).comp_continuousOn g.lam_cont).smul
    continuousOn_const

lemma exists_G (g : CLeg m P) : ∃ G,
    (∀ u, ‖LD J g (clamp g.t u) +
      free (MS (setupF D β P) (Mode P J)) (fz G' P true)‖ ≤ G) ∧
    ∀ u, ‖∑ c, DD J g c (clamp g.t u) * thD D G' β c‖ ≤ G := by
  obtain ⟨G₁, h₁⟩ := exists_bound g.t_nonneg ((continuousOn_LD (J := J) g).add
    (continuousOn_const (c := free (MS (setupF D β P) (Mode P J)) (fz G' P true))))
  obtain ⟨G₂, h₂⟩ := exists_bound g.t_nonneg (continuousOn_finsetSum Finset.univ fun c _ =>
    (continuousOn_DD (J := J) g c).mul (continuousOn_const (c := thD D G' β c)))
  exact ⟨max G₁ G₂, fun u => (h₁ u).trans (le_max_left _ _),
    fun u => (h₂ u).trans (le_max_right _ _)⟩

include G' in
lemma DD_modes (g : CLeg m P) (c : Fin ((P + 1) * (4 * m))) (s : ℝ) (k : Mode P J) :
    (MS (setupF D β P) (Mode P J)).f k * DD J g c s =
      -(DD J g c s * (MS (setupF D β P) (Mode P J)).f k) ∧
    DD J g c s * (MS (setupF D β P) (Mode P J)).fd k =
      -((MS (setupF D β P) (Mode P J)).fd k * DD J g c s) := by
  have e : DD J g c s = (sS D G' β true (g.at s)).D c := (ext_smul _ _).symm
  rw [e]
  exact ⟨(sS D G' β true (g.at s)).fD c k, (sS D G' β true (g.at s)).Dfd c k⟩

/-- A leg of the auxiliary model. -/
noncomputable def segD (g : CLeg m P) : DSeg (MS (setupF D β P) (Mode P J)) where
  b := sS D G' β true (g.at 0)
  a := 0
  L u := LD J g (clamp g.t u)
  D c u := DD J g c (clamp g.t u)
  G := (exists_G D G' β g).choose
  e := ((evoI g).map (extHom (Mode P J)) (LinearMap.continuous_of_finiteDimensional
    (extHom (Mode P J)).toLinearMap)).congr fun _ => rfl
  g := (evoC g.t_nonneg (continuousOn_gen G' β g)).congr fun _ => gen_split D G' β g _
  cD c := (continuousOn_DD g c).comp_continuous (continuous_clamp g.t) (clamp_mem g.t_nonneg)
  fL u := (sS D G' β true (g.at (clamp g.t u))).fL
  Lfd u := (sS D G' β true (g.at (clamp g.t u))).Lfd
  fD c _ k := (DD_modes D G' β g c _ k).1
  Dfd c _ k := (DD_modes D G' β g c _ k).2
  bare_le := (exists_G D G' β g).choose_spec.1
  cpl_le := (exists_G D G' β g).choose_spec.2

variable {β} (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)

/-- The driven contour of the auxiliary model. -/
noncomputable def contourD (l : List (CLeg m P)) :
    List (DSeg (MS (setupF D β P) (Mode P J))) :=
  l.map (segD D G' β) ++ [DSeg.ofSeg (sS D G' β false (prepF h₀ H hβ))]

lemma contourD_b (l : List (CLeg m P)) :
    (contourD D G' hβ H l).map DSeg.b = cS hβ H (sS D G' β) (froz l) := by
  induction l with
  | nil => rfl
  | cons g l ih => exact congrArg (List.cons _) ih

lemma extOf_contourD (l : List (CLeg m P)) : List.Forall₂ (DSeg.ExtOf (extHom _))
    (contourD D G' hβ H l) (impContourD h₀ H hβ l) := by
  unfold contourD impContourD
  refine List.rel_append ?_ (.cons ?_ .nil)
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun g _ => ⟨rfl, rfl, fun u v => ?_, fun c u => ?_⟩
    · exact Evo.map_p (evoI g) (extHom (Mode P J)) (LinearMap.continuous_of_finiteDimensional
        (extHom (Mode P J)).toLinearMap) _ _
    · show (if h : c < (P + 1) * (4 * m) then DD J g ⟨c, h⟩ (clamp g.t (0 + u)) else 0) =
        ext (Mode P J) (if h : c < (P + 1) * (4 * m) then (segID g).D ⟨c, h⟩ (0 + u) else 0)
      split_ifs
      · exact (ext_smul _ _).symm
      · exact ext_zero.symm
  · have h := extOf_step (P := P) D G' (β := β) false (prepF h₀ H hβ)
    refine ⟨h.2.1, h.2.2.1, fun u v => ?_, fun c u => h.2.2.2 c⟩
    show (Evo.const _).p _ _ = extHom _ ((Evo.const _).p _ _)
    rw [Evo.const_p, Evo.const_p, h.1]
    exact ((ext_exp _).trans (congrArg _ (ext_smul _ _))).symm

lemma pF_segD (g : CLeg m P) : DSeg.pF (segD D G' β g) 0 g.t =
    ordExp (fun s => auxGenF G' P β true (g.h s) (g.lam s)) g.t := by
  have h : DSeg.pF (segD D G' β g) 0 g.t = (evoC g.t_nonneg (continuousOn_gen G' β g)).p 0 g.t := by
    unfold DSeg.pF
    have ha : (segD D G' β g).a = 0 := rfl
    rw [ha, zero_add, zero_add]
    exact Evo.congr_p (evoC g.t_nonneg (continuousOn_gen G' β g))
      (fun _ => gen_split D G' β g _) 0 g.t
  rw [h, Evo.p_zero, evoC_V]

lemma pF_prep : DSeg.pF (DSeg.ofSeg (sS D G' β false (prepF (P := P) h₀ H hβ))) 0 β =
    exp ((β : ℂ) • auxGenF G' P β false h₀ fun _ => 1) := by
  have h := Evo.const_p (gen (sS D G' β false (prepF (P := P) h₀ H hβ))) (0 + 0) (0 + β)
  have e : (0 + β - (0 + 0) : ℝ) = β := by ring
  rw [e, gen_sS] at h
  exact h

lemma full_contourD (l : List (CLeg m P)) :
    DSeg.full (contourD D G' hβ H l) = auxProdD G' β h₀ (l.map CLeg.toFLeg) := by
  induction l with
  | nil =>
    refine (congrArg (fun Y => (sS D G' β false (prepF (P := P) h₀ H hβ)).X * Y * 1)
      (pF_prep D G' hβ H)).trans rfl
  | cons g l ih =>
    exact congrArg₂ (fun Y Y' => (sS D G' β true (g.at 0)).X * Y * Y') (pF_segD D G' g) ih

end big

/-! ## The representation -/

/-- **The driven auxiliary model represents its kernel exactly, in continuous time** (Proposition
    `prop:auxiliary` with a drive). Let the auxiliary modes have arbitrary complex frequencies and
    couplings `G'`, on any number of folds, and let the impurity Hamiltonian `h(s)` and the
    couplings `λ(s)` be continuous on each of the legs `l`. The value of the auxiliary model, with
    the ordered exponentials of its generator, is the sum of the hybridization expansion of the
    driven impurity for the kernel `K_{αα'}(s, u) = ∑_i a_{αi} b_{α'i} g_u(w_i) e^{-iw_i s}` of the
    modes in folded order. -/
theorem aux_exact_driven (G' : Fam J m) {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (l : List (CLeg m P)) :
    HasSum (hybTermD (G'.K β) h₀ H hβ l) (auxValD G' β h₀ (l.map CLeg.toFLeg)) := by
  let D : DiscreteModel m 0 := ⟨0, fun p => p.elim0, fun _ p => p.elim0⟩
  have hφ : Continuous (MS (setupF D β P) (Mode P J)).φ := continuous_fn _ _
  have hC : ∀ s ∈ contourD D G' hβ H l, s.b.C ≤ (P + 1) * (4 * m) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs; exact le_rfl
    · rw [List.mem_singleton.mp hs]; exact le_rfl
  have h1 := DSeg.modes_driven hφ (contourD D G' hβ H l) hC
  have h2 : (MS (setupF D β P) (Mode P J)).φ (DSeg.full (contourD D G' hβ H l)) =
      auxValD G' β h₀ (l.map CLeg.toFLeg) := by
    rw [full_contourD, auxValD]
    show fn (vac _ (rr (Occ m 0) (P + 1) ᵥ* JF D β P)) _ _ = _
    rw [rr_JF]; rfl
  have A := auxSeg_sS (P := P) (β := β) D G'
  have h4 : DSeg.len (contourD D G' hβ H l) = lenF β (froz l) := by
    refine (DSeg.len_map _).symm.trans ?_
    rw [contourD_b]
    exact len_cS hβ H A _
  have h3 : ∀ n, oint ((P + 1) * (4 * m)) n (DSeg.len (contourD D G' hβ H l)) (fun vs =>
      pairings (ker ((contourD D G' hβ H l).map DSeg.b)) vs *
        (MS (setupF D β P) (Mode P J)).φ (DSeg.sysW vs (contourD D G' hβ H l))) =
          hybTermD (G'.K β) h₀ H hβ l n := by
    intro n
    rw [h4, hybTermD, contourD_b]
    refine oint_congr _ n (hβ.trans (le_lenF _)) fun vs hvs => ?_
    have e1 : pairings (ker (cS hβ H (sS D G' β) (froz l))) vs =
        pairings (foldKer (G'.K β) β (froz l)) vs :=
      pairings_congr vs (hvs.pairwise.2.imp fun h => ker_eq hβ H A _ h.1 h.2.1 h.2.2)
    have e2 : (MS (setupF D β P) (Mode P J)).φ (DSeg.sysW vs (contourD D G' hβ H l)) =
        impValD h₀ H hβ l vs :=
      (congrArg _ (DSeg.extOf_sysW vs (extOf_contourD D G' hβ H l))).trans (phi_ext D _)
    exact congrArg₂ (· * ·) e1 e2
  exact (congrArg₂ (fun f a => HasSum f a) (funext h3) h2).mp h1

/-- **Equation `eq:algorithm` with a drive.** For nodes `z` and matrix weights `W`, all complex, the
    driven auxiliary correlator is the quotient of the hybridization expansions of the driven
    impurity with the legs `l` and without legs, for the kernel `K̃(s, u) = ∑_i g_u(z_i) e^{-iz_i s}
    W_i`. -/
theorem aux_representation_driven {M : ℕ} (z : Fin M → ℂ) (W : Fin M → Matrix (Fin m) (Fin m) ℂ)
    {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (l : List (CLeg m P)) :
    let K : Fin m → Fin m → ℝ → ℝ → ℂ := fun α α' s u =>
      (∑ i, (gu β u (z i) * Complex.exp (-Complex.I * z i * s)) • W i) α α'
    auxCorrD (nodeFam z W) β h₀ (l.map CLeg.toFLeg) =
      sgnF (froz l) * ((∑' n, hybTermD K h₀ H hβ l n) /
        ∑' n, hybTerm K h₀ H hβ ([] : List (FStep m P)) n) := by
  intro K
  have hK : (nodeFam z W).K β = K := by
    funext α α' s u; exact nodeFam_K z W β α α' s u
  have e : (l.map CLeg.toFLeg).map (fun g => g.at 0) = froz l := by rw [List.map_map]; rfl
  rw [auxCorrD, e, ← (aux_exact_driven (nodeFam z W) hβ H l).tsum_eq,
    ← (aux_exact (nodeFam z W) hβ H ([] : List (FStep m P))).tsum_eq, hK]

end ImpurityComplexity.Folds
