import ImpurityComplexity.ContinuousFockModes
import ImpurityComplexity.QuenchTruncate
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-!
# An impurity in a continuous bath

The bath has `n` modes at each energy of the band `Δ ≤ |x| ≤ E`; `Quantum n Δ E` is the space of
one quantum. The Hilbert space `Space m n Δ E` consists of the functions on the impurity states
with values in the Fock space of the bath, in which the filled negative levels are the vacuum.
`contHam h V` is the Hamiltonian `h + ∑ α, (d_α† B_α + B_α† d_α) + ∫ |x| b†b` for an impurity `h`
and coupling amplitudes `V`; `sqrtAmp Γ` are the amplitudes `√Γ(x)` of a bath with density `Γ`.
`contHam_semiBdd`: `contHam h V` is self-adjoint and bounded below.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open Matrix hiding ext
open MeasureTheory ComplexConjugate ContinuousLinearMap GappedHam ContFock Quench Exchange
open DiscreteModel
open scoped InnerProductSpace ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ## Operators on impurity and bath -/

section tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The operator `A ⊗ X` on functions of the impurity state with values in `F`. -/
noncomputable def kr (A : Matrix ι ι ℂ) (X : F →L[ℂ] F) :
    PiLp 2 (fun _ : ι => F) →L[ℂ] PiLp 2 (fun _ : ι => F) :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι => F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun S => ∑ S', A S S' • (X ∘L PiLp.proj 2 (fun _ : ι => F) S')

lemma kr_apply (A : Matrix ι ι ℂ) (X : F →L[ℂ] F) (ψ : PiLp 2 (fun _ : ι => F)) (S : ι) :
    kr A X ψ S = ∑ S', A S S' • X (ψ S') := by
  show (∑ S', A S S' • (X ∘L PiLp.proj 2 (fun _ : ι => F) S')) ψ = _
  rw [sum_apply]; rfl

lemma star_kr (A : Matrix ι ι ℂ) (X : F →L[ℂ] F) : star (kr A X) = kr Aᴴ (star X) := by
  rw [star_eq_adjoint, star_eq_adjoint]
  refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [kr_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    adjoint_inner_left, conjTranspose_apply, Complex.star_def, Complex.conj_conj]
  exact Finset.sum_comm

/-- The operator `1 ⊗ T` for an operator `T` with a domain. -/
noncomputable def onBathP (ι : Type*) [Fintype ι] (T : F →ₗ.[ℂ] F) :
    PiLp 2 (fun _ : ι => F) →ₗ.[ℂ] PiLp 2 (fun _ : ι => F) where
  domain :=
    { carrier := {ψ | ∀ S, ψ S ∈ T.domain}
      add_mem' := fun h1 h2 S => T.domain.add_mem (h1 S) (h2 S)
      zero_mem' := fun _ => T.domain.zero_mem
      smul_mem' := fun c _ h S => T.domain.smul_mem c (h S) }
  toFun :=
    { toFun := fun ψ => WithLp.toLp 2 fun S => T ⟨(ψ : PiLp 2 fun _ : ι => F) S, ψ.2 S⟩
      map_add' := fun ψ φ => by ext S; exact T.map_add ⟨_, ψ.2 S⟩ ⟨_, φ.2 S⟩
      map_smul' := fun c ψ => by ext S; exact T.map_smul c ⟨_, ψ.2 S⟩ }

lemma semiBdd_onBathP {T : F →ₗ.[ℂ] F} (h : SemiBdd T 0) : SemiBdd (onBathP ι T) 0 where
  symm := fun x y => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun S _ => h.symm ⟨_, x.2 S⟩ ⟨_, y.2 S⟩
  lower := fun x => by
    rw [neg_zero, zero_mul, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun S _ => by
      have h1 := h.lower ⟨_, x.2 S⟩
      rw [neg_zero, zero_mul] at h1
      exact h1
  surj := fun c hc y => by
    choose x hx using fun S => h.surj c hc (y S)
    exact ⟨⟨WithLp.toLp 2 fun S => (x S : F), fun S => (x S).2⟩, by ext S; exact hx S⟩

lemma star_add_hyb {A : F →L[ℂ] F} (hA : star A = A) {κ : Type*} (s : Finset κ)
    (X Y : κ → F →L[ℂ] F) :
    star (A + ∑ α ∈ s, (star (X α) * Y α + star (Y α) * X α)) =
      A + ∑ α ∈ s, (star (X α) * Y α + star (Y α) * X α) := by
  rw [star_add, hA, star_sum]
  refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  rw [star_add, star_mul, star_mul, star_star, star_star, add_comm]

end tensor

/-! ## The model -/

variable {m n : ℕ} {Δ E : ℝ}

/-- One quantum of the bath: a mode `β` and an energy `x` in the band `Δ ≤ |x| ≤ E`. -/
abbrev Quantum (n : ℕ) (Δ E : ℝ) := Fin n × {x : ℝ // Band Δ E x}

/-- The measure `∑ β, ∫ dx` over the band. -/
noncomputable def qMeas (n : ℕ) (Δ E : ℝ) : Measure (Quantum n Δ E) :=
  Measure.count.prod (Measure.comap Subtype.val volume)

lemma measurableSet_band : MeasurableSet {x : ℝ | Band Δ E x} := (isClosed_band Δ E).measurableSet

instance : IsFiniteMeasure (Measure.comap (Subtype.val : {x : ℝ // Band Δ E x} → ℝ) volume) :=
  ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => measurableSet_band.subtype_image hs) _ MeasurableSet.univ]
    refine (measure_mono (t := Set.Icc (-E) E) ?_).trans_lt measure_Icc_lt_top
    rintro x ⟨y, -, rfl⟩
    exact abs_le.mp y.2.2⟩

instance : IsFiniteMeasure (qMeas n Δ E) := by rw [qMeas]; infer_instance

/-- The space of the impurity with `m` spin-orbitals and the bath: functions of the impurity state
    with values in the fermionic Fock space over the quanta. -/
abbrev Space (m n : ℕ) (Δ E : ℝ) := PiLp 2 fun _ : Finset (Fin m) => FockSp (qMeas n Δ E)

/-- The energy `|x|` of a quantum: a particle with energy `x > 0` or a hole with energy `x < 0`. -/
def energy (q : Quantum n Δ E) : ℝ := |(q.2 : ℝ)|

lemma measurable_energy : Measurable (energy (n := n) (Δ := Δ) (E := E)) :=
  by
  have h : Measurable fun q : Quantum n Δ E => (q.2 : ℝ) :=
    measurable_subtypeVal.comp measurable_snd
  exact continuous_abs.measurable.comp h

lemma energy_le (q : Quantum n Δ E) : |energy q| ≤ E := by
  rw [energy, abs_abs]; exact q.2.2.2

/-- A square-integrable function as an element of `L²`, and `0` for all other functions. -/
noncomputable def toL2 {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ) : Lp ℂ 2 ν :=
  open Classical in if h : MemLp f 2 ν then h.toLp f else 0

/-- The amplitude with which `B_α` annihilates particles, conjugated. -/
noncomputable def partC (V : Fin m → Quantum n Δ E → ℂ) (α : Fin m) : Quantum n Δ E → ℂ :=
  fun q => if 0 < (q.2 : ℝ) then conj (V α q) else 0

/-- The amplitude with which `B_α` creates holes. -/
noncomputable def holeC (V : Fin m → Quantum n Δ E → ℂ) (α : Fin m) : Quantum n Δ E → ℂ :=
  fun q => if 0 < (q.2 : ℝ) then 0 else V α q

/-- `B_α = ∑ β, ∫ dx V_α(β, x) c_β(x)` on the bath, where `c_β(x)` annihilates a particle for
    `x > 0` and creates a hole for `x < 0`. -/
noncomputable def bathB (V : Fin m → Quantum n Δ E → ℂ) (α : Fin m) :
    FockSp (qMeas n Δ E) →L[ℂ] FockSp (qMeas n Δ E) :=
  annih (toL2 _ (partC V α)) + creat (toL2 _ (holeC V α))

/-- The hybridization `∑ α, (d_α† B_α + B_α† d_α)`. -/
noncomputable def contHyb (V : Fin m → Quantum n Δ E → ℂ) : Space m n Δ E →L[ℂ] Space m n Δ E :=
  ∑ α, (star (kr (jw α) 1) * kr (parity (Fin m)) (bathB V α) +
    star (kr (parity (Fin m)) (bathB V α)) * kr (jw α) 1)

/-- The energy of the bath, on its natural domain: a state with quanta of energies
    `x₁, …, xₖ` is multiplied by `|x₁| + ⋯ + |xₖ|`. -/
noncomputable def freeBath (m n : ℕ) (Δ E : ℝ) : Space m n Δ E →ₗ.[ℂ] Space m n Δ E :=
  onBathP _ (bathEnergy (qMeas n Δ E) energy measurable_energy E energy_le)

/-- **The Hamiltonian of an impurity in a continuous bath**: the impurity `h`, the hybridization
    with amplitudes `V`, and the energy of the bath, on the domain of the latter. -/
noncomputable def contHam (h : IOp m) (V : Fin m → Quantum n Δ E → ℂ) :
    Space m n Δ E →ₗ.[ℂ] Space m n Δ E :=
  ((kr h 1 + contHyb V : Space m n Δ E →L[ℂ] Space m n Δ E) :
    Space m n Δ E →ₗ[ℂ] Space m n Δ E) +ᵥ freeBath m n Δ E

/-- The amplitudes `V_α(β, x) = √Γ(x)_{αβ}` of a bath with density `Γ`. As everywhere in this
    library, `Γ` includes the factor `1/π` of the hybridization function. -/
noncomputable def sqrtAmp (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (α : Fin m) : Quantum m Δ E → ℂ :=
  open scoped MatrixOrder in fun q => CFC.sqrt (Γ (q.2 : ℝ)) α q.1

/-- **The gap of the continuous model.** The lowest point of the spectrum of the Hamiltonian of
    the impurity `h` in the continuous bath with density `Γ` is separated from the rest of the
    spectrum by at least `g`. -/
def HasContGap (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h : IOp m) (g : ℝ) : Prop :=
  HasSpecGap (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ)) g

lemma star_bounded {h : IOp m} (hh : h.IsHermitian) (V : Fin m → Quantum n Δ E → ℂ) :
    star (kr h 1 + contHyb V) = kr h 1 + contHyb V :=
  star_add_hyb (by rw [star_kr, hh.eq, star_one]) _ _ _

/-- **The Hamiltonian is self-adjoint and bounded below.** -/
theorem contHam_semiBdd {h : IOp m} (hh : h.IsHermitian) (V : Fin m → Quantum n Δ E → ℂ) :
    SemiBdd (contHam h V) ‖kr h 1 + contHyb V‖ :=
  (semiBdd_onBathP (semiBdd_bathEnergy _ _ fun _ => abs_nonneg _)).add_bdd (star_bounded hh V)

theorem contHam_isSelfAdjoint {h : IOp m} (hh : h.IsHermitian) (V : Fin m → Quantum n Δ E → ℂ) :
    IsSelfAdjoint (contHam h V) := (contHam_semiBdd hh V).isSelfAdjoint

/-! ## The amplitudes of a density -/

section density
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The amplitudes `V` are square integrable and reproduce the density `Γ` in the band. -/
structure IsAmp (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (V : Fin m → Quantum n Δ E → ℂ) : Prop where
  memLp : ∀ α, MemLp (V α) 2 (qMeas n Δ E)
  eq : ∀ (x : {x : ℝ // Band Δ E x}) (α α' : Fin m),
    ∑ β, V α (β, x) * conj (V α' (β, x)) = Γ (x : ℝ) α α'

/-- The integral over the band. -/
lemma integral_band {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → f x = 0) :
    ∫ x : {x : ℝ // Band Δ E x}, f x ∂Measure.comap Subtype.val volume = ∫ x, f x := by
  exact (integral_subtype_comap (measurableSet_band (Δ := Δ) (E := E)) f).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x hx)

/-- Square integrability for each mode. -/
lemma memLp_quantum {f : Quantum n Δ E → ℂ}
    (h : ∀ β, MemLp (fun x => f (β, x)) 2 (Measure.comap Subtype.val volume)) :
    MemLp f 2 (qMeas n Δ E) := memLp_count_prod h

lemma memLp_band {f : ℝ → ℂ} (h : MemLp f 2 volume) :
    MemLp (fun x : {x : ℝ // Band Δ E x} => f x) 2 (Measure.comap Subtype.val volume) := by
  have h1 : MeasurePreserving (Subtype.val : {x : ℝ // Band Δ E x} → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict {x : ℝ | Band Δ E x}) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal (measurableSet_band (Δ := Δ) (E := E)) _⟩
  exact (h.restrict _).comp_measurePreserving h1

/-- The entry of a matrix as a bounded linear map. -/
noncomputable def entryL (α α' : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  ⟨Matrix.entryLinearMap ℂ ℂ α α', continuous_id.matrix_elem α α'⟩

open scoped MatrixOrder in
/-- **The amplitudes `√Γ` belong to the density `Γ`.** -/
theorem isAmp_sqrt (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    IsAmp Γ (sqrtAmp (Δ := Δ) (E := E) Γ) := by
  have hself : ∀ x : ℝ, (CFC.sqrt (Γ x))ᴴ = CFC.sqrt (Γ x) := fun x =>
    (CFC.sqrt_nonneg (Γ x)).isSelfAdjoint
  have heq : ∀ x : ℝ, CFC.sqrt (Γ x) * (CFC.sqrt (Γ x))ᴴ = Γ x := fun x => by
    rw [hself]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (hp x))
  have hsum : ∀ (x : ℝ) (α α' : Fin m),
      ∑ β, CFC.sqrt (Γ x) α β * conj (CFC.sqrt (Γ x) α' β) = Γ x α α' := fun x α α' => by
    conv_rhs => rw [← heq x, Matrix.mul_apply]
    rfl
  refine ⟨fun α => memLp_quantum fun β => ?_, fun x α α' => hsum x α α'⟩
  have hm : AEStronglyMeasurable (fun x : ℝ => CFC.sqrt (Γ x) α β) volume := by
    borelize (Matrix (Fin m) (Fin m) ℂ)
    have h1 : AEStronglyMeasurable (fun x : ℝ => CFC.sqrt (Γ x)) volume :=
      (CFC.measurable_sqrt.comp_aemeasurable
        hi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact (continuous_id.matrix_elem α β).comp_aestronglyMeasurable h1
  refine memLp_band ((memLp_two_iff_integrable_sq_norm hm).mpr ?_)
  have hΓ : Integrable fun x : ℝ => Γ x α α :=
    (entryL (m := m) α α).integrable_comp hi
  refine hΓ.norm.mono' (hm.norm.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ((∑ β, ‖CFC.sqrt (Γ x) α β‖ ^ 2 : ℝ) : ℂ) = Γ x α α := by
    rw [← hsum x α α]; push_cast
    exact Finset.sum_congr rfl fun β _ => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← h1, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun β => ‖CFC.sqrt (Γ x) α β‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ β)

end density

end ImpurityComplexity.ContGap
