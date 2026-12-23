import ImpurityComplexity.ContinuousGapDiscrete
import Mathlib.MeasureTheory.Function.Floor

/-!
# Discrete baths as finite models of a continuous bath

The energies of the band are rounded to a grid of width `η` (`grid`). Finitely many orthonormal
eigenmodes of the rounded energy that contain the couplings form a discrete bath, `disc`. It is
close to the density `Γ` (`approx_disc`), and its Hamiltonian `HQ` is a finite model of
`contHam h V` (`exists_model`).
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open Matrix hiding ext
open MeasureTheory ComplexConjugate ContinuousLinearMap GappedHam ContFock Quench Exchange
open DiscreteModel
open scoped InnerProductSpace ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

/-! ## A grid in the band -/

section grid
variable {Δ E η : ℝ}

/-- The absolute value of the grid point of `x`. -/
noncomputable def gridAbs (Δ η x : ℝ) : ℝ := Δ + η * (⌊(|x| - Δ) / η⌋₊ : ℝ)

/-- The grid point of `x`, between `Δ` and `|x|` in absolute value and with the sign of `x`. -/
noncomputable def grid (Δ η x : ℝ) : ℝ := if 0 < x then gridAbs Δ η x else -gridAbs Δ η x

lemma gridAbs_mem (hη : 0 < η) {x : ℝ} (hx : Band Δ E x) :
    Δ ≤ gridAbs Δ η x ∧ gridAbs Δ η x ≤ |x| ∧ |x| ≤ gridAbs Δ η x + η := by
  have h1 : 0 ≤ (|x| - Δ) / η := div_nonneg (by linarith [hx.1]) hη.le
  have h2 := Nat.floor_le h1
  have h3 := (Nat.lt_floor_add_one ((|x| - Δ) / η)).le
  rw [le_div_iff₀ hη] at h2
  rw [div_le_iff₀ hη] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [gridAbs]; linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) ⌊(|x| - Δ) / η⌋₊)]
  · rw [gridAbs]; linarith
  · rw [gridAbs]; linarith

variable (hΔ : 0 < Δ) (hη : 0 < η)
include hΔ hη

lemma abs_grid {x : ℝ} (hx : Band Δ E x) : |grid Δ η x| = gridAbs Δ η x := by
  have h1 := gridAbs_mem hη hx
  rw [grid]; split_ifs
  · exact abs_of_nonneg (by linarith)
  · rw [abs_neg]; exact abs_of_nonneg (by linarith)

lemma band_grid {x : ℝ} (hx : Band Δ E x) : Band Δ E (grid Δ η x) := by
  have h1 := gridAbs_mem hη hx
  rw [Band, abs_grid hΔ hη hx]
  exact ⟨h1.1, h1.2.1.trans hx.2⟩

lemma grid_pos {x : ℝ} (hx : Band Δ E x) : 0 < grid Δ η x ↔ 0 < x := by
  have h1 := gridAbs_mem hη hx
  rw [grid]; split_ifs with h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun h2 => by linarith, fun h2 => absurd h2 h⟩

lemma abs_grid_sub {x : ℝ} (hx : Band Δ E x) : |(|x| - |grid Δ η x|)| ≤ η := by
  have h1 := gridAbs_mem hη hx
  rw [abs_grid hΔ hη hx, abs_le]
  constructor <;> linarith

lemma grid_sub {x : ℝ} (hx : Band Δ E x) : |grid Δ η x - x| ≤ η := by
  obtain ⟨h1, h2, h3⟩ := gridAbs_mem hη hx
  rw [grid, abs_le]
  split_ifs with h
  · rw [abs_of_pos h] at h2 h3
    constructor <;> linarith
  · rw [abs_of_nonpos (not_lt.mp h)] at h2 h3
    constructor <;> linarith

omit hΔ hη in
lemma measurable_grid : Measurable (grid Δ η) := by
  have h1 : Measurable (gridAbs Δ η) := by
    have h2 : Measurable fun x : ℝ => (|x| - Δ) / η := by fun_prop
    exact ((measurable_from_nat.comp (Nat.measurable_floor.comp h2)).const_mul η).const_add Δ
  exact Measurable.ite measurableSet_Ioi h1 h1.neg

lemma finite_grid : (Set.range fun x : {x : ℝ // Band Δ E x} => grid Δ η x).Finite := by
  refine (Set.finite_range fun q : Bool × Fin (⌊(E - Δ) / η⌋₊ + 1) =>
    if q.1 then Δ + η * ((q.2 : ℕ) : ℝ) else -(Δ + η * ((q.2 : ℕ) : ℝ))).subset ?_
  rintro _ ⟨x, rfl⟩
  have h1 : ⌊(|(x : ℝ)| - Δ) / η⌋₊ < ⌊(E - Δ) / η⌋₊ + 1 := Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [x.2.2]) hη.le))
  refine ⟨(decide (0 < (x : ℝ)), ⟨_, h1⟩), ?_⟩
  simp only [grid, gridAbs, decide_eq_true_eq]

end grid

lemma star_add_op {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (X Y : F →L[ℂ] F) : star (X + Y) = star X + star Y := star_add X Y

/-! ## States of impurity and modes -/

section lift
variable {m L : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The part of a state with the impurity state `S`. -/
noncomputable def row (φ : EuclideanSpace ℂ (Occ m L)) (S : Finset (Fin m)) :
    EuclideanSpace ℂ (Finset (Fin L)) := WithLp.toLp 2 fun T => φ (S, T)

lemma norm_sq_row (φ : EuclideanSpace ℂ (Occ m L)) : ‖φ‖ ^ 2 = ∑ S, ‖row φ S‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun S _ => by rw [EuclideanSpace.norm_sq_eq]; rfl

lemma row_kron (A : IOp m) (M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ)
    (φ : EuclideanSpace ℂ (Occ m L)) (S : Finset (Fin m)) :
    row (op (A ⊗ₖ M) φ) S = ∑ S', A S S' • op M (row φ S') := by
  ext T
  have e : (∑ S', A S S' • op M (row φ S')) T = ∑ S', A S S' * op M (row φ S') T := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
  rw [e]
  show op (A ⊗ₖ M) φ (S, T) = _
  rw [ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [ofLp_toEuclideanCLM, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T' _ => by rw [kroneckerMap_apply, mul_assoc]; rfl

/-- A map from the states of the modes, with the impurity as a spectator. -/
noncomputable def lift (J : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] F) :
    EuclideanSpace ℂ (Occ m L) →L[ℂ] PiLp 2 (fun _ : Finset (Fin m) => F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => WithLp.toLp 2 fun S => J (row φ S)
      map_add' := fun φ ψ => by ext S; exact map_add J (row φ S) (row ψ S)
      map_smul' := fun c φ => by ext S; exact map_smul J c (row φ S) }

lemma lift_apply (J : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] F) (φ : EuclideanSpace ℂ (Occ m L))
    (S : Finset (Fin m)) : lift J φ S = J (row φ S) := rfl

lemma norm_lift {J : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] F} (hJ : ∀ φ, ‖J φ‖ = ‖φ‖)
    (φ : EuclideanSpace ℂ (Occ m L)) : ‖lift J φ‖ = ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, norm_sq_row]
  exact Finset.sum_congr rfl fun S _ => by rw [lift_apply, hJ]

/-- `X` acts on the range of `J` as the matrix `M`. -/
def Acts {G ι : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fintype ι] [DecidableEq ι]
    (J : EuclideanSpace ℂ ι →L[ℂ] G) (X : G →L[ℂ] G) (M : Matrix ι ι ℂ) : Prop :=
  ∀ φ, X (J φ) = J (op M φ)

section acts
variable {G ι : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [Fintype ι] [DecidableEq ι]
  {J : EuclideanSpace ℂ ι →L[ℂ] G} {X Y : G →L[ℂ] G} {M N : Matrix ι ι ℂ}

lemma Acts.mul (hX : Acts J X M) (hY : Acts J Y N) : Acts J (X * Y) (M * N) := fun φ => by
  show X (Y (J φ)) = _
  rw [hY, hX, show op (M * N) = op M * op N from map_mul _ _ _]; rfl

lemma Acts.add (hX : Acts J X M) (hY : Acts J Y N) : Acts J (X + Y) (M + N) := fun φ => by
  show X (J φ) + Y (J φ) = _
  rw [hY, hX, show op (M + N) = op M + op N from map_add _ _ _, ← map_add]; rfl

lemma Acts.sum {κ : Type*} (s : Finset κ) {X : κ → G →L[ℂ] G} {M : κ → Matrix ι ι ℂ}
    (h : ∀ k ∈ s, Acts J (X k) (M k)) : Acts J (∑ k ∈ s, X k) (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro φ; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Acts.one : Acts J 1 1 := fun φ => by rw [op, map_one]; rfl

end acts

lemma Acts.kr {J : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] F} {X : F →L[ℂ] F}
    {M : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ} (h : Acts J X M) (A : IOp m) :
    Acts (lift J) (kr A X) (A ⊗ₖ M) := fun φ => by
  ext S
  rw [kr_apply, lift_apply, row_kron, map_sum]
  exact Finset.sum_congr rfl fun S' _ => by rw [map_smul, ← h, lift_apply]

end lift

/-! ## The discrete bath -/

variable {m n L : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}
  {V : Fin m → Quantum n Δ E → ℂ} {h : IOp m}

/-- The discrete bath of the modes `u` with energies `ε`, coupled with the amplitudes `V`. -/
noncomputable def disc (h : IOp m) (V : Fin m → Quantum n Δ E → ℂ) (ε : Fin L → ℝ)
    (u : Fin L → Lp ℂ 2 (qMeas n Δ E)) : DiscreteModel m L where
  Himp := h
  ε := ε
  V := fun α p => ⟪toL2 _ (partC V α), u p⟫_ℂ + ⟪u p, toL2 _ (holeC V α)⟫_ℂ

/-- The modes `u` are orthonormal eigenmodes of the rounded energy and contain the couplings. -/
structure IsDisc (Δ E η : ℝ) (V : Fin m → Quantum n Δ E → ℂ) (ε : Fin L → ℝ)
    (u : Fin L → Lp ℂ 2 (qMeas n Δ E)) : Prop where
  orth : Orthonormal ℂ u
  eig : ∀ᵐ q ∂qMeas n Δ E, ∀ p, u p q = 0 ∨ grid Δ η q.2 = ε p
  part : ∀ α, toL2 _ (partC V α) = ∑ p, ⟪u p, toL2 _ (partC V α)⟫_ℂ • u p
  hole : ∀ α, toL2 _ (holeC V α) = ∑ p, ⟪u p, toL2 _ (holeC V α)⟫_ℂ • u p

lemma measurableSet_pos : MeasurableSet {q : Quantum n Δ E | 0 < (q.2 : ℝ)} := by
  have h1 : Measurable fun q : Quantum n Δ E => (q.2 : ℝ) :=
    measurable_subtypeVal.comp measurable_snd
  exact measurableSet_lt measurable_const h1

lemma memLp_partC (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) (α : Fin m) :
    MemLp (partC V α) 2 (qMeas n Δ E) := by
  have hs : Measurable fun q : Quantum n Δ E => if 0 < (q.2 : ℝ) then (1 : ℂ) else 0 :=
    Measurable.ite measurableSet_pos measurable_const measurable_const
  convert memLp_mul hs (C := 1) (fun q => by split_ifs <;> simp) (hV α).star using 1
  funext q
  rw [partC]; split_ifs <;> simp

lemma memLp_holeC (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) (α : Fin m) :
    MemLp (holeC V α) 2 (qMeas n Δ E) := by
  have hs : Measurable fun q : Quantum n Δ E => if 0 < (q.2 : ℝ) then (0 : ℂ) else 1 :=
    Measurable.ite measurableSet_pos measurable_const measurable_const
  convert memLp_mul hs (C := 1) (fun q => by split_ifs <;> simp) (hV α) using 1
  funext q
  rw [holeC]; split_ifs <;> simp

lemma toL2_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 ν) :
    toL2 ν f = hf.toLp f := by rw [toL2, dite_eq_left hf]

section disc
variable {η : ℝ} {ε : Fin L → ℝ} {u : Fin L → Lp ℂ 2 (qMeas n Δ E)}
  (hΔ : 0 < Δ) (hη : 0 < η) (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) (hD : IsDisc Δ E η V ε u)
include hΔ hη hV hD

lemma inner_part_zero {p : Fin L} (hp : ¬ 0 < ε p) (α : Fin m) :
    ⟪u p, toL2 _ (partC V α)⟫_ℂ = 0 := by
  rw [toL2_eq (memLp_partC hV α), L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hD.eig, (memLp_partC hV α).coeFn_toLp] with q h1 h2
  rcases h1 p with h1 | h1
  · rw [h1, inner_zero_left]; rfl
  · have h3 : ¬ 0 < (q.2 : ℝ) := fun h4 => hp (h1 ▸ (grid_pos hΔ hη q.2.2).mpr h4)
    rw [h2, partC, ite_eq_right h3, inner_zero_right]; rfl

lemma inner_hole_zero {p : Fin L} (hp : 0 < ε p) (α : Fin m) :
    ⟪u p, toL2 _ (holeC V α)⟫_ℂ = 0 := by
  rw [toL2_eq (memLp_holeC hV α), L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hD.eig, (memLp_holeC hV α).coeFn_toLp] with q h1 h2
  rcases h1 p with h1 | h1
  · rw [h1, inner_zero_left]; rfl
  · have h3 : 0 < (q.2 : ℝ) := (grid_pos hΔ hη q.2.2).mp (h1 ▸ hp)
    rw [h2, holeC, ite_eq_left h3, inner_zero_right]; rfl

lemma part_zero' {p : Fin L} (hp : ¬ 0 < ε p) (α : Fin m) :
    ⟪toL2 _ (partC V α), u p⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_part_zero hΔ hη hV hD hp, map_zero]

/-- The coupling operators of the continuous bath act as those of the discrete bath. -/
lemma acts_bathB (α : Fin m) : Acts (modes u) (bathB V α) ((disc h V ε u).B₀ α) := by
  have e : (disc h V ε u).B₀ α = (∑ p, ⟪toL2 _ (partC V α), u p⟫_ℂ • jw p) +
      ∑ p, ⟪u p, toL2 _ (holeC V α)⟫_ℂ • (jw p)ᴴ := by
    rw [B₀, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    show (⟪toL2 _ (partC V α), u p⟫_ℂ + ⟪u p, toL2 _ (holeC V α)⟫_ℂ) •
      (if 0 < ε p then jw p else (jw p)ᴴ) = _
    by_cases hp : 0 < ε p
    · rw [ite_eq_left hp, inner_hole_zero hΔ hη hV hD hp, zero_smul, add_zero, add_zero]
    · rw [ite_eq_right hp, part_zero' hΔ hη hV hD hp, zero_smul, zero_add, zero_add]
  rw [e]
  exact Acts.add (annih_modes _) (creat_modes (hD.hole α))

lemma acts_star_bathB (α : Fin m) :
    Acts (modes u) (star (bathB V α)) ((disc h V ε u).B₀ α)ᴴ := by
  have e : ((disc h V ε u).B₀ α)ᴴ = (∑ p, ⟪u p, toL2 _ (partC V α)⟫_ℂ • (jw p)ᴴ) +
      ∑ p, ⟪toL2 _ (holeC V α), u p⟫_ℂ • jw p := by
    rw [B₀, conjTranspose_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    show ((⟪toL2 _ (partC V α), u p⟫_ℂ + ⟪u p, toL2 _ (holeC V α)⟫_ℂ) •
      (if 0 < ε p then jw p else (jw p)ᴴ))ᴴ = _
    rw [conjTranspose_smul, star_add, Complex.star_def, inner_conj_symm, inner_conj_symm]
    by_cases hp : 0 < ε p
    · rw [ite_eq_left hp, ← inner_conj_symm (toL2 _ (holeC V α)), inner_hole_zero hΔ hη hV hD hp,
        map_zero, zero_smul, add_zero, add_zero]
    · rw [ite_eq_right hp, inner_part_zero hΔ hη hV hD hp, zero_smul, zero_add, zero_add,
        conjTranspose_conjTranspose]
  have e2 : star (bathB V α) = creat (toL2 _ (partC V α)) + annih (toL2 _ (holeC V α)) :=
    (star_add_op _ _).trans (congrArg₂ (· + ·) (star_annih _) (star_creat _))
  rw [e, e2]
  exact Acts.add (creat_modes (hD.part α)) (annih_modes _)

lemma acts_contHyb : Acts (lift (modes u)) (contHyb V) (disc h V ε u).Hhyb := by
  refine Acts.sum _ fun α _ => ?_
  have h1 : Acts (lift (m := m) (modes u)) (star (kr (jw α) 1)) (d α)ᴴ := by
    rw [star_kr, star_one, d, imp, conjTranspose_kronecker, conjTranspose_one]
    exact Acts.one.kr _
  have h2 : Acts (lift (m := m) (modes u)) (kr (jw α) 1) (d α) := Acts.one.kr _
  have h3 : Acts (lift (m := m) (modes u)) (kr (parity (Fin m)) (bathB V α))
      ((disc h V ε u).B α) := by
    rw [B_eq]; exact (acts_bathB hΔ hη hV hD α).kr _
  have h4 : Acts (lift (m := m) (modes u)) (star (kr (parity (Fin m)) (bathB V α)))
      ((disc h V ε u).B α)ᴴ := by
    rw [B_eq, star_kr, conjTranspose_kronecker]
    exact (acts_star_bathB hΔ hη hV hD α).kr _
  exact (h1.mul h3).add (h4.mul h2)

end disc

/-! ## The discrete bath is close to `Γ` -/

lemma integrable_amp (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) (α α' : Fin m) :
    Integrable (fun q => V α q * conj (V α' q)) (qMeas n Δ E) :=
  (hV α).integrable_mul (hV α').star

/-- The strength of the couplings. -/
noncomputable def strength (V : Fin m → Quantum n Δ E → ℂ) : ℝ :=
  ∑ α, ∑ α', ∫ q, ‖V α q * conj (V α' q)‖ ∂qMeas n Δ E

lemma strength_nonneg : 0 ≤ strength V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

lemma le_strength (α α' : Fin m) :
    ∫ q, ‖V α q * conj (V α' q)‖ ∂qMeas n Δ E ≤ strength V := by
  have h1 : ∀ β β' : Fin m, 0 ≤ ∫ q, ‖V β q * conj (V β' q)‖ ∂qMeas n Δ E :=
    fun _ _ => integral_nonneg fun _ => norm_nonneg _
  refine le_trans ?_ (Finset.single_le_sum (f := fun β => ∑ β', ∫ q, ‖V β q * conj (V β' q)‖
    ∂qMeas n Δ E) (fun β _ => Finset.sum_nonneg fun β' _ => h1 β β') (Finset.mem_univ α))
  exact Finset.single_le_sum (f := fun β' => ∫ q, ‖V α q * conj (V β' q)‖ ∂qMeas n Δ E)
    (fun β' _ => h1 α β') (Finset.mem_univ α')

/-- Integrals of the density against test functions, over the quanta. -/
lemma integral_density (hV : IsAmp Γ V) (hi : Integrable fun x : ℝ => Γ x)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) {F : ℝ → ℂ} (hF : Test Δ E F) (α α' : Fin m)
    (hint : Integrable (fun q => V α q * conj (V α' q) * F (q.2 : ℝ)) (qMeas n Δ E)) :
    (∫ x : ℝ, F x • Γ x) α α' = ∫ q, V α q * conj (V α' q) * F (q.2 : ℝ) ∂qMeas n Δ E := by
  have h1 : (∫ x : ℝ, F x • Γ x) α α' = ∫ x : ℝ, F x * Γ x α α' :=
    ((entryL (m := m) α α').integral_comp_comm (integrable_test hi h0 hF)).symm
  rw [h1, ← integral_band fun x hx => by rw [h0 x hx, Matrix.zero_apply, mul_zero], qMeas]
  rw [qMeas] at hint
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show F x * Γ x α α' = ∫ β, V α (β, x) * conj (V α' (β, x)) * F x ∂Measure.count
  rw [integral_count, ← hV.eq x α α', Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => mul_comm _ _

section disc
variable {η : ℝ} {ε : Fin L → ℝ} {u : Fin L → Lp ℂ 2 (qMeas n Δ E)}
  (hΔ : 0 < Δ) (hη : 0 < η) (hD : IsDisc Δ E η V ε u)
include hΔ hη hD

omit hΔ hη hD in
lemma measurable_gridQ : Measurable fun q : Quantum n Δ E => grid Δ η q.2 := by
  have h1 : Measurable fun q : Quantum n Δ E => (q.2 : ℝ) :=
    measurable_subtypeVal.comp measurable_snd
  exact measurable_grid.comp h1

omit hD in
lemma finite_gridQ : (Set.range fun q : Quantum n Δ E => grid Δ η q.2).Finite := by
  refine (finite_grid (E := E) hΔ hη).subset ?_
  rintro _ ⟨q, rfl⟩; exact ⟨q.2, rfl⟩

omit hD in
lemma gridQ_le (q : Quantum n Δ E) : |grid Δ η q.2| ≤ E := (band_grid hΔ hη q.2.2).2

lemma band_eig (p : Fin L) : Band Δ E (ε p) := by
  by_contra hp
  refine hD.orth.ne_zero p ((Lp.eq_zero_iff_ae_eq_zero).mpr ?_)
  filter_upwards [hD.eig] with q hq
  exact (hq p).resolve_right fun h1 => hp (h1 ▸ band_grid hΔ hη q.2.2)

omit hD in
/-- The eigenvalue equation for a function of the rounded energy. -/
lemma mulOp_eig {G : ℝ → ℂ} (hG : Measurable fun q : Quantum n Δ E => G (grid Δ η q.2)) {B : ℝ}
    (hB : ∀ q : Quantum n Δ E, ‖G (grid Δ η q.2)‖ ≤ B)
    (hD : ∀ᵐ q ∂qMeas n Δ E, ∀ p, u p q = 0 ∨ grid Δ η q.2 = ε p) (p : Fin L) :
    mulOp _ hG B hB (u p) = G (ε p) • u p := by
  refine Lp.ext ?_
  filter_upwards [coe_mulOp hG hB (u p), Lp.coeFn_smul (G (ε p)) (u p), hD] with q h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]
  rcases h3 p with h3 | h3
  · rw [h3, mul_zero, mul_zero]
  · rw [h3]

/-- **The discrete bath is close to `Γ`.** -/
theorem approx_disc (hV : IsAmp Γ V) (hi : Integrable fun x : ℝ => Γ x)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) :
    Approx (disc h V ε u) Γ Δ E (η * strength V) := by
  refine ⟨band_eig hΔ hη hD, fun F hF α α' => ?_⟩
  have hG : Measurable fun q : Quantum n Δ E => F (grid Δ η q.2) :=
    measurable_comp_fin measurable_gridQ (finite_gridQ hΔ hη) F
  have hB : ∀ q : Quantum n Δ E, ‖F (grid Δ η q.2)‖ ≤ 1 := fun q =>
    hF.bound _ (band_grid hΔ hη q.2.2)
  have pars : ∀ f g : Lp ℂ 2 (qMeas n Δ E), g = ∑ p, ⟪u p, g⟫_ℂ • u p →
      ∑ p, ⟪f, u p⟫_ℂ * ⟪u p, g⟫_ℂ * F (ε p) = ⟪f, mulOp _ hG 1 hB g⟫_ℂ := fun f g hg => by
    conv_rhs => rw [hg, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, mulOp_eig hΔ hη hG hB hD.eig, inner_smul_right, inner_smul_right]; ring
  have hP := memLp_partC hV.memLp
  have hQ := memLp_holeC hV.memLp
  -- the sum over the levels
  have h1 : ∑ p, (disc h V ε u).V α p * conj ((disc h V ε u).V α' p) * F ((disc h V ε u).ε p) =
      ∫ q, V α q * conj (V α' q) * F (grid Δ η q.2) ∂qMeas n Δ E := by
    have h2 : ∀ p, (disc h V ε u).V α p * conj ((disc h V ε u).V α' p) *
        F ((disc h V ε u).ε p) =
        ⟪toL2 _ (partC V α), u p⟫_ℂ * ⟪u p, toL2 _ (partC V α')⟫_ℂ * F (ε p) +
          ⟪toL2 _ (holeC V α'), u p⟫_ℂ * ⟪u p, toL2 _ (holeC V α)⟫_ℂ * F (ε p) := fun p => by
      show (⟪toL2 _ (partC V α), u p⟫_ℂ + ⟪u p, toL2 _ (holeC V α)⟫_ℂ) *
        conj (⟪toL2 _ (partC V α'), u p⟫_ℂ + ⟪u p, toL2 _ (holeC V α')⟫_ℂ) * F (ε p) = _
      rw [map_add, inner_conj_symm, inner_conj_symm]
      by_cases hp : 0 < ε p
      · rw [← inner_conj_symm (toL2 _ (holeC V α')), inner_hole_zero hΔ hη hV.memLp hD hp,
          inner_hole_zero hΔ hη hV.memLp hD hp]
        simp
      · rw [part_zero' hΔ hη hV.memLp hD hp, inner_part_zero hΔ hη hV.memLp hD hp]
        ring
    rw [Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_add_distrib, pars _ _ (hD.part α'),
      pars _ _ (hD.hole α), toL2_eq (hP α), toL2_eq (hP α'), toL2_eq (hQ α), toL2_eq (hQ α'),
      mulOp_toLp, mulOp_toLp, inner_toLp, inner_toLp, ← integral_add]
    · refine integral_congr_ae (.of_forall fun q => ?_)
      simp only [partC, holeC]
      split_ifs <;> simp <;> ring
    · exact (hP α).star.integrable_mul (memLp_mul hG hB (hP α'))
    · exact (hQ α').star.integrable_mul (memLp_mul hG hB (hQ α))
  have hVi := integrable_amp hV.memLp α α'
  have hFm : Measurable fun q : Quantum n Δ E => F (q.2 : ℝ) := by
    have h2 : LipschitzWith 1 fun x : {x : ℝ // Band Δ E x} => F (x : ℝ) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
        simpa using hF.lip x y x.2 y.2
    exact h2.continuous.measurable.comp measurable_snd
  have hi1 : Integrable (fun q => V α q * conj (V α' q) * F (q.2 : ℝ)) (qMeas n Δ E) :=
    hVi.mul_bdd (c := 1) hFm.aestronglyMeasurable (.of_forall fun q => hF.bound _ q.2.2)
  have hi2 : Integrable (fun q => V α q * conj (V α' q) * F (grid Δ η q.2)) (qMeas n Δ E) :=
    hVi.mul_bdd (c := 1) hG.aestronglyMeasurable (.of_forall hB)
  rw [h1, integral_density hV hi h0 hF α α' hi1, ← integral_sub hi2 hi1]
  calc _ ≤ ∫ q, η * ‖V α q * conj (V α' q)‖ ∂qMeas n Δ E := by
        refine norm_integral_le_of_norm_le (hVi.norm.const_mul η) (.of_forall fun q => ?_)
        rw [← mul_sub, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hF.lip _ _ (band_grid hΔ hη q.2.2) q.2.2).trans
          (grid_sub hΔ hη q.2.2)) (norm_nonneg _)
    _ = η * ∫ q, ‖V α q * conj (V α' q)‖ ∂qMeas n Δ E := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_strength α α') hη.le

/-! ## The discrete Hamiltonian is a finite model -/

/-- The bounded part of the Hamiltonian. -/
noncomputable def bddPart (h : IOp m) (V : Fin m → Quantum n Δ E → ℂ) :
    Space m n Δ E →L[ℂ] Space m n Δ E := kr h 1 + contHyb V

omit hΔ hη hD in
lemma HQ_split (D : DiscreteModel m L) : op (HQ D) = op (imp D.Himp + D.Hhyb) + op D.Eb := by
  have e : HQ D = (imp D.Himp + D.Hhyb) + D.Eb := by
    rw [HQ, Ham_eq, Vr_add, add_sub_cancel_right]; abel
  rw [e]; exact map_add _ _ _

lemma acts_bddPart (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) :
    Acts (lift (modes u)) (bddPart h V) (imp h + (disc h V ε u).Hhyb) :=
  Acts.add (Acts.one.kr h) (acts_contHyb hΔ hη hV hD)

omit hΔ hη hD in
lemma row_Eb (D : DiscreteModel m L) (φ : EuclideanSpace ℂ (Occ m L)) (S : Finset (Fin m)) :
    row (op D.Eb φ) S = op (enM fun p => |D.ε p|) (row φ S) := by
  ext T
  show op D.Eb φ (S, T) = _
  rw [Eb, op_diag, enM, op_diag]; rfl

/-- The number of quanta is bounded by the energy. -/
lemma card_le_energy (φ : EuclideanSpace ℂ (Finset (Fin L))) :
    ‖op (cardM L) φ‖ ≤ Δ⁻¹ * ‖op (enM fun p => |ε p|) φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [cardM, enM, op_diag, op_diag, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => abs_nonneg _), inv_mul_eq_div,
    le_div_iff₀ hΔ, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun p _ => (band_eig hΔ hη hD p).1

theorem isModel_disc (hh : h.IsHermitian) (hV : ∀ α, MemLp (V α) 2 (qMeas n Δ E)) :
    IsModel (contHam h V) ‖bddPart h V‖ (η * Δ⁻¹ * (1 + ‖bddPart h V‖)) (op (HQ (disc h V ε u)))
      (lift (modes u)) := by
  set D := disc h V ε u with hDdef
  set W := bddPart h V with hW
  set J : EuclideanSpace ℂ (Occ m L) →L[ℂ] Space m n Δ E := lift (modes u) with hJdef
  have hJ : ∀ φ, ‖J φ‖ = ‖φ‖ := norm_lift (norm_modes hD.orth)
  have hact : ∀ φ, W (J φ) = J (op (imp h + D.Hhyb) φ) := acts_bddPart hΔ hη hD hV
  have hWn : ∀ φ, ‖op (imp h + D.Hhyb) φ‖ ≤ ‖W‖ * ‖φ‖ := fun φ => by
    rw [← hJ, ← hact, ← hJ φ]; exact W.le_opNorm _
  have hsplit : ∀ φ, op (HQ D) φ = op (imp h + D.Hhyb) φ + op D.Eb φ := fun φ => by
    rw [HQ_split]; rfl
  have hherm : (HQ D).IsHermitian := by
    have h1 : D.Eb.IsHermitian := by
      rw [IsHermitian, Eb, diagonal_conjTranspose]; congr 1
    have h2 : (imp h + D.Hhyb).IsHermitian := by
      refine IsHermitian.add ?_ ?_
      · rw [IsHermitian, imp, conjTranspose_kronecker, conjTranspose_one, hh.eq]
      · rw [← Vr_add, IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    have e : HQ D = (imp h + D.Hhyb) + D.Eb := by
      rw [HQ, Ham_eq, Vr_add, add_sub_cancel_right]
      show imp h + D.Eb + D.Hhyb = _
      abel
    rw [e]; exact h2.add h1
  -- the energy of the bath
  have hE := fun (φ : EuclideanSpace ℂ (Occ m L)) (S : Finset (Fin m)) =>
    energy_modes (u := u) (μ := qMeas n Δ E) (e := fun p => |ε p|) measurable_energy energy_le
      (w' := fun q => |grid Δ η q.2|) (continuous_abs.measurable.comp measurable_gridQ) (fun q => by
        rw [abs_abs]; exact gridQ_le hΔ hη q) (fun q => abs_grid_sub hΔ hη q.2.2) hη.le
      (fun p => mulOp_eig hΔ hη (G := fun x => ((|x| : ℝ) : ℂ)) _ _ hD.eig p) (row φ S)
  have hmem : ∀ φ, J φ ∈ (contHam h V).domain := fun φ S => (hE φ S).1
  refine ⟨by rw [op_star, hherm.eq], fun φ => ?_, hJ, hmem, fun φ => ?_⟩
  · rw [hsplit, inner_add_right, Complex.add_re]
    have h1 : 0 ≤ (⟪φ, op D.Eb φ⟫_ℂ).re := by
      rw [Eb, form_diag]
      exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
    have h2 := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) φ (op (imp h + D.Hhyb) φ))
    have h3 := (abs_le.mp h2).1
    have h4 : ‖φ‖ * ‖op (imp h + D.Hhyb) φ‖ ≤ ‖W‖ * ‖φ‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (hWn φ) (norm_nonneg φ)]
    linarith
  · have h1 : contHam h V ⟨J φ, hmem φ⟩ = W (J φ) + freeBath m n Δ E ⟨J φ, hmem φ⟩ := rfl
    rw [h1, hact, hsplit, map_add, add_sub_add_left_eq_sub]
    have h2 : ‖freeBath m n Δ E ⟨J φ, hmem φ⟩ - J (op D.Eb φ)‖ ≤ η * Δ⁻¹ * ‖op D.Eb φ‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, norm_sq_row (op D.Eb φ), PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      obtain ⟨h3, h4⟩ := hE φ S
      rw [norm_modes hD.orth] at h4
      have h5 : J (op D.Eb φ) S = modes u (op (enM fun p => |ε p|) (row φ S)) := by
        rw [hJdef, lift_apply, row_Eb]; rfl
      rw [PiLp.sub_apply, h5, row_Eb]
      refine h4.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (card_le_energy hΔ hη hD _) hη.le
    refine h2.trans ?_
    rw [mul_assoc (η * Δ⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : op D.Eb φ = op (HQ D) φ - op (imp h + D.Hhyb) φ := by rw [hsplit]; abel
    rw [← hsplit, h3]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [hWn φ, norm_nonneg φ, norm_nonneg (op (HQ D) φ), norm_nonneg W]

end disc

/-- **A continuous bath contains discrete baths.** For every precision `κ > 0` and finitely many
    states `χ i` there are a discrete bath within `κ` of `Γ` and an isometry `J` for which the
    Hamiltonian of the discrete bath is a finite model of `contHam h V` with precision `κ`, and the
    range of `J` comes within `κ` of every `χ i`. -/
theorem exists_model (hΔ : 0 < Δ) (hh : h.IsHermitian) (hV : IsAmp Γ V)
    (hi : Integrable fun x : ℝ => Γ x) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) {κ : ℝ} (hκ : 0 < κ)
    {ι : Type*} [Fintype ι] (χ : ι → Space m n Δ E) :
    ∃ (L : ℕ) (D : DiscreteModel m L) (J : EuclideanSpace ℂ (Occ m L) →L[ℂ] Space m n Δ E),
      D.Himp = h ∧ Approx D Γ Δ E κ ∧
      IsModel (contHam h V) ‖kr h 1 + contHyb V‖ κ (op (HQ D)) J ∧ ∀ i, ∃ φ, ‖J φ - χ i‖ ≤ κ := by
  classical
  -- the width of the grid
  obtain ⟨η, hη, h1, h2⟩ : ∃ η > 0, η * strength V ≤ κ ∧ η * Δ⁻¹ * (1 + ‖bddPart h V‖) ≤ κ := by
    have hs := strength_nonneg (V := V)
    refine ⟨min (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖))), by positivity, ?_, ?_⟩
    · have h3 := min_le_left (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖)))
      rw [le_div_iff₀ (by positivity)] at h3
      refine le_trans ?_ h3
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h3 := min_le_right (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖)))
      rw [le_div_iff₀ (by positivity)] at h3
      rw [mul_assoc]; exact h3
  -- the states that the modes contain
  set N : ℝ := (Fintype.card (Finset (Fin m)) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hreach : ∀ x : Finset (Fin m) × ι, ∃ s, Reaches s (κ / N) (χ x.2 x.1) := fun x =>
    (reach_eq_top (μ := qMeas n Δ E) ▸ Submodule.mem_top : χ x.2 x.1 ∈ reach _) _ (by positivity)
  choose s hs using hreach
  let t : Finset (Lp ℂ 2 (qMeas n Δ E)) := (Finset.univ.biUnion s) ∪
    (Finset.univ.image fun α => toL2 _ (partC V α)) ∪ Finset.univ.image fun α => toL2 _ (holeC V α)
  obtain ⟨L, ε, u, hu, heig, hspan⟩ := exists_modes (μ := qMeas n Δ E)
    (measurable_gridQ (n := n) (Δ := Δ) (E := E) (η := η)) (gridQ_le hΔ hη) (finite_gridQ hΔ hη)
    fun g : t => (g : Lp ℂ 2 (qMeas n Δ E))
  have ht : Contains u t := fun g hg => hspan ⟨g, hg⟩
  have hD : IsDisc Δ E η V ε u := by
    refine ⟨hu, ae_all_iff.mpr fun p => eigen_ae _ _ (heig p), fun α => ht _ ?_, fun α => ht _ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ α)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  refine ⟨L, disc h V ε u, lift (modes u), rfl, (approx_disc hΔ hη hD hV hi h0).mono h1, ?_, ?_⟩
  · have h3 := isModel_disc hΔ hη hD hh hV.memLp
    exact ⟨h3.sa, h3.lower, h3.iso, h3.mem, fun φ => (h3.close φ).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))⟩
  · intro i
    have h3 : ∀ S, ∃ φ, ‖modes u φ - χ i S‖ ≤ κ / N := fun S =>
      (hs (S, i)).mono (t := t) (fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(S, i), Finset.mem_univ _, hg⟩))) L u ht
    choose φ hφ using h3
    refine ⟨WithLp.toLp 2 fun x => φ x.1 x.2, ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) hκ.le).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc _ ≤ ∑ _S : Finset (Fin m), (κ / N) ^ 2 := Finset.sum_le_sum fun S _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hφ S) 2
      _ = κ ^ 2 / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; field_simp
      _ ≤ κ ^ 2 := div_le_self (by positivity) hN1

end ImpurityComplexity.ContGap
