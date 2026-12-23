import ImpurityComplexity.GroundEvolve
import ImpurityComplexity.DriveProp
import ImpurityComplexity.ThermalContour

/-!
# The auxiliary model for the ground state is close to the truncated dynamics

`kstate_ground`: the truncated state after the two steps of the model gives the correlator of the
state `orbK Φ σ (orbK Φ)ᴴ` of impurity and bath. `model_error`: the auxiliary modes and orthonormal
orbitals that differ a little from those of the model change it by little.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L M n₀ K : ℕ}

section general
variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Evolutions with nearby Hamiltonians. -/
lemma norm_stepE_sub_le {X Y : Matrix a a ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) {κ t : ℝ}
    (ht : 0 ≤ t) (h : ‖X - Y‖ ≤ κ) : ‖stepE X t - stepE Y t‖ ≤ κ * t := by
  have hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt (stepE X) ((-Complex.I) • (X * stepE X s)) (Set.Icc 0 t) s := by
    intro s _
    have e : stepE X = fun s : ℝ => exp (s • ((-Complex.I) • X)) := by
      funext s; rw [stepE]; congr 1; rw [← Complex.coe_smul, smul_smul]; congr 1; ring
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • X) s)
    rw [e]
    have hc : exp (s • ((-Complex.I) • X)) * ((-Complex.I) • X) =
        (-Complex.I) • (X * exp (s • ((-Complex.I) • X))) := by
      have : Commute (exp (s • ((-Complex.I) • X))) ((-Complex.I) • X) :=
        ((Commute.refl ((-Complex.I) • X)).smul_left s).exp_left
      rw [this.eq, smul_mul_assoc]
    rw [← hc]
    exact h1.hasDerivWithinAt
  have h0 : stepE X 0 = 1 := by simp [stepE]
  have := duhamel_step (H := fun _ => X) (V := stepE X) (t := t) (fun _ _ => hX) h0 hd le_rfl ht le_rfl hY
    (κ := κ) (fun _ _ => h)
  rwa [h0, Matrix.mul_one, sub_zero] at this

lemma expI_H (X : Matrix a a ℂ) (hX : X.IsHermitian) (t : ℝ) :
    (stepE X t)ᴴ = exp ((Complex.I * t) • X) := by
  rw [stepE, ← Matrix.exp_conjTranspose, conjTranspose_smul, hX.eq]; congr 2; simp

/-- Conjugation of a state by nearby evolutions, tested with a contraction. -/
lemma trace_conj_sub_le {X Y ρ Z : Matrix a a ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hρ : TrOne ρ)
    (hZ : ‖Z‖ ≤ 1) {κ t : ℝ} (ht : 0 ≤ t) (h : ‖X - Y‖ ≤ κ) :
    ‖(Z * (stepE X t * ρ * exp ((Complex.I * t) • X))).trace -
      (Z * (stepE Y t * ρ * exp ((Complex.I * t) • Y))).trace‖ ≤ 2 * (κ * t) := by
  have hκ : 0 ≤ κ * t := mul_nonneg ((norm_nonneg _).trans h) ht
  have h1 := norm_stepE_sub_le hX hY ht h
  have h1' : ‖exp ((Complex.I * t) • X) - exp ((Complex.I * t) • Y)‖ ≤ κ * t := by
    rw [← expI_H X hX, ← expI_H Y hY, ← conjTranspose_sub, l2_opNorm_conjTranspose]; exact h1
  have e : (Z * (stepE X t * ρ * exp ((Complex.I * t) • X))).trace -
      (Z * (stepE Y t * ρ * exp ((Complex.I * t) • Y))).trace =
      (((exp ((Complex.I * t) • X) - exp ((Complex.I * t) • Y)) * Z * stepE X t +
        exp ((Complex.I * t) • Y) * Z * (stepE X t - stepE Y t)) * ρ).trace := by
    have h2 : ∀ W V : Matrix a a ℂ, (Z * (W * ρ * V)).trace = (V * Z * W * ρ).trace := by
      intro W V
      rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [h2, h2, ← trace_sub]
    congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul]; abel
  have h3 : ‖(exp ((Complex.I * t) • X) - exp ((Complex.I * t) • Y)) * Z * stepE X t +
        exp ((Complex.I * t) • Y) * Z * (stepE X t - stepE Y t)‖ ≤ 2 * (κ * t) := by
    refine (norm_add_le _ _).trans ?_
    have p1 : ‖(exp ((Complex.I * t) • X) - exp ((Complex.I * t) • Y)) * Z * stepE X t‖ ≤ κ * t * 1 * 1 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1' hZ (norm_nonneg _) hκ))
        (norm_stepE hX t) (norm_nonneg _) (by positivity))
    have p2 : ‖exp ((Complex.I * t) • Y) * Z * (stepE X t - stepE Y t)‖ ≤ 1 * 1 * (κ * t) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (norm_expI hY t) hZ (norm_nonneg _)
        zero_le_one)) h1 (norm_nonneg _) (by norm_num))
    linarith
  rw [e]
  set V := (exp ((Complex.I * t) • X) - exp ((Complex.I * t) • Y)) * Z * stepE X t +
        exp ((Complex.I * t) • Y) * Z * (stepE X t - stepE Y t) with hV
  rcases hκ.eq_or_lt with h0 | h0
  · have : V = 0 := norm_le_zero_iff.mp (h3.trans_eq (by rw [← h0]; ring))
    rw [this]; simp [← h0]
  · have h4 := hρ (((2 * (κ * t) : ℝ) : ℂ)⁻¹ • V) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_one₀ (by positivity)).mpr h3)
    rw [Matrix.smul_mul, trace_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h4
    exact (inv_mul_le_one₀ (by positivity)).mp h4

/-- A submatrix is a compression. -/
lemma norm_sub_le {b : Type*} [Fintype b] [DecidableEq b] (X : Matrix a a ℂ) (g : b → a) (hg : g.Injective) :
    ‖X.submatrix g g‖ ≤ ‖X‖ := by
  let R : Matrix a b ℂ := (1 : Matrix a a ℂ).submatrix id g
  have hR : Rᴴ * R = 1 := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (g x) (fun z _ hz => by simp [R, conjTranspose_apply, Matrix.one_apply, hz]) (by simp)]
    simp [R, conjTranspose_apply, Matrix.one_apply, hg.eq_iff]
  have hn : ‖R‖ ≤ 1 := by
    have h1 : ‖R‖ * ‖R‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hR]
      exact norm_one_matrix_le
    nlinarith [norm_nonneg R]
  have e : X.submatrix g g = Rᴴ * X * R := by
    ext x y
    simp [R, Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  refine (l2_opNorm_mul _ _).trans ?_
  have h2 : ‖Rᴴ * X‖ ≤ ‖X‖ := (l2_opNorm_mul _ _).trans (by
    rw [l2_opNorm_conjTranspose]; exact mul_le_of_le_one_left (norm_nonneg _) hn)
  exact (mul_le_mul h2 hn (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le
end general

/-! ## The truncated state -/

variable {D : DiscreteModel m L} {E : ℝ} {h : IOp m} {t u : ℝ}

/-- The two steps of the model, latest first. -/
noncomputable def groundS (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u)
    (hh : HasPar (parity (Fin m)) h false) (ht : 0 ≤ t) (A B : IOp m) (o o' : Bool) :
    List (QStep (aP m M) (Nch m n₀)) :=
  [evolStep M n₀ h hh ht (part A o) o (part_par A o), swapStep U hu hU (part B o') o' (part_par B o')]

/-- The correlator of a state `R` of impurity and bath under the truncated dynamics. -/
noncomputable def keptCorr (D : DiscreteModel m L) (K : ℕ) (A B : IOp m) (t : ℝ)
    (R : Matrix (Kept m L K) (Kept m L K) ℂ) : ℂ :=
  (keep K (imp A) * (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) * R) *
    exp ((Complex.I * t) • keep K (HQ D)))).trace

/-- **The trace of the truncated state**, once the swap has produced the state `R`. -/
lemma kstate_ground (hD : D.Himp = h) (hh1 : h.IsHermitian) (hHQ : (HQ D).IsHermitian)
    (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ)
    (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hh : HasPar (parity (Fin m)) h false) (ht : 0 ≤ t)
    (A B : IOp m) (o o' : Bool) {ρ : Matrix (Few (Occ m M) L K) (Few (Occ m M) L K) ℂ}
    {R : Matrix (Kept m L K) (Kept m L K) ℂ}
    (hs : exp ((-(Complex.I * ((Real.pi / 2 * u : ℝ) : ℂ))) •
        few K (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')))) * ρ *
      exp ((Complex.I * ((Real.pi / 2 * u : ℝ) : ℂ)) •
        few K (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')))) =
      noAncK m M L K * R * (noAncK m M L K)ᴴ) :
    (kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U hu hU hh ht A B o o') ρ).trace =
      keptCorr D K (part A o) (part B o') t R := by
  have hr := (evol_noAnc (M := M) (n₀ := n₀) (E := E) hh hD ht (part_par A o)).few (K := K)
  have hH : (HS (fun p => |D.ε p|) (gamp D E n₀)
      (evolStep M n₀ h hh ht (part A o) o (part_par A o))).IsHermitian := by
    refine HS_herm _ _ ?_
    show (ext (Fin M) h)ᴴ = ext (Fin M) h
    rw [ext_H, hh1.eq]
  have hr' : (noAncK m M L K)ᴴ * few K (HS (fun p => |D.ε p|) (gamp D E n₀)
      (evolStep M n₀ h hh ht (part A o) o (part_par A o))) = keep K (HQ D) * (noAncK m M L K)ᴴ := by
    have h1 := congrArg conjTranspose hr
    rw [conjTranspose_mul, conjTranspose_mul] at h1
    have e1 : (few K (HS (fun p => |D.ε p|) (gamp D E n₀)
      (evolStep M n₀ h hh ht (part A o) o (part_par A o))))ᴴ = few K (HS (fun p => |D.ε p|) (gamp D E n₀)
      (evolStep M n₀ h hh ht (part A o) o (part_par A o))) := by
      rw [few, conjTranspose_submatrix, hH.eq]
    have e2 : (keep K (HQ D))ᴴ = keep K (HQ D) := by rw [keep, conjTranspose_submatrix, hHQ.eq]
    rwa [e1, e2] at h1
  generalize hX : HS (fun p => |D.ε p|) (gamp D E n₀)
    (evolStep M n₀ h hh ht (part A o) o (part_par A o)) = X at hr hr'
  have h1 := exp_intertwine (A := (-(Complex.I * t)) • few K X) (B := (-(Complex.I * t)) • keep K (HQ D))
      (J := noAncK m M L K) (by rw [Matrix.smul_mul, hr, Matrix.mul_smul])
  have h2 := exp_intertwine (A := (Complex.I * t) • keep K (HQ D)) (B := (Complex.I * t) • few K X)
      (J := (noAncK m M L K)ᴴ) (by rw [Matrix.smul_mul, ← hr', Matrix.mul_smul])
  have hA := (rides_imp (M := M) (L := L) (part A o)).few (K := K)
  have hB := (rides_imp (M := M) (L := L) (part B o')).few (K := K)
  have e : kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U hu hU hh ht A B o o') ρ =
      few K (ext (Fin L) (ext (Fin M) (part A o))) * (exp ((-(Complex.I * t)) • few K X) *
        (few K (ext (Fin L) (ext (Fin M) (part B o'))) * (noAncK m M L K * R * (noAncK m M L K)ᴴ)) *
        exp ((Complex.I * t) • few K X)) := by
    rw [← hs, ← hX]; rfl
  have e2 : few K (ext (Fin L) (ext (Fin M) (part A o))) * (exp ((-(Complex.I * t)) • few K X) *
        (few K (ext (Fin L) (ext (Fin M) (part B o'))) * (noAncK m M L K * R * (noAncK m M L K)ᴴ)) *
        exp ((Complex.I * t) • few K X)) = noAncK m M L K * (keep K (imp (part A o)) *
        (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp (part B o')) * R) *
          exp ((Complex.I * t) • keep K (HQ D)))) * (noAncK m M L K)ᴴ := by
    calc _ = few K (ext (Fin L) (ext (Fin M) (part A o))) * (exp ((-(Complex.I * t)) • few K X) *
        ((few K (ext (Fin L) (ext (Fin M) (part B o'))) * noAncK m M L K) * R)) *
        ((noAncK m M L K)ᴴ * exp ((Complex.I * t) • few K X)) := by simp only [Matrix.mul_assoc]
      _ = few K (ext (Fin L) (ext (Fin M) (part A o))) * ((exp ((-(Complex.I * t)) • few K X) *
        noAncK m M L K) * (keep K (imp (part B o')) * R)) *
        ((noAncK m M L K)ᴴ * exp ((Complex.I * t) • few K X)) := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = (few K (ext (Fin L) (ext (Fin M) (part A o))) * noAncK m M L K) *
        (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp (part B o')) * R)) *
        (exp ((Complex.I * t) • keep K (HQ D)) * (noAncK m M L K)ᴴ) := by
          rw [h1, h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA]; simp only [Matrix.mul_assoc]
  rw [e, e2, trace_mul_comm, ← Matrix.mul_assoc, noAncK_iso, Matrix.one_mul]; rfl

/-! ## States -/

/-- The inclusion of the states with fewer than `K` ancilla quanta. -/
def incM (m M K : ℕ) : Matrix (Occ m M) (Kept m M K) ℂ := fun a b => if a = b.1 then 1 else 0

lemma incM_mul {c : Type*} (Y : Matrix (Kept m M K) c ℂ) (a : Occ m M) (r : c) :
    (incM m M K * Y) a r = if h : a.2.card < K then Y ⟨a, h⟩ r else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h⟩ : Kept m M K)]
    · simp [incM]
    · intro b _ hb
      have : a ≠ b.1 := fun h' => hb (Subtype.ext h'.symm)
      simp [incM, this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : a ≠ b.1 := fun h' => h (h' ▸ b.2)
    simp [incM, this]

lemma fill_eq_incM (σ : Matrix (Kept m M K) (Kept m M K) ℂ) :
    fill K σ = incM m M K * σ * (incM m M K)ᴴ := by
  ext a b
  have h1 : (incM m M K * σ * (incM m M K)ᴴ) a b = star ((incM m M K * (incM m M K * σ)ᴴ) b a) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h1, incM_mul]
  by_cases hb : b.2.card < K
  · rw [dite_eq_left hb, conjTranspose_apply, star_star, incM_mul]
    by_cases ha : a.2.card < K <;> simp [fill, ha, hb]
  · rw [dite_eq_right hb, star_zero]; simp [fill, hb]

lemma incM_iso : (incM m M K)ᴴ * incM m M K = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a.1 (fun c _ hc => by simp [incM, hc]) (by simp)]
  simp [incM, Matrix.one_apply, Subtype.ext_iff]

lemma phase_iso : phase m M * (phase m M)ᴴ = 1 := by
  rw [phase, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  rw [Pi.star_apply, star_pow, ← mul_pow]; simp

/-- The initial state of the model is a density matrix. -/
lemma start_state {σ : Matrix (Kept m M K) (Kept m M K) ℂ} (hσ : σ.PosSemidef) (h1 : σ.trace = 1) :
    ((phase m M)ᴴ * fill K σ * phase m M).PosSemidef ∧ ((phase m M)ᴴ * fill K σ * phase m M).trace = 1 := by
  constructor
  · have h2 : (fill K σ).PosSemidef := by rw [fill_eq_incM]; exact hσ.mul_mul_conjTranspose_same _
    exact h2.conjTranspose_mul_mul_same _
  · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, phase_iso, Matrix.mul_one, fill_eq_incM,
      trace_mul_comm, ← Matrix.mul_assoc, incM_iso, Matrix.one_mul, h1]

/-- Truncation keeps a state with an empty bath. -/
lemma few_vac {i : Type*} [Fintype i] [DecidableEq i] (hK : 0 < K) {σ : Matrix i i ℂ} (hσ : σ.PosSemidef)
    (h1 : σ.trace = 1) : TrOne (few K (σ ⊗ₖ vacB L)) := by
  refine trOne_density ((hσ.kronecker (vacB_psd L)).submatrix _) ?_
  have h2 : ∀ x : St i L, (σ ⊗ₖ vacB L) x x = if x.2 = ∅ then σ x.1 x.1 else 0 := by
    rintro ⟨a, S⟩
    show σ a a * vacB L S S = _
    by_cases h : S = ∅
    · subst h; simp [vacB]
    · simp [vacB, h, eq_comm]
  have h3 : (few K (σ ⊗ₖ vacB L)).trace = (σ ⊗ₖ vacB L).trace := by
    rw [Matrix.trace, Matrix.trace]
    show ∑ x : Few i L K, (σ ⊗ₖ vacB L) x.1 x.1 = ∑ x, (σ ⊗ₖ vacB L) x x
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : St i L => x.2.card < K),
      Finset.sum_eq_zero (s := Finset.univ.filter fun x : St i L => ¬ x.2.card < K), add_zero,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    intro x hx
    rw [h2, ite_eq_right]
    intro h; exact (Finset.mem_filter.mp hx).2 (by rw [h]; simpa using hK)
  rw [h3, trace_kronecker, h1, trace_vacB, one_mul]

end ImpurityComplexity.Quench
