import ImpurityComplexity.ImpurityCommutator

/-!
# A concrete impurity model

The hypotheses collected in `ImpurityModel` can be satisfied: one impurity mode coupled to one bath
mode, as `4 × 4` matrices.
-/

namespace ImpurityComplexity

open scoped Matrix Matrix.Norms.L2Operator

/-- Integer matrices as complex matrices. -/
private noncomputable def φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) ℂ :=
  (Int.castRingHom ℂ).mapMatrix

private lemma star_φ (X : Matrix (Fin 4) (Fin 4) ℤ) : star (φ X) = φ Xᵀ := by
  ext i j; simp [φ, Matrix.star_eq_conjTranspose]

private def dz : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
private def cz : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]
private def Pz : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

private noncomputable def d₀ := φ dz
private noncomputable def c₀ := φ cz
private noncomputable def P₀ := φ Pz

private lemma P₀_sq : P₀ * P₀ = 1 := by
  rw [P₀, ← map_mul, show Pz * Pz = 1 by decide, map_one]

/-- Conjugation by the parity. -/
private noncomputable def par₀ : Matrix (Fin 4) (Fin 4) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun O := P₀ * O * P₀
  map_one' := by show P₀ * 1 * P₀ = 1; rw [mul_one, P₀_sq]
  map_mul' x y := by
    show P₀ * (x * y) * P₀ = P₀ * x * P₀ * (P₀ * y * P₀)
    calc P₀ * (x * y) * P₀ = P₀ * x * 1 * y * P₀ := by noncomm_ring
      _ = P₀ * x * (P₀ * P₀) * y * P₀ := by rw [P₀_sq]
      _ = _ := by noncomm_ring
  map_zero' := by simp
  map_add' x y := by noncomm_ring
  commutes' r := by
    show P₀ * algebraMap ℂ _ r * P₀ = algebraMap ℂ _ r
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, P₀_sq]

private lemma par₀_apply (O) : par₀ O = P₀ * O * P₀ := rfl

private lemma par₀_c : par₀ c₀ = -c₀ := by
  rw [par₀_apply, P₀, c₀, ← map_mul, ← map_mul, ← map_neg]; congr 1; decide

private lemma par₀_cs : par₀ (star c₀) = -star c₀ := by
  rw [par₀_apply, P₀, c₀, star_φ, ← map_mul, ← map_mul, ← map_neg]; congr 1; decide

private lemma par₀_par₀ (O) : par₀ (par₀ O) = O := by
  calc P₀ * (P₀ * O * P₀) * P₀ = (P₀ * P₀) * O * (P₀ * P₀) := by noncomm_ring
    _ = O := by rw [P₀_sq, one_mul, mul_one]

/-- Everything that graded-commutes with the bath mode. -/
private def imp₀ : Subalgebra ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {O | c₀ * O = par₀ O * c₀ ∧ star c₀ * O = par₀ O * star c₀}
  mul_mem' {x y} hx hy := by
    constructor
    · rw [map_mul, ← mul_assoc, hx.1, mul_assoc, hy.1, mul_assoc]
    · rw [map_mul, ← mul_assoc, hx.2, mul_assoc, hy.2, mul_assoc]
  add_mem' {x y} hx hy := by
    constructor
    · rw [map_add, mul_add, add_mul, hx.1, hy.1]
    · rw [map_add, mul_add, add_mul, hx.2, hy.2]
  algebraMap_mem' r := by
    constructor <;> rw [AlgHom.commutes, Algebra.commutes]

private lemma norm_le_one_of_sq {X : Matrix (Fin 4) (Fin 4) ℂ}
    (h : star X * X * (star X * X) = star X * X) : ‖X‖ ≤ 1 := by
  have h1 : ‖star X * X * (star X * X)‖ = ‖star X * X‖ * ‖star X * X‖ := by
    have : star (star X * X) = star X * X := by simp
    nth_rewrite 1 [← this]; exact CStarRing.norm_star_mul_self
  rw [h, CStarRing.norm_star_mul_self] at h1
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; exact zero_le_one
  · have h2 : 0 < ‖X‖ * ‖X‖ := by positivity
    have h3 : ‖X‖ * ‖X‖ = 1 := by nlinarith
    nlinarith

/-- The assumptions are consistent: one impurity mode coupled to one bath mode, in the
    Jordan–Wigner representation. -/
theorem exists_impurityModel :
    ∃ M : ImpurityModel (Matrix (Fin 4) (Fin 4) ℂ) ℂ Unit, M.hyb () = 1 ∧ M.Himp ≠ 0 := by
  have hP : ‖P₀‖ ≤ 1 := norm_le_one_of_sq (by
    simp only [P₀, star_φ, ← map_mul]; exact congrArg φ (by decide))
  have hcc : c₀ * c₀ = 0 := by
    rw [c₀, ← map_mul, ← map_zero φ]; exact congrArg φ (by decide)
  have hcs : star c₀ * c₀ + c₀ * star c₀ = 1 := by
    simp only [c₀, star_φ, ← map_mul, ← map_add]
    rw [← map_one φ]; exact congrArg φ (by decide)
  have hdo : par₀ d₀ = -d₀ := by
    rw [par₀_apply]; simp only [P₀, d₀, ← map_mul, ← map_neg]; exact congrArg φ (by decide)
  have hdso : par₀ (star d₀) = -star d₀ := by
    rw [par₀_apply]
    simp only [P₀, d₀, star_φ, ← map_mul, ← map_neg]; exact congrArg φ (by decide)
  have hd : d₀ ∈ imp₀ := by
    constructor <;> rw [hdo] <;> simp only [d₀, c₀, star_φ, ← map_mul, ← map_neg] <;>
      exact congrArg φ (by decide)
  have hds : star d₀ ∈ imp₀ := by
    constructor <;> rw [hdso] <;> simp only [d₀, c₀, star_φ, ← map_mul, ← map_neg] <;>
      exact congrArg φ (by decide)
  refine ⟨{
    a := LinearMap.toSpanSingleton ℂ _ c₀
    car := fun x y => by simp [hcc]
    car_star := fun x y => by
      simp only [LinearMap.toSpanSingleton_apply, star_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [mul_comm y, ← smul_add, hcs]; simp [mul_comm]
    imp := imp₀
    par := par₀
    par_mem := fun {O} h => by
      have h1 := congrArg par₀ h.1
      have h2 := congrArg par₀ h.2
      rw [map_mul, map_mul, par₀_c] at h1
      rw [map_mul, map_mul, par₀_cs] at h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    par_norm := fun O => by
      have h1 := norm_mul_le (P₀ * O) P₀
      have h2 := norm_mul_le P₀ O
      have h3 : ‖P₀‖ * ‖O‖ ≤ ‖O‖ := mul_le_of_le_one_left (norm_nonneg _) hP
      have h4 : ‖P₀ * O‖ * ‖P₀‖ ≤ ‖P₀ * O‖ := mul_le_of_le_one_right (norm_nonneg _) hP
      exact h1.trans (h4.trans (h2.trans h3))
    graded := fun x O h => by simp [h.1]
    graded_star := fun x O h => by simp [h.2]
    d := fun _ => d₀
    d_mem := fun _ => hd
    d_star_mem := fun _ => hds
    d_norm := fun _ => norm_le_one_of_sq (by
      simp only [d₀, star_φ, ← map_mul]; exact congrArg φ (by decide))
    d_odd := fun _ => hdo
    d_star_odd := fun _ => hdso
    Himp := star d₀ * d₀
    Himp_mem := imp₀.mul_mem hds hd
    Himp_even := by rw [map_mul, hdo, hdso, neg_mul_neg]
    hyb := fun _ => 1
    K := star c₀ * c₀
    h := LinearMap.id
    K_imp := fun O h => by
      rw [mul_assoc, h.1, ← mul_assoc]
      have := congrArg par₀ h.2
      rw [map_mul, map_mul, par₀_cs, par₀_par₀] at this
      have h' : star c₀ * par₀ O = O * star c₀ := by simpa using this
      rw [h', mul_assoc]
    K_a := fun x => by
      have : c₀ * (star c₀ * c₀) = c₀ := by
        calc c₀ * (star c₀ * c₀) = (star c₀ * c₀ + c₀ * star c₀) * c₀ - star c₀ * (c₀ * c₀) := by
              noncomm_ring
          _ = c₀ := by rw [hcs, hcc]; simp
      simp [mul_assoc, hcc, this]
    K_a_star := fun x => by
      have h0 : star c₀ * star c₀ = 0 := by rw [← star_mul, hcc, star_zero]
      have : star c₀ * c₀ * star c₀ = star c₀ := by
        calc star c₀ * c₀ * star c₀ = star c₀ * (star c₀ * c₀ + c₀ * star c₀)
              - (star c₀ * star c₀) * c₀ := by noncomm_ring
          _ = star c₀ := by rw [hcs, h0]; simp
      have h1 : star c₀ * (star c₀ * c₀) = 0 := by rw [← mul_assoc, h0, zero_mul]
      simp [this, h1] }, rfl, ?_⟩
  intro h
  have h1 : φ (dzᵀ * dz) = 0 := by rw [map_mul, ← star_φ]; exact h
  have h2 := congrFun (congrFun h1 2) 2
  simp [φ, show (dzᵀ * dz) 2 2 = 1 by decide] at h2

end ImpurityComplexity
