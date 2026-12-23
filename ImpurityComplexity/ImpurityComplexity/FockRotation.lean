import ImpurityComplexity.QuenchSetup
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Rotations of the modes

A unitary `U` that mixes the modes is implemented on the Fock space: there is a unitary `𝒰` with
`𝒰 b_p 𝒰† = ∑ q, U p q b_q` that preserves the number of particles and fixes the vacuum. With
`U = exp (i h)` one takes `𝒰 = exp (-i ∑ h p q b_p† b_q)`. An orthonormal family in `ℂ^L` is part of
a unitary, so the corresponding combinations of the modes become modes themselves.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix NormedSpace Exchange
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

variable {L : ℕ}

/-- Operators on the Fock space of `L` modes. -/
abbrev Fock (L : ℕ) := Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ

/-- Every unitary matrix is `exp (i h)` with a Hermitian `h`. -/
lemma exists_log {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) :
    ∃ h : Matrix n n ℂ, h.IsHermitian ∧ exp (Complex.I • h) = U := by
  have hn : IsStarNormal U := ⟨by
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU]⟩
  have hc : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ U) := fun g =>
    (Matrix.finite_spectrum U).continuousOn g
  have hs : IsSelfAdjoint (cfc (fun z : ℂ => (z.arg : ℂ)) U) := by
    rw [isSelfAdjoint_iff, ← cfc_star]; simp
  refine ⟨cfc (fun z : ℂ => (z.arg : ℂ)) U, hs, ?_⟩
  rw [← cfc_smul Complex.I (fun z : ℂ => (z.arg : ℂ)) U (hc _),
    ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (cfc_predicate _ _),
    ← cfc_comp' (hg := NormedSpace.exp_continuous.continuousOn) (hf := hc _)]
  conv_rhs => rw [← cfc_id' ℂ U]
  refine cfc_congr fun z hz => ?_
  have h1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hU hz
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [h1, Complex.ofReal_one, one_mul, mul_comm] at h2
  simpa [← Complex.exp_eq_exp_ℂ] using h2

/-- The quadratic Hamiltonian `∑ h p q b_p† b_q`. -/
def quad (h : Matrix (Fin L) (Fin L) ℂ) : Fock L := ∑ p, ∑ q, h p q • ((jw p)ᴴ * jw q)

lemma quad_herm {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) : (quad h)ᴴ = quad h := by
  simp only [quad, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hh.apply]

/-- `[∑ h b† b, b_r] = - ∑ h r q b_q`. -/
lemma quad_jw (h : Matrix (Fin L) (Fin L) ℂ) (r : Fin L) :
    quad h * jw r = jw r * quad h - ∑ q, h r q • jw q := by
  have key : ∀ p q, (jw p)ᴴ * jw q * jw r = jw r * ((jw p)ᴴ * jw q) - if p = r then jw q else 0 := by
    intro p q
    have h1 := eq_sub_of_add_eq' (jw_car p r)
    rw [← mul_assoc, h1, sub_mul, mul_assoc, mul_assoc, jw_anticomm r q]
    split_ifs <;> simp
  simp only [quad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, key, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Finset.sum_ite_eq']

lemma jw_card (g : ℕ → ℂ) (p : Fin L) :
    jw p * diagonal (fun S => g S.card) = diagonal (fun S => g (S.card + 1)) * jw p := by
  ext S T
  rw [mul_diagonal, diagonal_mul, jw]
  split_ifs with h
  · rw [h.2, Finset.card_insert_of_notMem h.1, mul_comm]
  · simp

lemma jwH_card (g : ℕ → ℂ) (p : Fin L) :
    (jw p)ᴴ * diagonal (fun S => g (S.card + 1)) = diagonal (fun S => g S.card) * (jw p)ᴴ := by
  have := congrArg conjTranspose (jw_card (fun k => star (g k)) p)
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, diagonal_conjTranspose] at this
  simpa [Function.comp_def, Pi.star_def] using this.symm

/-- The quadratic Hamiltonian conserves the number of particles. -/
lemma quad_card (h : Matrix (Fin L) (Fin L) ℂ) (g : ℕ → ℂ) :
    Commute (quad h) (diagonal fun S => g S.card) := by
  show _ * _ = _ * _
  simp only [quad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_assoc, jw_card, ← mul_assoc, jwH_card, mul_assoc]

lemma quad_vacB (h : Matrix (Fin L) (Fin L) ℂ) : quad h * Quench.vacB L = 0 := by
  simp [quad, Finset.sum_mul, mul_assoc, Quench.jw_vacB]

lemma one_kron_exp {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Y : Matrix b b ℂ) :
    (1 : Matrix a a ℂ) ⊗ₖ exp Y = exp ((1 : Matrix a a ℂ) ⊗ₖ Y) := by
  let φ : Matrix b b ℂ →ₐ[ℂ] Matrix (a × b) (a × b) ℂ :=
    { toFun := fun Y => (1 : Matrix a a ℂ) ⊗ₖ Y
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := kronecker_add _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul,
          one_kronecker_one] }
  have h : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact map_exp_of_mem_ball (𝕂 := ℂ) φ h Y (by simp [expSeries_radius_eq_top])

/-- The annihilators as one matrix. -/
def jwCol (L : ℕ) : Matrix (Fin L × Finset (Fin L)) (Finset (Fin L)) ℂ := fun x T => jw x.1 x.2 T

lemma one_kron_jwCol (Y : Fock L) (p : Fin L) (S T : Finset (Fin L)) :
    ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ Y * jwCol L) (p, S) T = (Y * jw p) S T := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p (fun q _ hq => by
    simp [hq.symm]) (by simp), Matrix.mul_apply]
  simp [jwCol]

lemma kron_one_jwCol (X : Matrix (Fin L) (Fin L) ℂ) (p : Fin L) (S T : Finset (Fin L)) :
    (X ⊗ₖ (1 : Fock L) * jwCol L) (p, S) T = (∑ q, X p q • jw q) S T := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single S (fun R _ hR => by simp [hR.symm]) (by simp)]
  simp [jwCol]

/-- The exponential of a quadratic Hamiltonian rotates the modes. -/
lemma exp_quad_jw (h : Matrix (Fin L) (Fin L) ℂ) (z : ℂ) (p : Fin L) :
    exp (-(z • quad h)) * jw p = (∑ q, exp (z • h) p q • jw q) * exp (-(z • quad h)) := by
  set Y : Fock L := -(z • quad h) with hY
  have h1 : ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ Y - (z • h) ⊗ₖ (1 : Fock L)) * jwCol L =
      jwCol L * Y := by
    ext ⟨r, S⟩ T
    rw [Matrix.sub_mul, Matrix.sub_apply, one_kron_jwCol, kron_one_jwCol, ← Matrix.sub_apply]
    have h2 : Y * jw r - ∑ q, (z • h) r q • jw q = jw r * Y := by
      rw [hY, neg_mul, smul_mul_assoc, quad_jw, mul_neg, mul_smul_comm, smul_sub, Finset.smul_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul]
      abel
    rw [h2]; rfl
  have h3 := exp_intertwine h1
  have hc : Commute ((z • h) ⊗ₖ (1 : Fock L)) ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ Y) := by
    show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have h4 : (1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ exp Y = (exp (z • h) ⊗ₖ (1 : Fock L)) *
      exp ((1 : Matrix (Fin L) (Fin L) ℂ) ⊗ₖ Y - (z • h) ⊗ₖ (1 : Fock L)) := by
    have h5 : exp (z • h) ⊗ₖ (1 : Fock L) = exp ((z • h) ⊗ₖ (1 : Fock L)) := ext_exp (κ := Fin L) _
    rw [one_kron_exp, h5, ← exp_add_commute (hc.sub_right (Commute.refl _)), add_sub_cancel]
  ext S T
  rw [← one_kron_jwCol, h4, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun R _ => by rw [kron_one_jwCol]

/-- **Rotations of the modes are unitary on the Fock space.** For every unitary `U` there is a
    unitary `𝒰` with `𝒰 b_p 𝒰† = ∑ q, U p q b_q` that commutes with every function of the number of
    particles, in particular with the parity, and fixes the vacuum. -/
theorem exists_fock_rotation {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : U ∈ unitary (Matrix (Fin L) (Fin L) ℂ)) :
    ∃ 𝒰 : Fock L, 𝒰ᴴ * 𝒰 = 1 ∧ 𝒰 * 𝒰ᴴ = 1 ∧ (∀ p, 𝒰 * jw p * 𝒰ᴴ = ∑ q, U p q • jw q) ∧
      (∀ g : ℕ → ℂ, Commute 𝒰 (diagonal fun S => g S.card)) ∧
      𝒰 * Quench.vacB L = Quench.vacB L := by
  obtain ⟨h, hh, rfl⟩ := exists_log hU
  have hs : -(Complex.I • quad h) ∈ skewAdjoint (Fock L) := by
    rw [skewAdjoint.mem_iff, star_neg, star_smul, star_eq_conjTranspose, quad_herm hh]; simp
  have h1 := exp_unitary hs
  have h2 := Unitary.star_mul_self_of_mem h1
  have h3 := Unitary.mul_star_self_of_mem h1
  rw [star_eq_conjTranspose] at h2 h3
  refine ⟨exp (-(Complex.I • quad h)), h2, h3, fun p => ?_, fun g => ?_, ?_⟩
  · rw [exp_quad_jw, Matrix.mul_assoc, h3, Matrix.mul_one]
  · exact (commute_exp ((quad_card h g).smul_left Complex.I).neg_left.symm).symm
  · have h4 : SemiconjBy (Quench.vacB L) 0 (-(Complex.I • quad h)) := by
      show _ * _ = _ * _
      rw [neg_mul, smul_mul_assoc, quad_vacB]; simp
    have h5 : _ * _ = _ * _ := semiconj_exp h4
    rw [exp_zero, mul_one] at h5
    exact h5.symm

/-- The rotated modes in terms of the old ones, solved for the old ones. -/
lemma fock_rotation_inv {U : Matrix (Fin L) (Fin L) ℂ}
    (hU : U ∈ unitary (Matrix (Fin L) (Fin L) ℂ)) {𝒰 : Fock L} (h1 : 𝒰ᴴ * 𝒰 = 1)
    (h2 : ∀ p, 𝒰 * jw p * 𝒰ᴴ = ∑ q, U p q • jw q) (q : Fin L) :
    𝒰ᴴ * jw q * 𝒰 = ∑ p, conj (U p q) • jw p := by
  have h3 : ∀ r, ∑ p, conj (U p q) * U p r = if q = r then 1 else 0 := fun r => by
    have h : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    have := congrFun (congrFun h q) r
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have h4 : ∑ p, conj (U p q) • (𝒰 * jw p * 𝒰ᴴ) = jw q := by
    simp only [h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h3]
    simp
  rw [← h4, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
    Matrix.mul_assoc, h1, Matrix.mul_one]

/-- An orthonormal basis `u` of `ℂ^L` as the unitary with the rows `conj (u k)`. -/
def rowU (u : Fin L → EuclideanSpace ℂ (Fin L)) : Matrix (Fin L) (Fin L) ℂ := fun k p => conj (u k p)

lemma rowU_mem {u : Fin L → EuclideanSpace ℂ (Fin L)} (hu : Orthonormal ℂ u) :
    rowU u ∈ unitary (Matrix (Fin L) (Fin L) ℂ) := by
  have h : rowU u * star (rowU u) = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := orthonormal_iff_ite.mp hu k l
    rw [← this, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [rowU, mul_comm]
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩

/-- An orthonormal family in `ℂ^L`, placed at the positions `ι`, extends to an orthonormal basis. -/
theorem exists_unitary_extension {M : ℕ} (ι : Fin M ↪ Fin L)
    {v : Fin M → EuclideanSpace ℂ (Fin L)} (hv : Orthonormal ℂ v) :
    ∃ u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)), (∀ k, u (ι k) = v k) ∧
      rowU u ∈ unitary (Matrix (Fin L) (Fin L) ℂ) ∧ ∀ k p, rowU u (ι k) p = conj (v k p) := by
  classical
  let w : Fin L → EuclideanSpace ℂ (Fin L) := Function.extend ι v 0
  have hw : ∀ k, w (ι k) = v k := fun k => ι.injective.extend_apply v 0 k
  have h1 : Orthonormal ℂ ((Set.range ι).domRestrict w) := by
    have h2 := hv.comp _ (Equiv.ofInjective ι ι.injective).symm.injective
    convert h2 using 1
    funext ⟨x, k, hk⟩
    subst hk
    simp [hw, Set.domRestrict]
  obtain ⟨u, hu⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h3 : ∀ k, u (ι k) = v k := fun k => (hu _ ⟨k, rfl⟩).trans (hw k)
  exact ⟨u, h3, rowU_mem u.orthonormal, fun k p => by rw [rowU, h3]⟩

/-- For a subspace of dimension `M` there is an orthonormal basis of `ℂ^L` whose vectors at the
    positions `ι` span it. The others are orthogonal to it. -/
theorem exists_basis_subspace {M : ℕ} (ι : Fin M ↪ Fin L)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin L))) (hS : Module.finrank ℂ S = M) :
    ∃ u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)),
      Submodule.span ℂ (Set.range fun k => u (ι k)) = S ∧ ∀ k ∉ Set.range ι, u k ∈ Sᗮ := by
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hS)
  have hb : Orthonormal ℂ fun k => (b k : EuclideanSpace ℂ (Fin L)) :=
    b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  obtain ⟨u, h1, -, -⟩ := exists_unitary_extension ι hb
  have h2 : Submodule.span ℂ (Set.range fun k => u (ι k)) = S := by
    have h3 := congrArg (Submodule.map S.subtype) b.toBasis.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h3
    rw [← h3]
    congr 2
    funext k
    simp [h1]
  refine ⟨u, h2, fun k hk => ?_⟩
  rw [← h2, Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact u.orthonormal.2 fun h => hk ⟨l, h⟩
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

end ImpurityComplexity
