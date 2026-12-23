import ImpurityComplexity.KernelZero
import ImpurityComplexity.JordanWigner
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Adding fermionic modes to a system

A system on `Matrix a a ℂ` with parity `Q` is extended by the Fock space of the modes `κ`: a system
operator becomes `X ⊗ 1` and the mode `m` becomes `Q ⊗ b_m`, so that odd operators anticommute.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords
open scoped Kronecker Matrix.Norms.L2Operator

variable {a : Type*} [Fintype a] [DecidableEq a] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- A system operator. -/
def ext (κ : Type*) [Fintype κ] [LinearOrder κ] (X : Matrix a a ℂ) :
    Matrix (a × Finset κ) (a × Finset κ) ℂ := X ⊗ₖ 1

/-- The annihilators of the added modes. -/
def ef (Q : Matrix a a ℂ) (m : κ) : Matrix (a × Finset κ) (a × Finset κ) ℂ := Q ⊗ₖ jw m
/-- Their creators. -/
def efd (Q : Matrix a a ℂ) (m : κ) : Matrix (a × Finset κ) (a × Finset κ) ℂ := Q ⊗ₖ (jw m)ᴴ

lemma ext_mul (X Y : Matrix a a ℂ) : ext κ (X * Y) = ext κ X * ext κ Y := by
  rw [ext, ext, ext, ← mul_kronecker_mul, Matrix.one_mul]
lemma ext_one : ext κ (1 : Matrix a a ℂ) = 1 := one_kronecker_one
lemma ext_add (X Y : Matrix a a ℂ) : ext κ (X + Y) = ext κ X + ext κ Y := add_kronecker _ _ _
lemma ext_smul (c : ℂ) (X : Matrix a a ℂ) : ext κ (c • X) = c • ext κ X := smul_kronecker _ _ _
lemma ext_zero : ext κ (0 : Matrix a a ℂ) = 0 := zero_kronecker _

/-- `ext` as a homomorphism. -/
def extHom (κ : Type*) [Fintype κ] [LinearOrder κ] :
    Matrix a a ℂ →ₐ[ℂ] Matrix (a × Finset κ) (a × Finset κ) ℂ where
  toFun := ext κ
  map_one' := ext_one
  map_mul' := ext_mul
  map_zero' := ext_zero
  map_add' := ext_add
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, ext_smul, ext_one,
    Algebra.algebraMap_eq_smul_one]

lemma extHom_apply (X : Matrix a a ℂ) : extHom κ X = ext κ X := rfl

lemma ext_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix a a ℂ) :
    ext κ (∑ i ∈ s, X i) = ∑ i ∈ s, ext κ (X i) := map_sum (extHom κ) X s

lemma ext_exp (X : Matrix a a ℂ) : ext κ (exp X) = exp (ext κ X) := by
  have h : Continuous (extHom (a := a) κ) :=
    LinearMap.continuous_of_finiteDimensional (extHom (a := a) κ).toLinearMap
  exact map_exp_of_mem_ball (𝕂 := ℂ) (extHom (a := a) κ) h X (by simp [expSeries_radius_eq_top])

lemma norm_ext_le (X : Matrix a a ℂ) : ‖ext κ X‖ ≤ ‖X‖ := by
  let φ : Matrix a a ℂ →⋆ₐ[ℂ] Matrix (a × Finset κ) (a × Finset κ) ℂ :=
    { extHom κ with
      map_star' := fun X => by
        show ext κ (star X) = star (ext κ X)
        rw [star_eq_conjTranspose, star_eq_conjTranspose, ext, ext, conjTranspose_kronecker,
          conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

variable {Q : Matrix a a ℂ}

lemma neg_kron' {b : Type*} (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  have := smul_kronecker (-1 : ℂ) X Y; simpa using this
lemma kron_neg' {b : Type*} (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  have := kronecker_smul (-1 : ℂ) X Y; simpa using this

lemma ef_ext {X : Matrix a a ℂ} {σ : ℂ} (h : Q * X = σ • (X * Q)) (m : κ) :
    ef Q m * ext κ X = σ • (ext κ X * ef Q m) := by
  rw [ef, ext, ← mul_kronecker_mul, ← mul_kronecker_mul, h, smul_kronecker, Matrix.one_mul,
    Matrix.mul_one]

lemma ext_efd {X : Matrix a a ℂ} {σ : ℂ} (h : X * Q = σ • (Q * X)) (m : κ) :
    ext κ X * efd Q m = σ • (efd Q m * ext κ X) := by
  rw [efd, ext, ← mul_kronecker_mul, ← mul_kronecker_mul, h, smul_kronecker, Matrix.one_mul,
    Matrix.mul_one]

variable (hQ : Q * Q = 1)
include hQ

lemma ef_car (m n : κ) : ef Q m * efd Q n + efd Q n * ef Q m = if m = n then 1 else 0 := by
  rw [ef, efd, ← mul_kronecker_mul, ← mul_kronecker_mul, hQ, ← kronecker_add, add_comm, jw_car]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]

lemma ef_ef (m n : κ) : ef Q m * ef Q n + ef Q n * ef Q m = 0 := by
  rw [ef, ef, ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, jw_anticomm m n,
    neg_add_cancel, kronecker_zero]

lemma efd_efd (m n : κ) : efd Q m * efd Q n + efd Q n * efd Q m = 0 := by
  have h : (jw m)ᴴ * (jw n)ᴴ = -((jw n)ᴴ * (jw m)ᴴ) := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, jw_anticomm n m, conjTranspose_neg]
  rw [efd, efd, ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add, h, neg_add_cancel,
    kronecker_zero]
omit hQ

/-! ## The functional -/

/-- A vector of the system with the added modes empty. -/
def vac (κ : Type*) [Fintype κ] [LinearOrder κ] (c : a → ℂ) : a × Finset κ → ℂ :=
  fun p => if p.2 = ∅ then c p.1 else 0

/-- `X ↦ r · X c`. -/
def fn (r c : a → ℂ) : Matrix a a ℂ →ₗ[ℂ] ℂ where
  toFun X := r ⬝ᵥ (X *ᵥ c)
  map_add' X Y := by rw [add_mulVec, dotProduct_add]
  map_smul' k X := by rw [smul_mulVec, dotProduct_smul]; rfl

lemma fn_apply (r c : a → ℂ) (X : Matrix a a ℂ) : fn r c X = r ⬝ᵥ (X *ᵥ c) := rfl

lemma ext_vac (X : Matrix a a ℂ) (c : a → ℂ) : ext κ X *ᵥ vac κ c = vac κ (X *ᵥ c) := by
  funext ⟨i, S⟩
  have h : (ext κ X *ᵥ vac κ c) (i, S) = ∑ p : a × Finset κ,
    X i p.1 * (1 : Matrix (Finset κ) (Finset κ) ℂ) S p.2 * (if p.2 = ∅ then c p.1 else 0) := rfl
  rw [h, Fintype.sum_prod_type]
  by_cases hS : S = ∅
  · subst hS
    show _ = if ∅ = ∅ then (X *ᵥ c) i else 0
    simp only [ite_true, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single ∅ (fun l _ hl => by simp [hl]) (by simp)]; simp
  · show _ = if S = ∅ then _ else _
    simp only [hS, ite_false]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = ∅
    · subst hl; simp [hS]
    · simp [hl]

lemma ef_vac (m : κ) (c : a → ℂ) : ef Q m *ᵥ vac κ c = 0 := by
  funext ⟨i, S⟩
  have h : (ef Q m *ᵥ vac κ c) (i, S) = ∑ p : a × Finset κ,
    Q i p.1 * jw m S p.2 * (if p.2 = ∅ then c p.1 else 0) := rfl
  rw [h]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.2 = ∅
  · have : jw m S p.2 = 0 := by
      rw [hp, jw, ite_eq_right]; rintro ⟨_, h⟩; exact (Finset.insert_nonempty _ _).ne_empty h.symm
    simp [this]
  · simp [hp]

lemma vac_efd (m : κ) (r : a → ℂ) : vac κ r ᵥ* efd Q m = 0 := by
  funext ⟨i, S⟩
  have h : (vac κ r ᵥ* efd Q m) (i, S) = ∑ p : a × Finset κ,
    (if p.2 = ∅ then r p.1 else 0) * (Q p.1 i * (jw m)ᴴ p.2 S) := rfl
  rw [h]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p.2 = ∅
  · have : (jw m)ᴴ p.2 S = 0 := by rw [hp, jw_conj_apply, ite_eq_right]; simp
    rw [this, mul_zero, mul_zero]
  · simp [hp]

lemma dot_vac (r c : a → ℂ) : vac κ r ⬝ᵥ vac κ c = r ⬝ᵥ c := by
  simp only [dotProduct, vac, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ∅ (fun l _ hl => by simp [hl]) (by simp)]; simp

lemma fn_vac_ext (r c : a → ℂ) (X : Matrix a a ℂ) :
    fn (vac κ r) (vac κ c) (ext κ X) = fn r c X := by
  rw [fn_apply, ext_vac, dot_vac]; rfl

lemma fn_left {r c : a → ℂ} {G : Matrix a a ℂ} (h : r ᵥ* G = 0) (Y : Matrix a a ℂ) :
    fn r c (G * Y) = 0 := by
  rw [fn_apply, ← mulVec_mulVec, dotProduct_mulVec, h, zero_dotProduct]

lemma fn_right {r c : a → ℂ} {G : Matrix a a ℂ} (h : G *ᵥ c = 0) (Y : Matrix a a ℂ) :
    fn r c (Y * G) = 0 := by
  rw [fn_apply, ← mulVec_mulVec, h, mulVec_zero, dotProduct_zero]

lemma vac_ext_zero {r : a → ℂ} {G : Matrix a a ℂ} (h : r ᵥ* G = 0) : vac κ r ᵥ* ext κ G = 0 := by
  have h1 : ∀ X : Matrix a a ℂ, vac κ r ᵥ* ext κ X = ext κ Xᵀ *ᵥ vac κ r := by
    intro X
    rw [← mulVec_transpose, ext, ext]
    congr 1
    ext ⟨i, j⟩ ⟨k, l⟩
    show X k i * (1 : Matrix (Finset κ) (Finset κ) ℂ) l j = X k i * (1 : Matrix (Finset κ) (Finset κ) ℂ) j l
    rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
  rw [h1, ext_vac, mulVec_transpose, h]
  funext p; simp [vac]

/-- The added modes. -/
def addModes (hQ : Q * Q = 1) (r c : a → ℂ) : Modes (Matrix (a × Finset κ) (a × Finset κ) ℂ) κ where
  f := ef Q
  fd := efd Q
  φ := fn (vac κ r) (vac κ c)
  car := ef_car hQ
  ff := ef_ef hQ
  fdfd := efd_efd hQ
  left m := fn_left (vac_efd m r)
  right m := fn_right (ef_vac m c)

lemma continuous_fn (r c : a → ℂ) : Continuous (fn r c) :=
  LinearMap.continuous_of_finiteDimensional _

/-! ## Intertwiners -/

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- An intertwiner of generators intertwines the evolutions. -/
lemma exp_intertwine {A : Matrix a a ℂ} {B : Matrix b b ℂ} {J : Matrix a b ℂ} (h : A * J = J * B) :
    exp A * J = J * exp B := by
  have hp : ∀ n, A ^ n * J = J * B ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
        ← pow_succ']
  let l : Matrix a a ℂ →L[ℂ] Matrix a b ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X * J
      map_add' := fun X Y => Matrix.add_mul X Y J
      map_smul' := fun c X => Matrix.smul_mul c X J }
  let r : Matrix b b ℂ →L[ℂ] Matrix a b ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => J * X
      map_add' := fun X Y => Matrix.mul_add J X Y
      map_smul' := fun c X => Matrix.mul_smul J c X }
  have h1 := (expSeries_hasSum_exp (𝕂 := ℂ) A).mapL l
  have h2 := (expSeries_hasSum_exp (𝕂 := ℂ) B).mapL r
  have h3 : (fun n => l ((expSeries ℂ (Matrix a a ℂ) n) fun _ => A)) =
      fun n => r ((expSeries ℂ (Matrix b b ℂ) n) fun _ => B) := by
    funext n
    rw [expSeries_apply_eq, expSeries_apply_eq]
    show ((n.factorial : ℂ)⁻¹ • A ^ n) * J = J * ((n.factorial : ℂ)⁻¹ • B ^ n)
    rw [Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [h3] at h1
  exact h1.unique h2

variable {κ₂ : Type*} [Fintype κ₂] [LinearOrder κ₂]

/-- The states in which only the modes `e k` are occupied. -/
def sub (e : κ₂ ↪o κ) : Matrix (Finset κ) (Finset κ₂) ℂ :=
  fun S T => if S = T.map e.toEmbedding then 1 else 0

lemma sgn_map (e : κ₂ ↪o κ) (k : κ₂) (T : Finset κ₂) : sgn (e k) (T.map e.toEmbedding) = sgn k T := by
  rw [sgn, sgn, Finset.filter_map, Finset.card_map]
  congr 3; ext x; simp

lemma jw_sub (e : κ₂ ↪o κ) (k : κ₂) : jw (e k) * sub e = sub e * jw k := by
  ext S T
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hr : ∀ U : Finset κ₂, S = U.map e.toEmbedding →
      ∑ V, sub e S V * jw k V T = jw k U T := by
    rintro U rfl
    rw [Finset.sum_eq_single U (fun V _ hV => by simp [sub, hV.symm]) (by simp)]
    simp [sub]
  rw [Finset.sum_eq_single (T.map e.toEmbedding) (fun V _ hV => by simp [sub, hV]) (by simp)]
  rw [sub, ite_eq_left rfl, mul_one, jw]
  by_cases h : e k ∉ S ∧ T.map e.toEmbedding = insert (e k) S
  · rw [ite_eq_left h]
    have hk : k ∈ T := by
      have : e k ∈ T.map e.toEmbedding := by rw [h.2]; simp
      simpa using this
    have hS : S = (T.erase k).map e.toEmbedding := by
      rw [Finset.map_erase]
      show S = (T.map e.toEmbedding).erase (e k)
      rw [h.2, Finset.erase_insert h.1]
    rw [hr _ hS, jw, ite_eq_left ⟨Finset.notMem_erase _ _, (Finset.insert_erase hk).symm⟩, hS,
      sgn_map]
  · rw [ite_eq_right h, eq_comm]
    refine Finset.sum_eq_zero fun V _ => ?_
    by_cases hV : S = V.map e.toEmbedding
    · have : jw k V T = 0 := by
        rw [jw, ite_eq_right]
        rintro ⟨h1, rfl⟩
        exact h ⟨by rw [hV]; simpa using h1, by rw [hV, Finset.map_insert]; rfl⟩
      rw [this, mul_zero]
    · simp [sub, hV]

lemma jwH_sub (e : κ₂ ↪o κ) (k : κ₂) : (jw (e k))ᴴ * sub e = sub e * (jw k)ᴴ := by
  ext S T
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (T.map e.toEmbedding) (fun V _ hV => by simp [sub, hV]) (by simp)]
  rw [sub, ite_eq_left rfl, mul_one, jw_conj_apply]
  by_cases h : e k ∈ S ∧ T.map e.toEmbedding = S.erase (e k)
  · rw [ite_eq_left h]
    have hk : k ∉ T := by
      intro hk
      have : e k ∈ T.map e.toEmbedding := by simpa using hk
      rw [h.2] at this; simp at this
    have hS : S = (insert k T).map e.toEmbedding := by
      rw [Finset.map_insert]
      show S = insert (e k) (T.map e.toEmbedding)
      rw [h.2, Finset.insert_erase h.1]
    rw [Finset.sum_eq_single (insert k T) (fun V _ hV => by
      have : S ≠ V.map e.toEmbedding := by
        rw [hS]; intro h'; exact hV (Finset.map_injective _ h').symm
      simp [sub, this]) (by simp), sub, ite_eq_left hS, one_mul, jw_conj_apply,
      ite_eq_left ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hk).symm⟩, hS, sgn_map]
  · rw [ite_eq_right h, eq_comm]
    refine Finset.sum_eq_zero fun V _ => ?_
    by_cases hV : S = V.map e.toEmbedding
    · have : (jw k)ᴴ V T = 0 := by
        rw [jw_conj_apply, ite_eq_right]
        rintro ⟨h1, rfl⟩
        exact h ⟨by rw [hV]; simpa using h1, by rw [hV, Finset.map_erase]; rfl⟩
      rw [this, mul_zero]
    · simp [sub, hV]

end ImpurityComplexity.Exchange
