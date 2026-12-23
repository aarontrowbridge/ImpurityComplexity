import ImpurityComplexity.ModeDynamics
import ImpurityComplexity.FockModel

/-!
# The thermofield modes of the physical bath

Operators act on an operator `Y` from the left, `sl X Y = X Y`, and from the right with a parity
twist, `tw X Y = P (Y X) P`. For a bath mode `c` with occupation `n` the combinations
`f = (1-n) c₊ + n c₋`, `f† = c₊† - c₋†`, `g = n c₊† + (1-n) c₋†`, `g† = c₊ - c₋`
are canonical; `f, g` annihilate the thermal state and the trace annihilates `f†, g†`.
So the physical bath is an auxiliary bath.
-/

namespace ImpurityComplexity.Thermofield

set_option linter.unusedSectionVars false

open Matrix NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multiplication from the left. -/
def sl (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ := X ⊗ₖ 1
/-- Multiplication from the right. -/
def sr (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ := 1 ⊗ₖ Xᵀ
/-- `Y ↦ P Y P`. -/
def sp (P : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ := P ⊗ₖ Pᵀ
/-- `Y ↦ P (Y X) P`. -/
def tw (P X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ := sp P * sr X

/-- An operator as a vector. -/
def vc (Y : Matrix n n ℂ) : n × n → ℂ := fun p => Y p.1 p.2

lemma sl_vc (X Y : Matrix n n ℂ) : sl X *ᵥ vc Y = vc (X * Y) := by
  funext ⟨i, j⟩
  have h : (sl X *ᵥ vc Y) (i, j) = ∑ p : n × n, X i p.1 * (1 : Matrix n n ℂ) j p.2 * Y p.1 p.2 :=
    rfl
  rw [h, Fintype.sum_prod_type]
  show _ = (X * Y) i j
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl.symm]) (by simp)]
  simp

lemma sr_vc (X Y : Matrix n n ℂ) : sr X *ᵥ vc Y = vc (Y * X) := by
  funext ⟨i, j⟩
  have h : (sr X *ᵥ vc Y) (i, j) = ∑ p : n × n, (1 : Matrix n n ℂ) i p.1 * X p.2 j * Y p.1 p.2 :=
    rfl
  rw [h, Fintype.sum_prod_type]
  show _ = (Y * X) i j
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

lemma sp_eq (P : Matrix n n ℂ) : sp P = sl P * sr P := by
  rw [sp, sl, sr, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma sl_mul (X Y : Matrix n n ℂ) : sl X * sl Y = sl (X * Y) := by
  rw [sl, sl, ← mul_kronecker_mul, Matrix.one_mul, sl]

lemma sr_mul (X Y : Matrix n n ℂ) : sr X * sr Y = sr (Y * X) := by
  rw [sr, sr, ← mul_kronecker_mul, Matrix.one_mul, sr, transpose_mul]

lemma sl_sr (X Y : Matrix n n ℂ) : sr Y * sl X = sl X * sr Y := by
  rw [sl, sr, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

lemma sl_add (X Y : Matrix n n ℂ) : sl (X + Y) = sl X + sl Y := add_kronecker _ _ _
lemma sr_add (X Y : Matrix n n ℂ) : sr (X + Y) = sr X + sr Y := by
  rw [sr, transpose_add, kronecker_add]; rfl
lemma sl_smul (a : ℂ) (X : Matrix n n ℂ) : sl (a • X) = a • sl X := smul_kronecker _ _ _
lemma sr_smul (a : ℂ) (X : Matrix n n ℂ) : sr (a • X) = a • sr X := by
  rw [sr, transpose_smul, kronecker_smul]; rfl
lemma sl_zero : sl (0 : Matrix n n ℂ) = 0 := zero_kronecker _
lemma sr_zero : sr (0 : Matrix n n ℂ) = 0 := by rw [sr, transpose_zero, kronecker_zero]
lemma sl_neg (X : Matrix n n ℂ) : sl (-X) = -sl X := by
  have := sl_smul (-1) X; simpa using this
lemma sr_neg (X : Matrix n n ℂ) : sr (-X) = -sr X := by
  have := sr_smul (-1) X; simpa using this
lemma sl_one : sl (1 : Matrix n n ℂ) = 1 := one_kronecker_one
lemma sr_one : sr (1 : Matrix n n ℂ) = 1 := by rw [sr, transpose_one, one_kronecker_one]
lemma sl_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix n n ℂ) :
    sl (∑ i ∈ s, X i) = ∑ i ∈ s, sl (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sl_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sl_add, ih, Finset.sum_insert ha]
lemma sr_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix n n ℂ) :
    sr (∑ i ∈ s, X i) = ∑ i ∈ s, sr (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sr_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sr_add, ih, Finset.sum_insert ha]

/-- A fermion parity. -/
structure IsParity (P : Matrix n n ℂ) : Prop where
  sq : P * P = 1

variable {P : Matrix n n ℂ} (hP : IsParity P)
include hP

lemma sp_sq : sp P * sp P = 1 := by
  rw [sp_eq, mul_assoc, ← mul_assoc (sr P), sl_sr, mul_assoc (sl P) (sr P), sr_mul, hP.sq, sr_one,
    mul_one, sl_mul, hP.sq, sl_one]

lemma sp_sl_odd {X : Matrix n n ℂ} (hX : P * X = -(X * P)) : sp P * sl X = -(sl X * sp P) := by
  rw [sp_eq, mul_assoc, sl_sr, ← mul_assoc, sl_mul, hX, sl_neg, ← sl_mul, neg_mul, mul_assoc]

lemma sp_sr_odd {X : Matrix n n ℂ} (hX : P * X = -(X * P)) : sp P * sr X = -(sr X * sp P) := by
  have h : X * P = -(P * X) := by rw [hX, neg_neg]
  rw [sp_eq, mul_assoc, sr_mul, h, sr_neg, ← sr_mul, ← mul_assoc (sr X), sl_sr, mul_neg, mul_assoc]

lemma sp_sl_even {X : Matrix n n ℂ} (hX : P * X = X * P) : sp P * sl X = sl X * sp P := by
  rw [sp_eq, mul_assoc, sl_sr, ← mul_assoc, sl_mul, hX, ← sl_mul, mul_assoc]

lemma sp_sr_even {X : Matrix n n ℂ} (hX : P * X = X * P) : sp P * sr X = sr X * sp P := by
  rw [sp_eq, mul_assoc, sr_mul, ← hX, ← sr_mul, ← mul_assoc (sr X), sl_sr, mul_assoc]

lemma sp_tw {X : Matrix n n ℂ} (hX : P * X = -(X * P)) : sp P * tw P X = -(tw P X * sp P) := by
  have h : sr X * sp P = -(sp P * sr X) := by rw [sp_sr_odd hP hX, neg_neg]
  rw [tw, mul_assoc (sp P) (sr X), h, mul_neg, neg_neg]

lemma sl_tw {X Y : Matrix n n ℂ} (hX : P * X = -(X * P)) :
    sl X * tw P Y = -(tw P Y * sl X) := by
  have h : sl X * sp P = -(sp P * sl X) := by rw [sp_sl_odd hP hX, neg_neg]
  rw [tw, ← mul_assoc, h, neg_mul, mul_assoc, ← sl_sr, mul_assoc]

lemma tw_tw {X : Matrix n n ℂ} (hX : P * X = -(X * P)) (Y : Matrix n n ℂ) :
    tw P X * tw P Y = -sr (Y * X) := by
  have h : sr X * sp P = -(sp P * sr X) := by rw [sp_sr_odd hP hX, neg_neg]
  rw [tw, tw, mul_assoc, ← mul_assoc (sr X), h, neg_mul, mul_neg, mul_assoc, ← mul_assoc (sp P),
    sp_sq hP, one_mul, sr_mul]

/-- `a X₊ + b X₋`. -/
def cmb (P : Matrix n n ℂ) (a b : ℂ) (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  a • sl X + b • tw P X

lemma sp_cmb (a b : ℂ) {X : Matrix n n ℂ} (hX : P * X = -(X * P)) :
    sp P * cmb P a b X = -(cmb P a b X * sp P) := by
  rw [cmb, mul_add, mul_smul_comm, mul_smul_comm, sp_sl_odd hP hX, sp_tw hP hX, add_mul,
    smul_mul_assoc, smul_mul_assoc, smul_neg, smul_neg, neg_add]

/-- Anticommutator of two combinations. -/
lemma cmb_anti (a b a' b' k : ℂ) {X Y : Matrix n n ℂ} (hX : P * X = -(X * P))
    (hY : P * Y = -(Y * P)) (h : X * Y + Y * X = k • 1) :
    cmb P a b X * cmb P a' b' Y + cmb P a' b' Y * cmb P a b X = ((a * a' - b * b') * k) • 1 := by
  have h1 : sl X * sl Y + sl Y * sl X = k • 1 := by
    rw [sl_mul, sl_mul, ← sl_add, h, sl_smul, sl_one]
  have h2 : tw P X * tw P Y + tw P Y * tw P X = -(k • 1) := by
    rw [tw_tw hP hX, tw_tw hP hY, ← neg_add, ← sr_add, add_comm, h, sr_smul, sr_one]
  have h3 := sl_tw hP hX (Y := Y)
  have h4 := sl_tw hP hY (Y := X)
  have e : cmb P a b X * cmb P a' b' Y + cmb P a' b' Y * cmb P a b X =
      (a * a') • (sl X * sl Y + sl Y * sl X) + (b * b') • (tw P X * tw P Y + tw P Y * tw P X) +
      (a * b') • (sl X * tw P Y + tw P Y * sl X) + (b * a') • (sl Y * tw P X + tw P X * sl Y) := by
    simp only [cmb, add_mul, mul_add, smul_mul_smul_comm, smul_add]
    rw [mul_comm a' a, mul_comm b' b, mul_comm b' a, mul_comm a' b]; abel
  rw [e, h1, h2, h3, h4, neg_add_cancel, neg_add_cancel, smul_zero, smul_zero, add_zero, add_zero,
    smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, sub_mul]

omit hP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A free fermionic bath with levels `ε`. -/
structure Bath (P : Matrix n n ℂ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  c : ι → Matrix n n ℂ
  ε : ι → ℝ
  odd : ∀ p, P * c p = -(c p * P)
  oddH : ∀ p, P * (c p)ᴴ = -((c p)ᴴ * P)
  cc : ∀ p q, c p * c q + c q * c p = 0
  car : ∀ p q, c p * (c q)ᴴ + (c q)ᴴ * c p = if p = q then 1 else 0

namespace Bath
variable (b : Bath P ι) (β : ℝ)

/-- Thermal occupation. -/
noncomputable def ν (p : ι) : ℂ := ((1 + Real.exp (β * b.ε p))⁻¹ : ℝ)

/-- Bath Hamiltonian. -/
noncomputable def Hb : Matrix n n ℂ := ∑ p, (b.ε p : ℂ) • ((b.c p)ᴴ * b.c p)

noncomputable def f (p : ι) := cmb P (1 - b.ν β p) (b.ν β p) (b.c p)
noncomputable def fd (p : ι) := cmb P 1 (-1) (b.c p)ᴴ
noncomputable def g (p : ι) := cmb P (b.ν β p) (1 - b.ν β p) (b.c p)ᴴ
noncomputable def gd (p : ι) := cmb P 1 (-1) (b.c p)

lemma ccH (p q : ι) : (b.c p)ᴴ * (b.c q)ᴴ + (b.c q)ᴴ * (b.c p)ᴴ = 0 := by
  have := congrArg conjTranspose (b.cc q p)
  rwa [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at this

lemma car' (p q : ι) : (b.c p)ᴴ * b.c q + b.c q * (b.c p)ᴴ = if p = q then 1 else 0 := by
  rw [add_comm, b.car]; simp only [eq_comm]

/-- The modes `(f, g)`. -/
noncomputable def F : ι ⊕ ι → Matrix (n × n) (n × n) ℂ := Sum.elim (b.f β) (b.g β)
/-- The modes `(f†, g†)`. -/
noncomputable def Fd : ι ⊕ ι → Matrix (n × n) (n × n) ℂ := Sum.elim b.fd b.gd

include hP

lemma F_odd (m : ι ⊕ ι) : sp P * b.F β m = -(b.F β m * sp P) := by
  rcases m with p | p
  · exact sp_cmb hP _ _ (b.odd p)
  · exact sp_cmb hP _ _ (b.oddH p)

lemma Fd_odd (m : ι ⊕ ι) : sp P * b.Fd m = -(b.Fd m * sp P) := by
  rcases m with p | p
  · exact sp_cmb hP _ _ (b.oddH p)
  · exact sp_cmb hP _ _ (b.odd p)

theorem F_car (m m' : ι ⊕ ι) :
    b.F β m * b.Fd m' + b.Fd m' * b.F β m = if m = m' then 1 else 0 := by
  rcases m with p | p <;> rcases m' with q | q
  · have := cmb_anti hP (1 - b.ν β p) (b.ν β p) 1 (-1) (if p = q then 1 else 0) (b.odd p) (b.oddH q)
      (by rw [b.car]; split_ifs <;> simp)
    refine this.trans ?_
    by_cases h : p = q <;> simp [h]
  · have := cmb_anti hP (1 - b.ν β p) (b.ν β p) 1 (-1) 0 (b.odd p) (b.odd q)
      (by rw [b.cc]; simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP (b.ν β p) (1 - b.ν β p) 1 (-1) 0 (b.oddH p) (b.oddH q)
      (by rw [b.ccH]; simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP (b.ν β p) (1 - b.ν β p) 1 (-1) (if p = q then 1 else 0) (b.oddH p) (b.odd q)
      (by rw [b.car']; split_ifs <;> simp)
    refine this.trans ?_
    by_cases h : p = q <;> simp [h]

theorem F_F (m m' : ι ⊕ ι) : b.F β m * b.F β m' + b.F β m' * b.F β m = 0 := by
  rcases m with p | p <;> rcases m' with q | q
  · have := cmb_anti hP (1 - b.ν β p) (b.ν β p) (1 - b.ν β q) (b.ν β q) 0 (b.odd p) (b.odd q)
      (by rw [b.cc]; simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP (1 - b.ν β p) (b.ν β p) (b.ν β q) (1 - b.ν β q) (if p = q then 1 else 0)
      (b.odd p) (b.oddH q) (by rw [b.car]; split_ifs <;> simp)
    refine this.trans ?_
    by_cases h : p = q
    · subst h; simp; ring_nf; simp
    · simp [h]
  · have := cmb_anti hP (b.ν β p) (1 - b.ν β p) (1 - b.ν β q) (b.ν β q) (if p = q then 1 else 0)
      (b.oddH p) (b.odd q) (by rw [b.car']; split_ifs <;> simp)
    refine this.trans ?_
    by_cases h : p = q
    · subst h; simp; ring_nf; simp
    · simp [h]
  · have := cmb_anti hP (b.ν β p) (1 - b.ν β p) (b.ν β q) (1 - b.ν β q) 0 (b.oddH p) (b.oddH q)
      (by rw [b.ccH]; simp)
    refine this.trans ?_; simp

theorem Fd_Fd (m m' : ι ⊕ ι) : b.Fd m * b.Fd m' + b.Fd m' * b.Fd m = 0 := by
  rcases m with p | p <;> rcases m' with q | q
  · have := cmb_anti hP 1 (-1) 1 (-1) 0 (b.oddH p) (b.oddH q) (by rw [b.ccH]; simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP 1 (-1) 1 (-1) (if p = q then 1 else 0) (b.oddH p) (b.odd q)
      (by rw [b.car']; split_ifs <;> simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP 1 (-1) 1 (-1) (if p = q then 1 else 0) (b.odd p) (b.oddH q)
      (by rw [b.car]; split_ifs <;> simp)
    refine this.trans ?_; simp
  · have := cmb_anti hP 1 (-1) 1 (-1) 0 (b.odd p) (b.odd q) (by rw [b.cc]; simp)
    refine this.trans ?_; simp

omit hP

/-! The physical operators in terms of the modes. -/

lemma sl_c (p : ι) : sl (b.c p) = b.f β p + b.ν β p • b.gd p := by
  simp only [f, gd, cmb]; module
lemma tw_c (p : ι) : tw P (b.c p) = b.f β p - (1 - b.ν β p) • b.gd p := by
  simp only [f, gd, cmb]; module
lemma sl_cH (p : ι) : sl (b.c p)ᴴ = b.g β p + (1 - b.ν β p) • b.fd p := by
  simp only [g, fd, cmb]; module
lemma tw_cH (p : ι) : tw P (b.c p)ᴴ = b.g β p - b.ν β p • b.fd p := by
  simp only [g, fd, cmb]; module

include hP

/-- `[H_b, ·]` counts the modes. -/
theorem sl_sub_sr_Hb : sl b.Hb - sr b.Hb =
    ∑ p, (b.ε p : ℂ) • (b.fd p * b.f β p - b.gd p * b.g β p) := by
  rw [Hb, sl_sum, sr_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sl_smul, sr_smul, ← smul_sub]
  congr 1
  have h1 : sr ((b.c p)ᴴ * b.c p) = -(tw P (b.c p) * tw P (b.c p)ᴴ) := by
    rw [tw_tw hP (b.odd p), neg_neg]
  have c1 := b.F_car hP β (.inl p) (.inl p)
  have c2 := b.F_car hP β (.inr p) (.inr p)
  have c3 := b.F_F hP β (.inl p) (.inr p)
  have c4 := b.Fd_Fd hP (.inl p) (.inr p)
  simp only [F, Fd, Sum.elim_inl, Sum.elim_inr, ite_true] at c1 c2 c3 c4
  have d1 : b.f β p * b.fd p = 1 - b.fd p * b.f β p := eq_sub_of_add_eq c1
  have d2 : b.g β p * b.gd p = 1 - b.gd p * b.g β p := eq_sub_of_add_eq c2
  have d3 : b.f β p * b.g β p = -(b.g β p * b.f β p) := eq_neg_of_add_eq_zero_left c3
  have d4 : b.gd p * b.fd p = -(b.fd p * b.gd p) := eq_neg_of_add_eq_zero_right c4
  rw [← sl_mul, h1, b.sl_c β, b.sl_cH β, b.tw_c β, b.tw_cH β, sub_neg_eq_add]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, d1, d2, d3, d4]
  module

end Bath

end ImpurityComplexity.Thermofield
