import ImpurityComplexity.FockExtend

/-!
# Exchanging a bath for auxiliary modes

The system is an impurity coupled to physical modes `F, F†`; both act on `Matrix a a ℂ`. Adding a
copy of the physical modes with the opposite sign and the auxiliary modes `κ₂` changes the
correlator by at most `Z (exp (η W²) - 1)` (`mode_stability`). In the enlarged system the physical
modes and their copy cancel (`zero_kernel`); what remains is the impurity with the auxiliary modes.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords
open scoped Kronecker Matrix.Norms.L2Operator

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {κ₁ : Type*} [Fintype κ₁] [LinearOrder κ₁] {κ₂ : Type*} [Fintype κ₂] [LinearOrder κ₂]

/-- The system with physical modes `κ₁`, its impurity part `b`, and the embedding `J`. -/
structure Setup (a b κ₁ : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype κ₁] [LinearOrder κ₁] where
  Q : Matrix a a ℂ
  Q_sq : Q * Q = 1
  F : κ₁ → Matrix a a ℂ
  Fd : κ₁ → Matrix a a ℂ
  F_car : ∀ m n, F m * Fd n + Fd n * F m = if m = n then 1 else 0
  F_F : ∀ m n, F m * F n + F n * F m = 0
  Fd_Fd : ∀ m n, Fd m * Fd n + Fd n * Fd m = 0
  F_odd : ∀ m, Q * F m = -(F m * Q)
  Fd_odd : ∀ m, Q * Fd m = -(Fd m * Q)
  r : a → ℂ
  c : a → ℂ
  r_Fd : ∀ m, r ᵥ* Fd m = 0
  F_c : ∀ m, F m *ᵥ c = 0
  J : Matrix a b ℂ
  q : Matrix b b ℂ
  q_sq : q * q = 1
  Q_J : Q * J = J * q
  c₀ : b → ℂ
  c_eq : c = J *ᵥ c₀

variable (U : Setup a b κ₁)

/-- A segment of the contour: impurity generator `l`, couplings `d c`, amplitudes `x, y` of the
    physical modes and `x', y'` of the auxiliary modes, external operator `e`. Capital letters denote
    the operators on the full system. -/
structure Piece' (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] where
  L : Matrix a a ℂ
  l : Matrix b b ℂ
  z : κ₁ → ℂ
  z' : κ₂ → ℂ
  C : ℕ
  D : Fin C → Matrix a a ℂ
  d : Fin C → Matrix b b ℂ
  x : Fin C → κ₁ → ℂ
  y : Fin C → κ₁ → ℂ
  x' : Fin C → κ₂ → ℂ
  y' : Fin C → κ₂ → ℂ
  t : ℝ
  X : Matrix a a ℂ
  e : Matrix b b ℂ
  σ : ℂ
  t_nonneg : 0 ≤ t
  σ_sq : σ * σ = 1
  L_J : L * U.J = U.J * l
  D_J : ∀ c, D c * U.J = U.J * d c
  X_J : X * U.J = U.J * e
  F_L : ∀ m, U.F m * L = L * U.F m
  L_Fd : ∀ m, L * U.Fd m = U.Fd m * L
  Q_L : U.Q * L = L * U.Q
  F_D : ∀ c m, U.F m * D c = -(D c * U.F m)
  D_Fd : ∀ c m, D c * U.Fd m = -(U.Fd m * D c)
  Q_D : ∀ c, U.Q * D c = -(D c * U.Q)
  F_X : ∀ m, U.F m * X = σ • (X * U.F m)
  X_Fd : ∀ m, X * U.Fd m = σ • (U.Fd m * X)
  Q_X : U.Q * X = σ • (X * U.Q)
  q_l : U.q * l = l * U.q
  q_d : ∀ c, U.q * d c = -(d c * U.q)
  q_e : U.q * e = σ • (e * U.q)
  norm_D : ∀ c, ‖D c‖ ≤ 1

variable {U}

/-- All added modes. -/
abbrev All (κ₁ κ₂ : Type*) := Lex (κ₁ ⊕ κ₂)

/-- The copy of the physical modes. -/
abbrev i₁ (κ₂ : Type*) (k : κ₁) : All κ₁ κ₂ := toLex (.inl k)
/-- The auxiliary modes. -/
abbrev i₂ (κ₁ : Type*) (k : κ₂) : All κ₁ κ₂ := toLex (.inr k)

/-- A vector on all added modes. -/
def el (x : κ₁ → ℂ) (x' : κ₂ → ℂ) : All κ₁ κ₂ → ℂ := fun k => Sum.elim x x' (ofLex k)

lemma sum_all {E : Type*} [AddCommMonoid E] (f : All κ₁ κ₂ → E) :
    ∑ k, f k = ∑ k, f (i₁ κ₂ k) + ∑ k, f (i₂ κ₁ k) :=
  Fintype.sum_sum_type (fun k : κ₁ ⊕ κ₂ => f (toLex k))

/-- Algebra of the enlarged system. -/
abbrev Big (a κ₁ κ₂ : Type*) [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] :=
  Matrix (a × Finset (All κ₁ κ₂)) (a × Finset (All κ₁ κ₂)) ℂ

/-- The added modes on the enlarged system. -/
def MA (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] : Modes (Big a κ₁ κ₂) (All κ₁ κ₂) := addModes U.Q_sq U.r U.c

lemma smul_neg_one {n : Type*} {A : Matrix n n ℂ} : (-1 : ℂ) • A = -A := by simp

lemma sys_ef {X : Matrix a a ℂ} (h : U.Q * X = -(X * U.Q)) (m : All κ₁ κ₂) :
    ext _ X * ef U.Q m = -(ef U.Q m * ext _ X) := by
  rw [ef_ext (σ := -1) (by rw [h, smul_neg_one]) m, smul_neg_one, neg_neg]

lemma sys_efd {X : Matrix a a ℂ} (h : U.Q * X = -(X * U.Q)) (m : All κ₁ κ₂) :
    ext _ X * efd U.Q m = -(efd U.Q m * ext _ X) := by
  rw [ext_efd (σ := -1) (by rw [h, smul_neg_one, neg_neg]) m, smul_neg_one]

/-- Physical modes and their copy. -/
def gf (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] :
    κ₁ ⊕ κ₁ → Big a κ₁ κ₂ := Sum.elim (fun m => ext _ (U.F m)) fun m => ef U.Q (i₁ κ₂ m)
/-- Their creators. -/
def gfd (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] :
    κ₁ ⊕ κ₁ → Big a κ₁ κ₂ := Sum.elim (fun m => ext _ (U.Fd m)) fun m => efd U.Q (i₁ κ₂ m)

/-- The physical modes and their copy on the enlarged system. -/
def MB (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] : Modes (Big a κ₁ κ₂) (κ₁ ⊕ κ₁) where
  f := gf U κ₂
  fd := gfd U κ₂
  φ := fn (vac _ U.r) (vac _ U.c)
  car := by
    rintro (m | m) (n | n)
    · show ext _ _ * ext _ _ + ext _ _ * ext _ _ = _
      rw [← ext_mul, ← ext_mul, ← ext_add, U.F_car]
      by_cases h : m = n
      · simp only [h, ite_true, ext_one]; rfl
      · simp only [h, Sum.inl.injEq, ite_false, ext_zero]
    · show ext _ _ * efd _ _ + efd _ _ * ext _ _ = _
      rw [sys_efd (U.F_odd m), neg_add_cancel]; simp
    · show ef _ _ * ext _ _ + ext _ _ * ef _ _ = _
      rw [sys_ef (U.Fd_odd n), add_neg_cancel]; simp
    · refine (ef_car U.Q_sq _ _).trans ?_
      by_cases h : m = n
      · rw [ite_eq_left (by rw [h]), ite_eq_left (by rw [h])]; rfl
      · rw [ite_eq_right (by simpa [i₁] using h), ite_eq_right (by simpa using h)]
  ff := by
    rintro (m | m) (n | n)
    · show ext _ _ * ext _ _ + ext _ _ * ext _ _ = _
      rw [← ext_mul, ← ext_mul, ← ext_add, U.F_F, ext_zero]
    · show ext _ _ * ef _ _ + ef _ _ * ext _ _ = _
      rw [sys_ef (U.F_odd m), neg_add_cancel]
    · show ef _ _ * ext _ _ + ext _ _ * ef _ _ = _
      rw [sys_ef (U.F_odd n), add_neg_cancel]
    · exact ef_ef U.Q_sq _ _
  fdfd := by
    rintro (m | m) (n | n)
    · show ext _ _ * ext _ _ + ext _ _ * ext _ _ = _
      rw [← ext_mul, ← ext_mul, ← ext_add, U.Fd_Fd, ext_zero]
    · show ext _ _ * efd _ _ + efd _ _ * ext _ _ = _
      rw [sys_efd (U.Fd_odd m), neg_add_cancel]
    · show efd _ _ * ext _ _ + ext _ _ * efd _ _ = _
      rw [sys_efd (U.Fd_odd n), add_neg_cancel]
    · exact efd_efd U.Q_sq _ _
  left := by
    rintro (m | m)
    · exact fn_left (vac_ext_zero (U.r_Fd m))
    · exact fn_left (vac_efd _ _)
  right := by
    rintro (m | m)
    · refine fn_right (?_ : ext _ (U.F m) *ᵥ vac _ U.c = 0)
      rw [ext_vac, U.F_c]; funext p; simp [vac]
    · exact fn_right (ef_vac _ _)

/-- `∑ z F†F`. -/
def pfree (U : Setup a b κ₁) (z : κ₁ → ℂ) : Matrix a a ℂ := ∑ m, z m • (U.Fd m * U.F m)
/-- `∑ x F + ∑ y F†`. -/
def plin (U : Setup a b κ₁) (x y : κ₁ → ℂ) : Matrix a a ℂ :=
  ∑ m, x m • U.F m + ∑ m, y m • U.Fd m

/-- The generator of the physical system. -/
def pgen (s : Piece' U κ₂) : Matrix a a ℂ :=
  s.L + pfree U s.z + ∑ c, s.D c * plin U (s.x c) (s.y c)

lemma ext_neg (X : Matrix a a ℂ) : ext (All κ₁ κ₂) (-X) = -ext _ X := map_neg (extHom _) X

lemma Q_free (z : κ₁ → ℂ) : U.Q * pfree U z = pfree U z * U.Q := by
  simp only [pfree, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, U.Fd_odd, neg_mul, mul_assoc, U.F_odd, mul_neg, neg_neg, mul_assoc]

lemma Q_plin (x y : κ₁ → ℂ) : U.Q * plin U x y = -(plin U x y * U.Q) := by
  simp only [plin, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    U.F_odd, U.Fd_odd, smul_neg, Finset.sum_neg_distrib, neg_add]

lemma Q_pgen (s : Piece' U κ₂) : U.Q * pgen s = pgen s * U.Q := by
  simp only [pgen, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Q_free, s.Q_L]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, s.Q_D, neg_mul, mul_assoc, Q_plin, mul_neg, neg_neg, mul_assoc]

lemma even_ef {X : Matrix a a ℂ} (h : U.Q * X = X * U.Q) (m : All κ₁ κ₂) :
    ef U.Q m * ext _ X = ext _ X * ef U.Q m := by
  rw [ef_ext (σ := 1) (by rw [h, one_smul]) m, one_smul]

lemma even_efd {X : Matrix a a ℂ} (h : U.Q * X = X * U.Q) (m : All κ₁ κ₂) :
    ext _ X * efd U.Q m = efd U.Q m * ext _ X := by
  rw [ext_efd (σ := 1) (by rw [h, one_smul]) m, one_smul]

lemma X_Q (s : Piece' U κ₂) : s.X * U.Q = s.σ • (U.Q * s.X) := by
  rw [s.Q_X, smul_smul, s.σ_sq, one_smul]

/-- The segment as the physical system with all added modes. -/
noncomputable def segA (s : Piece' U κ₂) : Seg (MA U κ₂) where
  L := ext _ (pgen s)
  z := el s.z s.z'
  C := s.C
  D c := ext _ (s.D c)
  α c := el (s.x c) (s.x' c)
  β c := el (-s.y c) (s.y' c)
  t := s.t
  X := ext _ s.X
  σ := s.σ
  t_nonneg := s.t_nonneg
  fL := even_ef (Q_pgen s)
  Lfd := even_efd (Q_pgen s)
  fD c m := by
    show ef _ _ * ext _ _ = -(ext _ _ * ef _ _)
    rw [sys_ef (s.Q_D c), neg_neg]
  Dfd c := sys_efd (s.Q_D c)
  fX := ef_ext s.Q_X
  Xfd := ext_efd (X_Q s)

/-- The auxiliary modes as part of the system. -/
def afree (U : Setup a b κ₁) (z : κ₂ → ℂ) : Big a κ₁ κ₂ :=
  ∑ m, z m • (efd U.Q (i₂ κ₁ m) * ef U.Q (i₂ κ₁ m))
/-- Linear combination of auxiliary modes. -/
def alin (U : Setup a b κ₁) (x y : κ₂ → ℂ) : Big a κ₁ κ₂ :=
  ∑ m, x m • ef U.Q (i₂ κ₁ m) + ∑ m, y m • efd U.Q (i₂ κ₁ m)

/-- The generator of impurity and auxiliary modes on the enlarged system. -/
def agen (s : Piece' U κ₂) : Big a κ₁ κ₂ :=
  ext _ s.L + afree U s.z' + ∑ c, ext _ (s.D c) * alin U (s.x' c) (s.y' c)

lemma ne12 (m : κ₁) (n : κ₂) : i₁ κ₂ m ≠ i₂ κ₁ n := by simp [i₁, i₂]

lemma gf_alin (x y : κ₂ → ℂ) (m : κ₁ ⊕ κ₁) : gf U κ₂ m * alin U x y = -(alin U x y * gf U κ₂ m) := by
  have h1 : ∀ n, gf U κ₂ m * ef U.Q (i₂ κ₁ n) = -(ef U.Q (i₂ κ₁ n) * gf U κ₂ m) := by
    intro n
    rcases m with m | m
    · exact sys_ef (U.F_odd m) _
    · exact eq_neg_of_add_eq_zero_left (ef_ef U.Q_sq _ _)
  have h2 : ∀ n, gf U κ₂ m * efd U.Q (i₂ κ₁ n) = -(efd U.Q (i₂ κ₁ n) * gf U κ₂ m) := by
    intro n
    rcases m with m | m
    · exact sys_efd (U.F_odd m) _
    · have := ef_car U.Q_sq (i₁ κ₂ m) (i₂ κ₁ n)
      rw [ite_eq_right (ne12 m n)] at this
      exact eq_neg_of_add_eq_zero_left this
  simp only [alin, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    h1, h2, smul_neg, Finset.sum_neg_distrib, neg_add]

lemma alin_gfd (x y : κ₂ → ℂ) (m : κ₁ ⊕ κ₁) :
    alin U x y * gfd U κ₂ m = -(gfd U κ₂ m * alin U x y) := by
  have h1 : ∀ n, ef U.Q (i₂ κ₁ n) * gfd U κ₂ m = -(gfd U κ₂ m * ef U.Q (i₂ κ₁ n)) := by
    intro n
    rcases m with m | m
    · show ef _ _ * ext _ _ = -(ext _ _ * ef _ _)
      rw [sys_ef (U.Fd_odd m), neg_neg]
    · have := ef_car U.Q_sq (i₂ κ₁ n) (i₁ κ₂ m)
      rw [ite_eq_right (ne12 m n).symm] at this
      exact eq_neg_of_add_eq_zero_left this
  have h2 : ∀ n, efd U.Q (i₂ κ₁ n) * gfd U κ₂ m = -(gfd U κ₂ m * efd U.Q (i₂ κ₁ n)) := by
    intro n
    rcases m with m | m
    · show efd _ _ * ext _ _ = -(ext _ _ * efd _ _)
      rw [sys_efd (U.Fd_odd m), neg_neg]
    · exact eq_neg_of_add_eq_zero_left (efd_efd U.Q_sq _ _)
  simp only [alin, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    h1, h2, smul_neg, Finset.sum_neg_distrib, neg_add]

lemma gf_afree (z : κ₂ → ℂ) (m : κ₁ ⊕ κ₁) : gf U κ₂ m * afree U z = afree U z * gf U κ₂ m := by
  have h1 : ∀ n, gf U κ₂ m * ef U.Q (i₂ κ₁ n) = -(ef U.Q (i₂ κ₁ n) * gf U κ₂ m) := by
    intro n
    have := gf_alin (U := U) (Pi.single n 1) 0 m
    simpa [alin, Pi.single_apply, ite_smul] using this
  have h2 : ∀ n, gf U κ₂ m * efd U.Q (i₂ κ₁ n) = -(efd U.Q (i₂ κ₁ n) * gf U κ₂ m) := by
    intro n
    have := gf_alin (U := U) 0 (Pi.single n 1) m
    simpa [alin, Pi.single_apply, ite_smul] using this
  simp only [afree, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, h2, neg_mul, mul_assoc, h1, mul_neg, neg_neg, mul_assoc]

lemma afree_gfd (z : κ₂ → ℂ) (m : κ₁ ⊕ κ₁) : afree U z * gfd U κ₂ m = gfd U κ₂ m * afree U z := by
  have h1 : ∀ n, ef U.Q (i₂ κ₁ n) * gfd U κ₂ m = -(gfd U κ₂ m * ef U.Q (i₂ κ₁ n)) := by
    intro n
    have := alin_gfd (U := U) (Pi.single n 1) 0 m
    simpa [alin, Pi.single_apply, ite_smul] using this
  have h2 : ∀ n, efd U.Q (i₂ κ₁ n) * gfd U κ₂ m = -(gfd U κ₂ m * efd U.Q (i₂ κ₁ n)) := by
    intro n
    have := alin_gfd (U := U) 0 (Pi.single n 1) m
    simpa [alin, Pi.single_apply, ite_smul] using this
  simp only [afree, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

lemma gf_sys {X : Matrix a a ℂ} {σ : ℂ} (h : ∀ m, U.F m * X = σ • (X * U.F m))
    (h' : U.Q * X = σ • (X * U.Q)) (m : κ₁ ⊕ κ₁) :
    gf U κ₂ m * ext _ X = σ • (ext _ X * gf U κ₂ m) := by
  rcases m with m | m
  · show ext _ _ * ext _ _ = σ • (ext _ _ * ext _ _)
    rw [← ext_mul, ← ext_mul, h, ext_smul]
  · exact ef_ext h' _

lemma sys_gfd {X : Matrix a a ℂ} {σ : ℂ} (h : ∀ m, X * U.Fd m = σ • (U.Fd m * X))
    (h' : X * U.Q = σ • (U.Q * X)) (m : κ₁ ⊕ κ₁) :
    ext _ X * gfd U κ₂ m = σ • (gfd U κ₂ m * ext _ X) := by
  rcases m with m | m
  · show ext _ _ * ext _ _ = σ • (ext _ _ * ext _ _)
    rw [← ext_mul, ← ext_mul, h, ext_smul]
  · exact ext_efd h' _

lemma gf_D (s : Piece' U κ₂) (c : Fin s.C) (m : κ₁ ⊕ κ₁) :
    gf U κ₂ m * ext _ (s.D c) = -(ext _ (s.D c) * gf U κ₂ m) := by
  rw [gf_sys (σ := -1) (fun m => by rw [s.F_D, smul_neg_one]) (by rw [s.Q_D, smul_neg_one]) m,
    smul_neg_one]

lemma D_gfd (s : Piece' U κ₂) (c : Fin s.C) (m : κ₁ ⊕ κ₁) :
    ext _ (s.D c) * gfd U κ₂ m = -(gfd U κ₂ m * ext _ (s.D c)) := by
  rw [sys_gfd (σ := -1) (fun m => by rw [s.D_Fd, smul_neg_one])
    (by rw [s.Q_D, smul_neg_one, neg_neg]) m, smul_neg_one]

/-- The segment as impurity and auxiliary modes, with the physical modes and their copy added. -/
noncomputable def segB (s : Piece' U κ₂) : Seg (MB U κ₂) where
  L := agen s
  z := Sum.elim s.z s.z
  C := s.C
  D c := ext _ (s.D c)
  α c := Sum.elim (s.x c) (s.x c)
  β c := Sum.elim (s.y c) (-s.y c)
  t := s.t
  X := ext _ s.X
  σ := s.σ
  t_nonneg := s.t_nonneg
  fL m := by
    show gf U κ₂ m * agen s = agen s * gf U κ₂ m
    have h0 : gf U κ₂ m * ext _ s.L = ext _ s.L * gf U κ₂ m := by
      rw [gf_sys (σ := 1) (fun m => by rw [s.F_L, one_smul]) (by rw [s.Q_L, one_smul]) m, one_smul]
    simp only [agen, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, h0, gf_afree]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, gf_D, neg_mul, mul_assoc, gf_alin, mul_neg, neg_neg, mul_assoc]
  Lfd m := by
    show agen s * gfd U κ₂ m = gfd U κ₂ m * agen s
    have h0 : ext _ s.L * gfd U κ₂ m = gfd U κ₂ m * ext _ s.L := by
      rw [sys_gfd (σ := 1) (fun m => by rw [s.L_Fd, one_smul]) (by rw [s.Q_L, one_smul]) m, one_smul]
    simp only [agen, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, h0, afree_gfd]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, alin_gfd, mul_neg, ← mul_assoc, D_gfd, neg_mul, neg_neg, mul_assoc]
  fD c m := gf_D s c m
  Dfd c m := D_gfd s c m
  fX := gf_sys s.F_X s.Q_X
  Xfd := sys_gfd s.X_Fd (X_Q s)

/-- Both groupings have the same generator. -/
lemma gen_eq (s : Piece' U κ₂) : gen (segA s) = gen (segB s) := by
  have e1 : ann (MA U κ₂) = fun α => ∑ m, α m • ef U.Q m := rfl
  have e2 : cre (MA U κ₂) = fun α => ∑ m, α m • efd U.Q m := rfl
  have e3 : ann (MB U κ₂) = fun α => ∑ m, α m • gf U κ₂ m := rfl
  have e4 : cre (MB U κ₂) = fun α => ∑ m, α m • gfd U κ₂ m := rfl
  have e5 : free (MA U κ₂) = fun α => ∑ m, α m • (efd U.Q m * ef U.Q m) := rfl
  have e6 : free (MB U κ₂) = fun α => ∑ m, α m • (gfd U κ₂ m * gf U κ₂ m) := rfl
  have hA : gen (segA s) = ext _ (pgen s) + ∑ m, el s.z s.z' m • (efd U.Q m * ef U.Q m) +
      ∑ c, ext _ (s.D c) * (∑ m, el (s.x c) (s.x' c) m • ef U.Q m +
        ∑ m, el (-s.y c) (s.y' c) m • efd U.Q m) := rfl
  have hB : gen (segB s) = agen s + ∑ m, Sum.elim s.z s.z m • (gfd U κ₂ m * gf U κ₂ m) +
      ∑ c, ext _ (s.D c) * (∑ m, Sum.elim (s.x c) (s.x c) m • gf U κ₂ m +
        ∑ m, Sum.elim (s.y c) (-s.y c) m • gfd U κ₂ m) := rfl
  rw [hA, hB]
  simp only [sum_all, Fintype.sum_sum_type, el, Sum.elim_inl, Sum.elim_inr, ofLex_toLex, gf, gfd,
    pgen, agen, afree, alin, pfree, plin, ext_add, ext_sum, ext_mul, ext_smul, mul_add,
    Finset.sum_add_distrib]
  abel

lemma full_eq (l : List (Piece' U κ₂)) : full (l.map segA) = full (l.map segB) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, full, ih, gen_eq]
    rfl

/-! ## Reduction to the small system -/

/-- The auxiliary modes on the small system. -/
def MS (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] : Modes (Matrix (b × Finset κ₂) (b × Finset κ₂) ℂ) κ₂ :=
  addModes U.q_sq (U.r ᵥ* U.J) U.c₀

/-- The segment for the small system. -/
noncomputable def segS (s : Piece' U κ₂) : Seg (MS U κ₂) where
  L := ext _ s.l
  z := s.z'
  C := s.C
  D c := ext _ (s.d c)
  α := s.x'
  β := s.y'
  t := s.t
  X := ext _ s.e
  σ := s.σ
  t_nonneg := s.t_nonneg
  fL m := by
    show ef _ _ * ext _ _ = ext _ _ * ef _ _
    rw [ef_ext (σ := 1) (by rw [s.q_l, one_smul]) m, one_smul]
  Lfd m := by
    show ext _ _ * efd _ _ = efd _ _ * ext _ _
    rw [ext_efd (σ := 1) (by rw [s.q_l, one_smul]) m, one_smul]
  fD c m := by
    show ef _ _ * ext _ _ = -(ext _ _ * ef _ _)
    rw [ef_ext (σ := -1) (by rw [s.q_d, smul_neg_one]) m, smul_neg_one]
  Dfd c m := by
    show ext _ _ * efd _ _ = -(efd _ _ * ext _ _)
    rw [ext_efd (σ := -1) (by rw [s.q_d, smul_neg_one, neg_neg]) m, smul_neg_one]
  fX := ef_ext s.q_e
  Xfd := ext_efd (by rw [s.q_e, smul_smul, s.σ_sq, one_smul])

/-- The auxiliary modes among all added modes. -/
def emb (κ₁ κ₂ : Type*) [LinearOrder κ₁] [LinearOrder κ₂] : κ₂ ↪o All κ₁ κ₂ :=
  OrderEmbedding.ofStrictMono (i₂ κ₁) Sum.Lex.inr_strictMono

/-- Embedding of the small system. -/
def JJ (U : Setup a b κ₁) (κ₂ : Type*) [Fintype κ₂] [LinearOrder κ₂] : Matrix (a × Finset (All κ₁ κ₂)) (b × Finset κ₂) ℂ := U.J ⊗ₖ sub (emb κ₁ κ₂)

lemma ext_JJ {X : Matrix a a ℂ} {x : Matrix b b ℂ} (h : X * U.J = U.J * x) :
    ext _ X * JJ U κ₂ = JJ U κ₂ * ext _ x := by
  rw [ext, ext, JJ, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul, Matrix.mul_one]

lemma ef_JJ (m : κ₂) : ef U.Q (i₂ κ₁ m) * JJ U κ₂ = JJ U κ₂ * ef U.q m := by
  have := jw_sub (emb κ₁ κ₂) m
  rw [ef, ef, JJ, ← mul_kronecker_mul, ← mul_kronecker_mul, U.Q_J]
  exact congrArg _ this

lemma efd_JJ (m : κ₂) : efd U.Q (i₂ κ₁ m) * JJ U κ₂ = JJ U κ₂ * efd U.q m := by
  have := jwH_sub (emb κ₁ κ₂) m
  rw [efd, efd, JJ, ← mul_kronecker_mul, ← mul_kronecker_mul, U.Q_J]
  exact congrArg _ this

lemma gen_JJ (s : Piece' U κ₂) : agen s * JJ U κ₂ = JJ U κ₂ * gen (segS s) := by
  have hS : gen (segS s) = ext _ s.l + ∑ m, s.z' m • (efd U.q m * ef U.q m) +
      ∑ c, ext _ (s.d c) * (∑ m, s.x' c m • ef U.q m + ∑ m, s.y' c m • efd U.q m) := rfl
  rw [hS, agen]
  simp only [afree, alin, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ext_JJ s.L_J, efd_JJ, ef_JJ]
  simp only [← Matrix.mul_assoc, efd_JJ, ext_JJ (s.D_J _)]

lemma bare_JJ (l : List (Piece' U κ₂)) :
    bareC (l.map segB) * JJ U κ₂ = JJ U κ₂ * full (l.map segS) := by
  induction l with
  | nil => simp [bareC, full]
  | cons s l ih =>
    simp only [List.map_cons, bareC, full]
    have h1 : exp ((s.t : ℂ) • agen s) * JJ U κ₂ = JJ U κ₂ * exp ((s.t : ℂ) • gen (segS s)) :=
      exp_intertwine (by rw [Matrix.smul_mul, gen_JJ, Matrix.mul_smul])
    have h2 : ext _ s.X * JJ U κ₂ = JJ U κ₂ * ext _ s.e := ext_JJ s.X_J
    show ext _ s.X * exp ((s.t : ℂ) • agen s) * _ * _ = _ * (ext _ s.e * exp _ * _)
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, Matrix.mul_assoc (ext _ s.X), h1,
      ← Matrix.mul_assoc, h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rfl

lemma JJ_vac (v : b → ℂ) : JJ U κ₂ *ᵥ vac _ v = vac _ (U.J *ᵥ v) := by
  funext ⟨i, S⟩
  have h : (JJ U κ₂ *ᵥ vac _ v) (i, S) = ∑ p : b × Finset κ₂,
    U.J i p.1 * sub (emb κ₁ κ₂) S p.2 * (if p.2 = ∅ then v p.1 else 0) := rfl
  have h2 : vac (All κ₁ κ₂) (U.J *ᵥ v) (i, S) = if S = ∅ then ∑ k, U.J i k * v k else 0 := rfl
  rw [h, Fintype.sum_prod_type, h2]
  have : ∀ k, ∑ T, U.J i k * sub (emb κ₁ κ₂) S T * (if T = ∅ then v k else 0) =
      if S = ∅ then U.J i k * v k else 0 := by
    intro k
    rw [Finset.sum_eq_single ∅ (fun l _ hl => by simp [hl]) (by simp)]
    by_cases hS : S = ∅ <;> simp [sub, hS]
  simp only [this]
  split_ifs <;> simp

lemma vac_JJ (r : a → ℂ) : vac _ r ᵥ* JJ U κ₂ = vac _ (r ᵥ* U.J) := by
  funext ⟨j, T⟩
  have h : (vac _ r ᵥ* JJ U κ₂) (j, T) = ∑ p : a × Finset (All κ₁ κ₂),
    (if p.2 = ∅ then r p.1 else 0) * (U.J p.1 j * sub (emb κ₁ κ₂) p.2 T) := rfl
  have h2 : vac κ₂ (r ᵥ* U.J) (j, T) = if T = ∅ then ∑ k, r k * U.J k j else 0 := rfl
  rw [h, Fintype.sum_prod_type, h2]
  have : ∀ k, ∑ S, (if S = ∅ then r k else 0) * (U.J k j * sub (emb κ₁ κ₂) S T) =
      if T = ∅ then r k * U.J k j else 0 := by
    intro k
    rw [Finset.sum_eq_single ∅ (fun l _ hl => by simp [hl]) (by simp)]
    by_cases hT : T = ∅
    · simp [sub, hT]
    · have : (∅ : Finset (All κ₁ κ₂)) ≠ T.map (emb κ₁ κ₂).toEmbedding := by
        intro h'; exact hT (Finset.map_eq_empty.mp h'.symm)
      simp [sub, hT, this]
  simp only [this]
  split_ifs <;> simp

/-- The value of the small model. -/
lemma small_eq (l : List (Piece' U κ₂)) :
    (MB U κ₂).φ (bareC (l.map segB)) = (MS U κ₂).φ (full (l.map segS)) := by
  show fn (vac _ U.r) (vac _ U.c) _ = fn (vac _ (U.r ᵥ* U.J)) (vac _ U.c₀) _
  rw [fn_apply, fn_apply, U.c_eq, ← JJ_vac, mulVec_mulVec, bare_JJ, ← mulVec_mulVec,
    dotProduct_mulVec, vac_JJ]

/-! ## The kernel of the pair cancels -/

lemma pair_two (x y : κ₁ → ℂ) : pair (Sum.elim x x) (Sum.elim y (-y)) = 0 := pair_opposite x y

lemma into_zero (l : List (Piece' U κ₂)) : ∀ v : κ₁ → ℂ, Into 0 (Sum.elim v v) (l.map segB) := by
  induction l with
  | nil => intro v; trivial
  | cons s l ih =>
    intro v
    have e : ∀ u : ℝ, flow (segB s) ((segB s).σ • Sum.elim v v) u =
        Sum.elim (fun m => s.σ * v m * Complex.exp (u * s.z m))
          (fun m => s.σ * v m * Complex.exp (u * s.z m)) := by
      intro u; funext m; rcases m with m | m <;> rfl
    refine ⟨fun c u _ => ?_, ?_⟩
    · rw [e]; exact (by rw [show (segB s).β c = Sum.elim (s.y c) (-s.y c) from rfl, pair_two]; simp)
    · rw [e]; exact ih _

lemma kb_zero (l : List (Piece' U κ₂)) : KB 0 (l.map segB) := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    have e : ∀ (c : Fin (segB s).C) (u : ℝ), flow (segB s) ((segB s).α c) u =
        Sum.elim (fun m => s.x c m * Complex.exp (u * s.z m))
          (fun m => s.x c m * Complex.exp (u * s.z m)) := by
      intro c u; funext m; rcases m with m | m <;> rfl
    refine ⟨fun c u _ => ⟨fun c' => ?_, ?_⟩, ih⟩
    · rw [e]
      exact (by rw [show (segB s).β c' = Sum.elim (s.y c') (-s.y c') from rfl, pair_two]; simp)
    · rw [e]; exact into_zero l _

variable [Nonempty a]

/-- **The bath can be exchanged for auxiliary modes.** -/
theorem exchange (l : List (Piece' U κ₂)) {Z η : ℝ} (hZ : 0 ≤ Z) (hη : 0 ≤ η)
    (hsys : ∀ Y, SysWord (l.map segA) Y → ‖(MA U κ₂).φ Y‖ ≤ Z) (hK : KB η (l.map segA)) :
    ‖(MS U κ₂).φ (full (l.map segS)) - (MA U κ₂).φ (bareC (l.map segA))‖ ≤
      Z * (Real.exp (η * Wt (l.map segA) ^ 2) - 1) := by
  have h1 := mode_stability (M := MA U κ₂) (continuous_fn _ _) (l.map segA) hZ hη hsys hK
  have h2 := zero_kernel (M := MB U κ₂) (continuous_fn _ _) (l.map segB) (by
    intro s hs c
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    exact (norm_ext_le _).trans (p.norm_D c)) (kb_zero l)
  rw [← small_eq, ← h2, ← full_eq]
  exact h1

end ImpurityComplexity.Exchange
