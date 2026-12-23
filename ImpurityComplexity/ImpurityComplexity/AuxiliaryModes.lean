import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Basic
import ImpurityComplexity.ExpLemmas
import Mathlib.Tactic

/-!
# Auxiliary modes reproduce a separable causal kernel exactly

`⟨0| T_{n-1} ⋯ T_0 |0⟩ = exp(-∑_{b<a} x_a α_a λ^(a-b) β_b y_b)`, by induction on the slices.

The setting is a complete normed `ℂ`-algebra containing odd elements `x a`, `y a` and an auxiliary
mode `f, fd`. The vacuum matrix element is written with the vacuum projector `P = f * fd`:
`⟨0|X|0⟩ = E` is the statement `P * X * P = E * P`. Slices are indexed from `0`. A kernel with
several exponentials, causal or anticausal, uses one mode per exponential (`AuxModes`).
-/

set_option linter.unusedSectionVars false

namespace ImpurityComplexity

open NormedSpace

/-- Anticommutation. -/
def Anti {A : Type*} [Ring A] (u v : A) : Prop := u * v = -(v * u)

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
lemma Anti.symm {u v : A} (h : Anti u v) : Anti v u := by
  unfold Anti at *; rw [h, neg_neg]

omit [NormedAlgebra ℂ A] in
lemma Anti.zero_right (u : A) : Anti u 0 := by simp [Anti]

omit [NormedAlgebra ℂ A] in
lemma Anti.add_right {u v w : A} (h : Anti u v) (h' : Anti u w) : Anti u (v + w) := by
  unfold Anti at *; rw [mul_add, add_mul, h, h']; abel

lemma Anti.smul_right {u v : A} (h : Anti u v) (c : ℂ) : Anti u (c • v) := by
  unfold Anti at *; rw [mul_smul_comm, smul_mul_assoc, h, smul_neg]

lemma Anti.sq_zero {u : A} (h : Anti u u) : u * u = 0 := by
  unfold Anti at h
  have h2 : (2 : ℂ) • (u * u) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [NormedAlgebra ℂ A] in
/-- An odd element commutes with a product of two odd elements. -/
lemma Anti.commute_mul {u v w : A} (h : Anti u v) (h' : Anti u w) : Commute u (v * w) := by
  unfold Anti at *
  show u * (v * w) = v * w * u
  rw [← mul_assoc, h, neg_mul, mul_assoc, h', mul_neg, neg_neg, mul_assoc]

/-- The exponential of a square-zero element. -/
lemma exp_of_sq_zero {x : A} (h : x * x = 0) : exp x = 1 + x := by
  rw [exp_eq_tsum ℂ]
  show ∑' n : ℕ, ((n.factorial : ℂ))⁻¹ • x ^ n = 1 + x
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by simp at hn; omega⟩
    rw [pow_add, pow_two, h, zero_mul, smul_zero]

end

/-- An auxiliary mode anticommuting with two families of odd elements. -/
structure AuxMode (A : Type*) [Ring A] where
  x : ℕ → A
  y : ℕ → A
  f : A
  fd : A
  xx : ∀ a b, Anti (x a) (x b)
  xy : ∀ a b, Anti (x a) (y b)
  yy : ∀ a b, Anti (y a) (y b)
  fx : ∀ a, Anti f (x a)
  fy : ∀ a, Anti f (y a)
  fdx : ∀ a, Anti fd (x a)
  fdy : ∀ a, Anti fd (y a)
  ff : f * f = 0
  fdfd : fd * fd = 0
  car : f * fd + fd * f = 1

namespace AuxMode
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (m : AuxMode A) (α β : ℕ → ℂ) (lam : ℂ)

/-- Vacuum projector `|0⟩⟨0|`. -/
def P : A := m.f * m.fd

/-- `T_a = λ^(f†f) exp(-β_a f† y_a) exp(α_a x_a f)`, with `λ^(f†f) = 1 + (λ-1) f†f`. -/
noncomputable def T (a : ℕ) : A :=
  (1 + (lam - 1) • (m.fd * m.f)) * exp (-(β a • (m.fd * m.y a))) * exp (α a • (m.x a * m.f))

/-- `T_{n-1} ⋯ T_0`. -/
noncomputable def W : ℕ → A
  | 0 => 1
  | n + 1 => m.T α β lam n * W n

/-- The Grassmann action `-∑_{b<a<n} x_a α_a λ^(a-b) β_b y_b`. -/
noncomputable def action (n : ℕ) : A :=
  -∑ a ∈ Finset.range n, ∑ b ∈ Finset.range a,
    (α a * lam ^ (a - b) * β b) • (m.x a * m.y b)

/-- The current carried by the occupied auxiliary mode on arrival at slice `n`. -/
noncomputable def J (n : ℕ) : A :=
  -∑ b ∈ Finset.range n, (lam ^ (n - b) * β b) • m.y b

lemma J_succ (n : ℕ) : m.J β lam (n + 1) = lam • (m.J β lam n - β n • m.y n) := by
  unfold J
  rw [Finset.sum_range_succ, smul_sub, smul_neg, Finset.smul_sum, neg_add, sub_eq_add_neg]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have : n + 1 - b = (n - b) + 1 := by have := Finset.mem_range.mp hb; omega
    rw [this, pow_succ, smul_smul]; ring_nf
  · simp [smul_smul]

lemma action_succ (n : ℕ) :
    m.action α β lam (n + 1) = m.action α β lam n + α n • (m.x n * m.J β lam n) := by
  unfold action J
  rw [Finset.sum_range_succ, neg_add]
  congr 1
  rw [mul_neg, smul_neg, Finset.mul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_smul]; ring_nf

lemma anti_J {u : A} (h : ∀ a, Anti u (m.y a)) (n : ℕ) : Anti u (m.J β lam n) := by
  induction n with
  | zero => simpa [J] using Anti.zero_right u
  | succ n ih =>
    rw [J_succ, sub_eq_add_neg, ← neg_smul]
    exact (ih.add_right ((h n).smul_right _)).smul_right _

lemma commute_action {u : A} (hx : ∀ a, Anti u (m.x a)) (hy : ∀ a, Anti u (m.y a)) (n : ℕ) :
    Commute u (m.action α β lam n) := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    rw [action_succ]
    exact ih.add_right (((hx n).commute_mul (m.anti_J β lam hy n)).smul_right _)

variable [CompleteSpace A]

/-- State after `n` slices: vacuum amplitude `exp S_n`, occupied amplitude `exp S_n * J_n`. -/
theorem state (n : ℕ) :
    m.W α β lam n * m.P = exp (m.action α β lam n) * m.P
      + m.fd * (exp (m.action α β lam n) * m.J β lam n) * m.P := by
  induction n with
  | zero => simp [W, action, J]
  | succ n ih =>
    set J := m.J β lam n with hJ
    set E := exp (m.action α β lam n) with hE
    set E' := exp (m.action α β lam (n + 1)) with hE'
    have cE : ∀ u : A, (∀ a, Anti u (m.x a)) → (∀ a, Anti u (m.y a)) → Commute u E :=
      fun u hx hy => (m.commute_action α β lam hx hy n).exp_right
    have cE' : ∀ u : A, (∀ a, Anti u (m.x a)) → (∀ a, Anti u (m.y a)) → Commute u E' :=
      fun u hx hy => (m.commute_action α β lam hx hy (n + 1)).exp_right
    have hyx : ∀ a b, Anti (m.y a) (m.x b) := fun a b => (m.xy b a).symm
    have cfE := cE m.f m.fx m.fy
    have cfE' := cE' m.f m.fx m.fy
    have cxE := cE (m.x n) (m.xx n) (m.xy n)
    have cyE' := cE' (m.y n) (hyx n) (m.yy n)
    have axJ : Anti (m.x n) J := m.anti_J β lam (m.xy n) n
    have afJ : Anti m.f J := m.anti_J β lam m.fy n
    have ayJ : ∀ a, Anti (m.y a) J := fun a => m.anti_J β lam (m.yy a) n
    have hJJ : J * J = 0 := (m.anti_J β lam (fun a => (ayJ a).symm) n).sq_zero
    have hxx := (m.xx n n).sq_zero
    have hyy := (m.yy n n).sq_zero
    have hff := m.ff
    have hdd := m.fdfd
    have hfP : m.f * m.P = 0 := by simp [P, ← mul_assoc, hff]
    have hfdf : m.f * m.fd = 1 - m.fd * m.f := eq_sub_of_add_eq m.car
    -- `exp S_{n+1} = exp S_n (1 + α x J)`
    have hXJ : (α n • (m.x n * J)) * (α n • (m.x n * J)) = 0 := by
      have : m.x n * J * (m.x n * J) = 0 := by
        rw [mul_assoc, ← mul_assoc J, axJ.symm, neg_mul, mul_assoc (m.x n) J, hJJ]; simp
      rw [smul_mul_smul_comm, this, smul_zero]
    have hEE' : E' = E * (1 + α n • (m.x n * J)) := by
      have hc : Commute (m.action α β lam n) (α n • (m.x n * J)) := by
        have h1 : Commute (m.x n) (m.action α β lam n) :=
          m.commute_action α β lam (m.xx n) (m.xy n) n
        have h2 : Commute J (m.action α β lam n) :=
          m.commute_action α β lam (fun a => (m.anti_J β lam (m.xy a) n).symm)
            (fun a => (ayJ a).symm) n
        exact ((h1.mul_left h2).symm).smul_right _
      rw [hE', action_succ, exp_add_commute hc, exp_of_sq_zero hXJ]
    have hEJ : E' * J = E * J := by
      rw [hEE', mul_assoc, add_mul, one_mul, smul_mul_assoc, mul_assoc (m.x n), hJJ]; simp
    -- the two exponentials in `T_n`
    have hX : (α n • (m.x n * m.f)) * (α n • (m.x n * m.f)) = 0 := by
      have : m.x n * m.f * (m.x n * m.f) = 0 := by
        rw [mul_assoc, ← mul_assoc m.f, m.fx n, neg_mul, mul_assoc (m.x n) m.f, hff]; simp
      rw [smul_mul_smul_comm, this, smul_zero]
    have hY : (-(β n • (m.fd * m.y n))) * (-(β n • (m.fd * m.y n))) = 0 := by
      have : m.fd * m.y n * (m.fd * m.y n) = 0 := by
        rw [mul_assoc, ← mul_assoc (m.y n), (m.fdy n).symm, neg_mul, mul_assoc m.fd (m.y n), hyy]
        simp
      rw [neg_mul_neg, smul_mul_smul_comm, this, smul_zero]
    have k1 : m.f * (E * m.P) = 0 := by rw [← mul_assoc, cfE.eq, mul_assoc, hfP, mul_zero]
    have k1' : m.f * (E' * m.P) = 0 := by rw [← mul_assoc, cfE'.eq, mul_assoc, hfP, mul_zero]
    have k2 : m.f * (m.fd * (E * J) * m.P) = E * J * m.P := by
      have : m.f * (E * J * m.P) = 0 := by
        rw [← mul_assoc, ← mul_assoc, cfE.eq, mul_assoc E, afJ, mul_neg, neg_mul, mul_assoc E,
          mul_assoc J, hfP]; simp
      rw [mul_assoc m.fd, ← mul_assoc m.f, hfdf, sub_mul, one_mul, mul_assoc m.fd, this]; simp
    have hEx : E * J * m.P = E * (J * m.P) := mul_assoc _ _ _
    -- step 1: annihilate
    have s1 : exp (α n • (m.x n * m.f)) * (E * m.P + m.fd * (E * J) * m.P)
        = E' * m.P + m.fd * (E' * J) * m.P := by
      rw [exp_of_sq_zero hX, add_mul, one_mul, smul_mul_assoc, mul_assoc (m.x n), mul_add, k1, k2,
        zero_add, hEJ, hEE', mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc (m.x n), ← mul_assoc (m.x n), cxE.eq, ← mul_assoc E]
      abel
    -- step 2: create
    have s2 : exp (-(β n • (m.fd * m.y n))) * (E' * m.P + m.fd * (E' * J) * m.P)
        = E' * m.P + m.fd * (E' * (J - β n • m.y n)) * m.P := by
      have t : m.fd * m.y n * (m.fd * (E' * J) * m.P) = 0 := by
        have : m.fd * m.y n * m.fd = 0 := by
          rw [mul_assoc, (m.fdy n).symm, mul_neg, ← mul_assoc, hdd]; simp
        rw [← mul_assoc, ← mul_assoc, this]; simp
      have t2 : m.fd * m.y n * (E' * m.P) = m.fd * (E' * m.y n) * m.P := by
        rw [← cyE'.eq]; simp only [mul_assoc]
      rw [exp_of_sq_zero hY, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_add, t, t2, add_zero,
        mul_sub, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
      abel
    -- step 3: damp
    have s3 : (1 + (lam - 1) • (m.fd * m.f)) * (E' * m.P + m.fd * (E' * (J - β n • m.y n)) * m.P)
        = E' * m.P + m.fd * (E' * m.J β lam (n + 1)) * m.P := by
      have t : m.fd * m.f * (m.fd * (E' * (J - β n • m.y n)) * m.P)
          = m.fd * (E' * (J - β n • m.y n)) * m.P := by
        have : m.fd * m.f * m.fd = m.fd := by
          rw [mul_assoc, hfdf, mul_sub, mul_one, ← mul_assoc, hdd]; simp
        rw [← mul_assoc, ← mul_assoc, this]
      rw [J_succ, add_mul, one_mul, smul_mul_assoc, mul_add, mul_assoc m.fd m.f (E' * m.P), k1',
        mul_zero, zero_add, t, mul_smul_comm, mul_smul_comm, smul_mul_assoc, sub_smul, one_smul]
      abel
    calc m.W α β lam (n + 1) * m.P
        = m.T α β lam n * (m.W α β lam n * m.P) := by rw [W, mul_assoc]
      _ = (1 + (lam - 1) • (m.fd * m.f)) * (exp (-(β n • (m.fd * m.y n))) *
            (exp (α n • (m.x n * m.f)) * (E * m.P + m.fd * (E * J) * m.P))) := by
          rw [ih, T]; simp only [mul_assoc]
      _ = _ := by rw [s1, s2, s3]

/-- **One causal mode.**
    `⟨0| T_{n-1} ⋯ T_0 |0⟩ = exp(-∑_{b<a} x_a α_a λ^(a-b) β_b y_b)`.
    Anticausal kernels are the same statement with the roles of `x` and `y` exchanged. -/
theorem vacuum_identity (n : ℕ) :
    m.P * m.W α β lam n * m.P = exp (m.action α β lam n) * m.P := by
  have h1 : m.P * m.fd = 0 := by simp [P, mul_assoc, m.fdfd]
  have hff : m.f * m.fd = 1 - m.fd * m.f := eq_sub_of_add_eq m.car
  have h2 : m.P * m.P = m.P := by
    have : m.fd * (m.f * m.fd) = m.fd := by
      rw [hff, mul_sub, mul_one, ← mul_assoc, m.fdfd]; simp
    simp only [P]; rw [mul_assoc, this]
  have h3 : Commute m.P (exp (m.action α β lam n)) :=
    ((m.commute_action α β lam m.fx m.fy n).mul_left
      (m.commute_action α β lam m.fdx m.fdy n)).exp_right
  rw [mul_assoc, state, mul_add, ← mul_assoc, h3.eq, mul_assoc, h2]
  rw [← mul_assoc m.P, ← mul_assoc m.P, h1]; simp

end AuxMode

/-! ## Any number of modes

Each exponential `k` of the kernel gets its own mode `f_k`. An anticausal mode is one whose `x`
family is `d` and whose `y` family is `d̄`, so the statement below covers the whole kernel.
`K` modes give auxiliary dimension `2^K`. -/

/-- Even bilinears from which every object of a mode is built. -/
inductive AuxMode.Gen {A : Type*} [Ring A] (m : AuxMode A) : A → Prop
  | fdf : Gen m (m.fd * m.f)
  | ffd : Gen m (m.f * m.fd)
  | fdy (a : ℕ) : Gen m (m.fd * m.y a)
  | xf (a : ℕ) : Gen m (m.x a * m.f)
  | xy (a b : ℕ) : Gen m (m.x a * m.y b)

/-- Modes whose odd elements anticommute with those of every other mode. -/
structure AuxModes (A : Type*) [Ring A] where
  m : ℕ → AuxMode A
  xx : ∀ k l, k ≠ l → ∀ a b, Anti ((m k).x a) ((m l).x b)
  xy : ∀ k l, k ≠ l → ∀ a b, Anti ((m k).x a) ((m l).y b)
  yy : ∀ k l, k ≠ l → ∀ a b, Anti ((m k).y a) ((m l).y b)
  fx : ∀ k l, k ≠ l → ∀ a, Anti (m k).f ((m l).x a)
  fy : ∀ k l, k ≠ l → ∀ a, Anti (m k).f ((m l).y a)
  fdx : ∀ k l, k ≠ l → ∀ a, Anti (m k).fd ((m l).x a)
  fdy : ∀ k l, k ≠ l → ∀ a, Anti (m k).fd ((m l).y a)
  ff : ∀ k l, k ≠ l → Anti (m k).f (m l).f
  ffd : ∀ k l, k ≠ l → Anti (m k).f (m l).fd
  fdfd : ∀ k l, k ≠ l → Anti (m k).fd (m l).fd

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
lemma AuxModes.gen_commute (M : AuxModes A) {k l : ℕ} (h : k ≠ l) {u v : A}
    (hu : (M.m k).Gen u) (hv : (M.m l).Gen v) : Commute u v := by
  have h' := h.symm
  have bi : ∀ {p q r s : A}, Anti p r → Anti p s → Anti q r → Anti q s → Commute (p * q) (r * s) :=
    fun h1 h2 h3 h4 => (h1.commute_mul h2).mul_left (h3.commute_mul h4)
  have xx := M.xx k l h
  have xy := M.xy k l h
  have yy := M.yy k l h
  have fx := M.fx k l h
  have fy := M.fy k l h
  have fdx := M.fdx k l h
  have fdy := M.fdy k l h
  have ff := M.ff k l h
  have ffd := M.ffd k l h
  have fdfd := M.fdfd k l h
  have yx : ∀ a b, Anti ((M.m k).y a) ((M.m l).x b) := fun a b => (M.xy l k h' b a).symm
  have xf : ∀ a, Anti ((M.m k).x a) (M.m l).f := fun a => (M.fx l k h' a).symm
  have yf : ∀ a, Anti ((M.m k).y a) (M.m l).f := fun a => (M.fy l k h' a).symm
  have xfd : ∀ a, Anti ((M.m k).x a) (M.m l).fd := fun a => (M.fdx l k h' a).symm
  have yfd : ∀ a, Anti ((M.m k).y a) (M.m l).fd := fun a => (M.fdy l k h' a).symm
  have fdf : Anti (M.m k).fd (M.m l).f := (M.ffd l k h').symm
  cases hu <;> cases hv <;> apply bi <;> solve_by_elim

namespace AuxMode
variable (m : AuxMode A) (α β : ℕ → ℂ) (lam : ℂ)

omit [NormedAlgebra ℂ A] in
lemma commute_P {u : A} (h : ∀ g, m.Gen g → Commute u g) : Commute u m.P := h _ .ffd

lemma commute_action' {u : A} (h : ∀ g, m.Gen g → Commute u g) (n : ℕ) :
    Commute u (m.action α β lam n) :=
  (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (h _ (.xy a b)).smul_right _).neg_right

variable [CompleteSpace A]

omit [CompleteSpace A] in
lemma commute_T {u : A} (h : ∀ g, m.Gen g → Commute u g) (a : ℕ) : Commute u (m.T α β lam a) :=
  (((Commute.one_right u).add_right ((h _ .fdf).smul_right _)).mul_right
    (commute_exp ((h _ (.fdy a)).smul_right _).neg_right)).mul_right
    (commute_exp ((h _ (.xf a)).smul_right _))

lemma commute_W {u : A} (h : ∀ g, m.Gen g → Commute u g) (n : ℕ) : Commute u (m.W α β lam n) := by
  induction n with
  | zero => exact Commute.one_right u
  | succ n ih => exact (m.commute_T α β lam h n).mul_right ih

end AuxMode

namespace AuxModes
variable (M : AuxModes A) (α β : ℕ → ℕ → ℂ) (lam : ℕ → ℂ)

/-- Joint vacuum projector of the first `K` modes. -/
def P : ℕ → A
  | 0 => 1
  | K + 1 => (M.m K).P * P K

/-- Total action of the first `K` modes: a separable kernel. -/
noncomputable def action (K n : ℕ) : A :=
  ∑ k ∈ Finset.range K, (M.m k).action (α k) (β k) (lam k) n

/-- Transfer operator of slice `a` for the first `K` modes. -/
noncomputable def T (a : ℕ) : ℕ → A
  | 0 => 1
  | K + 1 => (M.m K).T (α K) (β K) (lam K) a * T a K

/-- `T_{n-1} ⋯ T_0` for the first `K` modes. -/
noncomputable def W (K : ℕ) : ℕ → A
  | 0 => 1
  | n + 1 => M.T α β lam n K * W K n

variable [CompleteSpace A]

omit [CompleteSpace A] in
lemma commute_P {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) :
    Commute u (M.P K) := by
  induction K with
  | zero => exact Commute.one_right u
  | succ K ih =>
    exact ((M.m K).commute_P (h K (by omega))).mul_right (ih fun k hk => h k (by omega))

lemma commute_T {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) (a : ℕ) :
    Commute u (M.T α β lam a K) := by
  induction K with
  | zero => exact Commute.one_right u
  | succ K ih =>
    exact ((M.m K).commute_T _ _ _ (h K (by omega)) a).mul_right (ih fun k hk => h k (by omega))

lemma commute_W {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) (n : ℕ) :
    Commute u (M.W α β lam K n) := by
  induction n with
  | zero => exact Commute.one_right u
  | succ n ih => exact (M.commute_T α β lam h n).mul_right ih

omit [CompleteSpace A] in
lemma commute_action {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) (n : ℕ) :
    Commute u (M.action α β lam K n) :=
  Commute.sum_right _ _ _ fun k hk =>
    (M.m k).commute_action' _ _ _ (h k (Finset.mem_range.mp hk)) n

/-- The joint contraction factorizes over modes. -/
lemma W_succ (K n : ℕ) :
    M.W α β lam (K + 1) n = (M.m K).W (α K) (β K) (lam K) n * M.W α β lam K n := by
  induction n with
  | zero => simp [W, AuxMode.W]
  | succ n ih =>
    have hc : Commute ((M.m K).W (α K) (β K) (lam K) n) (M.T α β lam n K) :=
      M.commute_T α β lam (fun k hk g hg => ((M.m K).commute_W _ _ _
        (fun g' hg' => M.gen_commute (by omega) hg hg') n).symm) n
    simp only [W, AuxMode.W, T] at ih ⊢
    rw [ih, mul_assoc, ← mul_assoc (M.T α β lam n K), ← hc.eq]
    simp only [mul_assoc]

/-- **All modes.** The `2^K`-dimensional auxiliary contraction reproduces the Gaussian
    weight of a `K`-term separable causal kernel exactly. -/
theorem vacuum_identity (K n : ℕ) :
    M.P K * M.W α β lam K n * M.P K = exp (M.action α β lam K n) * M.P K := by
  induction K with
  | zero =>
    have : M.W α β lam 0 n = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [W, T, ih]
    simp [P, action, this]
  | succ K ih =>
    have gc : ∀ k < K, ∀ g g', (M.m k).Gen g → (M.m K).Gen g' → Commute g g' :=
      fun k hk g g' hg hg' => M.gen_commute (by omega) hg hg'
    have c1 : Commute ((M.m K).W (α K) (β K) (lam K) n) (M.P K) :=
      M.commute_P fun k hk g hg =>
        ((M.m K).commute_W _ _ _ (fun g' hg' => gc k hk g g' hg hg') n).symm
    have c0 : ∀ k < K, ∀ g, (M.m k).Gen g → Commute (M.m K).P g := fun k hk g hg =>
      ((M.m K).commute_P fun g' hg' => gc k hk g g' hg hg').symm
    have c2 : Commute (M.m K).P (M.W α β lam K n) := M.commute_W α β lam c0 n
    have c3 : Commute (M.m K).P (M.P K) := M.commute_P c0
    have c4 : Commute (M.m K).P (exp (M.action α β lam K n)) :=
      commute_exp (M.commute_action α β lam c0 n)
    have c5 : Commute ((M.m K).action (α K) (β K) (lam K) n) (M.action α β lam K n) :=
      M.commute_action α β lam (fun k hk g hg =>
        ((M.m K).commute_action' _ _ _ (fun g' hg' => gc k hk g g' hg hg') n).symm) n
    have hS : M.action α β lam (K + 1) n =
        (M.m K).action (α K) (β K) (lam K) n + M.action α β lam K n := by
      rw [action, Finset.sum_range_succ, add_comm]; rfl
    have h1 := (M.m K).vacuum_identity (α K) (β K) (lam K) n
    rw [W_succ, hS, exp_add_commute c5]
    simp only [P]
    set p := (M.m K).P
    set q := M.P K
    set w := (M.m K).W (α K) (β K) (lam K) n
    set v := M.W α β lam K n
    set e := exp ((M.m K).action (α K) (β K) (lam K) n)
    set r := exp (M.action α β lam K n)
    calc p * q * (w * v) * (p * q) = p * (q * w) * (v * p) * q := by simp only [mul_assoc]
      _ = p * w * (q * p) * (v * q) := by rw [← c1.eq, ← c2.eq]; simp only [mul_assoc]
      _ = p * w * p * (q * v * q) := by rw [← c3.eq]; simp only [mul_assoc]
      _ = e * (p * r) * q := by rw [h1, ih]; simp only [mul_assoc]
      _ = e * r * (p * q) := by rw [c4.eq]; simp only [mul_assoc]

end AuxModes
end

end ImpurityComplexity
