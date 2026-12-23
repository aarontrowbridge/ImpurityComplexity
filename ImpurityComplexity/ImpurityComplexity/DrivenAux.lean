import ImpurityComplexity.AuxiliaryModes

/-!
# Auxiliary modes with a frequency factor that depends on the slice

`AuxMode.vacuum_identity` with a factor `λ_a` for slice `a`: the kernel `λ^(a-b)` becomes the
product `∏_{b ≤ c < a} λ_c` (`AuxMode.vacuum_identityD` for one mode, `AuxModes.vacuum_identityD`
for several). For `λ_c = exp z_c` the product is `exp (∑_{b ≤ c < a} z_c)` (`lamProd_exp`): a mode
whose frequency follows a drive contributes the phase accumulated between the two slices. For a
constant factor the statements are those of `AuxiliaryModes` (`actionD_const`).
-/

set_option linter.unusedSectionVars false

namespace ImpurityComplexity

open NormedSpace

/-- `∏_{b ≤ c < a} λ_c`. -/
def lamProd (lam : ℕ → ℂ) (b a : ℕ) : ℂ := ∏ c ∈ Finset.Ico b a, lam c

lemma lamProd_const (lam : ℂ) (b a : ℕ) : lamProd (fun _ => lam) b a = lam ^ (a - b) := by
  rw [lamProd, Finset.prod_const, Nat.card_Ico]

/-- **Accumulated phase.** -/
lemma lamProd_exp (z : ℕ → ℂ) (b a : ℕ) :
    lamProd (fun c => Complex.exp (z c)) b a = Complex.exp (∑ c ∈ Finset.Ico b a, z c) := by
  rw [lamProd, Complex.exp_sum]

lemma lamProd_succ (lam : ℕ → ℂ) {b n : ℕ} (h : b ≤ n) :
    lamProd lam b (n + 1) = lamProd lam b n * lam n := Finset.prod_Ico_succ_top h _

lemma lamProd_self (lam : ℕ → ℂ) (n : ℕ) : lamProd lam n n = 1 := by simp [lamProd]

namespace AuxMode
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (m : AuxMode A) (α β lam : ℕ → ℂ)

/-- `T_a = λ_a^(f†f) exp(-β_a f† y_a) exp(α_a x_a f)`. -/
noncomputable def TD (a : ℕ) : A :=
  (1 + (lam a - 1) • (m.fd * m.f)) * exp (-(β a • (m.fd * m.y a))) * exp (α a • (m.x a * m.f))

/-- `T_{n-1} ⋯ T_0`. -/
noncomputable def WD : ℕ → A
  | 0 => 1
  | n + 1 => m.TD α β lam n * WD n

/-- The Grassmann action `-∑_{b<a<n} x_a α_a (∏_{b ≤ c < a} λ_c) β_b y_b`. -/
noncomputable def actionD (n : ℕ) : A :=
  -∑ a ∈ Finset.range n, ∑ b ∈ Finset.range a,
    (α a * lamProd lam b a * β b) • (m.x a * m.y b)

/-- The current carried by the occupied auxiliary mode on arrival at slice `n`. -/
noncomputable def JD (n : ℕ) : A :=
  -∑ b ∈ Finset.range n, (lamProd lam b n * β b) • m.y b

lemma JD_succ (n : ℕ) : m.JD β lam (n + 1) = lam n • (m.JD β lam n - β n • m.y n) := by
  unfold JD
  rw [Finset.sum_range_succ, smul_sub, smul_neg, Finset.smul_sum, neg_add, sub_eq_add_neg]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [lamProd_succ lam (Finset.mem_range.mp hb).le, smul_smul]; ring_nf
  · rw [lamProd_succ lam le_rfl, lamProd_self, smul_smul]; ring_nf

lemma actionD_succ (n : ℕ) :
    m.actionD α β lam (n + 1) = m.actionD α β lam n + α n • (m.x n * m.JD β lam n) := by
  unfold actionD JD
  rw [Finset.sum_range_succ, neg_add]
  congr 1
  rw [mul_neg, smul_neg, Finset.mul_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_smul]; ring_nf

/-- For a constant factor the action is the one of `AuxiliaryModes`. -/
lemma actionD_const (c : ℂ) (n : ℕ) : m.actionD α β (fun _ => c) n = m.action α β c n := by
  simp only [actionD, action, lamProd_const]

lemma TD_const (c : ℂ) (a : ℕ) : m.TD α β (fun _ => c) a = m.T α β c a := rfl

lemma anti_JD {u : A} (h : ∀ a, Anti u (m.y a)) (n : ℕ) : Anti u (m.JD β lam n) := by
  induction n with
  | zero => simpa [JD] using Anti.zero_right u
  | succ n ih =>
    rw [JD_succ, sub_eq_add_neg, ← neg_smul]
    exact (ih.add_right ((h n).smul_right _)).smul_right _

lemma commute_actionD {u : A} (hx : ∀ a, Anti u (m.x a)) (hy : ∀ a, Anti u (m.y a)) (n : ℕ) :
    Commute u (m.actionD α β lam n) := by
  induction n with
  | zero => simp [actionD]
  | succ n ih =>
    rw [actionD_succ]
    exact ih.add_right (((hx n).commute_mul (m.anti_JD β lam hy n)).smul_right _)

variable [CompleteSpace A]

/-- State after `n` slices: vacuum amplitude `exp S_n`, occupied amplitude `exp S_n * J_n`. -/
theorem stateD (n : ℕ) :
    m.WD α β lam n * m.P = exp (m.actionD α β lam n) * m.P
      + m.fd * (exp (m.actionD α β lam n) * m.JD β lam n) * m.P := by
  induction n with
  | zero => simp [WD, actionD, JD]
  | succ n ih =>
    set J := m.JD β lam n with hJ
    set E := exp (m.actionD α β lam n) with hE
    set E' := exp (m.actionD α β lam (n + 1)) with hE'
    have cE : ∀ u : A, (∀ a, Anti u (m.x a)) → (∀ a, Anti u (m.y a)) → Commute u E :=
      fun u hx hy => (m.commute_actionD α β lam hx hy n).exp_right
    have cE' : ∀ u : A, (∀ a, Anti u (m.x a)) → (∀ a, Anti u (m.y a)) → Commute u E' :=
      fun u hx hy => (m.commute_actionD α β lam hx hy (n + 1)).exp_right
    have hyx : ∀ a b, Anti (m.y a) (m.x b) := fun a b => (m.xy b a).symm
    have cfE := cE m.f m.fx m.fy
    have cfE' := cE' m.f m.fx m.fy
    have cxE := cE (m.x n) (m.xx n) (m.xy n)
    have cyE' := cE' (m.y n) (hyx n) (m.yy n)
    have axJ : Anti (m.x n) J := m.anti_JD β lam (m.xy n) n
    have afJ : Anti m.f J := m.anti_JD β lam m.fy n
    have ayJ : ∀ a, Anti (m.y a) J := fun a => m.anti_JD β lam (m.yy a) n
    have hJJ : J * J = 0 := (m.anti_JD β lam (fun a => (ayJ a).symm) n).sq_zero
    have hxx := (m.xx n n).sq_zero
    have hyy := (m.yy n n).sq_zero
    have hff := m.ff
    have hdd := m.fdfd
    have hfP : m.f * m.P = 0 := by simp [P, ← mul_assoc, hff]
    have hfdf : m.f * m.fd = 1 - m.fd * m.f := eq_sub_of_add_eq m.car
    have hXJ : (α n • (m.x n * J)) * (α n • (m.x n * J)) = 0 := by
      have : m.x n * J * (m.x n * J) = 0 := by
        rw [mul_assoc, ← mul_assoc J, axJ.symm, neg_mul, mul_assoc (m.x n) J, hJJ]; simp
      rw [smul_mul_smul_comm, this, smul_zero]
    have hEE' : E' = E * (1 + α n • (m.x n * J)) := by
      have hc : Commute (m.actionD α β lam n) (α n • (m.x n * J)) := by
        have h1 : Commute (m.x n) (m.actionD α β lam n) :=
          m.commute_actionD α β lam (m.xx n) (m.xy n) n
        have h2 : Commute J (m.actionD α β lam n) :=
          m.commute_actionD α β lam (fun a => (m.anti_JD β lam (m.xy a) n).symm)
            (fun a => (ayJ a).symm) n
        exact ((h1.mul_left h2).symm).smul_right _
      rw [hE', actionD_succ, exp_add_commute hc, exp_of_sq_zero hXJ]
    have hEJ : E' * J = E * J := by
      rw [hEE', mul_assoc, add_mul, one_mul, smul_mul_assoc, mul_assoc (m.x n), hJJ]; simp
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
    have s1 : exp (α n • (m.x n * m.f)) * (E * m.P + m.fd * (E * J) * m.P)
        = E' * m.P + m.fd * (E' * J) * m.P := by
      rw [exp_of_sq_zero hX, add_mul, one_mul, smul_mul_assoc, mul_assoc (m.x n), mul_add, k1, k2,
        zero_add, hEJ, hEE', mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc,
        ← mul_assoc (m.x n), ← mul_assoc (m.x n), cxE.eq, ← mul_assoc E]
      abel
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
    have s3 : (1 + (lam n - 1) • (m.fd * m.f)) *
        (E' * m.P + m.fd * (E' * (J - β n • m.y n)) * m.P)
        = E' * m.P + m.fd * (E' * m.JD β lam (n + 1)) * m.P := by
      have t : m.fd * m.f * (m.fd * (E' * (J - β n • m.y n)) * m.P)
          = m.fd * (E' * (J - β n • m.y n)) * m.P := by
        have : m.fd * m.f * m.fd = m.fd := by
          rw [mul_assoc, hfdf, mul_sub, mul_one, ← mul_assoc, hdd]; simp
        rw [← mul_assoc, ← mul_assoc, this]
      rw [JD_succ, add_mul, one_mul, smul_mul_assoc, mul_add, mul_assoc m.fd m.f (E' * m.P), k1',
        mul_zero, zero_add, t, mul_smul_comm, mul_smul_comm, smul_mul_assoc, sub_smul, one_smul]
      abel
    calc m.WD α β lam (n + 1) * m.P
        = m.TD α β lam n * (m.WD α β lam n * m.P) := by rw [WD, mul_assoc]
      _ = (1 + (lam n - 1) • (m.fd * m.f)) * (exp (-(β n • (m.fd * m.y n))) *
            (exp (α n • (m.x n * m.f)) * (E * m.P + m.fd * (E * J) * m.P))) := by
          rw [ih, TD]; simp only [mul_assoc]
      _ = _ := by rw [s1, s2, s3]

/-- **One causal mode, driven.**
    `⟨0| T_{n-1} ⋯ T_0 |0⟩ = exp(-∑_{b<a} x_a α_a (∏_{b ≤ c < a} λ_c) β_b y_b)`. -/
theorem vacuum_identityD (n : ℕ) :
    m.P * m.WD α β lam n * m.P = exp (m.actionD α β lam n) * m.P := by
  have h1 : m.P * m.fd = 0 := by simp [P, mul_assoc, m.fdfd]
  have hff : m.f * m.fd = 1 - m.fd * m.f := eq_sub_of_add_eq m.car
  have h2 : m.P * m.P = m.P := by
    have : m.fd * (m.f * m.fd) = m.fd := by
      rw [hff, mul_sub, mul_one, ← mul_assoc, m.fdfd]; simp
    simp only [P]; rw [mul_assoc, this]
  have h3 : Commute m.P (exp (m.actionD α β lam n)) :=
    ((m.commute_actionD α β lam m.fx m.fy n).mul_left
      (m.commute_actionD α β lam m.fdx m.fdy n)).exp_right
  rw [mul_assoc, stateD, mul_add, ← mul_assoc, h3.eq, mul_assoc, h2]
  rw [← mul_assoc m.P, ← mul_assoc m.P, h1]; simp

end AuxMode

/-! ## Any number of modes -/

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

namespace AuxMode
variable (m : AuxMode A) (α β lam : ℕ → ℂ)

lemma commute_actionD' {u : A} (h : ∀ g, m.Gen g → Commute u g) (n : ℕ) :
    Commute u (m.actionD α β lam n) :=
  (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (h _ (.xy a b)).smul_right _).neg_right

variable [CompleteSpace A]

lemma commute_TD {u : A} (h : ∀ g, m.Gen g → Commute u g) (a : ℕ) :
    Commute u (m.TD α β lam a) :=
  (((Commute.one_right u).add_right ((h _ .fdf).smul_right _)).mul_right
    (commute_exp ((h _ (.fdy a)).smul_right _).neg_right)).mul_right
    (commute_exp ((h _ (.xf a)).smul_right _))

lemma commute_WD {u : A} (h : ∀ g, m.Gen g → Commute u g) (n : ℕ) :
    Commute u (m.WD α β lam n) := by
  induction n with
  | zero => exact Commute.one_right u
  | succ n ih => exact (m.commute_TD α β lam h n).mul_right ih

end AuxMode

namespace AuxModes
variable (M : AuxModes A) (α β lam : ℕ → ℕ → ℂ)

/-- Total action of the first `K` modes, with factors `lam k a` for mode `k` and slice `a`. -/
noncomputable def actionD (K n : ℕ) : A :=
  ∑ k ∈ Finset.range K, (M.m k).actionD (α k) (β k) (lam k) n

/-- Transfer operator of slice `a` for the first `K` modes. -/
noncomputable def TD (a : ℕ) : ℕ → A
  | 0 => 1
  | K + 1 => (M.m K).TD (α K) (β K) (lam K) a * TD a K

/-- `T_{n-1} ⋯ T_0` for the first `K` modes. -/
noncomputable def WD (K : ℕ) : ℕ → A
  | 0 => 1
  | n + 1 => M.TD α β lam n K * WD K n

variable [CompleteSpace A]

lemma commute_TD {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) (a : ℕ) :
    Commute u (M.TD α β lam a K) := by
  induction K with
  | zero => exact Commute.one_right u
  | succ K ih =>
    exact ((M.m K).commute_TD _ _ _ (h K (by omega)) a).mul_right (ih fun k hk => h k (by omega))

lemma commute_WD {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g) (n : ℕ) :
    Commute u (M.WD α β lam K n) := by
  induction n with
  | zero => exact Commute.one_right u
  | succ n ih => exact (M.commute_TD α β lam h n).mul_right ih

omit [CompleteSpace A] in
lemma commute_actionD {K : ℕ} {u : A} (h : ∀ k < K, ∀ g, (M.m k).Gen g → Commute u g)
    (n : ℕ) : Commute u (M.actionD α β lam K n) :=
  Commute.sum_right _ _ _ fun k hk =>
    (M.m k).commute_actionD' _ _ _ (h k (Finset.mem_range.mp hk)) n

lemma WD_succ (K n : ℕ) :
    M.WD α β lam (K + 1) n = (M.m K).WD (α K) (β K) (lam K) n * M.WD α β lam K n := by
  induction n with
  | zero => simp [WD, AuxMode.WD]
  | succ n ih =>
    have hc : Commute ((M.m K).WD (α K) (β K) (lam K) n) (M.TD α β lam n K) :=
      M.commute_TD α β lam (fun k hk g hg => ((M.m K).commute_WD _ _ _
        (fun g' hg' => M.gen_commute (by omega) hg hg') n).symm) n
    simp only [WD, AuxMode.WD, TD] at ih ⊢
    rw [ih, mul_assoc, ← mul_assoc (M.TD α β lam n K), ← hc.eq]
    simp only [mul_assoc]

/-- **All modes, driven.** The `2^K`-dimensional auxiliary contraction with slice-dependent
    factors reproduces the Gaussian weight
    `exp(-∑_k ∑_{b<a} x_a α_a (∏_{b ≤ c < a} λ_{k,c}) β_b y_b)` exactly. -/
theorem vacuum_identityD (K n : ℕ) :
    M.P K * M.WD α β lam K n * M.P K = exp (M.actionD α β lam K n) * M.P K := by
  induction K with
  | zero =>
    have : M.WD α β lam 0 n = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [WD, TD, ih]
    simp [P, actionD, this]
  | succ K ih =>
    have gc : ∀ k < K, ∀ g g', (M.m k).Gen g → (M.m K).Gen g' → Commute g g' :=
      fun k hk g g' hg hg' => M.gen_commute (by omega) hg hg'
    have c1 : Commute ((M.m K).WD (α K) (β K) (lam K) n) (M.P K) :=
      M.commute_P fun k hk g hg =>
        ((M.m K).commute_WD _ _ _ (fun g' hg' => gc k hk g g' hg hg') n).symm
    have c0 : ∀ k < K, ∀ g, (M.m k).Gen g → Commute (M.m K).P g := fun k hk g hg =>
      ((M.m K).commute_P fun g' hg' => gc k hk g g' hg hg').symm
    have c2 : Commute (M.m K).P (M.WD α β lam K n) := M.commute_WD α β lam c0 n
    have c3 : Commute (M.m K).P (M.P K) := M.commute_P c0
    have c4 : Commute (M.m K).P (exp (M.actionD α β lam K n)) :=
      commute_exp (M.commute_actionD α β lam c0 n)
    have c5 : Commute ((M.m K).actionD (α K) (β K) (lam K) n) (M.actionD α β lam K n) :=
      M.commute_actionD α β lam (fun k hk g hg =>
        ((M.m K).commute_actionD' _ _ _ (fun g' hg' => gc k hk g g' hg hg') n).symm) n
    have hS : M.actionD α β lam (K + 1) n =
        (M.m K).actionD (α K) (β K) (lam K) n + M.actionD α β lam K n := by
      rw [actionD, Finset.sum_range_succ, add_comm]; rfl
    have h1 := (M.m K).vacuum_identityD (α K) (β K) (lam K) n
    rw [WD_succ, hS, exp_add_commute c5]
    simp only [P]
    set p := (M.m K).P
    set q := M.P K
    set w := (M.m K).WD (α K) (β K) (lam K) n
    set v := M.WD α β lam K n
    set e := exp ((M.m K).actionD (α K) (β K) (lam K) n)
    set r := exp (M.actionD α β lam K n)
    calc p * q * (w * v) * (p * q) = p * (q * w) * (v * p) * q := by simp only [mul_assoc]
      _ = p * w * (q * p) * (v * q) := by rw [← c1.eq, ← c2.eq]; simp only [mul_assoc]
      _ = p * w * p * (q * v * q) := by rw [← c3.eq]; simp only [mul_assoc]
      _ = e * (p * r) * q := by rw [h1, ih]; simp only [mul_assoc]
      _ = e * r * (p * q) := by rw [c4.eq]; simp only [mul_assoc]

end AuxModes
end

end ImpurityComplexity
