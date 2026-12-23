import ImpurityComplexity.ModesSparseValues
import ImpurityComplexity.ModesSparseContour
import ImpurityComplexity.SmoothCost

/-!
# Cost in the number of modes

`prop_modes` is Proposition `prop:modes`: from an `ε`-quadrature with `M` nodes for the bath,
`ε = δ/(32 m² L²)`, `L = 2 (P + 1) T + β` the length of the contour and `m = 2 N_orb` the number of
channels, one program computes the driven correlators on `P + 1` folds up to `δ` in
`2^m 4^((P + 1) m (M + 1)) poly` operations with `poly` bits. The quadrature is arbitrary, and it is
part of the instance, as are the density, `β`, the Hamiltonians and the drives.
`prop_modes_discrete` is the same for discrete baths with any numbers of levels.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Arith Set
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

/-! ## Polynomial growth -/

section growth
variable {Θ : Type*} {X f : Θ → ℝ}

lemma PolyLe.ceil (hX : ∀ θ, 2 ≤ X θ) (hf : PolyLe X f) : PolyLe X fun θ => (⌈f θ⌉₊ : ℝ) :=
  (hf.add hX (.const hX zero_le_one)).mono fun θ => ⟨Nat.cast_nonneg _, by
    obtain ⟨k, hk⟩ := hf
    exact (Nat.ceil_lt_add_one (hk θ).1).le⟩

lemma PolyLe.pow (hX : ∀ θ, 2 ≤ X θ) (hf : PolyLe X f) (n : ℕ) : PolyLe X fun θ => f θ ^ n := by
  induction n with
  | zero => simpa using PolyLe.const hX zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hX hf

end growth

/-- The parameters of a family of instances: `n` legs, `P + 1` folds, `m` channels, `M` nodes, the
    length `L` of the contour, the error `δ`, the bound `Q` on the data of the quadrature, the bound
    `B` on the Hamiltonians and the Lipschitz constant `ℓ` of the drives. -/
structure MPar where
  n : ℕ
  P : ℕ
  m : ℕ
  M : ℕ
  L : ℝ
  δ : ℝ
  Q : ℝ
  B : ℝ
  ℓ : ℝ
  L_ge : 1 ≤ L
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  Q_ge : 1 ≤ Q
  M_le : (M : ℝ) ≤ Q
  B_nonneg : 0 ≤ B
  ℓ_nonneg : 0 ≤ ℓ

namespace MPar
variable (θ : MPar)

/-- The quantity in which cost and bits are polynomial. -/
noncomputable def X : ℝ :=
  (θ.n + 1) * (θ.P + 1) * (θ.m + 1) * θ.L * (1 + θ.B) * (1 + θ.ℓ) * θ.Q / θ.δ

/-- Number of modes. -/
def κ : ℕ := (θ.P + 1) * (2 * (θ.M * θ.m))
/-- Number of couplings. -/
def C : ℕ := (θ.P + 1) * (4 * θ.m)
/-- Dimension of the auxiliary model. -/
def N : ℕ := 4 ^ ((θ.P + 1) * (θ.m + θ.M * θ.m))
/-- `N = 2^E`. -/
def E : ℕ := 2 * ((θ.P + 1) * (θ.m + θ.M * θ.m))
/-- Levels for the sums in one row of the generator. -/
def D : ℕ := θ.m + 2 * (θ.P + 1) + θ.C + θ.κ
/-- Constant steps for each leg. -/
noncomputable def Ns : ℕ :=
  ⌈32 * (θ.P + 1) * θ.ℓ * (1 + θ.m * (4 * θ.Q + 2)) * θ.L ^ 2 / θ.δ⌉₊ + 1
/-- Steps of the contour. -/
noncomputable def J : ℕ := θ.n * (θ.Ns + 1)
/-- Bound on the generators. -/
noncomputable def g : ℝ := gB θ.P θ.κ θ.C θ.B θ.Q
/-- Lower bound for the denominator. -/
noncomputable def z₀ : ℝ := Real.exp (-(θ.L * θ.B)) / 2
/-- Accuracy of numerator and denominator. -/
noncomputable def δ' : ℝ := θ.z₀ * (θ.δ / 4) / 8
/-- Bound on all values. -/
noncomputable def R : ℝ := evR θ.N θ.P θ.m θ.κ θ.C (θ.J + 1) θ.B (θ.Q * (1 + θ.Q)) θ.g θ.L +
  (θ.Q * (1 + θ.Q) + θ.B + θ.L + 3)
/-- Lower bound for the divisor. -/
noncomputable def μ : ℝ := θ.z₀ / 2
/-- Steps of the program. -/
noncomputable def k : ℕ := valK θ.N θ.P θ.m θ.κ θ.C θ.J θ.g θ.L θ.δ' + 3
/-- Levels of the program. -/
noncomputable def d : ℕ := valD θ.N θ.m θ.D θ.E θ.J θ.g θ.L θ.δ' + 2
/-- Bits of the program. -/
noncomputable def b : ℕ := bits θ.d θ.R θ.μ (θ.δ / 2)

lemma facs : 1 ≤ (θ.n : ℝ) + 1 ∧ 1 ≤ (θ.P : ℝ) + 1 ∧ 1 ≤ (θ.m : ℝ) + 1 ∧ 1 ≤ 1 + θ.B ∧
    1 ≤ 1 + θ.ℓ ∧ 2 ≤ 1 / θ.δ := by
  refine ⟨?_, ?_, ?_, by linarith [θ.B_nonneg], by linarith [θ.ℓ_nonneg], ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) θ.n]
  · linarith [Nat.cast_nonneg (α := ℝ) θ.P]
  · linarith [Nat.cast_nonneg (α := ℝ) θ.m]
  · rw [le_div_iff₀ θ.δ_pos]; linarith [θ.δ_lt]

/-- Every parameter is at most `X`. -/
lemma le_X : 2 ≤ θ.X ∧ (θ.n : ℝ) + 1 ≤ θ.X ∧ (θ.P : ℝ) + 1 ≤ θ.X ∧ (θ.m : ℝ) + 1 ≤ θ.X ∧ θ.L ≤ θ.X ∧
    1 + θ.B ≤ θ.X ∧ 1 + θ.ℓ ≤ θ.X ∧ θ.Q ≤ θ.X ∧ 1 / θ.δ ≤ θ.X := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := θ.facs
  have h7 := θ.L_ge
  have h8 := θ.Q_ge
  have h9 : 1 ≤ 1 / θ.δ := by linarith
  have e : θ.X = (θ.n + 1) * (θ.P + 1) * (θ.m + 1) * θ.L * (1 + θ.B) * (1 + θ.ℓ) * θ.Q *
      (1 / θ.δ) := by rw [X]; ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (2 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 * 1 * 2 := by ring
      _ ≤ _ := by gcongr
  · calc (θ.n : ℝ) + 1 = (θ.n + 1) * 1 * 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc (θ.P : ℝ) + 1 = 1 * (θ.P + 1) * 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc (θ.m : ℝ) + 1 = 1 * 1 * (θ.m + 1) * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc θ.L = 1 * 1 * 1 * θ.L * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc 1 + θ.B = 1 * 1 * 1 * 1 * (1 + θ.B) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc 1 + θ.ℓ = 1 * 1 * 1 * 1 * 1 * (1 + θ.ℓ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  · calc θ.Q = 1 * 1 * 1 * 1 * 1 * 1 * θ.Q * 1 := by ring
      _ ≤ _ := by gcongr
  · calc 1 / θ.δ = 1 * 1 * 1 * 1 * 1 * 1 * 1 * (1 / θ.δ) := by ring
      _ ≤ _ := by gcongr

lemma N_eq : θ.N = 2 ^ θ.E := by
  rw [N, E, pow_mul (2 : ℕ) 2]; norm_num

lemma D_ok : 2 * (θ.P + 1) * 2 ^ θ.m ≤ 2 ^ θ.D ∧ θ.κ ≤ 2 ^ θ.D ∧ θ.C * θ.κ ≤ 2 ^ θ.D := by
  have h : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  have h1 : ∀ n : ℕ, 1 ≤ 2 ^ n := fun n => Nat.one_le_two_pow
  have e : 2 ^ θ.D = 2 ^ θ.m * 2 ^ (2 * (θ.P + 1)) * 2 ^ θ.C * 2 ^ θ.κ := by
    rw [D, pow_add, pow_add, pow_add]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * (θ.P + 1) * 2 ^ θ.m = 2 ^ θ.m * (2 * (θ.P + 1)) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (h _)) (h1 _)) (h1 _)
  · calc θ.κ = 1 * 1 * 1 * θ.κ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h1 _) (h1 _)) (h1 _)) (h _)
  · calc θ.C * θ.κ = 1 * 1 * θ.C * θ.κ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h1 _) (h1 _)) (h _)) (h _)

lemma z₀_pos : 0 < θ.z₀ := by unfold z₀; positivity
lemma z₀_le : θ.z₀ ≤ 1 / 2 := by
  have : Real.exp (-(θ.L * θ.B)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (by linarith [θ.L_ge] : 0 ≤ θ.L) θ.B_nonneg
    linarith)
  unfold z₀; linarith
lemma δ'_pos : 0 < θ.δ' := by have := θ.z₀_pos; have := θ.δ_pos; unfold δ'; positivity
lemma δ'_lt : θ.δ' < 1 := by
  have := θ.z₀_pos; have := θ.δ_pos; have := θ.z₀_le; have := θ.δ_lt
  unfold δ'; nlinarith
lemma μ_pos : 0 < θ.μ := by have := θ.z₀_pos; unfold μ; positivity
lemma μ_le : θ.μ ≤ 1 := by have := θ.z₀_le; unfold μ; linarith
lemma g_nonneg : 0 ≤ θ.g := by
  have := θ.B_nonneg; have := θ.Q_ge; unfold g gB; positivity

/-! ## Bounds by powers of `X` -/

/-- The factor of the cost besides `N 2^m`. -/
noncomputable def F : ℝ :=
  1 + (θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12) + 2 + 2 * ((θ.J + 1) *
    (evn θ.g θ.L * (3 + evr θ.N (θ.J + 1) θ.g θ.L θ.δ' *
      (8 * (θ.P + 1) + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7 + 4)) + 5) + 3) + 3

lemma k_le : (θ.k : ℝ) ≤ 2 ^ θ.m * θ.N * θ.F := by
  have hN : (1 : ℝ) ≤ θ.N := by
    have : 1 ≤ θ.N := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hm : (1 : ℝ) ≤ 2 ^ θ.m := one_le_pow₀ one_le_two
  obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = evn θ.g θ.L := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = evr θ.N (θ.J + 1) θ.g θ.L θ.δ' := ⟨_, rfl⟩
  have hn0 : 0 ≤ n' := hn' ▸ Nat.cast_nonneg _
  have hr0 : 0 ≤ r := hr ▸ Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ θ.κ := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ θ.C := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have e : (θ.k : ℝ) = 1 + ((θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12) + (2 * θ.N +
      2 * ((θ.J + 1) * (n' * (3 + r * (θ.N * (8 * (θ.P + 1) * 2 ^ θ.m + 4 * θ.κ +
        8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2)) + θ.N * (4 * 2 ^ θ.m + 1)) + (2 * θ.N + 1)))) + 3 := by
    rw [k, valK, evK, kgen, kop, hn', hr]; push_cast; ring
  rw [e, F, ← hn', ← hr]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ θ.m * θ.N := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le hm hN
  have hNA : (θ.N : ℝ) ≤ A := hA ▸ le_mul_of_one_le_left (by linarith) hm
  have b1 : (θ.N : ℝ) * (8 * (θ.P + 1) * 2 ^ θ.m + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2 ≤
      A * (8 * (θ.P + 1) + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7 + 4) := by
    have c1 : (θ.N : ℝ) * (4 * θ.κ + 8 * (θ.C * θ.κ) + 7) ≤
        A * (4 * θ.κ + 8 * (θ.C * θ.κ) + 7) := by gcongr
    have c2 : (θ.N : ℝ) * (8 * (θ.P + 1) * 2 ^ θ.m) = A * (8 * (θ.P + 1)) := by rw [hA]; ring
    linarith
  have b2 : (θ.N : ℝ) * (4 * 2 ^ θ.m + 1) ≤ A * 5 := by
    have : (θ.N : ℝ) * (4 * 2 ^ θ.m) = A * 4 := by rw [hA]; ring
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 8 * (θ.P + 1) + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7 + 4 := ⟨_, rfl⟩
  rw [← hG] at b1 ⊢
  have b3 : n' * (3 + r * (θ.N * (8 * (θ.P + 1) * 2 ^ θ.m + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7) +
      2 * θ.N + 2)) ≤ A * (n' * (3 + r * G)) := by
    calc _ ≤ n' * (3 * A + r * (A * G)) := by gcongr; linarith
      _ = _ := by ring
  have b4 : (θ.J + 1) * (n' * (3 + r * (θ.N * (8 * (θ.P + 1) * 2 ^ θ.m + 4 * θ.κ +
      8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2)) + θ.N * (4 * 2 ^ θ.m + 1)) ≤
        A * ((θ.J + 1) * (n' * (3 + r * G) + 5)) := by
    calc _ ≤ (θ.J + 1) * (A * (n' * (3 + r * G)) + A * 5) := by gcongr
      _ = _ := by ring
  have b5 : (θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12) ≤
      A * ((θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12)) :=
    le_mul_of_one_le_left (by positivity) hA1
  linarith

/-- `log(5R/μ²) ≤ ρ`. -/
noncomputable def ρ : ℝ :=
  (θ.E + (θ.J + 1) * ((θ.m + 1) + evn θ.g θ.L * (2 + θ.E + θ.m +
    (2 * (θ.P + 1) * θ.B + θ.κ * (θ.Q * (1 + θ.Q)) + 2 * (θ.C * θ.κ * (θ.Q * (1 + θ.Q))) + 4)))) +
      (θ.L + 1 + (θ.Q * (1 + θ.Q) + θ.B + θ.L + 3)) + 3 + 2 * (θ.L * θ.B + 2)

lemma one_le_R : 1 ≤ θ.R ∧ evR θ.N θ.P θ.m θ.κ θ.C (θ.J + 1) θ.B (θ.Q * (1 + θ.Q)) θ.g θ.L ≤ θ.R ∧
    θ.Q * (1 + θ.Q) + θ.B + θ.L + 3 ≤ θ.R := by
  have hB := θ.B_nonneg; have hQ := θ.Q_ge; have hL := θ.L_ge
  have hq : 0 ≤ θ.Q * (1 + θ.Q) := by nlinarith
  have hc := cgen_ge (P := θ.P) (m := θ.m) (κ := θ.κ) (C := θ.C) hB hq
  have h1 : 0 ≤ evR θ.N θ.P θ.m θ.κ θ.C (θ.J + 1) θ.B (θ.Q * (1 + θ.Q)) θ.g θ.L := by
    unfold evR evC
    have : 0 ≤ cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q)) := by linarith
    positivity
  unfold R
  exact ⟨by linarith, by linarith, by linarith⟩

lemma log_R_le : Real.log (5 * θ.R / θ.μ ^ 2) ≤ θ.ρ := by
  obtain ⟨h1R, -, -⟩ := θ.one_le_R
  have hB := θ.B_nonneg; have hQ := θ.Q_ge; have hL := θ.L_ge
  have hq : 0 ≤ θ.Q * (1 + θ.Q) := by nlinarith
  have hx : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := fun n => by
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
  have hN : (θ.N : ℝ) ≤ Real.exp θ.E := by rw [N_eq]; push_cast; exact h2 _
  have hN1 : (1 : ℝ) ≤ θ.N := by
    have : 1 ≤ θ.N := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 2 * (θ.P + 1) * θ.B + θ.κ * (θ.Q * (1 + θ.Q)) +
    2 * (θ.C * θ.κ * (θ.Q * (1 + θ.Q))) + 4 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hcg : cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q)) ≤ Real.exp (θ.m + c₁) := by
    have h3 : (1 : ℝ) ≤ 2 ^ θ.m := one_le_pow₀ one_le_two
    have h4 : 0 ≤ θ.κ * (θ.Q * (1 + θ.Q)) + 2 * (θ.C * θ.κ * (θ.Q * (1 + θ.Q))) + 4 := by
      positivity
    calc cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q)) ≤ 2 ^ θ.m * c₁ := by
          rw [cgen, hc₁]
          have := le_mul_of_one_le_left h4 h3
          linarith
      _ ≤ Real.exp θ.m * Real.exp c₁ := by gcongr; exacts [h2 _, hx _]
      _ = _ := by rw [Real.exp_add]
  have hcg0 : 0 ≤ cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q)) := by
    linarith [cgen_ge (P := θ.P) (m := θ.m) (κ := θ.κ) (C := θ.C) hB hq]
  have hX : (1 : ℝ) + 2 ^ θ.m ≤ Real.exp (θ.m + 1) := by
    rw [Real.exp_add]
    have h3 : (1 : ℝ) ≤ 2 ^ θ.m := one_le_pow₀ one_le_two
    have h4 := h2 θ.m
    nlinarith
  have h3e : (3 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = evn θ.g θ.L := ⟨_, rfl⟩
  have hev : evC θ.N n' (cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q))) (1 + 2 ^ θ.m) (θ.J + 1) ≤
      Real.exp ((θ.J + 1) * ((θ.m + 1) + n' * (2 + θ.E + θ.m + c₁))) := by
    unfold evC
    calc _ ≤ (Real.exp (θ.m + 1) * (Real.exp 2 * (Real.exp θ.E * Real.exp (θ.m + c₁))) ^ n') ^
          (θ.J + 1) := by gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add,
          ← Real.exp_natCast_mul]
        congr 1; push_cast; ring
  obtain ⟨a, ha⟩ : ∃ a, a = θ.E + (θ.J + 1) * ((θ.m + 1) + n' * (2 + θ.E + θ.m + c₁)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = θ.L + 1 + (θ.Q * (1 + θ.Q) + θ.B + θ.L + 3) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have he0 : 1 ≤ e := by rw [he]; linarith
  have hRe : θ.R ≤ Real.exp a + e := by
    have h5 : (θ.N : ℝ) * evC θ.N n' (cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q))) (1 + 2 ^ θ.m)
        (θ.J + 1) ≤ Real.exp a := by
      rw [ha, Real.exp_add]
      have : 0 ≤ evC θ.N n' (cgen θ.P θ.m θ.κ θ.C θ.B (θ.Q * (1 + θ.Q))) (1 + 2 ^ θ.m)
          (θ.J + 1) := by unfold evC; positivity
      gcongr
    rw [R, evR, ← hn', he]; linarith
  have h5R : 5 * θ.R ≤ Real.exp (a + e + 3) := by
    have h6 : Real.exp a + e ≤ 2 * (Real.exp a * Real.exp e) := by
      have h7 := Real.one_le_exp ha0
      have h8 := hx e
      have h9 : 1 ≤ Real.exp e := by linarith
      nlinarith
    have h10 : (10 : ℝ) ≤ Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [this]
      have := Real.exp_one_gt_d9
      have h11 : (7.2 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    calc 5 * θ.R ≤ 10 * (Real.exp a * Real.exp e) := by linarith
      _ ≤ Real.exp 3 * (Real.exp a * Real.exp e) := by gcongr
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hμ := θ.μ_pos
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  have h12 : Real.log (5 * θ.R) ≤ a + e + 3 := by
    rw [← Real.log_exp (a + e + 3)]; exact Real.log_le_log (by positivity) h5R
  have h13 : -(θ.L * θ.B + 2) ≤ Real.log θ.μ := by
    have e1 : θ.μ = Real.exp (-(θ.L * θ.B)) / 4 := by rw [μ, z₀]; ring
    rw [e1, Real.log_div (by positivity) (by norm_num), Real.log_exp]
    have : Real.log 4 ≤ 2 := by
      have h14 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h14, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    linarith
  have e2 : θ.ρ = a + e + 3 + 2 * (θ.L * θ.B + 2) := by rw [ρ, ← hc₁, ← hn', ha, he]
  rw [e2]; push_cast; linarith

lemma b_le : (θ.b : ℝ) ≤ 2 * (θ.d * θ.ρ + (θ.L * θ.B + 5 + 1 / θ.δ)) + 1 := by
  obtain ⟨h1R, -, -⟩ := θ.one_le_R
  have hδ := θ.δ_pos
  have hμ := θ.μ_pos
  have h1 := bits_le θ.d h1R hμ θ.μ_le (show 0 < θ.δ / 2 by positivity)
    (by linarith [θ.δ_lt])
  have h2 : Real.log (2 / (θ.μ * (θ.δ / 2))) ≤ θ.L * θ.B + 5 + 1 / θ.δ := by
    have e1 : 2 / (θ.μ * (θ.δ / 2)) = 2 ^ 4 * Real.exp (θ.L * θ.B) * (1 / θ.δ) := by
      rw [μ, z₀, Real.exp_neg]; field_simp
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_pow]
    have h3 := Real.log_two_lt_d9
    have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 / θ.δ by positivity)
    push_cast; linarith
  have h3 := mul_le_mul_of_nonneg_left θ.log_R_le (Nat.cast_nonneg (α := ℝ) θ.d)
  unfold b
  linarith

/-- Cost and bits are polynomial in `X`. -/
theorem poly : ∃ K : ℕ, ∀ θ : MPar, (θ.k : ℝ) ≤ 2 ^ θ.m * θ.N * θ.X ^ K ∧ (θ.b : ℝ) ≤ θ.X ^ K ∧
    (θ.Ns : ℝ) ≤ θ.X ^ K := by
  have hX : ∀ θ : MPar, 2 ≤ θ.X := fun θ => θ.le_X.1
  have c : ∀ {c : ℝ}, 0 ≤ c → PolyLe X fun _ => c := .const hX
  have c1 := c zero_le_one
  have c2 := c zero_le_two
  have c3 := c (by norm_num : (0 : ℝ) ≤ 3)
  have c4 := c (by norm_num : (0 : ℝ) ≤ 4)
  have c5 := c (by norm_num : (0 : ℝ) ≤ 5)
  have c7 := c (by norm_num : (0 : ℝ) ≤ 7)
  have c8 := c (by norm_num : (0 : ℝ) ≤ 8)
  have c12 := c (by norm_num : (0 : ℝ) ≤ 12)
  have c32 := c (by norm_num : (0 : ℝ) ≤ 32)
  have pn : PolyLe X fun θ => (θ.n : ℝ) := .of_le fun θ => ⟨Nat.cast_nonneg _, by
    linarith [θ.le_X.2.1]⟩
  have pP : PolyLe X fun θ => (θ.P : ℝ) + 1 := .of_le fun θ => ⟨by positivity, θ.le_X.2.2.1⟩
  have pm : PolyLe X fun θ => (θ.m : ℝ) := .of_le fun θ => ⟨Nat.cast_nonneg _, by
    linarith [θ.le_X.2.2.2.1]⟩
  have pL : PolyLe X fun θ => θ.L := .of_le fun θ => ⟨by linarith [θ.L_ge], θ.le_X.2.2.2.2.1⟩
  have pB : PolyLe X fun θ => θ.B := .of_le fun θ => ⟨θ.B_nonneg, by
    linarith [θ.le_X.2.2.2.2.2.1]⟩
  have pℓ : PolyLe X fun θ => θ.ℓ := .of_le fun θ => ⟨θ.ℓ_nonneg, by
    linarith [θ.le_X.2.2.2.2.2.2.1]⟩
  have pQ : PolyLe X fun θ => θ.Q := .of_le fun θ => ⟨by linarith [θ.Q_ge],
    θ.le_X.2.2.2.2.2.2.2.1⟩
  have pδ : PolyLe X fun θ => 1 / θ.δ := .of_le fun θ => ⟨by have := θ.δ_pos; positivity,
    θ.le_X.2.2.2.2.2.2.2.2⟩
  have pM : PolyLe X fun θ => (θ.M : ℝ) := pQ.mono fun θ => ⟨Nat.cast_nonneg _, θ.M_le⟩
  have pr : PolyLe X fun θ => θ.Q * (1 + θ.Q) := pQ.mul hX (c1.add hX pQ)
  have pκ : PolyLe X fun θ => (θ.κ : ℝ) := by
    refine (pP.mul hX (c2.mul hX (pM.mul hX pm))).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [κ]; push_cast; ring
  have pC : PolyLe X fun θ => (θ.C : ℝ) := by
    refine (pP.mul hX (c4.mul hX pm)).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [C]; push_cast; ring
  have pCκ := pC.mul hX pκ
  have pE : PolyLe X fun θ => (θ.E : ℝ) := by
    refine (c2.mul hX (pP.mul hX (pm.add hX (pM.mul hX pm)))).mono fun θ =>
      ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [E]; push_cast; ring
  have pD : PolyLe X fun θ => (θ.D : ℝ) := by
    refine (((pm.add hX (c2.mul hX pP)).add hX pC).add hX pκ).mono fun θ =>
      ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [D]; push_cast; ring
  have pNs : PolyLe X fun θ => (θ.Ns : ℝ) := by
    have h1 := ((((c32.mul hX pP).mul hX pℓ).mul hX (c1.add hX (pm.mul hX ((c4.mul hX pQ).add hX
      c2)))).mul hX (pL.pow hX 2)).mul hX pδ
    refine ((h1.ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [Ns, div_eq_mul_one_div]; push_cast; rfl
  have pJ : PolyLe X fun θ => (θ.J : ℝ) := by
    refine (pn.mul hX (pNs.add hX c1)).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [J]; push_cast; ring
  have pg : PolyLe X fun θ => θ.g :=
    ((c2.mul hX pP).mul hX pB).add hX ((pκ.mul hX pQ).add hX (pCκ.mul hX (c1.add hX pr)))
  have pevn : PolyLe X fun θ => (evn θ.g θ.L : ℝ) := by
    refine (((pg.mul hX pL).ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [evn]; push_cast; ring
  have pLB := pL.mul hX pB
  have pord : PolyLe X fun θ => order θ.N (θ.J + 1) θ.g θ.L 1 1 θ.δ' := by
    refine ((((c2.mul hX (pE.add hX c1)).add hX (pJ.add hX c1)).add hX (c2.mul hX (pg.mul hX
      pL))).add hX (c2.add hX ((pLB.add hX c5).add hX pδ))).mono fun θ => ⟨?_, ?_⟩
    · have := (order_spec (N := θ.N) (J := θ.J + 1) (n := 0)
        (R := ⌈2 * order θ.N (θ.J + 1) θ.g θ.L 1 1 θ.δ' + 1⌉₊) (g := θ.g) (T := θ.L)
        (mul_nonneg θ.g_nonneg (by linarith [θ.L_ge])) (x := 1) (V := 1) le_rfl le_rfl θ.δ'_pos
        θ.δ'_lt (by
          have := mul_nonneg θ.g_nonneg (by linarith [θ.L_ge] : 0 ≤ θ.L)
          push_cast; linarith) (Nat.le_ceil _)).1
      exact this
    · have hN1 : (1 : ℝ) ≤ θ.N := by
        have : 1 ≤ θ.N := Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast this
      have h1 : Real.log (θ.N + 1) ≤ θ.E + 1 := by
        have h2 : (θ.N : ℝ) + 1 ≤ 2 ^ (θ.E + 1) := by
          have : (θ.N : ℝ) = 2 ^ θ.E := by rw [N_eq]; push_cast; rfl
          rw [pow_succ, ← this]; linarith
        refine (Real.log_le_log (by positivity) h2).trans ?_
        rw [Real.log_pow]
        have := Real.log_two_lt_d9
        have h3 : (0 : ℝ) ≤ ((θ.E + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4 : ((θ.E + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((θ.E + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith
        push_cast at h4 ⊢; linarith
      have h2 : Real.log (1 / θ.δ') ≤ θ.L * θ.B + 5 + 1 / θ.δ := by
        have hδ := θ.δ_pos
        have e1 : 1 / θ.δ' = 2 ^ 6 * Real.exp (θ.L * θ.B) * (1 / θ.δ) := by
          rw [δ', z₀, Real.exp_neg]; field_simp; norm_num
        rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_exp, Real.log_pow]
        have h3 := Real.log_two_lt_d9
        have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 / θ.δ by positivity)
        push_cast; linarith
      unfold order
      rw [Real.log_one]
      push_cast
      linarith
  have pevr : PolyLe X fun θ => (evr θ.N (θ.J + 1) θ.g θ.L θ.δ' : ℝ) := by
    refine (((c2.mul hX pord).ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [evr]; push_cast; ring
  have pJ1 := pJ.add hX c1
  have pF : PolyLe X fun θ => θ.F := by
    have t1 := pJ1.mul hX ((pκ.add hX (c2.mul hX pCκ)).mul hX c12)
    have t2 := ((((c8.mul hX pP).add hX (c4.mul hX pκ)).add hX (c8.mul hX pCκ)).add hX c7).add hX c4
    have t3 := pJ1.mul hX ((pevn.mul hX (c3.add hX (pevr.mul hX t2))).add hX c5)
    exact (((c1.add hX t1).add hX c2).add hX (c2.mul hX (t3.add hX c3))).add hX c3
  have pd : PolyLe X fun θ => (θ.d : ℝ) := by
    have t3 := (pJ1.mul hX ((pevn.mul hX (c1.add hX (pevr.mul hX ((pD.add hX c5).add hX
      c3)))).add hX (c2.add hX pm))).add hX (c1.add hX pE)
    refine ((c5.add hX t3).add hX c2).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [d, valD, evD]; push_cast; ring
  have pρ : PolyLe X fun θ => θ.ρ := by
    have t1 := ((((c2.mul hX pP).mul hX pB).add hX (pκ.mul hX pr)).add hX
      (c2.mul hX (pCκ.mul hX pr))).add hX c4
    have t2 := pE.add hX (pJ1.mul hX ((pm.add hX c1).add hX (pevn.mul hX
      (((c2.add hX pE).add hX pm).add hX t1))))
    have t3 := (pL.add hX c1).add hX (((pr.add hX pB).add hX pL).add hX c3)
    exact ((t2.add hX t3).add hX c3).add hX (c2.mul hX (pLB.add hX c2))
  have pb : PolyLe X fun θ => (θ.b : ℝ) :=
    ((c2.mul hX ((pd.mul hX pρ).add hX ((pLB.add hX c5).add hX pδ))).add hX c1).mono fun θ =>
      ⟨Nat.cast_nonneg _, θ.b_le⟩
  obtain ⟨K, hK⟩ := (pF.add hX pb).add hX pNs
  obtain ⟨K₁, hK₁⟩ := pF
  obtain ⟨K₂, hK₂⟩ := pb
  obtain ⟨K₃, hK₃⟩ := pNs
  refine ⟨K, fun θ => ?_⟩
  have h0 := (hK θ).2
  have h1 := (hK₁ θ).1
  have h2 := (hK₂ θ).1
  have h3 := (hK₃ θ).1
  exact ⟨θ.k_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)), by linarith,
    by linarith⟩

end MPar

/-! ## The program -/

section main

universe u

variable {m P M : ℕ} {Ω : Type u}

/-- The input numbers: `β`, the nodes, the entries of the weights, the Fermi factors `n(z)` at the
    nodes, the entries of `h₀`, and the values of the drives at the points `k t/N`. -/
noncomputable def modeInputs (β : Ω → ℝ) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ)
    (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ) : Set (Ω → ℂ) :=
  {fun ω => (β ω : ℂ)} ∪ (range (fun (i : Fin M) ω => z ω i) ∪
    (range (fun (p : Fin M × Fin m × Fin m) ω => W ω p.1 p.2.1 p.2.2) ∪
      (range (fun (i : Fin M) ω => gu (β ω) 0 (z ω i)) ∪ (mEnt h₀ ∪ driveSamples l N))))

/-- What is asked of the nodes `z` and weights `W` of a family of instances: `L` bounds the length
    `2 (P + 1) T + β` of the contour, `Q` bounds the nodes, the weights and the Fermi factors
    `n(z) = gu β 0 z = 1/(1 + e^{βz})`, and no node is a pole of `n`. -/
structure NodeData (P : ℕ) (T L Q : ℝ) (β : Ω → ℝ) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop where
  β_pos : ∀ ω, 0 < β ω
  len : ∀ ω, 2 * (P + 1) * T + β ω ≤ L
  node_le : ∀ ω i, ‖z ω i‖ ≤ Q
  weight_le : ∀ ω i, ‖W ω i‖ ≤ Q
  fermi_le : ∀ ω i, ‖gu (β ω) 0 (z ω i)‖ ≤ Q
  no_pole : ∀ ω i, 1 + Complex.exp (β ω * z ω i) ≠ 0

/-- What is asked of a family of continuous baths and quadratures. For every instance `Γ` is a
    positive integrable density with `∫ ‖Γ‖ ≤ Q`, and the nodes `z` and weights `W` are an
    `ε`-quadrature for it up to time `T` with `ε = δ/(32 m² (2 (P + 1) T + β)²)`, that is
    `δ/(128 N_orb² L_C²)` for `m = 2 N_orb` channels. -/
structure ModeData (P : ℕ) (T L δ Q : ℝ) (β : Ω → ℝ) (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (z : Ω → Fin M → ℂ) (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop extends
    NodeData P T L Q β z W where
  int : ∀ ω, Integrable fun x : ℝ => Γ ω x
  pos : ∀ ω, ∀ x : ℝ, (Γ ω x).PosSemidef
  mass : ∀ ω, ∫ x : ℝ, ‖Γ ω x‖ ≤ Q
  quad : ∀ ω, IsNodeQuad (Γ ω) (β ω) T (δ / (32 * m ^ 2 * (2 * (P + 1) * T + β ω) ^ 2)) (z ω) (W ω)

/-- What is asked of a family of discrete baths and quadratures. The number `Lb ω` of levels depends
    on the instance and is not bounded; `Q` bounds the hybridization `v = ∑_α ‖V_α‖₂`, and the nodes
    and weights reproduce the kernels of the bath up to `ε = δ/(32 m² (2 (P + 1) T + β)²)`. The
    levels and couplings of the bath themselves are such a quadrature, with error `0`
    (`discrete_self`). -/
structure DiscreteData (P : ℕ) (T L δ Q : ℝ) (β : Ω → ℝ) {Lb : Ω → ℕ}
    (D : ∀ ω, DiscreteModel m (Lb ω)) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Prop extends NodeData P T L Q β z W where
  v_le : ∀ ω, (D ω).v ≤ Q
  quad : ∀ ω, Fam.Close (physFam (D ω)) (nodeFam (z ω) (W ω)) (β ω) T
    (δ / (32 * m ^ 2 * (2 * (P + 1) * T + β ω) ^ 2))

/-- **The levels of a bath are an exact quadrature**: the energies `ε_p` as nodes and the matrices
    `V_{αp} V̄_{α'p}` as weights reproduce the kernels with error `0`. -/
lemma discrete_self {Lb : ℕ} (D : DiscreteModel m Lb) (β T : ℝ) : Fam.Close (physFam D)
    (nodeFam (fun p => (D.ε p : ℂ)) fun p => Matrix.of fun α α' =>
      D.V α p * starRingEnd ℂ (D.V α' p)) β T 0 := by
  intro α α' s u _ _ _ _
  rw [nodeFam_K, Matrix.sum_apply, norm_le_zero_iff, sub_eq_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma gu_compl {β : ℝ} {z : ℂ} (h : 1 + Complex.exp (β * z) ≠ 0) : gu β β z = 1 - gu β 0 z := by
  rw [gu, gu]
  field_simp
  simp

section known
variable {T L Q B ℓ : ℝ} {β : Ω → ℝ} {z : Ω → Fin M → ℂ}
  {W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ} {h₀ : Ω → IOp m}
  {l : List (Ω → FLeg m P)}

lemma NodeData.known (A : NodeData P T L Q β z W) (hQ : 1 ≤ Q) {R μ : ℝ}
    (hR : Q * (1 + Q) ≤ R) (N : ℕ) :
    NKnown (fun ω => nodeFam (z ω) (W ω)) (modeInputs β z W h₀ l N) β Q R μ := by
  have hR1 : 1 + Q ≤ R := le_trans (by nlinarith) hR
  have h1R : 1 ≤ R := by linarith
  have ng1 : ∀ ω i, ‖gu (β ω) (β ω) (z ω i)‖ ≤ 1 + Q := fun ω i => by
    rw [gu_compl (A.no_pole ω i)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith [A.fermi_le ω i]
  have m0 : ∀ i : Fin M, (fun ω => gu (β ω) 0 (z ω i)) ∈ modeInputs β z W h₀ l N := fun i =>
    .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
  exact
    { w := fun i => .inr (.inl ⟨(ofLex i).1, rfl⟩)
      a := fun α i => by
        have h1 : ‖if α = (ofLex i).2 then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        exact dcost_gauss (g_ite gauss.one_mem gauss.zero_mem) (h1.trans h1R)
      b := fun α i => .inr (.inr (.inl ⟨((ofLex i).1, (ofLex i).2, α), rfl⟩))
      g0 := fun i => (dmem (m0 (ofLex i).1)).le (by omega) (by omega)
      g1 := fun i => by
        have e : (fun ω => gu (β ω) (β ω) ((nodeFam (z ω) (W ω)).w i)) =
            fun ω => 1 - gu (β ω) 0 (z ω (ofLex i).1) := by
          funext ω; exact gu_compl (A.no_pole ω _)
        rw [e]
        exact ((dcost_gauss gauss.one_mem (by simpa using h1R)).bind (k' := 1) (d' := 1)
          fun S' s1 s2 => dcost_sub (sub_single.mp s2) (s1 (m0 (ofLex i).1)) fun ω => by
            rw [← gu_compl (A.no_pole ω _)]; exact (ng1 ω _).trans hR1).le le_rfl (by omega)
      nw := fun ω i => A.node_le ω _
      na := fun ω α i => by
        show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> simp
      nb := fun ω α i => (norm_apply_le_l2_opNorm (W ω (ofLex i).1) (ofLex i).2 α).trans
        (A.weight_le ω _)
      ng0 := fun ω i => (A.fermi_le ω _).trans (by linarith)
      ng1 := fun ω i => ng1 ω _
      one_le := hQ
      le := hR }

/-- The numbers of the constant steps are among the inputs. -/
lemma stepIn_sub (β : Ω → ℝ) (z : Ω → Fin M → ℂ) (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ)
    (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) {N : ℕ} (hN : N ≠ 0) {s : Ω → FStep m P}
    (hs : s ∈ l.flatMap (famRefine N)) : stepIn s ⊆ modeInputs β z W h₀ l N := by
  intro f hf
  have h := inputs_sub (fun _ => (0 : Matrix (Fin m) (Fin m) ℂ)) [] 0 h₀ l hN
    (.inr (.inr (.inr ⟨s, hs, hf⟩)))
  rcases h with h | ⟨p, hp, -⟩ | h | h
  · refine .inr (.inr (.inr (.inr (.inr (.inl (.inl ?_))))))
    rw [Set.mem_singleton_iff.mp h]; simp
  · simp at hp
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- The inputs are bounded. -/
lemma modeInputs_le (A : NodeData P T L Q β z W) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hQ : 1 ≤ Q) (H : DriveAdmissible T B ℓ h₀ l) (N : ℕ) :
    ∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ Q * (1 + Q) + B + L + 3 := by
  have hq : Q ≤ Q * (1 + Q) := by nlinarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_pos ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    constructor <;> nlinarith
  rintro x (hx | ⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩ | hx) ω
  · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_of_nonneg (A.β_pos ω).le]
    linarith [(hTL ω).2]
  · have := A.node_le ω i
    have := A.β_pos ω; have := (hTL ω).2
    show ‖z ω i‖ ≤ _; linarith
  · have := (norm_apply_le_l2_opNorm (W ω p.1) p.2.1 p.2.2).trans (A.weight_le ω p.1)
    have := A.β_pos ω; have := (hTL ω).2
    show ‖W ω p.1 p.2.1 p.2.2‖ ≤ _; linarith
  · have := A.fermi_le ω i
    have := A.β_pos ω; have := (hTL ω).2
    show ‖gu (β ω) 0 (z ω i)‖ ≤ _; linarith
  · have := (norm_apply_le_l2_opNorm (h₀ ω) p.1 p.2).trans (H.prep ω).2.2
    have := A.β_pos ω; have := (hTL ω).2
    show ‖h₀ ω p.1 p.2‖ ≤ _; linarith
  · have hL : 0 < L := (A.β_pos ω).trans_le (hTL ω).2
    rcases hx with hx | ⟨g, hg, hx | ⟨p, rfl⟩ | ⟨k, hk, ⟨p, rfl⟩ | ⟨α, rfl⟩⟩⟩
    · rcases hx with hx | hx
      · rw [hx]; simp; positivity
      · rw [Set.mem_singleton_iff.mp hx]; simp only [norm_one]; linarith
    · rw [hx]
      have h1 : (g ω).t ≤ T := by
        refine le_trans ?_ (H.time ω)
        exact List.single_le_sum (fun x hx => by
          obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; exact (s' ω).t_nonneg) _
          (List.mem_map.mpr ⟨g, hg, rfl⟩)
      have h2 : (g ω).t / N ≤ (g ω).t := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · subst h0; simp [(g ω).t_nonneg]
        · exact div_le_self (g ω).t_nonneg (by exact_mod_cast h0)
      show ‖(((g ω).t / N : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (g ω).t_nonneg N.cast_nonneg)]
      linarith [(hTL ω).1]
    · have := (norm_apply_le_l2_opNorm (g ω).A p.1 p.2).trans (H.leg ω g hg).1.2.1
      show ‖(g ω).A p.1 p.2‖ ≤ _; linarith
    · have := (norm_apply_le_l2_opNorm ((g ω).h (k * ((g ω).t / N))) p.1 p.2).trans
        ((H.leg ω g hg).2 _ (grid_mem_Icc (g ω).t_nonneg hk))
      show ‖(g ω).h (k * ((g ω).t / N)) p.1 p.2‖ ≤ _; linarith
    · have := (g ω).lam_le (k * ((g ω).t / N)) α
      show ‖(g ω).lam (k * ((g ω).t / N)) α‖ ≤ _; linarith

end known

/-- The error `ε = δ/(32 m² L²)` of the quadrature against the length of the contour. -/
lemma eps_len {T β δ : ℝ} (hT : 0 ≤ T) (hβ : 0 < β) (hδ : 0 < δ) :
    0 ≤ δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) ∧
      δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) * Lc m P T β ^ 2 ≤ δ / 32 := by
  have hL : 0 < 2 * ((P : ℝ) + 1) * T + β := by positivity
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [Lc, h0]; simp; positivity
  · have hm : (0 : ℝ) < m := by exact_mod_cast h0
    rw [Lc]
    refine le_of_eq ?_
    field_simp

/-- The error of the constant steps. -/
lemma steps_small {T L β δ Q ℓ v : ℝ} (hT : 0 ≤ T) (hL : 2 * (P + 1) * T + β ≤ L) (hβ : 0 < β)
    (hδ : 0 < δ) (hℓ : 0 ≤ ℓ) (hv0 : 0 ≤ v) (hv : v ≤ m * (4 * Q + 2)) {N : ℕ} (hN : N ≠ 0)
    (hNK : 32 * (P + 1) * ℓ * (1 + m * (4 * Q + 2)) * L ^ 2 / δ ≤ N) :
    4 * (P + 1) * (ℓ * (1 + v) * T ^ 2 / N) ≤ δ / 8 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hTL : T ≤ L := by
    have : 0 ≤ (P : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT
    nlinarith
  rw [div_le_iff₀ hδ] at hNK
  rw [mul_div_assoc', div_le_iff₀ hN0]
  have h3 : 0 ≤ ℓ * (1 + m * (4 * Q + 2)) := mul_nonneg hℓ (by linarith)
  have h4 : 4 * (P + 1) * (ℓ * (1 + v) * T ^ 2) ≤
      4 * (P + 1) * (ℓ * (1 + m * (4 * Q + 2)) * L ^ 2) := by gcongr
  linarith

/-- **The program of `prop_modes`** for any correlators that the auxiliary correlators with enough
    constant steps for each leg reproduce up to `δ/4`. `Tgt ω c`: `c` is the correlator of the
    instance `ω`. -/
theorem modes_core : ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ → δ < 1 / 2 →
    1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P))
      (Tgt : Ω → ℂ → Prop), NodeData P T L Q β z W → DriveAdmissible T B ℓ h₀ l →
      (∀ ω, ∀ N : ℕ, N ≠ 0 → 32 * (P + 1) * ℓ * (1 + m * (4 * Q + 2)) * L ^ 2 / δ ≤ N →
        ∃ c, Tgt ω c ∧ (Real.exp (-β ω * ‖h₀ ω‖) / 2 ≤
          ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ∧
          ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.map fun g => g ω).flatMap (FLeg.refine N))‖ ≤
              2 * ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖) ∧
          ‖auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.map fun g => g ω).flatMap (FLeg.refine N)) - c‖ ≤ δ / 4) →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, Tgt ω c ∧ ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := MPar.poly
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β z W h₀ l Tgt A H hT0 => ?_⟩
  let θ : MPar := ⟨l.length, P, m, M, L, δ, Q, B, ℓ, hL, hδ, hδ2, hQ, hM, hB, hℓ⟩
  have hNs : θ.Ns ≠ 0 := by unfold MPar.Ns; omega
  obtain ⟨h1R, hR1, hR2⟩ := θ.one_le_R
  obtain ⟨d1, d2, d3⟩ := θ.D_ok
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L ∧ T + β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_pos ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hq0 : 0 ≤ Q * (1 + Q) := by nlinarith
  have hqR : Q * (1 + Q) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : θ.Q * (1 + θ.Q) = Q * (1 + Q) := rfl
    linarith
  have hKn : NKnown (fun ω => nodeFam (z ω) (W ω)) (modeInputs β z W h₀ l θ.Ns) β Q θ.R θ.μ :=
    A.known hQ hqR θ.Ns
  have hR := H.refine hNs
  have hin := modeInputs_le (N := θ.Ns) A hT hB hQ H
  have hz := θ.z₀_pos
  have hlen : (l.flatMap (famRefine θ.Ns)).length = θ.J := by
    rw [length_famRefine_flatMap]; rfl
  obtain ⟨za, zb, hc, hval⟩ := sparse_values (P := P) (E := θ.E) (D := θ.D) (T := L) (δ := θ.δ')
    hKn (fun ω => (A.β_pos ω).le) (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inr (.inr (.inl hx))))) (l := l.flatMap (famRefine θ.Ns))
    (fun s hs => ⟨stepIn_sub β z W h₀ l hNs hs, hR.kind s hs⟩) (card_auxG m P M m)
    (card_mode m P M) rfl d1 d2 d3 θ.N_eq.le hB θ.δ'_pos θ.δ'_lt (fun ω => (H.prep ω).2.2)
    (fun ω s hs => (hR.step ω s hs).2) (fun ω => by
      have := hR.time ω; linarith [(hTL ω).2.2]) (by rw [hlen]; exact hR1)
  rw [hlen] at hc
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const (l.flatMap (famRefine θ.Ns)) hR.kind
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, θ.μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧
      ∃ c, Tgt ω c ∧ ‖c₀ * (za ω / zb ω) - c‖ ≤ δ / 2 := fun ω => by
    obtain ⟨c, hcω, ⟨a1, a2⟩, a3⟩ := hT0 ω θ.Ns hNs (by
      refine (Nat.le_ceil _).trans ?_
      show _ ≤ ((⌈_⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      exact le_add_of_nonneg_right zero_le_one)
    rw [← famRefine_flatMap] at a2 a3
    have hz2 : θ.z₀ ≤ ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ a1
      unfold MPar.z₀
      gcongr ?_ / 2
      refine Real.exp_le_exp.mpr ?_
      have h5 : β ω * ‖h₀ ω‖ ≤ L * B :=
        mul_le_mul (hTL ω).2.1 (H.prep ω).2.2 (norm_nonneg _) (by linarith)
      show -(L * B) ≤ _
      linarith
    have hδ4 : δ / 4 < 1 / 2 := by linarith
    obtain ⟨e1, e2⟩ := norm_div_sub_div_le hz (show 0 < δ / 4 by positivity) hδ4 hz2 a2
      (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ :=
      hz.trans_le hz2
    have hab : ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
        auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact a2
    have hzb : θ.μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ([] : List (FStep m P))) (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : θ.δ' ≤ θ.z₀ / 2 := by
        have : θ.δ' = θ.z₀ * (δ / 4) / 8 := rfl
        rw [this]; nlinarith
      unfold MPar.μ; linarith
    refine ⟨hzb, ?_, c, hcω, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
        ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
          auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))) +
          (auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
            ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e]
      have f1 : ‖c₀ * (za ω / zb ω - auxValF (nodeFam (z ω) (W ω)) (β ω)
          (h₀ ω) ((l.flatMap (famRefine θ.Ns)).map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))‖ ≤ δ / 4 := by
        rw [norm_mul]
        exact (mul_le_mul hs1 e2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
      refine (norm_add_le_of_le f1 a3).trans ?_
      linarith
  have h3R : (3 : ℝ) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : 0 ≤ θ.Q * (1 + θ.Q) := hq0
    linarith
  have hprog : DComputes θ.R θ.μ (modeInputs β z W h₀ l θ.Ns) {fun ω => c₀ * (za ω / zb ω)}
      θ.k θ.d :=
    hc.bind (k' := 3) (d' := 2) fun S₁ _ g1 =>
      (((dcost_gauss hc₀ (hs1.trans h1R)).le le_rfl (Nat.zero_le _)).mul
        (dcost_div (g1 (.inl rfl)) (g1 (.inr rfl)) (fun ω => (key ω).1)
          fun ω => (key ω).2.1.trans h3R) fun ω => by
            rw [norm_mul]
            exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
              (by linarith)).le (by omega) le_rfl
  have hinR : ∀ x ∈ modeInputs β z W h₀ l θ.Ns, ∀ ω, ‖x ω‖ ≤ θ.R := fun x hx ω =>
    (hin x hx ω).trans hR2
  have hd0 : θ.d ≠ 0 := by unfold MPar.d; omega
  have hBit := hprog.levelBits hinR h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith) hd0
  obtain ⟨-, hpow⟩ := bits_spec θ.d h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith)
  obtain ⟨k1, k2, k3⟩ := hK θ
  refine ⟨θ.Ns, fun ω => c₀ * (za ω / zb ω), θ.k, θ.b, hBit,
    fun x hx ω => (hinR x hx ω).trans (hpow hd0), ?_, k2, k3, fun ω => (key ω).2.2⟩
  have eN : (θ.N : ℝ) = 4 ^ ((P + 1) * (m * (M + 1))) := by
    have : θ.N = 4 ^ ((P + 1) * (m * (M + 1))) := by
      show 4 ^ ((P + 1) * (m + M * m)) = _
      congr 1; ring
    rw [this]; push_cast; rfl
  rw [eN] at k1
  exact k1

/-- **Proposition `prop:modes`, cost in the number of modes.** There is a universal constant `K`
    such that the following holds for all numbers `m` of channels, `P + 1` of folds and `M` of
    nodes. Let a family `Ω` of instances consist of a density `Γ` and an `ε`-quadrature with `M`
    nodes for it, `ε = δ/(32 m² (2 (P + 1) T + β)²)` (`ModeData`), of `h₀`, and of driven legs on `P
    + 1` folds with Lipschitz constant `ℓ`, Hamiltonians of norm at most `B` and total time at most
    `T` (`DriveAdmissible`). One program computes the driven correlators of the continuous baths of
    all instances up to `δ/2` from the `modeInputs`, in at most `2^m 4^((P + 1) m (M + 1)) X^K`
    steps. Every run with rounding to `2^{-b}`, by any rule, stays within `δ/2` of the exact run
    (`LevelBits`), so within `δ` of the correlator, and `b ≤ X^K`. Here `X = (n + 1)(P + 1)(m + 1) L
    (1 + B)(1 + ℓ) Q/δ`, `n` is the number of legs, `L ≥ 1` a bound for the length `2 (P + 1) T + β`
    of the contour, and `Q` bounds `M`, `∫ ‖Γ‖`, the nodes, the weights and the Fermi factors at the
    nodes. For `m = 2 N_orb` the first factors are `4^{N_orb}` and `16^{(P + 1) N_orb (M + 1)}`. -/
theorem prop_modes : ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ → δ < 1 / 2 →
    1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ)
      (Γ : Ω → ℂ → Matrix (Fin m) (Fin m) ℂ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      ModeData P T L δ Q β Γ z W → DriveAdmissible T B ℓ h₀ l →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ c, IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c ∧
            ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := modes_core.{u}
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β Γ z W h₀ l A H => ?_⟩
  refine hK m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β z W h₀ l
    (fun ω c => IsDrivenCorrF (Γ ω) (β ω) T (h₀ ω) (l.map fun g => g ω) c) A.toNodeData H ?_
  intro ω N hN hNK
  have hβ := A.β_pos ω
  obtain ⟨c, hcω⟩ := exists_corrD (A.int ω) (A.pos ω) hβ hT (H.prep ω).1 (H.prep ω).2.1 hℓ
    (H.good ω) (H.time' ω)
  obtain ⟨hε0, hεW⟩ := eps_len (m := m) (P := P) hT hβ hδ
  obtain ⟨a1, a3⟩ := node_driven (A.int ω) (A.pos ω) hβ hT (A.quad ω) hε0 (by linarith)
    (H.prep ω).1 (H.prep ω).2.1 hℓ (H.good ω) (H.time' ω) hcω hN
  refine ⟨c, hcω, a1, a3.trans ?_⟩
  have hb : bΓ (Γ ω) ≤ m * (4 * Q + 2) := by
    unfold bΓ
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : 4 * (∫ x : ℝ, ‖Γ ω x‖) + 2 ≤ 4 * Q + 2 := by linarith [A.mass ω]
    refine (Real.sqrt_le_sqrt h2).trans ?_
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have := steps_small (P := P) (m := m) hT (A.len ω) hβ hδ hℓ (bΓ_nonneg (Γ ω)) hb hN hNK
  linarith

/-- **Proposition `prop:modes` for discrete baths.** As `prop_modes`, for a family of discrete baths
    with any numbers of levels: the cost depends on a bath only through the number `M` of complex
    frequencies that represent it, and on `Q`. The levels and couplings of a bath with `L` levels
    are a quadrature with `M = L` nodes and error `0`. The correlators are those of Schrödinger's
    equation for impurity and bath (`Props`, `corrD`). -/
theorem prop_modes_discrete : ∃ K : ℕ, ∀ (m P M : ℕ) (T L δ Q B ℓ : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ →
    δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → 0 ≤ ℓ → ∀ (Ω : Type u) (β : Ω → ℝ) (Lb : Ω → ℕ)
      (D : ∀ ω, DiscreteModel m (Lb ω)) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)),
      DiscreteData P T L δ Q β D z W → DriveAdmissible T B ℓ h₀ l →
        ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
          LevelBits (modeInputs β z W h₀ l N) {out} k b (δ / 2) ∧
          (∀ x ∈ modeInputs β z W h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
            ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (b : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          (N : ℝ) ≤ ((l.length + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Q / δ) ^ K ∧
          ∀ ω, ∃ U, Props (D ω) (l.map fun g => g ω) U ∧
            ‖out ω - corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U‖ ≤ δ / 2 := by
  obtain ⟨K, hK⟩ := modes_core.{u}
  refine ⟨K, fun m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β Lb D z W h₀ l A H => ?_⟩
  have key := hK m P M T L δ Q B ℓ hT hL hδ hδ2 hQ hM hB hℓ Ω β z W h₀ l
    (fun ω c => ∃ U, Props (D ω) (l.map fun g => g ω) U ∧
      c = corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U) A.toNodeData H ?_
  · obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := key
    refine ⟨N, out, k, b, r1, r2, r3, r4, r5, fun ω => ?_⟩
    obtain ⟨c, ⟨U, hU, rfl⟩, h⟩ := r6 ω
    exact ⟨U, hU, h⟩
  intro ω N hN hNK
  have hβ := A.β_pos ω
  obtain ⟨U, hU⟩ := exists_props (D ω) hℓ (H.good ω)
  obtain ⟨hε0, hεW⟩ := eps_len (m := m) (P := P) hT hβ hδ
  obtain ⟨r1, r2⟩ := refine_okF hN _ (H.good ω)
  obtain ⟨a1, a2⟩ := folds_sharp (D ω) (nodeFam (z ω) (W ω)) (H.prep ω).1 (H.prep ω).2.1 hβ
    ((l.map fun g => g ω).flatMap (FLeg.refine N)) r1 (r2.trans_le (H.time' ω)) hε0 (A.quad ω)
      (by linarith)
  have a4 := corrD_sub_le (D ω) hβ.le hℓ le_rfl hN (H.prep ω).2.1 (H.good ω) (H.time' ω) hU
  rw [norm_sub_rev] at a4
  have hv0 : 0 ≤ (D ω).v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hv : (D ω).v ≤ m * (4 * Q + 2) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : (D ω).v = 0 := Finset.sum_eq_zero fun α => α.elim0
      rw [this]; simp
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have := A.v_le ω
      nlinarith
  have h5 := steps_small (P := P) (m := m) hT (A.len ω) hβ hδ hℓ hv0 hv hN hNK
  refine ⟨_, ⟨U, hU, rfl⟩, a1, ?_⟩
  have t := norm_sub_le_norm_sub_add_norm_sub
    (auxCorrF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ((l.map fun g => g ω).flatMap (FLeg.refine N)))
    (corrF (D ω) (β ω) (h₀ ω) ((l.map fun g => g ω).flatMap (FLeg.refine N)))
    (corrD (D ω) (β ω) (h₀ ω) (l.map fun g => g ω) U)
  linarith

end main

end ImpurityComplexity.Folds
