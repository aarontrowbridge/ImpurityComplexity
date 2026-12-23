import ImpurityComplexity.DriveProp
import ImpurityComplexity.ContinuousBath

/-!
# Theorem 1 for one fold with time-dependent Hamiltonians

A `Leg` is a stretch of real time with an impurity Hamiltonian `h(s)` and couplings `λ(s)`, followed
by an operator. `refine N` replaces each leg by `N` constant steps. `theorem_one_driven`: for
Lipschitz drives the auxiliary model with constant steps reproduces the correlator of the continuous
bath to error `δ`.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Sectorial ComplexConjugate MeasureTheory Set
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

/-- A driven stretch of the contour: `h(s)`, `λ(s)` for `0 ≤ s ≤ t`, then the operator `A`. -/
structure Leg (m : ℕ) where
  h : ℝ → IOp m
  lam : ℝ → Fin m → ℂ
  t : ℝ
  A : IOp m
  left : Bool
  o : Bool
  h_even : ∀ s, pp m * h s = h s * pp m
  lam_le : ∀ s α, ‖lam s α‖ ≤ 1
  t_nonneg : 0 ≤ t
  A_par : pp m * A = sg o • (A * pp m)

namespace Leg

/-- The operator at the end of a leg, as a step of no duration. -/
def last (g : Leg m) : Step m :=
  ⟨g.h 0, g.lam 0, 0, g.A, g.left, g.o, g.h_even 0, g.lam_le 0, le_rfl, g.A_par⟩

/-- `k` constant steps of length `τ`, latest first. -/
def steps (g : Leg m) (τ : ℝ) (hτ : 0 ≤ τ) : ℕ → List (Step m)
  | 0 => []
  | k + 1 => ⟨g.h (k * τ), g.lam (k * τ), τ, 1, true, false, g.h_even _, g.lam_le _, hτ,
      by simp [sg]⟩ :: steps g τ hτ k

/-- `N` constant steps, then the operator. -/
noncomputable def refine (N : ℕ) (g : Leg m) : List (Step m) :=
  g.last :: g.steps (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) N

/-- Hermitian, bounded operator, drive with Lipschitz constant `ℓ`. -/
def Good (ℓ : ℝ) (g : Leg m) : Prop :=
  (∀ s, (g.h s).IsHermitian) ∧ ‖g.A‖ ≤ 1 ∧ ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t,
    ‖g.h s - g.h s'‖ ≤ ℓ * |s - s'| ∧ ∀ α, ‖g.lam s α - g.lam s' α‖ ≤ ℓ * |s - s'|

end Leg

/-- The Hamiltonian of a leg. -/
noncomputable def legH (D : DiscreteModel m L) (g : Leg m) (s : ℝ) : Matrix (Occ m L) (Occ m L) ℂ :=
  HW D (g.h s) (g.lam s)

/-- `Y` is the state after the legs `l`, latest first, starting from `ρ`: on each leg it evolves by
    Schrödinger's equation. -/
def Driven (D : DiscreteModel m L) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    List (Leg m) → Matrix (Occ m L) (Occ m L) ℂ → Prop
  | [], Y => Y = ρ
  | g :: l, Y => ∃ U Y', IsProp (legH D g) g.t U ∧ Driven D ρ l Y' ∧ Y = act g.last (U * Y' * Uᴴ)

/-! ## Norm of the hybridization -/

/-- The model with couplings multiplied by `μ`. -/
def scaleV (D : DiscreteModel m L) (μ : Fin m → ℂ) : DiscreteModel m L :=
  { D with V := fun α p => μ α * D.V α p }

lemma HD_eq (D : DiscreteModel m L) (μ : Fin m → ℂ) : HD D μ = (scaleV D μ).Hhyb := by
  have h : ∀ α, (scaleV D μ).B α = μ α • D.B α := fun α => by
    rw [B, B, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_smul _ _ _
  rw [HD, Hhyb]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h, conjTranspose_smul, mul_smul_comm, smul_mul_assoc]; rfl

lemma norm_HD_le (D : DiscreteModel m L) (μ : Fin m → ℂ) :
    ‖HD D μ‖ ≤ ∑ α, ‖μ α‖ * √(D.vsq α) := by
  rw [HD_eq]
  refine (norm_Hhyb_le _).trans_eq (Finset.sum_congr rfl fun α _ => ?_)
  have : (scaleV D μ).vsq α = ‖μ α‖ ^ 2 * D.vsq α := by
    rw [vsq, vsq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [show (scaleV D μ).V α p = μ α * D.V α p from rfl, norm_mul, mul_pow]
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma HD_sub (D : DiscreteModel m L) (μ ν : Fin m → ℂ) : HD D μ - HD D ν = HD D (μ - ν) := by
  rw [HD, HD, HD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Pi.sub_apply, map_sub, sub_smul, sub_smul]; abel

lemma imp_sub' (X Y : IOp m) : (imp X : Matrix (Occ m L) (Occ m L) ℂ) - imp Y = imp (X - Y) := by
  ext p q; simp [imp, sub_mul]

/-- The Hamiltonian of a leg is Lipschitz. -/
lemma legH_lip (D : DiscreteModel m L) {g : Leg m} {ℓ b : ℝ} (hg : g.Good ℓ) (hℓ : 0 ≤ ℓ)
    (hb : D.v ≤ b) : ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t,
      ‖legH D g s - legH D g s'‖ ≤ ℓ * (1 + b) * |s - s'| := by
  intro s hs s' hs'
  obtain ⟨h1, h2⟩ := hg.2.2 s hs s' hs'
  have e : legH D g s - legH D g s' = imp (g.h s - g.h s') + HD D (g.lam s - g.lam s') := by
    rw [legH, legH, HW, HW, ← imp_sub', ← HD_sub]; abel
  rw [e]
  have h3 : ‖HD D (g.lam s - g.lam s')‖ ≤ ℓ * |s - s'| * b := by
    refine (norm_HD_le _ _).trans ?_
    calc _ ≤ ∑ α, ℓ * |s - s'| * √(D.vsq α) :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (h2 α) (Real.sqrt_nonneg _)
      _ = ℓ * |s - s'| * D.v := by rw [← Finset.mul_sum, DiscreteModel.v]
      _ ≤ _ := by gcongr
  refine (norm_add_le_of_le ((norm_imp_le _).trans h1) h3).trans_eq (by ring)

/-! ## Constant steps approximate the drive -/

/-- `Y`, `Y'` arise from `ρ` by multiplication with contractions that differ by at most `e`. -/
def Near (ρ : Matrix (Occ m L) (Occ m L) ℂ) (e : ℝ) (Y Y' : Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∃ P R P' R' : Matrix (Occ m L) (Occ m L) ℂ, Y = P * ρ * R ∧ Y' = P' * ρ * R' ∧ ‖P‖ ≤ 1 ∧
    ‖R‖ ≤ 1 ∧ ‖P'‖ ≤ 1 ∧ ‖R'‖ ≤ 1 ∧ ‖P - P'‖ ≤ e ∧ ‖R - R'‖ ≤ e

lemma sub_mul_le {A B A' B' : Matrix (Occ m L) (Occ m L) ℂ} {e f : ℝ} (hB : ‖B‖ ≤ 1)
    (hA' : ‖A'‖ ≤ 1) (h1 : ‖A - A'‖ ≤ e) (h2 : ‖B - B'‖ ≤ f) : ‖A * B - A' * B'‖ ≤ e + f := by
  have e1 : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e1]
  refine norm_add_le_of_le ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · exact (mul_le_mul h1 hB (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq (mul_one e)
  · exact (mul_le_mul hA' h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul f)

lemma Near.sandwich {ρ Y Y' : Matrix (Occ m L) (Occ m L) ℂ} {e f : ℝ} (h : Near ρ e Y Y')
    {A B A' B' : Matrix (Occ m L) (Occ m L) ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hA' : ‖A'‖ ≤ 1)
    (hB' : ‖B'‖ ≤ 1) (h1 : ‖A - A'‖ ≤ f) (h2 : ‖B - B'‖ ≤ f) :
    Near ρ (e + f) (A * Y * B) (A' * Y' * B') := by
  obtain ⟨P, R, P', R', rfl, rfl, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨A * P, R * B, A' * P', R' * B', by simp only [Matrix.mul_assoc],
    by simp only [Matrix.mul_assoc], mul_contr hA a1, mul_contr a2 hB, mul_contr hA' a3,
    mul_contr a4 hB', ?_, sub_mul_le hB a4 a6 h2⟩
  rw [add_comm]; exact sub_mul_le a1 hA' h1 a5

lemma Near.act {ρ Y Y' : Matrix (Occ m L) (Occ m L) ℂ} {e : ℝ} (h : Near ρ e Y Y') (s : Step m)
    (hA : ‖s.A‖ ≤ 1) : Near ρ e (act s Y) (act s Y') := by
  have h1 : ‖(imp s.A : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := (norm_imp_le _).trans hA
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  have key : ∀ A B : Matrix (Occ m L) (Occ m L) ℂ, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      Near ρ e (A * Y * B) (A * Y' * B) := fun A B a b => by
    simpa using h.sandwich (f := 0) a b a b (by simp) (by simp)
  unfold Exchange.act
  split_ifs
  · simpa using key _ 1 h1 h0
  · have := key (PP m L) (imp s.A * PP m L) norm_PP (mul_contr h1 norm_PP)
    simpa only [Matrix.mul_assoc] using this
  · simpa using key 1 _ h0 h1

lemma Near.mono {ρ Y Y' : Matrix (Occ m L) (Occ m L) ℂ} {e f : ℝ} (h : Near ρ e Y Y') (hf : e ≤ f) :
    Near ρ f Y Y' := by
  obtain ⟨P, R, P', R', a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨P, R, P', R', a1, a2, a3, a4, a5, a6, a7.trans hf, a8.trans hf⟩

lemma Near.conj {ρ Y Y' U V : Matrix (Occ m L) (Occ m L) ℂ} {e f : ℝ} (h : Near ρ e Y Y')
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : ‖U - V‖ ≤ f) :
    Near ρ (e + f) (U * Y * Uᴴ) (V * Y' * Vᴴ) := by
  have h1 : ‖Uᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose U).trans_le hU
  have h2 : ‖Vᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose V).trans_le hV
  have h3 : ‖Uᴴ - Vᴴ‖ ≤ f := by
    rw [← conjTranspose_sub]; exact (l2_opNorm_conjTranspose _).trans_le hUV
  exact h.sandwich hU h1 hV h2 hUV h3

lemma steps_arith {ℓ b x y N : ℝ} (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 ≤ N) :
    ℓ * (1 + b) * x ^ 2 / N + ℓ * (1 + b) * y ^ 2 / N ≤ ℓ * (1 + b) * (y + x) ^ 2 / N := by
  rw [← add_div, ← mul_add]
  gcongr; nlinarith [mul_nonneg hx hy]

variable (D : DiscreteModel m L)

lemma prodE_conj {H : ℝ → Matrix (Occ m L) (Occ m L) ℂ} (hH : ∀ s, (H s).IsHermitian) (τ : ℝ) (k : ℕ) :
    (prodE H τ (k + 1))ᴴ = (prodE H τ k)ᴴ * exp ((Complex.I * τ) • H (k * τ)) := by
  rw [prodE, conjTranspose_mul, stepE, ← Matrix.exp_conjTranspose, conjTranspose_smul, (hH _).eq]
  congr 3; simp

lemma act_one (h : IOp m) (lam : Fin m → ℂ) (t : ℝ) (h1 h2 h3 h4) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    act (⟨h, lam, t, 1, true, false, h1, h2, h3, h4⟩ : Step m) Y = Y := by
  show imp 1 * Y = Y
  rw [imp, one_kronecker_one, Matrix.one_mul]

lemma state_cons (s : Step m) (l : List (Step m)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    state D (s :: l) ρ = act s (exp ((-(Complex.I * s.t)) • HW D s.h s.lam) * state D l ρ *
      exp ((Complex.I * s.t) • HW D s.h s.lam)) := rfl

/-- The constant steps apply `prodE`. -/
lemma state_steps {g : Leg m} (hg : ∀ s, (legH D g s).IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ)
    (l : List (Step m)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) : ∀ k : ℕ,
    state D (g.steps τ hτ k ++ l) ρ = prodE (legH D g) τ k * state D l ρ * (prodE (legH D g) τ k)ᴴ
  | 0 => by simp [Leg.steps, prodE]
  | k + 1 => by
    rw [Leg.steps, List.cons_append, state_cons, act_one, state_steps hg τ hτ l ρ k,
      prodE_conj hg, prodE]
    show stepE (legH D g (k * τ)) τ * _ * exp ((Complex.I * τ) • legH D g (k * τ)) = _
    simp only [Matrix.mul_assoc]

lemma state_refine {g : Leg m} (hg : ∀ s, (legH D g s).IsHermitian) (N : ℕ) (l : List (Step m))
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) : state D (g.refine N ++ l) ρ =
      act g.last (prodE (legH D g) (g.t / N) N * state D l ρ * (prodE (legH D g) (g.t / N) N)ᴴ) := by
  rw [Leg.refine, List.cons_append, state_cons, state_steps D hg]
  show act g.last (exp ((-(Complex.I * (0 : ℝ))) • _) * _ * exp ((Complex.I * (0 : ℝ)) • _)) = _
  simp

/-- **Constant steps approximate the driven state.** -/
lemma near_refine {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0)
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) : ∀ (l : List (Leg m)) (Y : Matrix (Occ m L) (Occ m L) ℂ),
      (∀ g ∈ l, g.Good ℓ) → Driven D ρ l Y →
      Near ρ (ℓ * (1 + b) * (l.map Leg.t).sum ^ 2 / N) Y (state D (l.flatMap (Leg.refine N)) ρ) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  intro l
  induction l with
  | nil =>
    rintro Y - rfl
    exact ⟨1, 1, 1, 1, by simp, by simp [state], h0, h0, h0, h0, by simp, by simp⟩
  | cons g l ih =>
    rintro Y hl ⟨U, Y', hU, hY', rfl⟩
    have hg := hl g List.mem_cons_self
    have hH : ∀ s, (legH D g s).IsHermitian := fun s => herm_HW D (hg.1 s) _
    have h1 := ih Y' (fun g hg => hl g (List.mem_cons_of_mem _ hg)) hY'
    have h2 := hU.sub_prodE_le g.t_nonneg (fun s _ => hH s) (legH_lip D hg hℓ hb) (by positivity) hN
    have h3 := hU.norm_le g.t_nonneg fun s _ => hH s
    have h4 : ‖prodE (legH D g) (g.t / N) N‖ ≤ 1 := norm_prodE N fun j _ => hH _
    have ht : 0 ≤ (l.map Leg.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    rw [List.flatMap_cons, state_refine D hH, List.map_cons, List.sum_cons]
    exact ((h1.conj h3 h4 h2).mono (steps_arith hℓ hb0 ht g.t_nonneg N.cast_nonneg)).act _ hg.2.1

/-- Traces of nearby states. -/
lemma Near.trace_le {H₀ : Matrix (Occ m L) (Occ m L) ℂ} (hH : H₀.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    {e : ℝ} {Y Y' : Matrix (Occ m L) (Occ m L) ℂ} (h : Near (heat H₀ β) e Y Y') :
    ‖Y.trace - Y'.trace‖ ≤ 2 * e * (heat H₀ β).trace.re := by
  obtain ⟨P, R, P', R', rfl, rfl, a1, a2, a3, a4, a5, a6⟩ := h
  have he : 0 ≤ e := (norm_nonneg _).trans a5
  have hC : ‖R * P - R' * P'‖ ≤ 2 * e := by
    refine (sub_mul_le a1 a4 a6 a5).trans_eq (by ring)
  have e1 : (P * heat H₀ β * R).trace - (P' * heat H₀ β * R').trace =
      (heat H₀ β * (R * P - R' * P')).trace := by
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_assoc P, trace_mul_comm P, Matrix.mul_assoc P',
      trace_mul_comm P', Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e1]
  have key : ∀ C : Matrix (Occ m L) (Occ m L) ℂ, ‖C‖ ≤ 1 →
      ‖(heat H₀ β * C).trace‖ ≤ (heat H₀ β).trace.re := by
    intro C hC
    have := thermal_correlator_le H₀ hH [(β, 1)] (by simp)
      (fun p hp => by
        obtain rfl := List.mem_singleton.mp hp; exact ⟨hβ, norm_one_matrix_le⟩) C hC
    simpa [word] using this
  rcases he.eq_or_lt with h0 | h0
  · have : R * P - R' * P' = 0 := norm_le_zero_iff.mp (by rw [← h0] at hC; simpa using hC)
    rw [this, ← h0]; simp
  · have h2 := key (((2 * e : ℝ) : ℂ)⁻¹ • (R * P - R' * P')) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]; exact hC)
    rw [Matrix.mul_smul, trace_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h2
    exact h2

end ImpurityComplexity.Exchange
