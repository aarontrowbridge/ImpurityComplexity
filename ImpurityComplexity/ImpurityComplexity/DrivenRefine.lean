import ImpurityComplexity.DriveTheorem
import ImpurityComplexity.DrivenExchange
import ImpurityComplexity.RescaledBath
import ImpurityComplexity.QuenchCounter
import ImpurityComplexity.FoldsDrive

/-!
# Continuous drives of the bath levels

An `LLeg` drives the impurity, the couplings and the bath levels `e(s)` on a stretch of real time;
`DrivenL` is the state given by Schrödinger's equation, and `LLeg.refine N` freezes drive and levels
at the left ends of `N` equal pieces. `drivenL_sub_le` bounds the error by `2 ℓ (1 + b + L) T²/N`.
`drivenL_sub_unif` bounds it by `(2 (1 + b) + 8 b² W²) ℓ T²/N`, independently of the number `L` of
levels: the levels are moved in the kernel (`corrL_levels_sub`), the drive by Duhamel's formula
(`near_fine`). `one_foldL` is `one_foldD` for continuously moving levels.
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Sectorial ComplexConjugate MeasureTheory Set
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m L : ℕ}

/-! ## Legs with moving levels -/

/-- A driven stretch of the contour in which bath level `p` has energy `e s p` at time `s`. -/
structure LLeg (m L : ℕ) extends Leg m where
  e : ℝ → Fin L → ℝ

namespace LLeg

/-- `Leg.Good`, and every level is Lipschitz with constant `ℓ`. -/
def Good (ℓ : ℝ) (g : LLeg m L) : Prop :=
  g.toLeg.Good ℓ ∧ ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t, ∀ p, |g.e s p - g.e s' p| ≤ ℓ * |s - s'|

/-- The operator at the end of a leg, with the levels of `s = 0`. -/
def last (g : LLeg m L) : LStep m L := { g.toLeg.last with e := g.e 0 }

/-- `k` constant steps of length `τ`, latest first: step `j` has the drive of time `a j`, the levels
    of time `b j` and auxiliary frequencies equal to the levels of time `c j`. -/
def dsteps (g : LLeg m L) (τ : ℝ) (hτ : 0 ≤ τ) (a b c : ℕ → ℝ) : ℕ → List (DStep m L (Fin L))
  | 0 => []
  | k + 1 => ⟨⟨⟨g.h (a k), g.lam (a k), τ, 1, true, false, g.h_even _, g.lam_le _, hτ,
      by simp [sg]⟩, g.e (b k)⟩, fun p => (g.e (c k) p : ℂ)⟩ :: dsteps g τ hτ a b c k

/-- `k` constant steps of length `τ`: step `j` has the drive of time `a j` and the levels of time
    `b j`. -/
def steps (g : LLeg m L) (τ : ℝ) (hτ : 0 ≤ τ) (a b : ℕ → ℝ) (k : ℕ) : List (LStep m L) :=
  (g.dsteps τ hτ a b b k).map (·.toLStep)

/-- `N` constant steps with drive and levels frozen at the left ends, then the operator. -/
noncomputable def refine (N : ℕ) (g : LLeg m L) : List (LStep m L) :=
  g.last :: g.steps (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) (fun k => k * (g.t / N))
    (fun k => k * (g.t / N)) N

end LLeg

/-- The Hamiltonian of a leg with moving levels. -/
noncomputable def legHL (D : DiscreteModel m L) (g : LLeg m L) (s : ℝ) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  HL D (g.e s) (g.h s) (g.lam s)

/-- `Y` is the state after the legs `l`, latest first, starting from `ρ`: on each leg it evolves by
    Schrödinger's equation with the moving levels. -/
def DrivenL (D : DiscreteModel m L) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    List (LLeg m L) → Matrix (Occ m L) (Occ m L) ℂ → Prop
  | [], Y => Y = ρ
  | g :: l, Y => ∃ U Y', IsProp (legHL D g) g.t U ∧ DrivenL D ρ l Y' ∧
      Y = act g.toLeg.last (U * Y' * Uᴴ)

/-! ## Norm of the level Hamiltonian -/

variable (D : DiscreteModel m L)

lemma norm_number (p : Fin L) : ‖(D.c p)ᴴ * D.c p‖ ≤ 1 := by
  have e : (D.c p)ᴴ * D.c p =
      (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ ((D.c₀ p)ᴴ * D.c₀ p) := by
    rw [DiscreteModel.c, conjTranspose_kronecker, ← mul_kronecker_mul, parity_conj, parity_sq]
  have h0 : ‖D.c₀ p‖ ≤ 1 := by
    unfold DiscreteModel.c₀
    split_ifs
    · exact norm_jw_le p
    · rw [l2_opNorm_conjTranspose]; exact norm_jw_le p
  rw [e]
  refine (Quench.norm_one_kron_le _).trans ((norm_mul_le _ _).trans ?_)
  rw [l2_opNorm_conjTranspose]
  nlinarith [norm_nonneg (D.c₀ p)]

lemma norm_Hlev_le (x : Fin L → ℝ) : ‖Hlev D x‖ ≤ ∑ p, |x p| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_number D p) (abs_nonneg _)).trans_eq (mul_one _)

lemma Hlev_sub (x y : Fin L → ℝ) : Hlev D x - Hlev D y = Hlev D (x - y) := by
  rw [Hlev, Hlev, Hlev, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.sub_apply, Complex.ofReal_sub, sub_smul]

lemma HL_sub (e e' : Fin L → ℝ) (h h' : IOp m) (lam lam' : Fin m → ℂ) :
    HL D e h lam - HL D e' h' lam' = (HW D h lam - HW D h' lam') + Hlev D (e - e') := by
  rw [← Hlev_sub, HL, HL, HW, HW]; abel

/-- The Hamiltonian of a leg is Lipschitz; the levels contribute `ℓ L`. -/
lemma legHL_lip {g : LLeg m L} {ℓ b : ℝ} (hg : g.Good ℓ) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) :
    ∀ s ∈ Icc 0 g.t, ∀ s' ∈ Icc 0 g.t,
      ‖legHL D g s - legHL D g s'‖ ≤ ℓ * (1 + (b + L)) * |s - s'| := by
  intro s hs s' hs'
  have h1 := legH_lip D hg.1 hℓ hb s hs s' hs'
  have h2 : ‖Hlev D (g.e s - g.e s')‖ ≤ L * (ℓ * |s - s'|) := by
    refine (norm_Hlev_le D _).trans ?_
    calc _ ≤ ∑ _p : Fin L, ℓ * |s - s'| := Finset.sum_le_sum fun p _ => hg.2 s hs s' hs' p
      _ = _ := by simp
  rw [legHL, legHL, HL_sub]
  refine (norm_add_le_of_le h1 h2).trans_eq ?_
  ring

lemma herm_legHL {g : LLeg m L} (hg : ∀ s, (g.h s).IsHermitian) (s : ℝ) :
    (legHL D g s).IsHermitian :=
  herm_HL D _ (hg s) _

/-! ## Products of constant steps -/

section prod
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `k` constant steps of length `τ` with the Hamiltonians `H 0, …, H (k - 1)`, latest first. -/
noncomputable def prodL (H : ℕ → Matrix n n ℂ) (τ : ℝ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => stepE (H k) τ * prodL H τ k

lemma norm_prodL {H : ℕ → Matrix n n ℂ} (hH : ∀ j, (H j).IsHermitian) (τ : ℝ) :
    ∀ k, ‖prodL H τ k‖ ≤ 1
  | 0 => norm_le_of_star_mul (by simp [prodL])
  | k + 1 => (norm_mul_le _ _).trans ((mul_le_mul (norm_stepE (hH k) _) (norm_prodL hH τ k)
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

lemma prodE_eq (H : ℝ → Matrix n n ℂ) (τ : ℝ) :
    ∀ k, prodE H τ k = prodL (fun j => H (j * τ)) τ k
  | 0 => rfl
  | k + 1 => by rw [prodE, prodL, prodE_eq H τ k]

lemma prodL_congr {H H' : ℕ → Matrix n n ℂ} (τ : ℝ) :
    ∀ k, (∀ j < k, H j = H' j) → prodL H τ k = prodL H' τ k
  | 0, _ => rfl
  | k + 1, h => by
    rw [prodL, prodL, h k k.lt_succ_self, prodL_congr τ k fun j hj => h j (hj.trans k.lt_succ_self)]

lemma prodL_add (H : ℕ → Matrix n n ℂ) (τ : ℝ) (k : ℕ) :
    ∀ M, prodL H τ (k + M) = prodL (fun j => H (k + j)) τ M * prodL H τ k
  | 0 => by simp [prodL]
  | M + 1 => by rw [← add_assoc, prodL, prodL_add H τ k M, prodL, Matrix.mul_assoc]

lemma stepE_add (K : Matrix n n ℂ) (a b : ℝ) : stepE K a * stepE K b = stepE K (a + b) := by
  rw [stepE, stepE, stepE, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl K).smul_left _).smul_right _), ← add_smul]
  congr 2; push_cast; ring

lemma prodL_const (K : Matrix n n ℂ) (τ : ℝ) : ∀ M : ℕ, prodL (fun _ => K) τ M = stepE K (M * τ)
  | 0 => by simp [prodL, stepE]
  | M + 1 => by rw [prodL, prodL_const K τ M, stepE_add]; congr 1; push_cast; ring

/-- Merging `M` equal steps. -/
lemma prodL_merge (K : ℕ → Matrix n n ℂ) (τ : ℝ) {M : ℕ} (hM : 0 < M) :
    ∀ k, prodL (fun j => K (j / M)) τ (k * M) = prodL K (M * τ) k
  | 0 => by simp [prodL]
  | k + 1 => by
    rw [add_mul, one_mul, prodL_add, prodL_merge K τ hM k, prodL]
    congr 1
    rw [prodL_congr τ M (H' := fun _ => K k) fun j hj => by
      show K ((k * M + j) / M) = K k
      rw [show k * M + j = j + M * k by ring, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hj,
        zero_add]]
    exact prodL_const _ _ _

lemma prodL_conj {H : ℕ → Matrix n n ℂ} (hH : ∀ j, (H j).IsHermitian) (τ : ℝ) (k : ℕ) :
    (prodL H τ (k + 1))ᴴ = (prodL H τ k)ᴴ * exp ((Complex.I * τ) • H k) := by
  rw [prodL, conjTranspose_mul, stepE, ← Matrix.exp_conjTranspose, conjTranspose_smul, (hH _).eq]
  congr 3; simp

lemma norm_stepE_sub {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {τ : ℝ}
    (hτ : 0 ≤ τ) : ‖stepE A τ - stepE B τ‖ ≤ ‖A - B‖ * τ := by
  obtain ⟨V, h0, h1, hV⟩ := Folds.isProp_const A τ
  have := duhamel_step (H := fun _ => A) (fun _ _ => hA) h0 hV le_rfl hτ le_rfl hB
    (fun _ _ => le_rfl)
  rwa [h0, Matrix.mul_one, sub_zero, h1] at this

/-- **Duhamel for products of constant steps.** -/
lemma prodL_sub_le {H H' : ℕ → Matrix n n ℂ} (hH : ∀ j, (H j).IsHermitian)
    (hH' : ∀ j, (H' j).IsHermitian) {τ κ : ℝ} (hτ : 0 ≤ τ) :
    ∀ k : ℕ, (∀ j < k, ‖H j - H' j‖ ≤ κ) → ‖prodL H τ k - prodL H' τ k‖ ≤ k * (κ * τ)
  | 0, _ => by simp [prodL]
  | k + 1, h => by
    have e : prodL H τ (k + 1) - prodL H' τ (k + 1) =
        (stepE (H k) τ - stepE (H' k) τ) * prodL H τ k +
          stepE (H' k) τ * (prodL H τ k - prodL H' τ k) := by
      rw [prodL, prodL, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have a1 := (norm_stepE_sub (hH k) (hH' k) hτ).trans
      (mul_le_mul_of_nonneg_right (h k k.lt_succ_self) hτ)
    have a2 := prodL_sub_le hH hH' hτ k (fun j hj => h j (hj.trans k.lt_succ_self))
    refine (norm_add_le_of_le ((norm_mul_le _ _).trans (mul_le_mul a1 (norm_prodL hH τ k)
      (norm_nonneg _) ((norm_nonneg _).trans a1))) ((norm_mul_le _ _).trans
        (mul_le_mul (norm_stepE (hH' k) τ) a2 (norm_nonneg _) zero_le_one))).trans_eq ?_
    push_cast; ring

end prod

/-! ## The state after constant steps -/

lemma stateL_cons (s : LStep m L) (l : List (LStep m L)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    stateL D (s :: l) ρ = act s.toStep (exp ((-(Complex.I * s.t)) • HL D s.e s.h s.lam) *
      stateL D l ρ * exp ((Complex.I * s.t) • HL D s.e s.h s.lam)) := rfl

lemma steps_eq (g : LLeg m L) (τ : ℝ) (hτ : 0 ≤ τ) (a b c : ℕ → ℝ) :
    ∀ k, (g.dsteps τ hτ a b c k).map (·.toLStep) = g.steps τ hτ a b k
  | 0 => rfl
  | k + 1 => by
    rw [LLeg.steps, LLeg.dsteps, LLeg.dsteps, List.map_cons, List.map_cons]
    congr 1
    exact steps_eq g τ hτ a b c k

/-- The Hamiltonians of the steps. -/
noncomputable def stepH (g : LLeg m L) (a b : ℕ → ℝ) (j : ℕ) : Matrix (Occ m L) (Occ m L) ℂ :=
  HL D (g.e (b j)) (g.h (a j)) (g.lam (a j))

lemma herm_stepH {g : LLeg m L} (hg : ∀ s, (g.h s).IsHermitian) (a b : ℕ → ℝ) (j : ℕ) :
    (stepH D g a b j).IsHermitian := herm_HL D _ (hg _) _

/-- Constant steps apply `prodL`. -/
lemma stateL_steps {g : LLeg m L} (hg : ∀ s, (g.h s).IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ)
    (a b : ℕ → ℝ) (l : List (LStep m L)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) : ∀ k : ℕ,
    stateL D (g.steps τ hτ a b k ++ l) ρ =
      prodL (stepH D g a b) τ k * stateL D l ρ * (prodL (stepH D g a b) τ k)ᴴ
  | 0 => by simp [LLeg.steps, LLeg.dsteps, prodL]
  | k + 1 => by
    rw [LLeg.steps, LLeg.dsteps, List.map_cons, List.cons_append, stateL_cons, ← LLeg.steps,
      stateL_steps hg τ hτ a b l ρ k, prodL_conj (herm_stepH D hg a b), prodL]
    show act ⟨_, _, _, 1, true, false, _, _, _, _⟩ _ = _
    rw [act_one]
    show stepE (stepH D g a b k) τ * _ * exp ((Complex.I * τ) • stepH D g a b k) = _
    simp only [Matrix.mul_assoc]

/-- The operator at the end of a leg takes no time. -/
lemma stateL_last (g : LLeg m L) (l : List (LStep m L)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    stateL D (g.last :: l) ρ = act g.toLeg.last (stateL D l ρ) := by
  rw [stateL_cons]
  show act g.toLeg.last (exp ((-(Complex.I * (0 : ℝ))) • _) * _ *
    exp ((Complex.I * (0 : ℝ)) • _)) = _
  simp

/-- The state after `N` constant steps. -/
lemma stateL_refine {g : LLeg m L} (hg : ∀ s, (g.h s).IsHermitian) (N : ℕ) (l : List (LStep m L))
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) : stateL D (g.refine N ++ l) ρ =
      act g.toLeg.last (prodE (legHL D g) (g.t / N) N * stateL D l ρ *
        (prodE (legHL D g) (g.t / N) N)ᴴ) := by
  rw [LLeg.refine, List.cons_append, stateL_last, stateL_steps D hg, prodE_eq]
  rfl

lemma steps_toStep (g : LLeg m L) (τ : ℝ) (hτ : 0 ≤ τ) (b : ℕ → ℝ) :
    ∀ k, (g.steps τ hτ (fun k => k * τ) b k).map (·.toStep) = g.toLeg.steps τ hτ k
  | 0 => rfl
  | k + 1 => by
    rw [LLeg.steps, LLeg.dsteps, List.map_cons, List.map_cons, ← LLeg.steps,
      steps_toStep g τ hτ b k]; rfl

lemma refine_toStep (N : ℕ) (g : LLeg m L) : (g.refine N).map (·.toStep) = g.toLeg.refine N := by
  rw [LLeg.refine, List.map_cons, steps_toStep]; rfl

/-- Hermitian steps, bounded operators, and the duration of the legs, for any steps that refine the
    drive of the legs `l` into `K` pieces. -/
lemma ok_of_toStep {ℓ : ℝ} {K : ℕ} (hK : K ≠ 0) (l : List (LLeg m L)) (hl : ∀ g ∈ l, g.Good ℓ)
    (r : List (LStep m L)) (hr : r.map (·.toStep) = (l.map (·.toLeg)).flatMap (Leg.refine K)) :
    (∀ s ∈ r, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧ (r.map (·.t)).sum = (l.map fun g => g.t).sum := by
  obtain ⟨h1, h2⟩ := refine_ok hK (l.map (·.toLeg)) (fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact (hl g' hg').1)
  refine ⟨fun s hs => h1 s.toStep (hr ▸ List.mem_map_of_mem hs), ?_⟩
  have e2 : r.map (·.t) = (r.map (·.toStep)).map Step.t := by rw [List.map_map]; rfl
  rw [e2, hr, h2, List.map_map]; rfl

lemma refine_flat (N : ℕ) (l : List (LLeg m L)) :
    (l.flatMap (LLeg.refine N)).map (·.toStep) = (l.map (·.toLeg)).flatMap (Leg.refine N) := by
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun g _ => refine_toStep N g

lemma refine_okL {ℓ : ℝ} {N : ℕ} (hN : N ≠ 0) (l : List (LLeg m L)) (hl : ∀ g ∈ l, g.Good ℓ) :
    (∀ s ∈ l.flatMap (LLeg.refine N), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) ∧
      ((l.flatMap (LLeg.refine N)).map (·.t)).sum = (l.map fun g => g.t).sum :=
  ok_of_toStep hN l hl _ (refine_flat N l)

/-! ## Constant steps approximate moving levels -/

/-- **Constant steps approximate the state with moving levels**, with the Lipschitz constant
    `ℓ (1 + b + L)` of the Hamiltonian. -/
lemma near_refineL {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0)
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    ∀ (l : List (LLeg m L)) (Y : Matrix (Occ m L) (Occ m L) ℂ), (∀ g ∈ l, g.Good ℓ) →
      DrivenL D ρ l Y → Near ρ (ℓ * (1 + (b + L)) * (l.map fun g => g.t).sum ^ 2 / N) Y
        (stateL D (l.flatMap (LLeg.refine N)) ρ) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  intro l
  induction l with
  | nil =>
    rintro Y - rfl
    exact ⟨1, 1, 1, 1, by simp, by simp [stateL], h0, h0, h0, h0, by simp, by simp⟩
  | cons g l ih =>
    rintro Y hl ⟨U, Y', hU, hY', rfl⟩
    have hg := hl g List.mem_cons_self
    have hH : ∀ s, (legHL D g s).IsHermitian := herm_legHL D hg.1.1
    have h1 := ih Y' (fun g hg => hl g (List.mem_cons_of_mem _ hg)) hY'
    have h2 := hU.sub_prodE_le g.t_nonneg (fun s _ => hH s) (legHL_lip D hg hℓ hb) (by positivity)
      hN
    have h3 := hU.norm_le g.t_nonneg fun s _ => hH s
    have h4 : ‖prodE (legHL D g) (g.t / N) N‖ ≤ 1 := norm_prodE N fun j _ => hH _
    have ht : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    rw [List.flatMap_cons, stateL_refine D hg.1.1, List.map_cons, List.sum_cons]
    exact ((h1.conj h3 h4 h2).mono (steps_arith hℓ (by positivity) ht g.t_nonneg
      N.cast_nonneg)).act _ hg.1.2.1

/-- Ratios of traces of nearby states. -/
lemma near_ratio {H₀ : Matrix (Occ m L) (Occ m L) ℂ} (hH : H₀.IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    {e : ℝ} {Y Y' : Matrix (Occ m L) (Occ m L) ℂ} (h : Near (heat H₀ β) e Y Y') :
    ‖Y.trace / (heat H₀ β).trace - Y'.trace / (heat H₀ β).trace‖ ≤ 2 * e := by
  obtain ⟨hpos, him⟩ := partition_pos hH hβ
  have h1 := h.trace_le hH hβ
  rw [← sub_div, norm_div, div_le_iff₀ (by rw [him, Complex.norm_real]; exact abs_pos.mpr hpos.ne')]
  have h2 : ‖(heat H₀ β).trace‖ = (heat H₀ β).trace.re := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  rwa [h2]

/-- **Constant steps approximate the correlator with moving levels**; the bound grows with the
    number `L` of levels. -/
theorem drivenL_sub_le {β ℓ b T : ℝ} (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ}
    (hN : N ≠ 0) {h₀ : IOp m} (hh : h₀.IsHermitian) {l : List (LLeg m L)}
    (hl : ∀ g ∈ l, g.Good ℓ) (hT : (l.map fun g => g.t).sum ≤ T)
    {Y : Matrix (Occ m L) (Occ m L) ℂ} (hY : DrivenL D (heat (HW D h₀ fun _ => 1) β) l Y) :
    ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - corrL D β h₀ (l.flatMap (LLeg.refine N))‖ ≤
      2 * (ℓ * (1 + (b + L)) * T ^ 2 / N) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have h1 := near_ratio (herm_HW D hh fun _ => 1) hβ (near_refineL D hℓ hb hN _ l Y hl hY)
  refine h1.trans ?_
  have := N.cast_nonneg (α := ℝ)
  gcongr

/-- **Correlators of the driven bath are bounded by one.** -/
lemma norm_corrL_le {β : ℝ} (hβ : 0 < β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (l : List (LStep m L)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ‖corrL D β h₀ l‖ ≤ 1 := by
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh fun _ => 1) hβ.le
  have hm : (l.map LStep.self).map (·.toLStep) = l := by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) l
  have hle : ‖(stateL D l (thermal D β h₀)).trace‖ ≤
      (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
    rw [← hm, ← contour_valueD D (physFam D) h₀ H hβ.le (l.map LStep.self)]
    exact sys_boundD D (physFam D) H hh hβ (l.map LStep.self)
      (fun s hs => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hl q hq) _ (bare_sysWord _)
  rw [thermal, stateL_smul, trace_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hb.le] at hle
  have h2 : ‖(stateL D l (heat (HW D h₀ fun _ => 1) β)).trace‖ ≤
      ‖(heat (HW D h₀ fun _ => 1) β).trace‖ := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hPpos.le]
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hb)
  rw [corrL, norm_div]
  exact div_le_one_of_le₀ h2 (norm_nonneg _)

/-! ## Phases of real rates -/

section clock
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Time spent in the steps `l` up to time `s`. -/
noncomputable def clock : List (DStep m L J) → ℝ → ℝ
  | [], _ => 0
  | d :: r, s => clock r s + min (max (s - dur r) 0) d.t

lemma clock_mono : ∀ (l : List (DStep m L J)) {s s' : ℝ}, s' ≤ s → clock l s' ≤ clock l s
  | [], _, _, _ => le_rfl
  | d :: r, s, s', h => by
    have h1 := clock_mono r h
    have h2 : min (max (s' - dur r) 0) d.t ≤ min (max (s - dur r) 0) d.t := by gcongr
    simp only [clock]; linarith

lemma clock_nonneg : ∀ (l : List (DStep m L J)) (s : ℝ), 0 ≤ clock l s
  | [], _ => le_rfl
  | d :: r, s => by
    have h1 := clock_nonneg r s
    have h2 : 0 ≤ min (max (s - dur r) 0) d.t := le_min (le_max_right _ _) d.t_nonneg
    simp only [clock]; linarith

lemma clock_le : ∀ (l : List (DStep m L J)) (s : ℝ), clock l s ≤ dur l
  | [], _ => le_rfl
  | d :: r, s => by
    have h1 := clock_le r s
    have h2 := min_le_right (max (s - dur r) 0) d.t
    simp only [clock]; rw [dur_cons]; linarith

variable {I : Type*}

lemma phase_im (f : DStep m L J → I → ℂ) (i : I) :
    ∀ l : List (DStep m L J), (∀ d ∈ l, (f d i).im = 0) → ∀ s, (phase f l s i).im = 0
  | [], _, _ => by simp [phase]
  | d :: r, h, s => by
    have h1 := phase_im f i r (fun d hd => h d (List.mem_cons_of_mem _ hd)) s
    have h2 := h d List.mem_cons_self
    simp only [phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, h1, h2]
    ring

/-- Phases whose rates differ by at most `ε` differ by at most `ε` times the elapsed time. -/
lemma phase_sub_le (f g : DStep m L J → I → ℂ) (i : I) {ε : ℝ} :
    ∀ l : List (DStep m L J), (∀ d ∈ l, ‖f d i - g d i‖ ≤ ε) → ∀ {s s' : ℝ}, s' ≤ s →
      ‖(phase f l s i - phase f l s' i) - (phase g l s i - phase g l s' i)‖ ≤
        ε * (clock l s - clock l s')
  | [], _, s, s', _ => by simp [phase, clock]
  | d :: r, h, s, s', hss => by
    have ih := phase_sub_le f g i r (fun d hd => h d (List.mem_cons_of_mem _ hd)) hss
    have hd := h d List.mem_cons_self
    have hc : min (max (s' - dur r) 0) d.t ≤ min (max (s - dur r) 0) d.t := by gcongr
    have e : (phase f (d :: r) s i - phase f (d :: r) s' i) -
        (phase g (d :: r) s i - phase g (d :: r) s' i) =
        ((phase f r s i - phase f r s' i) - (phase g r s i - phase g r s' i)) +
          ((min (max (s - dur r) 0) d.t - min (max (s' - dur r) 0) d.t : ℝ) : ℂ) *
            (f d i - g d i) := by
      simp only [phase, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc)]
    calc _ ≤ ε * (clock r s - clock r s') +
          (min (max (s - dur r) 0) d.t - min (max (s' - dur r) 0) d.t) * ε :=
          add_le_add ih (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hc))
      _ = ε * (clock (d :: r) s - clock (d :: r) s') := by simp only [clock]; ring

end clock

/-! ## The kernel of moved levels -/

lemma norm_exp_sub_real {z z' : ℂ} (hz : z.im = 0) (hz' : z'.im = 0) :
    ‖Complex.exp (-Complex.I * z) - Complex.exp (-Complex.I * z')‖ ≤ ‖z - z'‖ := by
  have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  have e2 : z' = (z'.re : ℂ) := Complex.ext rfl (by simp [hz'])
  have h := Rescaled.norm_exp_sub_le 1 z.re z'.re
  rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa using h

/-- **The kernel moves by at most `v² δ`** if every real phase moves by at most `δ`. -/
lemma KD_phys_sub {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (α α' : Fin m) {θ θ' : Fin L → ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hθ : ∀ p, (θ p).im = 0) (hθ' : ∀ p, (θ' p).im = 0)
    (h : ∀ p, ‖θ p - θ' p‖ ≤ δ) :
    ‖(physFam D).KD β α α' θ' u - (physFam D).KD β α α' θ u‖ ≤ D.v ^ 2 * δ := by
  rw [Fam.KD, Fam.KD, ← Finset.sum_sub_distrib]
  have key : ∀ p, ‖(physFam D).a α p * (physFam D).b α' p *
      (gu β u ((physFam D).w p) * Complex.exp (-Complex.I * θ' p)) -
      (physFam D).a α p * (physFam D).b α' p *
        (gu β u ((physFam D).w p) * Complex.exp (-Complex.I * θ p))‖ ≤
      ‖D.V α p‖ * ‖D.V α' p‖ * δ := by
    intro p
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul]
    have g1 : ‖gu β u ((physFam D).w p)‖ ≤ 1 := Rescaled.norm_gu_real hu huβ (D.ε p)
    have g2 : ‖Complex.exp (-Complex.I * θ' p) - Complex.exp (-Complex.I * θ p)‖ ≤ δ :=
      (norm_exp_sub_real (hθ' p) (hθ p)).trans (by rw [norm_sub_rev]; exact h p)
    show ‖D.V α p‖ * ‖conj (D.V α' p)‖ * _ ≤ _
    rw [Complex.norm_conj]
    gcongr
    calc _ ≤ 1 * δ := mul_le_mul g1 g2 (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => key p).trans ?_)
  rw [← Finset.sum_mul]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖D.V α p‖) (fun p => ‖D.V α' p‖)
  have hv : ∀ α, √(∑ p, ‖D.V α p‖ ^ 2) ≤ D.v := fun α =>
    Finset.single_le_sum (f := fun α => √(D.vsq α)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ α)
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc (∑ p, ‖D.V α p‖ * ‖D.V α' p‖) * δ ≤ (D.v * D.v) * δ := by
        gcongr
        exact cs.trans (mul_le_mul (hv α) (hv α') (Real.sqrt_nonneg _) hv0)
    _ = D.v ^ 2 * δ := by ring

/-- The driven value of the auxiliary modes depends on the steps only through their drive and
    frequencies, not through the levels of the bath. -/
lemma smallD_congr {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m) {β : ℝ} (h₀ : IOp m)
    (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β) {l₁ l₂ : List (DStep m L J)}
    (h : l₁.map (fun d => (d.toStep, d.w)) = l₂.map (fun d => (d.toStep, d.w))) :
    smallD D G' β h₀ H hβ l₁ = smallD D G' β h₀ H hβ l₂ := by
  have e : ∀ l : List (DStep m L J), (contourD D G' l h₀ H hβ).map segS =
      ((l.map fun d => (d.toStep, d.w)).map fun x => segS (pieceD D β G' ⟨⟨x.1, 0⟩, x.2⟩)) ++
        [segS (piece D β G' false (prep h₀ H hβ))] := by
    intro l
    rw [contourD, List.map_append, List.map_map, List.map_map]
    congr 1
  unfold smallD
  rw [e, e, h]

/-! ## Moving the levels of constant steps -/

/-- **Moving the levels of constant steps.** Let `d` be constant steps whose auxiliary frequencies
    are real and within `ε` of the levels, and `l` the same steps with the levels set to these
    frequencies. Then the correlators of `l` and of `d` differ by at most `8 b² ε T W²`,
    `W = 4 m (T + β)`, for any `b ≥ v`. -/
lemma corrL_levels_sub {β b T ε : ℝ} (hβ : 0 < β) (hb : D.v ≤ b) (hε0 : 0 ≤ ε) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (d : List (DStep m L (Fin L)))
    (l : List (LStep m L))
    (hdl : d.map (fun s => (s.toStep, s.w)) = (l.map LStep.self).map (fun s => (s.toStep, s.w)))
    (hd : ∀ s ∈ d, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    (hT : dur d ≤ T) (hε : ∀ s ∈ d, ∀ p, ‖(s.e p : ℂ) - s.w p‖ ≤ ε)
    (hre : ∀ s ∈ d, ∀ p, (s.w p).im = 0) :
    ‖corrL D β h₀ l - corrL D β h₀ (d.map (·.toLStep))‖ ≤
      8 * (b ^ 2 * (ε * T) * (4 * m * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (T + β) with hW
  set η : ℝ := b ^ 2 * (ε * T) with hηdef
  have hT0 : 0 ≤ T := (dur_nonneg d).trans hT
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hη : 0 ≤ η := by positivity
  have hc : DClose D β (physFam D) η d := by
    intro s s' hs' hss hs α α' u hu huβ
    have h1 : ∀ p, ‖(phE d s - phE d s') p - (phW d s - phW d s') p‖ ≤ ε * T := fun p => by
      have := phase_sub_le (fun x p => (x.e p : ℂ)) (fun x => x.w) p d (fun x hx => hε x hx p) hss
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hε0)
      linarith [clock_le d s, clock_nonneg d s']
    have h2 : ∀ p, ((phE d s - phE d s') p).im = 0 := fun p => by
      have a1 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s
      have a2 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s'
      simp only [Pi.sub_apply, Complex.sub_im, phE, a1, a2, sub_zero]
    have h3 : ∀ p, ((phW d s - phW d s') p).im = 0 := fun p => by
      have a1 := phase_im (fun x => x.w) p d (fun x hx => hre x hx p) s
      have a2 := phase_im (fun x => x.w) p d (fun x hx => hre x hx p) s'
      simp only [Pi.sub_apply, Complex.sub_im, phW, a1, a2, sub_zero]
    refine (KD_phys_sub D hu huβ α α' (by positivity) h2 h3 h1).trans ?_
    rw [hηdef]; gcongr
  obtain ⟨-, htf⟩ := thermofield_driven D H hh hβ l hl
  have hS : smallD D (physFam D) β h₀ H hβ.le d =
      smallD D (physFam D) β h₀ H hβ.le (l.map LStep.self) := smallD_congr D _ h₀ H hβ.le hdl
  by_cases hs : η * W ^ 2 ≤ 1 / 4
  · obtain ⟨-, k⟩ := one_foldD D (physFam D) H hh hβ d hd hT hη hc hs
    rw [hS, htf] at k
    have : 0 ≤ η * W ^ 2 := by positivity
    linarith
  · replace hs := lt_of_not_ge hs
    have a1 := norm_corrL_le D hβ H hh l hl
    have a2 := norm_corrL_le D hβ H hh (d.map (·.toLStep)) (fun s hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hd q hq)
    calc _ ≤ 1 + 1 := norm_sub_le_of_le a1 a2
      _ ≤ _ := by nlinarith

/-! ## Two refinements -/

namespace LLeg

/-- `N M` constant steps; the drive is frozen at their left ends, the levels at the left ends of
    `N` groups of `M`. -/
noncomputable def fine (N M : ℕ) (g : LLeg m L) : List (LStep m L) :=
  g.last :: g.steps (g.t / (N * M : ℕ)) (div_nonneg g.t_nonneg (Nat.cast_nonneg _))
    (fun j => j * (g.t / (N * M : ℕ))) (fun j => (j / M : ℕ) * (g.t / N)) (N * M)

/-- `g.refine (N M)`, with auxiliary frequencies equal to the levels of `g.fine N M`. -/
noncomputable def mixD (N M : ℕ) (g : LLeg m L) : List (DStep m L (Fin L)) :=
  g.last.self :: g.dsteps (g.t / (N * M : ℕ)) (div_nonneg g.t_nonneg (Nat.cast_nonneg _))
    (fun j => j * (g.t / (N * M : ℕ))) (fun j => j * (g.t / (N * M : ℕ)))
    (fun j => (j / M : ℕ) * (g.t / N)) (N * M)

end LLeg

lemma mem_dsteps {g : LLeg m L} {τ : ℝ} {hτ : 0 ≤ τ} {a b c : ℕ → ℝ} {s : DStep m L (Fin L)} :
    ∀ {k : ℕ}, s ∈ g.dsteps τ hτ a b c k →
      ∃ j < k, s.e = g.e (b j) ∧ s.w = fun p => (g.e (c j) p : ℂ)
  | 0, h => by simp [LLeg.dsteps] at h
  | k + 1, h => by
    rw [LLeg.dsteps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, k.lt_succ_self, rfl, rfl⟩
    · obtain ⟨j, hj, h1, h2⟩ := mem_dsteps h
      exact ⟨j, hj.trans k.lt_succ_self, h1, h2⟩

lemma dsteps_self (g : LLeg m L) (τ : ℝ) (hτ : 0 ≤ τ) (a b c : ℕ → ℝ) : ∀ k,
    (g.dsteps τ hτ a b c k).map (fun s => (s.toStep, s.w)) =
      ((g.steps τ hτ a c k).map LStep.self).map (fun s => (s.toStep, s.w))
  | 0 => rfl
  | k + 1 => by
    rw [LLeg.steps, LLeg.dsteps, LLeg.dsteps, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, ← LLeg.steps, dsteps_self g τ hτ a b c k]; rfl

lemma mixD_toLStep (N M : ℕ) (g : LLeg m L) : (g.mixD N M).map (·.toLStep) = g.refine (N * M) := by
  rw [LLeg.mixD, List.map_cons, steps_eq]; rfl

lemma mixD_self (N M : ℕ) (g : LLeg m L) : (g.mixD N M).map (fun s => (s.toStep, s.w)) =
    ((g.fine N M).map LStep.self).map (fun s => (s.toStep, s.w)) := by
  rw [LLeg.mixD, LLeg.fine, List.map_cons, List.map_cons, List.map_cons, dsteps_self]

lemma fine_toStep (N M : ℕ) (g : LLeg m L) :
    (g.fine N M).map (·.toStep) = g.toLeg.refine (N * M) := by
  rw [LLeg.fine, List.map_cons, steps_toStep]; rfl

/-- The grid of `N M` steps and its groups of `M`. -/
lemma grid {t : ℝ} (ht : 0 ≤ t) {N M j : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hj : j < N * M) :
    (j : ℝ) * (t / (N * M : ℕ)) ∈ Icc 0 t ∧ ((j / M : ℕ) : ℝ) * (t / N) ∈ Icc 0 t ∧
      |(j : ℝ) * (t / (N * M : ℕ)) - ((j / M : ℕ) : ℝ) * (t / N)| ≤ t / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hd : (j : ℝ) = M * (j / M : ℕ) + (j % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod j M).symm
  have hr : ((j % M : ℕ) : ℝ) < M := by exact_mod_cast Nat.mod_lt j (Nat.pos_of_ne_zero hM)
  have hq : ((j / M : ℕ) : ℝ) + 1 ≤ N := by
    have : j / M < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact_mod_cast this
  have hj' : (j : ℝ) + 1 ≤ N * M := by exact_mod_cast hj
  have e : t / ((N * M : ℕ) : ℝ) = t / N / M := by rw [Nat.cast_mul, div_div]
  rw [e]
  have hτ0 : 0 ≤ t / N := by positivity
  have hNτ : N * (t / N) = t := by field_simp
  have key : (j : ℝ) * (t / N / M) - ((j / M : ℕ) : ℝ) * (t / N) =
      ((j % M : ℕ) : ℝ) * (t / N / M) := by
    rw [hd]; field_simp; ring
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ?_⟩
  · calc (j : ℝ) * (t / N / M) ≤ (N * M) * (t / N / M) := by gcongr; linarith
      _ = t := by field_simp
  · calc ((j / M : ℕ) : ℝ) * (t / N) ≤ N * (t / N) :=
          mul_le_mul_of_nonneg_right (by linarith) hτ0
      _ = t := hNτ
  · rw [key, abs_of_nonneg (by positivity)]
    calc ((j % M : ℕ) : ℝ) * (t / N / M) ≤ M * (t / N / M) := by gcongr
      _ = t / N := by field_simp

lemma Hlev_zero : Hlev D 0 = 0 := by simp [Hlev]

lemma prodL_merge' (K : ℕ → Matrix (Occ m L) (Occ m L) ℂ) {τ τ' : ℝ} {M : ℕ} (hM : M ≠ 0)
    (h : τ = M * τ') (k : ℕ) : prodL K τ k = prodL (fun j => K (j / M)) τ' (k * M) := by
  rw [prodL_merge K τ' (Nat.pos_of_ne_zero hM), h]

/-- On one leg, freezing the drive in groups of `M` costs `ℓ (1 + b) t² / N`. -/
lemma prod_fine_sub {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    {g : LLeg m L} (hg : g.Good ℓ) :
    ‖prodL (stepH D g (fun j => j * (g.t / (N * M : ℕ))) (fun j => (j / M : ℕ) * (g.t / N)))
        (g.t / (N * M : ℕ)) (N * M) -
      prodL (stepH D g (fun k => k * (g.t / N)) (fun k => k * (g.t / N))) (g.t / N) N‖ ≤
      ℓ * (1 + b) * g.t ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hτ : g.t / N = M * (g.t / (N * M : ℕ)) := by rw [Nat.cast_mul]; field_simp
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  rw [prodL_merge' _ hM hτ]
  have hH := herm_stepH D hg.1.1
  refine (prodL_sub_le (hH _ _) (fun j => hH _ _ (j / M))
    (div_nonneg g.t_nonneg (Nat.cast_nonneg _)) (N * M)
    (κ := ℓ * (1 + b) * (g.t / N)) fun j hj => ?_).trans_eq ?_
  · obtain ⟨g1, g2, g3⟩ := grid g.t_nonneg hN hM hj
    simp only [stepH]
    rw [HL_sub, sub_self, Hlev_zero, add_zero]
    refine (legH_lip D hg.1 hℓ hb _ g1 _ g2).trans ?_
    gcongr
  · rw [Nat.cast_mul]; field_simp

/-- **Freezing the drive on finer steps than the levels** costs `ℓ (1 + b) T² / N`. -/
lemma near_fine {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) : ∀ l : List (LLeg m L), (∀ g ∈ l, g.Good ℓ) →
      Near ρ (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N)
        (stateL D (l.flatMap (LLeg.fine N M)) ρ) (stateL D (l.flatMap (LLeg.refine N)) ρ)
  | [], _ => by
    have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
    exact ⟨1, 1, 1, 1, by simp [stateL], by simp [stateL], h0, h0, h0, h0, by simp, by simp⟩
  | g :: l, hl => by
    have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
    have hg := hl g List.mem_cons_self
    have h1 := near_fine hℓ hb hN hM ρ l fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have ht : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    rw [List.flatMap_cons, List.flatMap_cons, LLeg.fine, LLeg.refine, List.cons_append,
      List.cons_append, stateL_last, stateL_last, stateL_steps D hg.1.1,
      stateL_steps D hg.1.1, List.map_cons, List.sum_cons]
    exact ((h1.conj (norm_prodL (herm_stepH D hg.1.1 _ _) _ _)
      (norm_prodL (herm_stepH D hg.1.1 _ _) _ _) (prod_fine_sub D hℓ hb hN hM hg)).mono
        (steps_arith hℓ hb0 ht g.t_nonneg N.cast_nonneg)).act _ hg.1.2.1

/-! ## Moving levels, uniformly in the bath -/

/-- The state with moving levels exists for every discrete bath. -/
lemma exists_drivenL (ρ : Matrix (Occ m L) (Occ m L) ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ l : List (LLeg m L), (∀ g ∈ l, g.Good ℓ) → ∃ Y, DrivenL D ρ l Y
  | [], _ => ⟨ρ, rfl⟩
  | g :: l, h => by
    obtain ⟨Y', hY'⟩ := exists_drivenL ρ hℓ l fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hv : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hl := legHL_lip D (h g List.mem_cons_self) hℓ (le_refl D.v)
    have hc : ContinuousOn (legHL D g) (Icc 0 g.t) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := (ℓ * (1 + (D.v + L))).toNNReal)
        fun s hs s' hs' => ?_).continuousOn
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hl s hs s' hs'
    obtain ⟨U, hU⟩ := exists_isProp g.t_nonneg hc
    exact ⟨_, U, Y', hU, hY', rfl⟩

lemma mixD_flat (N M : ℕ) (l : List (LLeg m L)) :
    (l.flatMap (LLeg.mixD N M)).map (·.toLStep) = l.flatMap (LLeg.refine (N * M)) := by
  rw [List.map_flatMap]; exact List.flatMap_congr fun g _ => mixD_toLStep N M g

/-- **Frozen levels approximate moving ones, uniformly in the bath.** If the drive and every level
    are Lipschitz with constant `ℓ`, `N` constant steps per leg with drive and levels frozen at the
    left ends give the correlator with moving levels up to `(2 (1 + b) + 8 b² W²) ℓ T² / N`,
    `W = 4 m (T + β)`, for any `b ≥ v`: the bound does not depend on the number of levels. -/
theorem drivenL_sub_unif {β ℓ b T : ℝ} (hβ : 0 < β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ}
    (hN : N ≠ 0) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    {l : List (LLeg m L)} (hl : ∀ g ∈ l, g.Good ℓ) (hT : (l.map fun g => g.t).sum ≤ T)
    {Y : Matrix (Occ m L) (Occ m L) ℂ} (hY : DrivenL D (heat (HW D h₀ fun _ => 1) β) l Y) :
    ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - corrL D β h₀ (l.flatMap (LLeg.refine N))‖ ≤
      (2 * (1 + b) + 8 * b ^ 2 * (4 * m * (T + β)) ^ 2) * ℓ * T ^ 2 / N := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hs0 : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hT0 : 0 ≤ T := hs0.trans hT
  have hgt : ∀ g ∈ l, g.t ≤ T := fun g hg =>
    (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := fun g => g.t) hg)).trans hT
  set W : ℝ := 4 * m * (T + β) with hW
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (ℓ * (1 + (b + L)) * T ^ 2) / κ)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hMne : M ≠ 0 := by rintro rfl; simp at hM0
  have hNM : N * M ≠ 0 := Nat.mul_ne_zero hN hMne
  -- the levels and the drive on `N M` steps
  have a1 := drivenL_sub_le D hβ.le hℓ hb hNM hh hl hT hY
  have a1' : 2 * (ℓ * (1 + (b + L)) * T ^ 2 / ((N * M : ℕ) : ℝ)) ≤ κ := by
    rw [div_lt_iff₀ hκ] at hM
    rw [Nat.cast_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    have h2 : (1 : ℝ) * (M * κ) ≤ N * (M * κ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  -- the levels frozen on groups of `M` steps
  obtain ⟨r1, r2⟩ := refine_okL hNM l hl
  have hdl : (l.flatMap (LLeg.mixD N M)).map (fun s => (s.toStep, s.w)) =
      ((l.flatMap (LLeg.fine N M)).map LStep.self).map (fun s => (s.toStep, s.w)) := by
    rw [List.map_map, List.map_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun g _ => by rw [mixD_self, List.map_map]
  have hd : ∀ s ∈ l.flatMap (LLeg.mixD N M), s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := fun s hs =>
    r1 s.toLStep (by rw [← mixD_flat]; exact List.mem_map_of_mem hs)
  have hfl := (ok_of_toStep hNM l hl (l.flatMap (LLeg.fine N M)) (by
    rw [List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun g _ => fine_toStep N M g)).1
  have hdT : dur (l.flatMap (LLeg.mixD N M)) ≤ T := by
    have : dur (l.flatMap (LLeg.mixD N M)) =
        (((l.flatMap (LLeg.mixD N M)).map (·.toLStep)).map (·.t)).sum := by
      rw [List.map_map]; rfl
    rw [this, mixD_flat, r2]; exact hT
  have hε : ∀ s ∈ l.flatMap (LLeg.mixD N M), ∀ p, ‖(s.e p : ℂ) - s.w p‖ ≤ ℓ * T / N := by
    intro s hs p
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    rw [LLeg.mixD, List.mem_cons] at hs
    rcases hs with rfl | hs
    · show ‖(g.e 0 p : ℂ) - (g.e 0 p : ℂ)‖ ≤ _
      rw [sub_self, norm_zero]; positivity
    · obtain ⟨j, hj, h1, h2⟩ := mem_dsteps hs
      obtain ⟨g1, g2, g3⟩ := grid g.t_nonneg hN hMne hj
      simp only [h1, h2]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ ℓ * |(j : ℝ) * (g.t / (N * M : ℕ)) - ((j / M : ℕ) : ℝ) * (g.t / N)| :=
            (hl g hg).2 _ g1 _ g2 p
        _ ≤ ℓ * (g.t / N) := by gcongr
        _ ≤ ℓ * T / N := by rw [mul_div_assoc]; gcongr; exact hgt g hg
  have hre : ∀ s ∈ l.flatMap (LLeg.mixD N M), ∀ p, (s.w p).im = 0 := by
    intro s hs p
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
    rw [LLeg.mixD, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact Complex.ofReal_im _
    · obtain ⟨j, hj, h1, h2⟩ := mem_dsteps hs
      simp only [h2, Complex.ofReal_im]
  have a2 := corrL_levels_sub D hβ hb (by positivity) H hh _ _ hdl hd hfl hdT hε hre
  rw [mixD_flat] at a2
  -- the drive frozen on groups of `M` steps
  have a3 := near_ratio (herm_HW D hh fun _ => 1) hβ.le (near_fine D hℓ hb hN hMne _ l hl)
  have a3' : 2 * (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N) ≤ 2 * (ℓ * (1 + b) * T ^ 2 / N) :=
    by gcongr
  set x := Y.trace / (heat (HW D h₀ fun _ => 1) β).trace
  set yF := corrL D β h₀ (l.flatMap (LLeg.refine (N * M)))
  set yM := corrL D β h₀ (l.flatMap (LLeg.fine N M))
  set yC := corrL D β h₀ (l.flatMap (LLeg.refine N))
  have a3'' : ‖yM - yC‖ ≤ 2 * (ℓ * (1 + b) * T ^ 2 / N) := a3.trans a3'
  calc ‖x - yC‖ = ‖(x - yF) - (yM - yF) + (yM - yC)‖ := by congr 1; ring
    _ ≤ ‖x - yF‖ + ‖yM - yF‖ + ‖yM - yC‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ κ + 8 * (b ^ 2 * (ℓ * T / N * T) * W ^ 2) + 2 * (ℓ * (1 + b) * T ^ 2 / N) := by
        gcongr
        · exact a1.trans a1'
    _ = _ := by field_simp; ring

/-- **Frozen levels converge to moving ones.** -/
theorem tendsto_corrL_refine {β ℓ : ℝ} (hβ : 0 < β) (hℓ : 0 ≤ ℓ) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (LLeg m L)}
    (hl : ∀ g ∈ l, g.Good ℓ) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (hY : DrivenL D (heat (HW D h₀ fun _ => 1) β) l Y) :
    Filter.Tendsto (fun N : ℕ => corrL D β h₀ (l.flatMap (LLeg.refine N))) Filter.atTop
      (nhds (Y.trace / (heat (HW D h₀ fun _ => 1) β).trace)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((2 * (1 + D.v) + 8 * D.v ^ 2 *
      (4 * m * ((l.map fun g => g.t).sum + β)) ^ 2) * ℓ * (l.map fun g => g.t).sum ^ 2))
  filter_upwards [Filter.eventually_ne_atTop 0] with N hN
  rw [norm_sub_rev]
  exact drivenL_sub_unif D hβ hℓ le_rfl hN H hh hl le_rfl hY

/-! ## The exchange with moving levels -/

/-- **A bath with moving levels can be exchanged for auxiliary modes.** Let the drive and every
    level be Lipschitz with constant `ℓ`, and let `d` be the `N` constant steps per leg of
    `LLeg.refine N`, with frequencies of the auxiliary family `G'` on each step. If the driven
    kernel of `G'` is within `η` of that of the bath along `d`, the auxiliary correlator equals the
    correlator with continuously moving levels up to `4 η W² + (2 (1 + b) + 8 b² W²) ℓ T² / N`,
    `W = 4 m (T + β)`, `b ≥ v`. -/
theorem one_foldL {β ℓ b T η : ℝ} (hβ : 0 < β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N : ℕ} (hN : N ≠ 0)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (LLeg m L)}
    (hl : ∀ g ∈ l, g.Good ℓ) (hT : (l.map fun g => g.t).sum ≤ T)
    {Y : Matrix (Occ m L) (Occ m L) ℂ} (hY : DrivenL D (heat (HW D h₀ fun _ => 1) β) l Y)
    {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m) (d : List (DStep m L J))
    (hd : d.map (·.toLStep) = l.flatMap (LLeg.refine N)) (hη : 0 ≤ η) (hc : DClose D β G' η d)
    (hsmall : η * (4 * m * (T + β)) ^ 2 ≤ 1 / 4) :
    smallD D G' β h₀ H hβ.le [] ≠ 0 ∧
      ‖smallD D G' β h₀ H hβ.le d / smallD D G' β h₀ H hβ.le [] -
          Y.trace / (heat (HW D h₀ fun _ => 1) β).trace‖ ≤
        4 * (η * (4 * m * (T + β)) ^ 2) +
          (2 * (1 + b) + 8 * b ^ 2 * (4 * m * (T + β)) ^ 2) * ℓ * T ^ 2 / N := by
  obtain ⟨r1, r2⟩ := refine_okL hN l hl
  have hd1 : ∀ s ∈ d, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := fun s hs =>
    r1 s.toLStep (by rw [← hd]; exact List.mem_map_of_mem hs)
  have hdT : dur d ≤ T := by
    have : dur d = ((d.map (·.toLStep)).map (·.t)).sum := by rw [List.map_map]; rfl
    rw [this, hd, r2]; exact hT
  obtain ⟨k1, k2⟩ := one_foldD D G' H hh hβ d hd1 hdT hη hc hsmall
  refine ⟨k1, ?_⟩
  have k3 := drivenL_sub_unif D hβ hℓ hb hN H hh hl hT hY
  rw [hd] at k2
  rw [norm_sub_rev] at k3
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k2 k3)

end ImpurityComplexity.Exchange
