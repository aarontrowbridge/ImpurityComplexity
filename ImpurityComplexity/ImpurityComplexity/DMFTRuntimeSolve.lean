import ImpurityComplexity.DMFTRuntimeGreen
import ImpurityComplexity.DMFTRuntimePoints
import ImpurityComplexity.FockMatrixElements

/-!
# One step of the DMFT iteration as a program

`solve_step`: one program computes the Green's function `G[Δ]` of the DMFT map at all pairs of
points of the contour `C`, the imaginary leg included, from an `ε`-quadrature with `M` nodes for the
bath with the hybridization function `Δ`. The points are part of the input, so the error bound is
uniform on `C × C`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Hyb Arith
open scoped Kronecker Matrix.Norms.L2Operator

universe u

variable {m : ℕ}

/-- The first operator in contour order: `d`, or `-d†` if the points are exchanged. -/
def opX (α₀ : Fin m) (sw : Bool) : IOp m := if sw then -dd α₀ true else dd α₀ false
/-- The second operator in contour order. -/
def opY (α₀ : Fin m) (sw : Bool) : IOp m := dd α₀ (!sw)

lemma opX_true (α₀ : Fin m) : opX α₀ true = -dd α₀ true := by simp [opX]
lemma opX_false (α₀ : Fin m) : opX α₀ false = dd α₀ false := by simp [opX]

lemma opX_par (α₀ : Fin m) (sw : Bool) :
    pp m * opX α₀ sw = sg true • (opX α₀ sw * pp m) := by
  cases sw
  · rw [opX_false]; exact dd_odd _ _
  · rw [opX_true, Matrix.mul_neg, dd_odd, Matrix.neg_mul, smul_neg]

lemma opY_par (α₀ : Fin m) (sw : Bool) :
    pp m * opY α₀ sw = sg true • (opY α₀ sw * pp m) := dd_odd _ _

lemma norm_opX (α₀ : Fin m) (sw : Bool) : ‖opX α₀ sw‖ ≤ 1 := by
  cases sw
  · rw [opX_false]; exact norm_dd _ _
  · rw [opX_true, norm_neg]; exact norm_dd _ _

lemma gmat_dd (α : Fin m) (b : Bool) : GMat (dd α b) := by
  cases b
  · exact Arith.gmat_jw α
  · exact Arith.gmat_conjTranspose (Arith.gmat_jw α)

lemma gmat_opX (α₀ : Fin m) (sw : Bool) : GMat (opX α₀ sw) := by
  cases sw
  · rw [opX_false]; exact gmat_dd _ _
  · rw [opX_true]; exact fun i j => gauss.neg_mem (gmat_dd α₀ true i j)

/-- The pairs of points of an arrangement. -/
abbrev Pts (T β : ℝ) (a : Arr) : Type := {p : ℝ × ℝ // a.Ok T β p.1 p.2}

/-- `q` is the pair of points `p`, in this order or exchanged. -/
def IsPt (sw : Bool) (p q : ℝ × ℝ) : Prop :=
  if sw then q = (p.2, p.1) ∧ p.2 < p.1 else q = p

section inputs
variable {Ω : Type u} {T β : ℝ} {a : Arr} (h : Ω → IOp m) (H : ∀ ω, pp m * h ω = h ω * pp m)
  (α₀ : Fin m) (sw : Bool)

/-- The steps on the fold for all instances and all points of an arrangement. -/
noncomputable def famF (T β : ℝ) (a : Arr) : List (Ω × Pts T β a → FStep m 0) :=
  match a with
  | .ff => [fun x => mkF (h x.1) (H x.1) (x.2.1.1 - x.2.1.2) _ (opX_par α₀ sw) true,
      fun x => mkF (h x.1) (H x.1) x.2.1.2 _ (opY_par α₀ sw) true]
  | .bf => [fun x => mkF (h x.1) (H x.1) (2 * T - x.2.1.1 - x.2.1.2) _ (opX_par α₀ sw) false,
      fun x => mkF (h x.1) (H x.1) x.2.1.2 _ (opY_par α₀ sw) true]
  | .fb => [fun x => mkF (h x.1) (H x.1) (x.2.1.2 - (2 * T - x.2.1.1)) _ (opY_par α₀ sw) true,
      fun x => mkF (h x.1) (H x.1) (2 * T - x.2.1.1) _ (opX_par α₀ sw) false]
  | .bb => [fun x => mkF (h x.1) (H x.1) (x.2.1.1 - x.2.1.2) _ (opY_par α₀ sw) false,
      fun x => mkF (h x.1) (H x.1) (2 * T - x.2.1.1) _ (opX_par α₀ sw) false]
  | .ir => [fun x => mkF (h x.1) (H x.1) (kz T β x.2.1.2).re _ (opY_par α₀ sw) true]
  | .ii => []

/-- The pieces of the imaginary leg for all instances and points. -/
noncomputable def famI (Ω : Type u) (T β : ℝ) (a : Arr) : List (Ω × Pts T β a → ILeg m) :=
  match a with
  | .ir => [fun x => mkI (β - (x.2.1.1 - 2 * T)) 1 false one_par,
      fun x => mkI (x.2.1.1 - 2 * T) _ true (opX_par α₀ sw)]
  | .ii => [fun x => mkI (β - (x.2.1.1 - 2 * T)) 1 false one_par,
      fun x => mkI (x.2.1.1 - x.2.1.2) _ true (opX_par α₀ sw),
      fun x => mkI (x.2.1.2 - 2 * T) _ true (opY_par α₀ sw)]
  | .ff => [fun _ => mkI β 1 false one_par]
  | .bf => [fun _ => mkI β 1 false one_par]
  | .fb => [fun _ => mkI β 1 false one_par]
  | .bb => [fun _ => mkI β 1 false one_par]

lemma famF_map (x : Ω × Pts T β a) : (famF h H α₀ sw T β a).map (fun s => s x) =
    legsF (h x.1) (H x.1) T β _ _ (opX_par α₀ sw) (opY_par α₀ sw) a x.2.1.1 x.2.1.2 := by
  cases a <;> rfl

lemma famI_map (x : Ω × Pts T β a) : (famI α₀ sw Ω T β a).map (fun i => i x) =
    legsI T β _ _ (opX_par α₀ sw) (opY_par α₀ sw) a x.2.1.1 x.2.1.2 := by
  cases a <;> rfl

/-- **The inputs of one step**: `β`, the nodes and weights of the quadrature and the Fermi factors
    at the nodes, the entries of `h`, the durations of the pieces of the contour between the two
    points, and constants of `ℚ + iℚ` of modulus at most one. -/
noncomputable def stepInputs {M : ℕ} (T β : ℝ) (a : Arr) (z : Ω → Fin M → ℂ)
    (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) : Set (Ω × Pts T β a → ℂ) :=
  modeInputs (P := 0) (fun _ => β) (fun x => z x.1) (fun x => W x.1) (fun x => h x.1) [] 0 ∪
    ({f | ∃ c ∈ gauss, ‖c‖ ≤ 1 ∧ f = fun _ => c} ∪
      ({f | ∃ s ∈ famF h H α₀ sw T β a, f = fun x => ((s x).t : ℂ)} ∪
        {f | ∃ i ∈ famI α₀ sw Ω T β a, f = fun x => ((i x).t : ℂ)}))

lemma famF_form (T β : ℝ) (a : Arr) : ∀ s ∈ famF h H α₀ sw T β a, ∃ (τ : Ω × Pts T β a → ℝ)
    (A : IOp m) (hA : pp m * A = sg true • (A * pp m)) (l : Bool), GMat A ∧ ‖A‖ ≤ 1 ∧
      s = fun x => mkF (h x.1) (H x.1) (τ x) A hA l := by
  have gx := gmat_opX α₀ sw
  have gy : GMat (opY α₀ sw) := gmat_dd _ _
  have nx := norm_opX α₀ sw
  have ny : ‖opY α₀ sw‖ ≤ 1 := norm_dd _ _
  intro s hs
  cases a <;> simp only [famF, List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl
    exacts [⟨_, _, _, _, gx, nx, rfl⟩, ⟨_, _, _, _, gy, ny, rfl⟩]
  · rcases hs with rfl | rfl
    exacts [⟨_, _, _, _, gx, nx, rfl⟩, ⟨_, _, _, _, gy, ny, rfl⟩]
  · rcases hs with rfl | rfl
    exacts [⟨_, _, _, _, gy, ny, rfl⟩, ⟨_, _, _, _, gx, nx, rfl⟩]
  · rcases hs with rfl | rfl
    exacts [⟨_, _, _, _, gy, ny, rfl⟩, ⟨_, _, _, _, gx, nx, rfl⟩]
  · subst hs
    exact ⟨_, _, _, _, gy, ny, rfl⟩

lemma famI_form (T β : ℝ) (a : Arr) : ∀ i ∈ famI α₀ sw Ω T β a, ∃ (τ : Ω × Pts T β a → ℝ)
    (A : IOp m) (o : Bool) (hA : pp m * A = sg o • (A * pp m)), GMat A ∧ ‖A‖ ≤ 1 ∧
      i = fun x => mkI (τ x) A o hA := by
  have gx := gmat_opX α₀ sw
  have gy : GMat (opY α₀ sw) := gmat_dd _ _
  have nx := norm_opX α₀ sw
  have ny : ‖opY α₀ sw‖ ≤ 1 := norm_dd _ _
  have g1 : GMat (1 : IOp m) := Arith.gmat_one
  have n1 : ‖(1 : IOp m)‖ ≤ 1 := norm_one_matrix_le
  intro i hi
  cases a <;> simp only [famI, List.mem_cons, List.not_mem_nil, or_false] at hi
  · subst hi; exact ⟨fun _ => β, _, _, _, g1, n1, rfl⟩
  · subst hi; exact ⟨fun _ => β, _, _, _, g1, n1, rfl⟩
  · subst hi; exact ⟨fun _ => β, _, _, _, g1, n1, rfl⟩
  · subst hi; exact ⟨fun _ => β, _, _, _, g1, n1, rfl⟩
  · rcases hi with rfl | rfl
    exacts [⟨_, _, _, _, g1, n1, rfl⟩, ⟨_, _, _, _, gx, nx, rfl⟩]
  · rcases hi with rfl | rfl | rfl
    exacts [⟨_, _, _, _, g1, n1, rfl⟩, ⟨_, _, _, _, gx, nx, rfl⟩, ⟨_, _, _, _, gy, ny, rfl⟩]

lemma fam_length (T β : ℝ) (a : Arr) :
    (famF h H α₀ sw T β a).length + (famI α₀ sw Ω T β a).length = 2 * 1 + 1 ∧
      famI α₀ sw Ω T β a ≠ [] := by
  cases a <;> simp [famF, famI]

lemma famF_sum (hT : 0 ≤ T) (x : Ω × Pts T β a) :
    ((famF h H α₀ sw T β a).map fun s => (s x).t).sum ≤ T := by
  obtain ⟨ω, ⟨⟨t, t'⟩, ha⟩⟩ := x
  cases a
  · obtain ⟨h1, h2, h3⟩ : 0 ≤ t' ∧ t' ≤ t ∧ t ≤ T := ha
    simp only [famF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkF]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · obtain ⟨h1, h2, h3, h4⟩ : 0 ≤ t' ∧ t' ≤ 2 * T - t ∧ T ≤ t ∧ t ≤ 2 * T := ha
    simp only [famF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkF]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · obtain ⟨h1, h2, h3, h4⟩ : 2 * T - t ≤ t' ∧ t' ≤ T ∧ T ≤ t ∧ t ≤ 2 * T := ha
    simp only [famF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkF]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · obtain ⟨h1, h2, h3⟩ : T ≤ t' ∧ t' ≤ t ∧ t ≤ 2 * T := ha
    simp only [famF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkF]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · obtain ⟨h1, h2, h3, h4⟩ : 0 ≤ t' ∧ t' ≤ 2 * T ∧ 2 * T ≤ t ∧ t ≤ 2 * T + β := ha
    simp only [famF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkF, kz_re]
    rw [max_eq_right (le_max_left _ _), add_zero]
    refine max_le hT ?_
    rcases le_total t' T with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · simpa [famF] using hT

lemma famI_sum (hβ : 0 ≤ β) (x : Ω × Pts T β a) :
    ((famI α₀ sw Ω T β a).map fun i => (i x).t).sum = β := by
  obtain ⟨ω, ⟨⟨t, t'⟩, ha⟩⟩ := x
  cases a
  · simp [famI, mkI, hβ]
  · simp [famI, mkI, hβ]
  · simp [famI, mkI, hβ]
  · simp [famI, mkI, hβ]
  · obtain ⟨h1, h2, h3, h4⟩ : 0 ≤ t' ∧ t' ≤ 2 * T ∧ 2 * T ≤ t ∧ t ≤ 2 * T + β := ha
    simp only [famI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkI]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · obtain ⟨h1, h2, h3⟩ : 2 * T ≤ t' ∧ t' ≤ t ∧ t ≤ 2 * T + β := ha
    simp only [famI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mkI]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

end inputs

end ImpurityComplexity.Folds
