import ImpurityComplexity.DMFTRuntime

/-!
# The kernel of complex modes on the contour

`modeJ z w β s u = ∑ w_k g_u(z_k) e^{-i z_k s}` is the family of kernels of modes with complex
energies `z_k` and weights `w_k`. `modeF` is the function on pairs of points of the contour that it
defines: at a pair whose first point is later in physical time it is `± modeJ` at `(pS, pU)`, so
complex linear in `w` (`modeF_later`), and at the other pairs `±` the complex conjugate. For real
energies and `w = |v|²` it is the hybridization function of a discrete bath (`modeK_bath`, in
`DMFTModesSolve`). `modeK` carries the weight `-ż ż'`; its class `modeL` in `L¹(C × C)` is in
`DMFTModesNorm`. `NJ` is the `L¹` norm in terms of `modeJ`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate Sectorial

variable {M : ℕ}

/-- `J(s, u) = ∑ w_k g_u(z_k) e^{-i z_k s}`, `g_u(z) = e^{uz}/(1 + e^{βz})`. -/
def modeJ (z w : Fin M → ℂ) (β s u : ℝ) : ℂ := ∑ k, w k * (gu β u (z k) * exp (-I * z k * s))

/-- The first point of the pair is later in physical time than the second; the imaginary leg comes
    first, ordered by imaginary time. -/
def Later (T β : ℝ) (q : ℝ × ℝ) : Prop :=
  (kz T β q.2).re < (kz T β q.1).re ∨ ((kz T β q.2).re = (kz T β q.1).re ∧ q.2 ≤ q.1)

/-- The difference of the physical times. -/
def pS (T β : ℝ) (q : ℝ × ℝ) : ℝ := |(kz T β q.1).re - (kz T β q.2).re|

/-- The imaginary time of the pair: `β - (τ - τ')` if the first point is later on the contour,
    `τ' - τ` otherwise, for the imaginary parts `-τ`, `-τ'`. -/
def pU (T β : ℝ) (q : ℝ × ℝ) : ℝ :=
  (if q.2 ≤ q.1 then β else 0) + ((kz T β q.1).im - (kz T β q.2).im)

/-- The sign `1` if the first point is later on the contour, `-1` otherwise. -/
def pσ (q : ℝ × ℝ) : ℂ := if q.2 ≤ q.1 then 1 else -1

open Classical in
/-- **The function of the modes on pairs of points of the contour.** -/
def modeF (T β : ℝ) (z w : Fin M → ℂ) (q : ℝ × ℝ) : ℂ :=
  pσ q * if Later T β q then modeJ z w β (pS T β q) (pU T β q) else
    conj (modeJ z w β (pS T β q) (pU T β q))

/-- **The kernel of the modes** with the weight `-ż ż'`. -/
def modeK {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (z w : Fin M → ℂ) (q : ℝ × ℝ) : ℂ :=
  -((kel hT hβ).dz q.1 * (kel hT hβ).dz q.2) * modeF T β z w q

/-- On pairs with the first point later in physical time the function is complex linear in the
    weights, with the coefficients `± g_u(z_k) e^{-i z_k s}`, `s = pS q`, `u = pU q`. -/
lemma modeF_later {T β : ℝ} (z w : Fin M → ℂ) {q : ℝ × ℝ} (h : Later T β q) :
    modeF T β z w q = ∑ k, w k *
      (pσ q * (gu β (pU T β q) (z k) * exp (-I * z k * pS T β q))) := by
  rw [modeF, ite_eq_left h, modeJ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma modeF_earlier {T β : ℝ} (z w : Fin M → ℂ) {q : ℝ × ℝ} (h : ¬ Later T β q) :
    modeF T β z w q = pσ q * conj (modeJ z w β (pS T β q) (pU T β q)) := by
  rw [modeF, ite_eq_right h]

lemma modeJ_add (z w w' : Fin M → ℂ) (β s u : ℝ) :
    modeJ z (w + w') β s u = modeJ z w β s u + modeJ z w' β s u := by
  simp only [modeJ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma modeJ_smul (c : ℂ) (z w : Fin M → ℂ) (β s u : ℝ) :
    modeJ z (c • w) β s u = c * modeJ z w β s u := by
  simp only [modeJ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma modeF_add (T β : ℝ) (z w w' : Fin M → ℂ) (q : ℝ × ℝ) :
    modeF T β z (w + w') q = modeF T β z w q + modeF T β z w' q := by
  unfold modeF; split_ifs <;> simp only [modeJ_add, map_add] <;> ring

/-- The function of the modes is real linear in the weights. -/
lemma modeF_smul (T β : ℝ) (r : ℝ) (z w : Fin M → ℂ) (q : ℝ × ℝ) :
    modeF T β z ((r : ℂ) • w) q = r * modeF T β z w q := by
  unfold modeF; split_ifs <;> simp only [modeJ_smul, map_mul, Complex.conj_ofReal] <;> ring

/-- **The `L¹` norm on the contour of a function given by `f(s, u)`**: the pairs of real points, the
    pairs of a real and an imaginary point, and the pairs of imaginary points. -/
def NJ (T β : ℝ) (f : ℝ → ℝ → ℂ) : ℝ :=
  4 * (∫ x in (0 : ℝ)..T, ((∫ v in (0 : ℝ)..x, (‖f v β‖ + ‖f v 0‖)) +
    ∫ u in (0 : ℝ)..β, ‖f x u‖)) +
  ∫ y in (0 : ℝ)..β, ∫ u in (0 : ℝ)..y, (‖f 0 (β - u)‖ + ‖f 0 u‖)

end

end ImpurityComplexity.Hyb
