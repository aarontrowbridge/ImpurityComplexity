import ImpurityComplexity.DMFTModesStep
import ImpurityComplexity.DMFTModesNorm

/-!
# One step of the DMFT iteration for given modes, against the exact iterate

`solve_step_modes`: the program of `solve_step` for the kernel of given complex modes with `m
‖modeL z w‖₁ ≤ 1/4`. For every hybridization function `Δ` of a bath, discrete or continuous, with
`m ‖modeL z w - Δ‖₁ ≤ 1/8`, its output is within `δ/4 + 4 m ‖modeL z w - Δ‖₁` of the Green's
function `G[Δ]`. `modeK_bath` identifies the kernel of modes with real energies and weights `|v|²`
with the kernel of the bath, and `norm_modeL_sub` computes the distance from it.
-/

open private kerOf_eq_ae_bathK from ImpurityComplexity.DMFTUnconditional

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate Sectorial Set

variable {T β : ℝ} {k M : ℕ}

lemma modeJ_real (e Γ : Fin k → ℝ) (s u : ℝ) :
    conj (modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β s u) =
      modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β (-s) u := by
  simp only [modeJ, map_sum, map_mul, gu, map_div₀, map_add, map_one, ← Complex.exp_conj,
    Complex.conj_ofReal, map_neg, Complex.conj_I]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 3
  push_cast; ring

/-- **For real energies and positive weights the function of the modes is the hybridization function
    of a bath.** -/
theorem modeF_real (e Γ : Fin k → ℝ) (q : ℝ × ℝ) :
    modeF T β (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) q =
      ∑ p, (Γ p : ℂ) * exp (-I * e p * (kz T β q.1 - kz T β q.2)) *
        ((if q.2 ≤ q.1 then 1 else 0) - (fermiOcc β (e p) : ℂ)) := by
  set d := (kz T β q.1).re - (kz T β q.2).re with hd
  set v := (kz T β q.1).im - (kz T β q.2).im with hv
  have h1 : modeF T β (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) q =
      pσ q * modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β d (pU T β q) := by
    rw [modeF]
    split_ifs with h
    · have : pS T β q = d := abs_of_nonneg (sub_nonneg.mpr (by
        rcases h with h | h
        · exact h.le
        · exact h.1.le))
      rw [this]
    · have : pS T β q = -d := abs_of_nonpos (sub_nonpos.mpr (by
        by_contra h'
        exact h (Or.inl (not_le.mp h'))))
      rw [modeJ_real, this, neg_neg]
  have hz : kz T β q.1 - kz T β q.2 = (d : ℂ) + (v : ℂ) * I := by
    refine Complex.ext ?_ ?_ <;> simp [hd, hv]
  rw [h1, modeJ, Finset.mul_sum, hz]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hE : (1 : ℂ) + exp ((β : ℂ) * e p) ≠ 0 := by
    have : (1 : ℂ) + exp ((β : ℂ) * e p) = ((1 + Real.exp (β * e p) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (β * e p)).ne'
  have e1 : exp (-I * e p * ((d : ℂ) + (v : ℂ) * I)) = exp (-I * e p * d) * exp (v * e p) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have e2 : (fermiOcc β (e p) : ℂ) = (1 + exp ((β : ℂ) * e p))⁻¹ := by
    rw [fermiOcc]; push_cast; rfl
  rw [e1, e2, pσ, pU, gu]
  by_cases h : q.2 ≤ q.1
  · simp only [h, ite_true, ← hv]
    have : exp (((β + v : ℝ) : ℂ) * e p) = exp ((β : ℂ) * e p) * exp ((v : ℂ) * e p) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    field_simp
    ring
  · simp only [h, ite_false, ← hv, zero_add]
    field_simp
    ring

/-- The kernel of modes with real energies `e` and weights `|v|²` is that of the discrete bath. -/
theorem modeK_bath (hT : 0 < T) (hβ : 0 ≤ β) (e : Fin k → ℝ) (v : Fin k → ℂ) (q : ℝ × ℝ) :
    modeK hT hβ (fun p => (e p : ℂ)) (fun p => ((‖v p‖ ^ 2 : ℝ) : ℂ)) q =
      bathK (kel hT hβ) e v q := by
  rw [modeK, modeF_real e fun p => ‖v p‖ ^ 2]; rfl

section linear
variable (hT : 0 < T) (hβ : 0 ≤ β) (z : Fin M → ℂ)

lemma modeL_add (w w' : Fin M → ℂ) :
    modeL hT hβ z (w + w') = modeL hT hβ z w + modeL hT hβ z w' := by
  rw [modeL, modeL, modeL, ← map_add]
  congr 1
  exact Subtype.ext (lp.ext (funext fun q => modeF_add T β z w w' (q.1.1, q.2.1)))

/-- The class is real linear in the weights. -/
lemma modeL_smul (r : ℝ) (w : Fin M → ℂ) :
    modeL hT hβ z ((r : ℂ) • w) = r • modeL hT hβ z w := by
  rw [modeL, modeL, ← map_smul]
  congr 1
  exact Subtype.ext (lp.ext (funext fun q => modeF_smul T β r z w (q.1.1, q.2.1)))

/-- **The distance of the modes from a discrete bath** in `L¹(C × C)`. -/
theorem norm_modeL_sub (w : Fin M → ℂ) (e Γ : Fin k → ℝ) (f : BM (CT (kel hT hβ)))
    (hf : bmEv (CT (kel hT hβ)) f = bathKernel β e Γ fun s : CT (kel hT hβ) => kz T β s.1) :
    ‖modeL hT hβ z w - inc (kel hT hβ) f‖ = NJ T β fun s u =>
      modeJ z w β s u - modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β s u := by
  have hc : Continuous fun p : ℝ × ℝ => modeJ z w β p.1 p.2 -
      modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β p.1 p.2 :=
    (cont_modeJ z w β).sub (cont_modeJ _ _ β)
  have key : ∀ q : ℝ × ℝ, ‖modeF T β z w q -
      modeF T β (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) q‖ =
        ‖modeJ z w β (pS T β q) (pU T β q) -
          modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β (pS T β q) (pU T β q)‖ := by
    intro q
    have h : ‖pσ q‖ = 1 := by unfold pσ; split_ifs <;> simp
    rw [modeF, modeF, ← mul_sub, norm_mul, h, one_mul]
    split_ifs
    · rfl
    · rw [← map_sub]; exact Complex.norm_conj _
  have h0 : modeL hT hβ z w - inc (kel hT hβ) f = inc (kel hT hβ) (modeB hT hβ z w - f) := by
    rw [modeL, ← map_sub]
  rw [h0]
  have h1 := norm_inc_kel hT hβ (modeB hT hβ z w - f)
    (g := sqF (fun s u => ‖modeJ z w β s u -
      modeJ (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) β s u‖) T β) fun s s' => by
    have h2 : f.1 (s, s') = modeF T β (fun p => (e p : ℂ)) (fun p => (Γ p : ℂ)) (s.1, s'.1) := by
      rw [modeF_real]
      exact congrFun (congrFun hf s) s'
    show ‖modeF T β z w (s.1, s'.1) - f.1 (s, s')‖ = _
    rw [h2]
    exact key (s.1, s'.1)
  exact h1.trans (square_eq hc.norm hT.le hβ)

end linear

end

end ImpurityComplexity.Hyb

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Hyb Arith Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator

universe u

section solver
variable {m : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (h : IOp m) (hh : h.IsHermitian)
  (hp : pp m * h = h * pp m) (α₀ : Fin m)

/-- **The impurity solver is Lipschitz** with the constant `4m` in the ball `m ‖Δ‖₁ ≤ 1/8`. -/
theorem eqG_lipschitz (Δ Δ' : L1C (kel hT hβ)) (h1 : m * ‖Δ‖ ≤ 1 / 8) (h2 : m * ‖Δ'‖ ≤ 1 / 8) :
    ‖eqG hT hβ h hh hp α₀ Δ - eqG hT hβ h hh hp α₀ Δ'‖ ≤ 4 * m * ‖Δ - Δ'‖ :=
  ((Drive.static (fockSys (kel hT hβ) h hh hp : Imp hT hβ m)).drvFun
    (fockSys_nil (kel hT hβ) h hh hp) α₀).green_ball' Δ Δ' h1 h2

/-- The impurity solver is Lipschitz around the hybridization function of any bath. -/
theorem eqG_stable {W : ℝ} {Δ : L1C (kel hT hβ)} (hΔ : Δ ∈ closure (bathL1 (kel hT hβ) W))
    (Δ' : L1C (kel hT hβ)) (h1 : m * ‖Δ' - Δ‖ ≤ 1 / 4) :
    ‖eqG hT hβ h hh hp α₀ Δ' - eqG hT hβ h hh hp α₀ Δ‖ ≤ 4 * m * ‖Δ' - Δ‖ :=
  ((Drive.static (fockSys (kel hT hβ) h hh hp : Imp hT hβ m)).drvFun
    (fockSys_nil (kel hT hβ) h hh hp) α₀).green_stability
      (Drive.drv_dominated _ (fockSys_nil (kel hT hβ) h hh hp) α₀
        (DB.closure (fun _ h => DB.bath h) Δ hΔ)) Δ' h1

end solver

/-- **One step of the DMFT iteration for given modes is a program.** There is a universal constant
    `K` such that the following holds for all `m`, `M`, `T > 0`, `β ≥ 0`, `L ≥ max(1, 2T + β)`, `δ <
    1/2`, and all families `Ω` of instances: impurity Hamiltonians `h` with `‖h‖ ≤ B`, and `M`
    complex nodes `z` and scalar weights `w` with values and Fermi factors at most `Q` and `m
    ‖modeL z w‖₁ ≤ 1/4`. For each arrangement of two points one program computes from `stepInputs`,
    for all instances and all pairs of points, a number `out`, in at most `2^m 4^(m (M + 1)) X^K`
    steps, and every run rounded to `2^{-b}`, `b ≤ X^K`, stays within `δ/4` of it, `X = 4 (m + 1) L
    (1 + B) Q/δ`. For every hybridization function `Δ` of a bath, discrete or a limit of discrete
    ones in `L¹(C × C)`, with `m ‖modeL z w - Δ‖₁ ≤ 1/8`, `out` is within `δ/4 + 4 m ‖modeL z w -
    Δ‖₁` of the Green's function `G[Δ]`. The bath is not an input of the program. -/
theorem solve_step_modes : ∃ K : ℕ, ∀ (m M : ℕ) (T β L δ Q B : ℝ) (hT : 0 < T) (hβ : 0 ≤ β), 1 ≤ L →
    2 * T + β ≤ L → 0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → ∀ (Ω : Type u)
      (h : Ω → IOp m) (hh : ∀ ω, (h ω).IsHermitian) (H : ∀ ω, pp m * h ω = h ω * pp m)
      (α₀ : Fin m) (z w : Ω → Fin M → ℂ), (∀ ω, ‖h ω‖ ≤ B) →
      NodeData₀ 0 T L Q (fun _ : Ω => β) z (fun ω k => w ω k • (1 : Matrix (Fin m) (Fin m) ℂ)) →
      (∀ ω, m * ‖modeL hT hβ (z ω) (w ω)‖ ≤ 1 / 4) → ∀ (a : Arr) (sw : Bool),
      ∃ (out : Ω × Pts T β a → ℂ) (n b : ℕ),
        LevelBits (stepInputs h H α₀ sw T β a z fun ω k => w ω k • 1) {out} n b (δ / 4) ∧
        (∀ x ∈ stepInputs h H α₀ sw T β a z (fun ω k => w ω k • 1), ∀ y, ‖x y‖ ≤ 2 ^ b) ∧
        (n : ℝ) ≤ 2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        (b : ℝ) ≤ (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        ∀ (y : Ω × Pts T β a) (S : ℝ) (Δ : L1C (kel hT hβ)), Δ ∈ closure (bathL1 (kel hT hβ) S) →
          m * ‖modeL hT hβ (z y.1) (w y.1) - Δ‖ ≤ 1 / 8 →
          ∀ q : CT (kel hT hβ) × CT (kel hT hβ), IsPt sw y.2.1 (q.1.1, q.2.1) →
            ‖out y - (eqG hT hβ (h y.1) (hh y.1) (H y.1) α₀ Δ).1 q‖ ≤
              δ / 4 + 4 * m * ‖modeL hT hβ (z y.1) (w y.1) - Δ‖ := by
  obtain ⟨K, hK⟩ := solve_step_NJ.{u}
  refine ⟨K, fun m M T β L δ Q B hT hβ hL hTL hδ hδ2 hQ hM hB Ω h hh H α₀ z w hhB A hs a sw => ?_⟩
  obtain ⟨out, n, b, r1, r2, r3, r4, r5⟩ := hK m M T β L δ Q B hT hβ hL hTL hδ hδ2 hQ hM hB Ω h hh
    H α₀ z w hhB A (fun ω => by rw [← norm_modeL hT hβ]; exact hs ω) a sw
  refine ⟨out, n, b, r1, r2, r3, r4, fun y S Δ hΔ hy q hq => ?_⟩
  set X := modeL hT hβ (z y.1) (w y.1) with hX
  set G := eqG hT hβ (h y.1) (hh y.1) (H y.1) α₀ with hG
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- discrete baths
  have h1 : ∀ Δ' ∈ bathL1 (kel hT hβ) S, m * ‖X - Δ'‖ ≤ 1 / 4 →
      ‖out y - (G Δ').1 q‖ ≤ δ / 4 + 4 * m * ‖X - Δ'‖ := by
    rintro _ ⟨f, rfl, k, e, Γ, hΓ, -, hf⟩ h2
    have e1 : sqW (fun p => (Real.sqrt (Γ p) : ℂ)) = fun p => (Γ p : ℂ) := by
      funext p
      rw [sqW, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hΓ p)]
    have e2 := norm_modeL_sub hT hβ (z y.1) (w y.1) e Γ f hf
    have h3 := r5 y k e (fun p => (Real.sqrt (Γ p) : ℂ))
    rw [e1] at h3
    have h4 := h3 ((congrArg (fun x => (m : ℝ) * x) e2).symm.trans_le h2) (inc (kel hT hβ) f)
      ((ker_inc _ f).trans (kerOf_eq_ae_bathK _ e Γ hΓ f hf)) q hq
    refine h4.trans_eq ?_
    rw [hX, e2, mul_assoc]
    rfl
  -- the limit
  obtain ⟨Δs, hs1, hs2⟩ := mem_closure_iff_seq_limit.mp hΔ
  have t0 : Tendsto (fun j => ‖Δs j - Δ‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hs2
  have t1 : Tendsto (fun j => ‖X - Δs j‖) atTop (𝓝 ‖X - Δ‖) := (tendsto_const_nhds.sub hs2).norm
  have ev1 : ∀ᶠ j in atTop, m * ‖X - Δs j‖ ≤ 1 / 4 :=
    (t1.const_mul (m : ℝ)).eventually_le_const (by linarith)
  have ev2 : ∀ᶠ j in atTop, m * ‖Δs j - Δ‖ ≤ 1 / 4 :=
    (t0.const_mul (m : ℝ)).eventually_le_const (by norm_num)
  have t2 : Tendsto (fun j => δ / 4 + 4 * m * ‖X - Δs j‖ + 4 * m * ‖Δs j - Δ‖) atTop
      (𝓝 (δ / 4 + 4 * m * ‖X - Δ‖ + 4 * m * 0)) :=
    ((t1.const_mul (4 * (m : ℝ))).const_add _).add (t0.const_mul (4 * (m : ℝ)))
  rw [mul_zero, add_zero] at t2
  refine ge_of_tendsto t2 ?_
  filter_upwards [ev1, ev2] with j h2 h3
  have h4 := eqG_stable hT hβ (h y.1) (hh y.1) (H y.1) α₀ hΔ (Δs j) h3
  have h5 : ‖(G (Δs j)).1 q - (G Δ).1 q‖ ≤ 4 * m * ‖Δs j - Δ‖ :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (G (Δs j) - G Δ).1 q).trans h4
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h1 _ (hs1 j) h2) h5)

end ImpurityComplexity.Folds
