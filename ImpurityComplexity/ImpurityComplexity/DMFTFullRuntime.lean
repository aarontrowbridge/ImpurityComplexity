import ImpurityComplexity.DMFTFullRuntimeLoop
import ImpurityComplexity.DMFTFullRuntimeParams
import ImpurityComplexity.RidgeFitBits
import ImpurityComplexity.DMFTModesSolve

/-!
# The running time of the DMFT iteration, with the modes found by the program

`dmft_full_runtime` is the running time of Theorem 6(b) for an impurity with a constant Hamiltonian
when all baths of the iteration are sectorial with uniform constants. No quadrature of the later
baths is given: the nodes depend only on the class of densities, on `T`, `β` and on `δ`, and in
every step the weights are fitted to the computed Green's function on a grid of pairs of points of
the contour.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange Hyb Arith Sectorial Ridge MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The impurity Hamiltonians with `m` spin-orbitals and norm at most `B`: Hermitian and even. -/
abbrev ImpB (m : ℕ) (B : ℝ) : Type :=
  {h : IOp m // h.IsHermitian ∧ pp m * h = h * pp m ∧ ‖h‖ ≤ B}

/-- **The numbers that are fixed before the iteration**: `M` nodes `z`, an `n × n` grid of pairs of
    points of the contour with weights `v`, the exponent `κ` of the weights `(1 + |z_k|)^κ`, the
    regularization `mu`, the accuracy `ε` of the quadrature, the tolerance `τ` of all computed
    numbers, the bound `C` of the weights of a quadrature, and the bound `Q` of all weights. -/
structure Plan where
  M : ℕ
  n : ℕ
  z : Fin M → ℂ
  p : Fin n × Fin n → ℝ × ℝ
  v : Fin n × Fin n → ℝ
  κ : ℝ
  mu : ℝ
  ε : ℝ
  τ : ℝ
  C : ℝ
  Q : ℝ

namespace Plan
variable (D : Plan)

/-- Weights for a density `Γ` to start from: `∑ w_k g_u(z_k) e^{-i z_k s}` is
    `∫ g_u(ω) e^{-iωs} Γ(ω) dω` up to `ε` for all `s ≥ 0`, `0 ≤ u ≤ β`, and
    `∑ |w_k| (1 + |z_k|)^κ ≤ C`. -/
def Start (β : ℝ) (Γ : ℂ → ℂ) (w : Fin D.M → ℂ) : Prop :=
  Reproduces β D.ε D.z w Γ ∧ ∑ k, ‖w k‖ * nodeP D.κ D.z k ≤ D.C

/-- **What is known of the fixed numbers**, in terms of the size `X = (2T + β)/δ`: the nodes lie in
    the sectors below the axis, there are at most `K log² X` nodes and `X^K` grid points, all
    parameters are polynomial in `X`, and every density of the class has weights to start from. -/
structure Valid (S : Finset ℝ) (σ C₀ r a T β δ : ℝ) (K : ℕ) : Prop where
  node : ∀ k, D.z k ∈ dom S σ ∧ (D.z k).im < 0 ∧ ‖D.z k‖ ≤ ((2 * T + β) / δ) ^ K
  grid : ∀ j, (D.p j).1 ∈ Set.Icc 0 (2 * T + β) ∧ (D.p j).2 ∈ Set.Icc 0 (2 * T + β)
  v_nonneg : ∀ j, 0 ≤ D.v j
  v_sum : ∑ j, D.v j = 1
  κ_eq : D.κ = min 1 (a / 2)
  M_le : (D.M : ℝ) ≤ K * Real.log ((2 * T + β) / δ) ^ 2
  n_pos : 0 < D.n
  n_le : ((D.n * D.n : ℕ) : ℝ) ≤ ((2 * T + β) / δ) ^ K
  mu_ge : 1 / ((2 * T + β) / δ) ^ K ≤ D.mu ∧ D.mu ≤ 1
  ε_ge : 1 / ((2 * T + β) / δ) ^ K ≤ D.ε ∧ D.ε ≤ 1
  τ_ge : 1 / ((2 * T + β) / δ) ^ K ≤ D.τ ∧ D.τ ≤ 1
  Q_le : 1 ≤ D.Q ∧ D.Q ≤ ((2 * T + β) / δ) ^ K
  C_le : D.C ≤ K
  start : ∀ Γ : ℂ → ℂ, IsSectorial Γ S σ C₀ r a → ∃ w, D.Start β Γ w

/-- The instances of the solver: an impurity Hamiltonian and admissible weights of the modes. -/
abbrev Inst (m : ℕ) (T β B : ℝ) : Type := ImpB m B × {w : Fin D.M → ℂ // AdmW m T β D.κ D.Q D.z w}

/-- The data of the fit: numbers of modulus at most `Q` at the grid points. -/
abbrev Data : Type := {y : Fin D.n × Fin D.n → ℂ // ∀ j, ‖y j‖ ≤ D.Q}

/-- The inputs of the solver, `stepInputs` for the instances `Inst`: `β`, the nodes, the weights and
    the Fermi factors at the nodes, the entries of `h`, the durations of the pieces of the contour,
    and constants of `ℚ + iℚ`. -/
noncomputable def solveIn {m : ℕ} (α₀ : Fin m) (T β B : ℝ) (a : Arr) (sw : Bool) :
    Set (D.Inst m T β B × Pts T β a → ℂ) :=
  stepInputs (fun x : D.Inst m T β B => x.1.1) (fun x => x.1.2.2.1) α₀ sw T β a (fun _ => D.z)
    fun x k => x.2.1 k • 1

/-- The fit: the minimizer of `∑_j v_j |∑_k A_jk w_k - y_j|² + mu ∑_k (1 + |z_k|)^{2κ} |w_k|²`,
    `A_jk` the value of the mode `k` at the grid point `j`. -/
noncomputable def fitW (T β : ℝ) (y : Fin D.n × Fin D.n → ℂ) : Fin D.M → ℂ :=
  fit (gridA T β D.z D.p) D.v (nodeP D.κ D.z) D.mu y

/-- The inputs of the fit: the entries of `A`, the weights `v_j` and `(1 + |z_k|)^{2κ}`, `mu`, and
    the data. -/
noncomputable def fitS (T β : ℝ) : Set (D.Data → ℂ) :=
  fitIn (fun _ : D.Data => gridA T β D.z D.p) (fun _ => D.v) (fun _ => nodeP D.κ D.z)
    (fun _ => D.mu) Subtype.val

/-- **An execution with rounding.** `W r` are the weights before step `r` and `Y r` the values of
    `t² G` at the grid points in step `r`. All numbers are within the tolerance `τ` of what the two
    programs compute from the numbers before: `W 0` from the weights `w₀/π` of the first bath, `Y r`
    from `t²` times the output of the solver at the weights `W r`, and `W (r + 1)` from the fit to
    `Y r`. Any rule of rounding is allowed. The grid point `p j` is the pair `P j` of the
    arrangement `a j`, with the points exchanged if `sw j`. -/
structure Run {m : ℕ} {T β B : ℝ} (t : ℝ)
    (out : ∀ a : Arr, Bool → D.Inst m T β B × Pts T β a → ℂ) (h : ImpB m B) (R : ℕ)
    (a : Fin D.n × Fin D.n → Arr) (sw : Fin D.n × Fin D.n → Bool) (P : ∀ j, Pts T β (a j))
    (w₀ : Fin D.M → ℂ) (W : ℕ → Fin D.M → ℂ) (Y : ℕ → Fin D.n × Fin D.n → ℂ) : Prop where
  start : ∀ k, ‖W 0 k - (Real.pi : ℂ)⁻¹ * w₀ k‖ ≤ D.τ
  solve : ∀ r < R, ∀ hW : AdmW m T β D.κ D.Q D.z (W r), ∀ j,
    ‖Y r j - (t : ℂ) ^ 2 * out (a j) (sw j) ((h, ⟨W r, hW⟩), P j)‖ ≤ D.τ
  fit : ∀ r < R, ∀ k, ‖W (r + 1) k - D.fitW T β (Y r) k‖ ≤ D.τ

/-- Executions exist: without rounding, for example. -/
lemma exists_run {m : ℕ} {T β B : ℝ} (t : ℝ)
    (out : ∀ a : Arr, Bool → D.Inst m T β B × Pts T β a → ℂ) (h : ImpB m B) (R : ℕ)
    (a : Fin D.n × Fin D.n → Arr) (sw : Fin D.n × Fin D.n → Bool) (P : ∀ j, Pts T β (a j))
    (w₀ : Fin D.M → ℂ) (hτ : 0 ≤ D.τ) : ∃ W Y, D.Run t out h R a sw P w₀ W Y := by
  classical
  let y : (Fin D.M → ℂ) → Fin D.n × Fin D.n → ℂ := fun w j =>
    if hw : AdmW m T β D.κ D.Q D.z w then
      (t : ℂ) ^ 2 * out (a j) (sw j) ((h, ⟨w, hw⟩), P j) else 0
  let W : ℕ → Fin D.M → ℂ := fun r => Nat.rec (fun k => (Real.pi : ℂ)⁻¹ * w₀ k)
    (fun _ w => D.fitW T β (y w)) r
  refine ⟨W, fun r => y (W r), fun k => ?_, fun r _ hW j => ?_, fun r _ k => ?_⟩
  · simpa [W] using hτ
  · simp only [y, dite_eq_left hW, sub_self, norm_zero]; exact hτ
  · simpa [W] using hτ

end Plan

set_option maxHeartbeats 1600000 in
/-- **The running time of Theorem 6(b), end to end.** Fix the number `m` of spin-orbitals and a
    class of densities: singular points `S ∋ 0` and constants `σ`, `C`, `r`, `a` of Definition 1.
    There is a number `K` such that the following holds for all `T > 0`, `β ≥ 0` with
    `L = 2T + β ≥ 1` and all `δ < 1/2`.

    *Fixed numbers.* There is a plan `D`, which depends only on the class and on `T`, `β`, `δ`: at
    most `K log² (L/δ)` nodes in the lower half plane, a grid of at most `(L/δ)^K` pairs of points
    of the contour with weights, and parameters that are polynomial in `L/δ` (`Plan.Valid`). The
    nodes, the Fermi factors and the values of the modes at the grid points, and the weights of the
    grid are inputs of the programs.

    *Programs.* For all `B ≥ 0` and all `t` with `q = 4 m t² L² ≤ 1/4`, with `X = (1 + B) L/δ` and
    `R = max(1, ⌈log (8/δ)/log (1/q)⌉)` steps, there are programs that serve all impurity
    Hamiltonians `h` with `‖h‖ ≤ B` and all admissible weights of the modes: one solver for each of
    the twelve arrangements of two points of the contour, and one fit. With `X^K` bits every run
    with rounding stays within `D.τ` of the exact one. One call of the solver for each grid point
    and one fit in each of the `R` steps, and one more call of the solver, take at most
    `exp (K log² X)` operations together.

    *Correctness.* Let `Γ 0, …, Γ R` be nonnegative densities of the class such that the exact
    iterates are the hybridization functions of baths with these densities: `m ‖Δ_{Γ 0}‖₁ ≤ 1/8`,
    and `Δ_{Γ (r + 1)} = t² G[Δ_{Γ r}]` at all pairs of points of the contour, with the convention
    of `densF` at equal points. Start from weights `w₀` of a quadrature of `Γ 0` at the nodes
    (`Plan.Start`; they exist by `Plan.Valid`); these are the only data of a bath that are used. For
    every execution with rounding (`Plan.Run`; they exist by `Plan.exists_run`) all weights are
    admissible and all data of the fits are bounded, so every call is within the family of its
    program, and the value of the last call at any pair of points of the contour, the imaginary leg
    included, is within `δ` of the Green's function of the unique fixed point `Δs` of `Δ ↦ t² G[Δ]`
    in the ball `m ‖Δ‖₁ ≤ 1/8`. -/
theorem dmft_full_runtime {m : ℕ} (α₀ : Fin m) {S : Finset ℝ}
    {σ r a : ℝ} (C : ℝ) (h0 : (0 : ℝ) ∈ S) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℕ, ∀ (T β δ : ℝ) (hT : 0 < T) (hβ : 0 ≤ β), 1 ≤ 2 * T + β → 0 < δ → δ < 1 / 2 →
      ∃ D : Plan, D.Valid S σ C r a T β δ K ∧
        ∀ (B t : ℝ), 0 ≤ B → 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4 →
          ∀ (R : ℕ), R = max 1 ⌈Real.log (8 / δ) /
            Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊ →
          ∃ (out : ∀ a : Arr, Bool → D.Inst m T β B × Pts T β a → ℂ) (n b : Arr → Bool → ℕ)
            (nF bF : ℕ),
            (∀ a sw, LevelBits (D.solveIn α₀ T β B a sw) {out a sw} (n a sw) (b a sw) D.τ ∧
              (b a sw : ℝ) ≤ ((1 + B) * (2 * T + β) / δ) ^ K) ∧
            (LevelBits (D.fitS T β) (vEnt fun y : D.Data => D.fitW T β y.1) nF bF D.τ ∧
              (bF : ℝ) ≤ ((1 + B) * (2 * T + β) / δ) ^ K) ∧
            (∀ (a : Fin D.n × Fin D.n → Arr) (sw : Fin D.n × Fin D.n → Bool) (a' : Arr)
              (sw' : Bool),
              ((R * (∑ j, n (a j) (sw j) + nF) + n a' sw' : ℕ) : ℝ) ≤
                Real.exp (K * Real.log ((1 + B) * (2 * T + β) / δ) ^ 2)) ∧
            ∀ (h : ImpB m B) (Γ : ℕ → ℂ → ℂ),
              (∀ r' ≤ R, IsSectorial (Γ r') S σ C r a ∧ Pos (Γ r')) →
              m * ‖bathL hT hβ (Γ 0)‖ ≤ 1 / 8 →
              let G := eqG hT hβ h.1 h.2.1 h.2.2.1 α₀
              (∀ r' < R, ∀ q : CT (kel hT hβ) × CT (kel hT hβ),
                densF T β (Γ (r' + 1)) (q.1.1, q.2.1) =
                  (t : ℂ) ^ 2 * (G (bathL hT hβ (Γ r'))).1 q) →
              ∀ (a : Fin D.n × Fin D.n → Arr) (sw : Fin D.n × Fin D.n → Bool)
                (P : ∀ j, Pts T β (a j)), (∀ j, IsPt (sw j) (P j).1 (D.p j)) →
              ∀ (w₀ : Fin D.M → ℂ) (W : ℕ → Fin D.M → ℂ) (Y : ℕ → Fin D.n × Fin D.n → ℂ),
                D.Start β (Γ 0) w₀ → D.Run t out h R a sw P w₀ W Y →
              ∃! Δs : L1C (kel hT hβ),
                (m * ‖Δs‖ ≤ 1 / 8 ∧ t ^ 2 • inc (kel hT hβ) (G Δs) = Δs) ∧
                (∀ r' ≤ R, AdmW m T β D.κ D.Q D.z (W r')) ∧ (∀ r' < R, ∀ j, ‖Y r' j‖ ≤ D.Q) ∧
                ∀ (hW : AdmW m T β D.κ D.Q D.z (W R)) (q : CT (kel hT hβ) × CT (kel hT hβ))
                  (a' : Arr) (sw' : Bool) (p : Pts T β a'), IsPt sw' p.1 (q.1.1, q.2.1) →
                  ∀ x : ℂ, ‖x - out a' sw' ((h, ⟨W R, hW⟩), p)‖ ≤ D.τ →
                    ‖x - (G Δs).1 q‖ ≤ δ := by
  obtain ⟨K₁, hK₁, hN⟩ := nodes_uniform_mass C h0 hσ hσ1 hr ha
  obtain ⟨K₂, hsol⟩ := solve_step_modes.{0}
  set κ : ℝ := min 1 (a / 2) with hκd
  have hκ0 : 0 < κ := lt_min one_pos (by linarith)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge K₁
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, p₀ = ⌈(3 * (K₀ : ℝ) + 10) / κ⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = m + 1 + (m + 11) * (5 * K₀ + 16) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, c₁ = K₂ + (2 * p₀ + 4) + 2 + m * (2 * K₀ + 3) +
    7 * ((2 * p₀ + 4) + K₀ + 2) := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e : ℕ, e = K₀ * (m + 11) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e : ℕ, e = (m + 11) * (2 * p₀ + 4) := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e : ℕ, e = (m + 11) * (4 * K₀ + 8) := ⟨_, rfl⟩
  obtain ⟨e4, he4⟩ : ∃ e : ℕ, e = A * K₂ := ⟨_, rfl⟩
  obtain ⟨e5, he5⟩ : ∃ e : ℕ, e = (m + 11) * (10 * K₀ + 2 * p₀ + 27) * 6 := ⟨_, rfl⟩
  obtain ⟨e6, he6⟩ : ∃ e : ℕ, e = c₁ * A ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = K₀ + e1 + e2 + e3 + e4 + e5 + e6 := ⟨_, rfl⟩
  refine ⟨K, fun T β δ hT hβ hL1 hδ hδ2 => ?_⟩
  set L := 2 * T + β with hL
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 512 * (m + 1) * (L / δ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨-, hX₀2, -, hY2048, hLY, hδY, hmY, hYX, -, -⟩ :=
    scale_params m K₀ (B := 0) hL1 hδ hδ2 le_rfl rfl hY
  set X₀ := L / δ with hX₀
  have hY16 : 16 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hX₀1 : 1 ≤ X₀ := by linarith
  have hYpow : ∀ i e : ℕ, (m + 11) * i ≤ e → Y ^ i ≤ X₀ ^ e := fun i e h => calc
    Y ^ i ≤ (X₀ ^ (m + 11)) ^ i := by gcongr
    _ = X₀ ^ ((m + 11) * i) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hX₀1 h
  have hYinv : ∀ i e : ℕ, (m + 11) * i ≤ e → 1 / X₀ ^ e ≤ 1 / Y ^ i ∧ 1 / Y ^ i ≤ 1 := fun i e h =>
    ⟨one_div_le_one_div_of_le (by positivity) (hYpow i e h), by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hY1⟩
  -- the nodes
  have hε0 : 0 < 1 / Y := by positivity
  obtain ⟨M, z, hM, hz, hw⟩ := hN (1 / Y) hε0 (by
    rw [div_lt_div_iff₀ hY0 two_pos]; linarith)
  rw [one_div_one_div] at hM hz
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hM' : (M : ℝ) ≤ K₀ * Real.log Y ^ 2 := hM.trans (by gcongr)
  have hlow : Low z := fun k => ⟨(dom_sub h0 hσ hσ1 (hz k).1).le, (hz k).2.1.le⟩
  have hzY : ∀ k, ‖z k‖ ≤ Y ^ K₀ := fun k => by
    refine (hz k).2.2.trans ?_
    calc Real.exp (K₁ * Real.log Y) ≤ Real.exp (K₀ * Real.log Y) := by gcongr
      _ = Y ^ K₀ := by rw [Real.exp_natCast_mul, Real.exp_log hY0]
  have hPY : ∀ k, nodeP κ z k ≤ Y ^ (K₀ + 1) := fun k => by
    calc (1 + ‖z k‖) ^ κ ≤ (1 + ‖z k‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (z k)]) hκ1
      _ = 1 + ‖z k‖ := Real.rpow_one _
      _ ≤ 2 * Y ^ K₀ := by linarith [hzY k, one_le_pow₀ (n := K₀) hY1]
      _ ≤ Y * Y ^ K₀ := by gcongr; linarith
      _ = _ := by ring
  have hPs : ∑ k, nodeP κ z k ≤ M * Y ^ (K₀ + 1) := by
    refine (Finset.sum_le_sum fun k _ => hPY k).trans_eq ?_
    simp
  have hK₁Y : K₁ ≤ Y ^ K₀ := by
    have h1 : (K₀ : ℝ) ≤ 2 ^ K₀ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact hK₀.trans (h1.trans (by gcongr; linarith))
  -- the grid
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈L * Y ^ p₀⌉₊ := ⟨_, rfl⟩
  have hLp : 0 < L * Y ^ p₀ := by positivity
  have hn0 : 0 < n := by rw [hn]; exact Nat.ceil_pos.mpr hLp
  have hn1 : (n : ℝ) ≤ L * Y ^ p₀ + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hLp.le).le
  have hn2 : L * Y ^ p₀ ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hLn : L / n ≤ 1 / Y ^ p₀ := by
    rw [div_le_div_iff₀ hn0' (by positivity), one_mul]; exact hn2
  obtain ⟨p, v, hp, hv, hv1, hgrid⟩ := NJ_grid hT hβ hn0
  have hg : GridBound T β (L / n) κ p v := fun f H hH hf => (hgrid f H κ hH hκ0 hf).1
  -- the parameters
  obtain ⟨hMY, hQ1, hQ2, hQ3⟩ := fit_params hκ0 K₀ hY16 (by positivity) (hp₀ ▸ hLn) hM' hK₁.le hK₁Y
    hPs
  obtain ⟨hnY, hbF⟩ := size_params K₀ p₀ (n := n) hY16 hLY hMY hn1
  set Q := Y ^ (3 * K₀ + 8) with hQd
  set mu := 1 / Y ^ (4 * K₀ + 2) with hmu
  set τ := 1 / Y ^ (2 * K₀ + 8) with hτd
  have hmu0 : 0 < mu := by positivity
  have hτ0 : 0 < τ := by positivity
  have hQ1' : 1 ≤ Q := one_le_pow₀ hY1
  have hτY : τ ≤ 1 / Y := by
    refine one_div_le_one_div_of_le hY0 ?_
    exact le_self_pow₀ hY1 (by omega)
  have hstart : ∀ Γ : ℂ → ℂ, IsSectorial Γ S σ C r a → ∃ w : Fin M → ℂ,
      Reproduces β (1 / Y) z w Γ ∧ ∑ k, ‖w k‖ * nodeP κ z k ≤ K₁ := fun Γ hΓ => by
    obtain ⟨w, h1, h2⟩ := hw Γ hΓ
    exact ⟨w, fun s u hs hu => (h1 β s u hs hu).2, h2⟩
  let D : Plan := ⟨M, n, z, p, v, κ, mu, 1 / Y, τ, K₁, Q⟩
  refine ⟨D, ?_, fun B t hB hq R hR => ?_⟩
  · have hlog : Real.log Y ≤ (m + 11 : ℕ) * Real.log X₀ := by
      rw [← Real.log_pow]; exact Real.log_le_log hY0 hYX
    have he3' : ∀ i ≤ 4 * K₀ + 8, (m + 11) * i ≤ K := fun i h =>
      (Nat.mul_le_mul_left _ h).trans (by omega)
    refine ⟨fun k => ⟨(hz k).1, (hz k).2.1, (hzY k).trans (hYpow _ _ (he3' _ (by omega)))⟩,
      fun j => ⟨(hp j).1, (hp j).2.1⟩, hv, hv1, rfl, ?_, hn0, hnY.trans (hYpow _ _ (by omega)),
      hYinv _ _ (he3' _ (by omega)), by
        have h := hYinv 1 K (he3' _ (by omega))
        rwa [pow_one] at h,
      hYinv _ _ (he3' _ (by omega)), ⟨hQ1', hYpow _ _ (he3' _ (by omega))⟩,
      hK₀.trans (by exact_mod_cast (by omega : K₀ ≤ K)), hstart⟩
    calc (M : ℝ) ≤ K₀ * Real.log Y ^ 2 := hM'
      _ ≤ K₀ * ((m + 11 : ℕ) * Real.log X₀) ^ 2 := by gcongr
      _ = (e1 : ℝ) * Real.log X₀ ^ 2 := by rw [he1]; push_cast; ring
      _ ≤ K * Real.log X₀ ^ 2 := by gcongr; omega
  -- the programs
  set X := (1 + B) * L / δ with hXd
  obtain ⟨hX2, -, hX₀X, -, -, -, -, -, hXs, hYXs⟩ :=
    scale_params m K₀ hL1 hδ hδ2 hB hXd hY
  rw [← hQd, ← hτd] at hXs hYXs
  rw [← hA] at hXs
  set Xs := 4 * ((m : ℝ) + 1) * L * (1 + B) * Q / (4 * τ) with hXsd
  have hX1 : 1 ≤ X := by linarith
  have hXpow : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => pow_le_pow_right₀ hX1 h
  have hτ1 : 4 * τ < 1 / 2 := by
    have h1 : 1 / Y ≤ 1 / 2048 := one_div_le_one_div_of_le (by norm_num) hY2048
    linarith
  have hMQ : (M : ℝ) ≤ Q := hMY.trans (pow_le_pow_right₀ hY1 (by omega))
  have hYQ : Y ≤ Q := le_self_pow₀ hY1 (by omega)
  have hND : NodeData₀ 0 T L Q (fun _ : D.Inst m T β B => β) (fun _ => z)
      (fun x k => x.2.1 k • (1 : Matrix (Fin m) (Fin m) ℂ)) :=
    ⟨fun _ => hβ, fun _ => by rw [hL]; push_cast; linarith,
      fun _ k => (hzY k).trans (pow_le_pow_right₀ hY1 (by omega)), fun x k => by
        have h1 : ‖x.2.1 k‖ ≤ ‖x.2.1 k‖ * nodeP κ z k :=
          le_mul_of_one_le_right (norm_nonneg _) (one_le_nodeP hκ0.le z k)
        have h2 : ‖x.2.1 k‖ * nodeP κ z k ≤ ∑ k, ‖x.2.1 k‖ * nodeP κ z k :=
          Finset.single_le_sum (f := fun k => ‖x.2.1 k‖ * nodeP κ z k)
            (fun k _ => mul_nonneg (norm_nonneg _) (nodeP_pos κ z k).le) (Finset.mem_univ k)
        have h3 : ‖x.2.1 k • (1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ ‖x.2.1 k‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) norm_one_matrix_le
        exact h3.trans (h1.trans (h2.trans x.2.2.1)),
      fun _ k => (norm_gu_le le_rfl hβ (hlow k).1).trans (by linarith),
      fun _ k => one_add_exp_ne hβ (hlow k).1⟩
  have hsolve := hsol m M T β L (4 * τ) Q B hT hβ hL1 le_rfl (by positivity) hτ1 hQ1' hMQ hB
    (D.Inst m T β B) (fun x => x.1.1) (fun x => x.1.2.1) (fun x => x.1.2.2.1) α₀ (fun _ => z)
    (fun x => x.2.1) (fun x => x.1.2.2.2) hND
    (fun x => by rw [norm_modeL]; exact x.2.2.2)
  have h4τ : 4 * τ / 4 = τ := by ring
  simp only [h4τ] at hsolve
  choose out nS bS s1 s5 s2 s3 s4 using hsolve
  have hFD : FitData (fun _ : D.Data => gridA T β z p) (fun _ => v) (fun _ => nodeP κ z)
      (fun _ => mu) Subtype.val Q mu :=
    ⟨hQ1', hmu0, (hYinv _ _ le_rfl).2, fun _ j k => norm_gridA_le hβ hlow p j k, fun _ => hv,
      fun _ => hv1.le, fun _ => one_le_nodeP hκ0.le z,
      fun _ k => (hPY k).trans (pow_le_pow_right₀ hY1 (by omega)), fun _ => le_rfl,
      fun _ => (hYinv _ _ le_rfl).2.trans hQ1', fun y j => y.2 j⟩
  obtain ⟨bF, f1, -, f2⟩ := fit_bits hFD hτ0 (hYinv _ _ le_rfl).2
  have hcard : Fintype.card (Fin n × Fin n) = n * n := by simp
  rw [hcard] at f1 f2
  refine ⟨out, nS, bS, 16 * (M ^ 3 + n * n * M ^ 2), bF, fun a sw => ⟨s1 a sw, ?_⟩, ⟨f1, ?_⟩,
    fun a sw a' sw' => ?_, ?_⟩
  · calc (bS a sw : ℝ) ≤ Xs ^ K₂ := s3 a sw
      _ ≤ (X ^ A) ^ K₂ := by
          have : 0 ≤ Xs := by linarith
          gcongr
      _ = X ^ e4 := by rw [he4, pow_mul]
      _ ≤ X ^ K := hXpow (by omega)
  · refine f2.trans ((fit_bits_poly hQ1' hmu0 (hYinv _ _ le_rfl).2 hτ0
      (hYinv _ _ le_rfl).2).trans ?_)
    calc _ ≤ (Y ^ (10 * K₀ + 2 * p₀ + 27)) ^ 6 := by gcongr
      _ = Y ^ ((10 * K₀ + 2 * p₀ + 27) * 6) := (pow_mul _ _ _).symm
      _ ≤ X₀ ^ e5 := hYpow _ _ (by rw [he5, mul_assoc])
      _ ≤ X ^ e5 := by gcongr
      _ ≤ X ^ K := hXpow (by omega)
  · -- the count
    have hXs0 : 0 < Xs := by linarith
    have hXs1 : 1 ≤ Xs := by linarith
    set S₁ : ℝ := 2 ^ m * 4 ^ (m * (M + 1)) * Xs ^ K₂ with hS₁
    have hS₁0 : 0 ≤ S₁ := by positivity
    have hl8 : 0 ≤ Real.log (8 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hR' : (R : ℝ) ≤ Real.log (8 / δ) + 1 := by
      have h1 := iterations_le (q := 4 * m * t ^ 2 * L ^ 2) (δ := δ / 4) (by positivity) hq
        (by positivity) (by linarith)
      rw [show 1 / (δ / 4 / 2) = 8 / δ by field_simp; norm_num,
        show 2 / (δ / 4) = 8 / δ by field_simp; norm_num] at h1
      rw [hR, Nat.cast_max]
      exact max_le (by push_cast; linarith) h1
    have hF : ((16 * (M ^ 3 + n * n * M ^ 2) : ℕ) : ℝ) ≤ (((n * n : ℕ) : ℝ) + M + 2) ^ 7 := by
      have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have h0' : (0 : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_nonneg _
      set N₁ : ℝ := ((n * n : ℕ) : ℝ) with hN₁
      have e : ((16 * (M ^ 3 + n * n * M ^ 2) : ℕ) : ℝ) = 16 * ((M : ℝ) ^ 3 + N₁ * M ^ 2) := by
        rw [hN₁]; push_cast; ring
      have h2 : (16 : ℝ) ≤ (N₁ + M + 2) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ _ := by gcongr; linarith
      have h3 : (M : ℝ) ^ 3 + N₁ * M ^ 2 ≤ (N₁ + M + 2) ^ 3 := by
        calc (M : ℝ) ^ 3 + N₁ * M ^ 2 = (N₁ + M) * M ^ 2 := by ring
          _ ≤ (N₁ + M + 2) * (N₁ + M + 2) ^ 2 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ h0 (by linarith) 2) (by positivity)
              (by positivity)
          _ = _ := by ring
      rw [e]
      calc _ ≤ (N₁ + M + 2) ^ 4 * (N₁ + M + 2) ^ 3 := by gcongr
        _ = _ := by ring
    have hlYX : Real.log Y ≤ Real.log Xs := Real.log_le_log hY0 hYXs
    have hcount := full_count (m := m) (M := M) (N := n * n) (K := K₂) (k := 2 * p₀ + 4) (c := 7)
      (R := (R : ℝ) + 1) (F := ((16 * (M ^ 3 + n * n * M ^ 2) : ℕ) : ℝ)) (S := S₁) (X := Xs)
      (δ := δ / 2) (κ := K₀) (by linarith) (by linarith) (by
        have h1 : 8 / (δ / 2) = 16 / δ := by field_simp; norm_num
        have h2 : 16 / δ ≤ 512 / δ := by gcongr; norm_num
        rw [h1]; linarith)
      (Nat.cast_nonneg _) (hM'.trans (by gcongr)) (hnY.trans (by gcongr)) (by positivity)
      (by rw [show 4 / (δ / 2) = 8 / δ by field_simp; norm_num]; linarith) le_rfl hF
    have hlX : Real.log Xs ≤ A * Real.log X := by
      rw [← Real.log_pow]; exact Real.log_le_log hXs0 hXs
    have hlXs0 : 0 ≤ Real.log Xs := Real.log_nonneg hXs1
    have hn1' : (1 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hn0 hn0
    set F₁ : ℝ := ((16 * (M ^ 3 + n * n * M ^ 2) : ℕ) : ℝ) with hF₁
    have hF₁0 : 0 ≤ F₁ := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    calc _ = (R : ℝ) * (∑ j, (nS (a j) (sw j) : ℝ) + F₁) + nS a' sw' := by
          rw [hF₁, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
      _ ≤ (R : ℝ) * (((n * n : ℕ) : ℝ) * S₁ + F₁) + S₁ := by
          have h1 : ∑ j, (nS (a j) (sw j) : ℝ) ≤ ((n * n : ℕ) : ℝ) * S₁ := by
            refine (Finset.sum_le_sum fun j _ => s2 (a j) (sw j)).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          have h2 : (nS a' sw' : ℝ) ≤ S₁ := s2 a' sw'
          gcongr
      _ ≤ ((R : ℝ) + 1) * (((n * n : ℕ) : ℝ) * S₁ + F₁) := by nlinarith
      _ ≤ _ := hcount
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          calc _ = (c₁ : ℝ) * Real.log Xs ^ 2 := by rw [hc₁]; push_cast; ring
            _ ≤ c₁ * (A * Real.log X) ^ 2 := by gcongr
            _ = (e6 : ℝ) * Real.log X ^ 2 := by rw [he6]; push_cast; ring
            _ ≤ K * Real.log X ^ 2 := by gcongr; omega
  -- the iteration
  intro h Γ hΓ hΓ0 G hΓs a sw P hP w₀ W Yv hst hrun
  have hΛ : ModeClass hT hβ z (modeL hT hβ z) := ⟨ker_modeL hT hβ z, norm_modeL hT hβ z⟩
  have hm0 : 0 < m := Fin.pos α₀
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hi : ∀ r' ≤ R, Integrable fun x : ℝ => Γ r' x := fun r' hr' => by
    obtain ⟨w, h1, -⟩ := hw (Γ r') (hΓ r' hr').1
    have h2 := (h1 0 0 0 le_rfl ⟨le_rfl, le_rfl⟩).1.const_mul 2
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [gu, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero]
    ring
  set s := L ^ 2 * (8 / Y) with hsd
  have hs0 : 0 ≤ s := by positivity
  have hsδ : 64 * m * s ≤ δ := by
    have h1 : 64 * m * s = 512 * m * L ^ 2 / Y := by rw [hsd]; ring
    rw [h1, div_le_iff₀ hY0]; exact hmY
  have ht : t ^ 2 ≤ 1 := by
    have h1 : t ^ 2 ≤ 4 * m * t ^ 2 * L ^ 2 := by
      have h2 : (1 : ℝ) ≤ 4 * m * L ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hL1]
      nlinarith [sq_nonneg t]
    linarith
  have hR1 : 1 ≤ R := by rw [hR]; exact le_max_left _ _
  have hτδ : τ ≤ δ / 512 := by
    refine hτY.trans ?_
    rw [div_le_div_iff₀ hY0 (by norm_num), one_mul]
    rwa [div_le_iff₀ hδ, mul_comm] at hδY
  -- the solver at an iterate
  have hout : ∀ r' ≤ R, ∀ hW : AdmW m T β κ Q z (W r'),
      m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖ ≤ 1 / 8 → ∀ (a : Arr) (sw : Bool)
      (p' : Pts T β a) (q : CT (kel hT hβ) × CT (kel hT hβ)), IsPt sw p'.1 (q.1.1, q.2.1) →
      ‖out a sw ((h, ⟨W r', hW⟩), p') - (G (bathL hT hβ (Γ r'))).1 q‖ ≤
        τ + 4 * m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖ := by
    intro r' hr' hW hsm a sw p' q hq
    obtain ⟨W₁, hcl⟩ := bathL_mem_closure hT hβ (hΓ r' hr').2 (hi r' hr')
    exact s4 a sw ((h, ⟨W r', hW⟩), p') W₁ _ hcl hsm q hq
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hYb : ∀ r' < R, AdmW m T β κ Q z (W r') →
      m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖ ≤ 1 / 8 → ∀ j,
      ‖Yv r' j - densF T β (Γ (r' + 1)) (p j)‖ ≤
        τ + t ^ 2 * (τ + 4 * m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖) := by
    intro r' hr' hW hsm j
    have h1 := hrun.solve r' hr' hW j
    have h2 := hout r' hr'.le hW hsm (a j) (sw j) (P j) (⟨(p j).1, (hp j).1⟩, ⟨(p j).2, (hp j).2.1⟩)
      (hP j)
    have h3 : densF T β (Γ (r' + 1)) (p j) = _ :=
      hΓs r' hr' (⟨(p j).1, (hp j).1⟩, ⟨(p j).2, (hp j).2.1⟩)
    rw [h3]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 ?_)
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left h2 ht0
  let S₀ : Imp hT hβ m := fockSys (kel hT hβ) h.1 h.2.1 h.2.2.1
  let hs' : S₀.Nil := fockSys_nil (kel hT hβ) h.1 h.2.1 h.2.2.1
  obtain ⟨Δs, ⟨hb, hf⟩, huniq⟩ := (dmft_driven_fixed (Drive.static S₀) hs' α₀ (t := t)
    (hq.trans (by norm_num))).2.2
  have hloop := loop_ok h.2.1 h.2.2.1 α₀ hΛ hlow (h := L / n) hκ0.le hκ1 (by positivity)
    (fun j => (hp j).2.2.1) hv hv1.le hg (ε := 1 / Y) (C := K₁) (mu := mu) (τ := τ) (t := t)
    (δ := δ) (s := s) (Q := Q) hε0.le hmu0 hτ0.le (by linarith) ht hq hδ (by linarith) hQ1 hQ2
    (mul_le_mul_of_nonneg_left hQ3 (sq_nonneg L)) hsδ hR1
    (by rw [show 1 / (δ / 8) = 8 / δ by field_simp, hR]; exact le_max_right _ _)
    (fun r' hr' => (hΓ r' hr').2) hi (fun r' hr' => hstart _ (hΓ r' hr').1) hΓ0 hΓs hst.1 hst.2
    hrun.start hYb hrun.fit hb hf
  obtain ⟨hall, hend⟩ := hloop
  have hms : ∀ r' ≤ R, m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖ ≤ δ / 32 := fun r' hr' => by
    have h1 := mul_le_mul_of_nonneg_left (hall r' hr').2 (by linarith : (0 : ℝ) ≤ m)
    linarith
  refine ⟨Δs, ⟨⟨hb, hf⟩, fun r' hr' => (hall r' hr').1, fun r' hr' j => ?_,
    fun hW q a' sw' p' hp' x hx => ?_⟩, fun Δ' h' => huniq Δ' h'.1⟩
  · have h1 := hms r' hr'.le
    have h2 := hYb r' hr' (hall r' hr'.le).1 (by linarith) j
    obtain ⟨w, h3, h4⟩ := hstart _ (hΓ (r' + 1) hr').1
    have h5 := modeF_sub_densF_le (T := T) hβ (hΓ (r' + 1) hr').2 h3 (p j)
    have h6 := norm_modeF_le (T := T) hβ hlow (fun k => (Real.pi : ℂ)⁻¹ * w k) (p j)
    have hpi : ‖(Real.pi : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have h7 : ∑ k, ‖(Real.pi : ℂ)⁻¹ * w k‖ ≤ K₁ := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans h4
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_nodeP hκ0.le z k))
    have h8 : t ^ 2 * (τ + 4 * m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖) ≤
        τ + 4 * m * ‖modeL hT hβ z (W r') - bathL hT hβ (Γ r')‖ :=
      mul_le_of_le_one_left (by positivity) ht
    have h9 : ‖Yv r' j‖ ≤ 2 * K₁ + 2 := by
      have a1 := norm_le_norm_add_norm_sub' (Yv r' j) (densF T β (Γ (r' + 1)) (p j))
      have a2 := norm_le_norm_add_norm_sub (modeF T β z (fun k => (Real.pi : ℂ)⁻¹ * w k) (p j))
        (densF T β (Γ (r' + 1)) (p j))
      have a3 : 1 / Y ≤ 1 := by rw [div_le_one hY0]; exact hY1
      linarith
    refine h9.trans ?_
    have h10 : 1 ≤ Y ^ K₀ := one_le_pow₀ hY1
    calc _ ≤ 4 * Y ^ K₀ := by linarith
      _ ≤ Y * Y ^ K₀ := by gcongr; linarith
      _ = Y ^ (K₀ + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hY1 (by omega)
  · have h1 := hms R le_rfl
    have h2 := hout R le_rfl hW (by linarith) a' sw' p' q hp'
    have h3 : ‖(G (bathL hT hβ (Γ R))).1 q - (G Δs).1 q‖ ≤ 3 * δ / 8 :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (G (bathL hT hβ (Γ R)) - G Δs).1 q).trans hend
    have h4 := norm_sub_le_norm_sub_add_norm_sub x (out a' sw' ((h, ⟨W R, hW⟩), p')) ((G Δs).1 q)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (out a' sw' ((h, ⟨W R, hW⟩), p'))
      ((G (bathL hT hβ (Γ R))).1 q) ((G Δs).1 q)
    linarith

end ImpurityComplexity.Folds
