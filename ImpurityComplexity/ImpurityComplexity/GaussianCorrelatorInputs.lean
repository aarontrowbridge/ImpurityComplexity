import ImpurityComplexity.GaussianCorrelator

/-!
# The program computes the nodes and weights of the Gaussian rule

`gaussData` consists of four real numbers: the spacing `w h`, the depth `w α`, the size
`(Γ₀/π) e^{α²}` of `Γ/π` at the central node, and `e^{-h²}`. `bcost_ruleIn`: from these a program
computes all nodes, weights and values of `Γ/π` in at most `(2 M₀ + 1)(M₀² + 11)` steps, using
`e^{-(j h - i α)²} = e^{α²} i^j (e^{-h²})^{j²}`. `driveSamples_le`: the samples of the drives are
bounded by the bound for the inputs of the program with constant steps.
-/

namespace ImpurityComplexity.GaussianBath

open Matrix DiscreteModel Exchange Sectorial Folds GaussianPoisson Arith
open scoped Matrix.Norms.L2Operator

variable {m P : ℕ} {Ω : Type*} {S : Set (Ω → ℂ)} {Γ₀ w ε R μ : ℝ}

/-- **The four numbers that describe the rule**: `w h`, `w α`, `(Γ₀/π) e^{α²}` and `e^{-h²}`. -/
noncomputable def gaussData (Ω : Type*) (Γ₀ w ε : ℝ) : Set (Ω → ℂ) :=
  {fun _ => ((w * gaussH ε : ℝ) : ℂ), fun _ => ((w * gaussAlpha ε : ℝ) : ℂ),
    fun _ => ((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ),
    fun _ => ((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ)}

/-- Powers of a number of modulus at most one. -/
lemma bcost_pow {a : Ω → ℂ} (ha : a ∈ S) (h1R : 1 ≤ R) (h : ∀ ω, ‖a ω‖ ≤ 1) : ∀ n : ℕ,
    BComputes R μ S {fun ω => a ω ^ n} (n + 1)
  | 0 => by simpa using bcost_gauss (S := S) (R := R) (μ := μ) gauss.one_mem (by simpa using h1R)
  | n + 1 => by
    simp only [pow_succ]
    refine (bcost_pow ha h1R h n).bind fun S' h2 h3 =>
      bcost_mul (sub_single.mp h3) (h2 ha) fun ω => ?_
    rw [norm_mul, norm_pow]
    exact ((mul_le_mul (pow_le_one₀ (norm_nonneg _) (h ω)) (h ω) (norm_nonneg _)
      zero_le_one).trans (one_mul 1).le).trans h1R

/-- Integer powers of `i` are Gaussian numbers. -/
lemma I_zpow_mem (j : ℤ) : Complex.I ^ j ∈ gauss := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast]; exact gauss.pow_mem I_mem_gauss n
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_I]
    exact gauss.pow_mem (gauss.neg_mem I_mem_gauss) n

variable (hε : 0 < ε) (hε1 : ε ≤ 1 / 4)
include hε hε1

/-- **The data of the bath at the nodes are computed from `gaussData`** in at most
    `(2 M₀ + 1)(M₀² + 11)` steps. -/
theorem bcost_ruleIn (hw : 0 < w) (h1R : 1 ≤ R)
    (hS : gaussData Ω Γ₀ w ε ⊆ S) (hM : (gaussM0 ε : ℝ) ≤ R)
    (hnode : ∀ p ∈ gaussRule w ε, ∀ _ : Ω, ‖p.1‖ ≤ R)
    (hg : ∀ _ : Ω, ‖((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ)‖ ≤ R) :
    BComputes R μ S (ruleIn Ω (gaussΓ m Γ₀ w) (gaussRule w ε) 0)
      ((gaussRule w ε).length * (gaussM0 ε ^ 2 + 11)) := by
  have s1 : (fun _ => ((w * gaussH ε : ℝ) : ℂ)) ∈ S := hS (.inl rfl)
  have s2 : (fun _ => ((w * gaussAlpha ε : ℝ) : ℂ)) ∈ S := hS (.inr (.inl rfl))
  have s3 : (fun _ => ((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ)) ∈ S :=
    hS (.inr (.inr (.inl rfl)))
  have s4 : (fun _ => ((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ)) ∈ S := hS (.inr (.inr (.inr rfl)))
  obtain ⟨p1, -, p3, -, -⟩ := gauss_params hε hε1
  refine BComputes.list (T := fun p : ℂ × ℂ => {f | (f = fun _ => p.1) ∨ (f = fun _ => p.2) ∨
    (f = fun _ => gu 0 0 p.1) ∨ (f = fun _ => gu 0 0 p.1) ∨
    ∃ α α', f = fun _ => gaussΓ m Γ₀ w p.1 α α'}) (gaussRule w ε) fun p hp => ?_
  have hpR := hnode p hp
  obtain ⟨j, hj, rfl⟩ := mem_gaussRule.mp hp
  obtain ⟨-, n1, n2, -⟩ := norm_gaussNode_le hε hε1 hj
  have hjR : |(j : ℝ)| ≤ R := by
    refine le_trans ?_ hM
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hj
  have hwn : ‖(w : ℂ) * gaussNode ε j‖ = w * ‖gaussNode ε j‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
  simp only [hwn] at hpR
  -- the node
  have c1 : BComputes R μ S {fun _ => (w : ℂ) * gaussNode ε j} 5 := by
    have e : (fun _ : Ω => (w : ℂ) * gaussNode ε j) = fun _ =>
        ((j : ℚ) : ℂ) * ((w * gaussH ε : ℝ) : ℂ) - Complex.I * ((w * gaussAlpha ε : ℝ) : ℂ) := by
      funext _; rw [gaussNode]; push_cast; ring
    rw [e]
    have a1 := (bcost_rat (S := S) (R := R) (μ := μ) (j : ℚ) (by
      rw [Rat.cast_intCast, Complex.norm_intCast]; exact hjR)).mul (bmem0 s1) fun ω => by
        rw [norm_mul, Rat.cast_intCast, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        calc |(j : ℝ)| * (w * gaussH ε) = w * (|(j : ℝ)| * gaussH ε) := by ring
          _ ≤ w * ‖gaussNode ε j‖ := by gcongr
          _ ≤ R := hpR ω
    have a2 := (bcost_gauss (S := S) (R := R) (μ := μ) I_mem_gauss
      (by rw [Complex.norm_I]; exact h1R)).mul (bmem0 s2) fun ω => by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left n2 hw.le).trans (hpR ω)
    refine (a1.bind fun S₁ g1 g2 => (a2.mono g1 subset_rfl le_rfl le_rfl).bind fun S₂ g3 g4 =>
      BComputes.op (.sub (g3 (sub_single.mp g2)) (sub_single.mp g4)) fun ω => ?_).le (by norm_num)
    rw [← congrFun e ω, hwn]; exact hpR ω
  -- the value at the node
  have hr : ‖((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hI : ‖Complex.I ^ j‖ = 1 := by rw [norm_zpow, Complex.norm_I, _root_.one_zpow]
  have hIr : ‖Complex.I ^ j * ((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ) ^ (j.natAbs ^ 2)‖ ≤ 1 := by
    rw [norm_mul, hI, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hr
  have c2 : BComputes R μ S {fun _ => ((Γ₀ / Real.pi * Real.exp (gaussAlpha ε ^ 2) : ℝ) : ℂ) *
      (Complex.I ^ j * ((Real.exp (-gaussH ε ^ 2) : ℝ) : ℂ) ^ (j.natAbs ^ 2))}
      (gaussM0 ε ^ 2 + 4) := by
    refine ((bmem0 s3).mul ((bcost_gauss (I_zpow_mem j) (by rw [hI]; exact h1R)).mul
      (bcost_pow s4 h1R (fun _ => hr) (j.natAbs ^ 2)) fun _ => hIr.trans h1R) fun ω => ?_).le ?_
    · rw [norm_mul]
      calc _ ≤ R * 1 := mul_le_mul (hg ω) hIr (norm_nonneg _) (by linarith)
        _ = R := mul_one R
    · have : j.natAbs ^ 2 ≤ gaussM0 ε ^ 2 := Nat.pow_le_pow_left hj 2
      omega
  have c3 : BComputes R μ S {fun _ => (1 / 2 : ℂ)} 1 := by
    have := bcost_rat (S := S) (R := R) (μ := μ) (1 / 2) (by norm_num; linarith)
    simpa using this
  have c4 : BComputes R μ S {fun _ => (0 : ℂ)} 1 := bcost_zero (by linarith)
  refine (c1.union (c2.union (c3.union (c4.union (bmem0 s1))))).mono subset_rfl ?_ (by omega) le_rfl
  rintro f (rfl | rfl | rfl | rfl | ⟨α, α', rfl⟩)
  · exact .inl rfl
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inr (.inr (.inl (by rw [Set.mem_singleton_iff]; funext _; exact gu_zero _)))
  · exact .inr (.inr (.inl (by rw [Set.mem_singleton_iff]; funext _; exact gu_zero _)))
  · by_cases h : α = α'
    · subst h
      refine .inr (.inl ?_)
      rw [Set.mem_singleton_iff]; funext _
      show gaussΓ m Γ₀ w ((w : ℂ) * gaussNode ε j) α α = _
      rw [gaussΓ_node hε hε1 m Γ₀ hw, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · refine .inr (.inr (.inr (.inl ?_)))
      rw [Set.mem_singleton_iff]; funext _
      show gaussΓ m Γ₀ w ((w : ℂ) * gaussNode ε j) α α' = _
      rw [gaussΓ, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]

omit hε hε1 in
/-- A bound for the inputs of the constant steps bounds the samples of the drives. -/
lemma driveSamples_le {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {β : ℝ}
    {h₀ : Ω → IOp m} {l : List (Ω → FLeg m P)} {N : ℕ} (hN : N ≠ 0) (h1R : 1 ≤ R)
    (h : ∀ x ∈ inputs Γ q β h₀ (l.flatMap (famRefine N)), ∀ ω, ‖x ω‖ ≤ R) :
    ∀ x ∈ driveSamples l N, ∀ ω, ‖x ω‖ ≤ R := by
  have hmem : ∀ (g : Ω → FLeg m P) (k n : ℕ), k < n → famStep g N k ∈ famSteps g N n := by
    intro g k n hk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_self
  have hstep : ∀ g ∈ l, ∀ k < N, ∀ x ∈ stepIn (famStep g N k), ∀ ω, ‖x ω‖ ≤ R :=
    fun g hg k hk x hx => h x (.inr (.inr (.inr ⟨_, List.mem_flatMap.mpr
      ⟨g, hg, List.mem_cons_of_mem _ (hmem g k N hk)⟩, hx⟩)))
  rintro x ((rfl | hx) | ⟨g, hg, rfl | hx | ⟨k, hk, hx | ⟨α, rfl⟩⟩⟩) ω
  · simpa using zero_le_one.trans h1R
  · rw [Set.mem_singleton_iff.mp hx]; simpa using h1R
  · exact hstep g hg 0 (Nat.pos_of_ne_zero hN) _ (.inl rfl) ω
  · exact h x (.inr (.inr (.inr ⟨famLast g, List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩,
      .inr (.inr (.inl hx))⟩))) ω
  · exact hstep g hg k hk x (.inr (.inl hx)) ω
  · exact hstep g hg k hk _ (.inr (.inr (.inr ⟨α, rfl⟩))) ω

end ImpurityComplexity.GaussianBath
