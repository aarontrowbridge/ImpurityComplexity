import ImpurityComplexity.JiangCostFinalModel
import ImpurityComplexity.JiangCostFinalCount

/-!
# Theorem 5: the statics algorithm end to end, with its operation count

`cost_theorem_five_final`: for `m` orbitals there is a constant `C` such that `C_AB(t)` is computed
to error `δ` with probability at least `1 - η` in at most
`((L + 2) (2 + X) (2 + log (1/η))) ^ C (16 κ / δ) ^ (C κ)` arithmetic operations and square roots,
for all instances with `L` bath modes, `β Λ ≤ X` and `κ(t) ≤ κ`. `cost_theorem_five_short`: for
`t ≤ β'` and `Λ t ≤ s` the count is polynomial in `L`, `X`, `1/δ` and `log (1/η)`.

Branching is resolved by the combinatorial type, as in the rest of the project: there is one
straight-line program for each type `IType` of an instance (energy bands, pivots of Gram–Schmidt,
vanishing dark couplings) and each `Shape` of a sample (the orders and insertion indices of the
configurations), and it serves all instances and samples of that type (`Point`). The programs start
from the entries of the model, `β`, the weights of the continuation and the sampled jump times
(`progIn`). Nothing is assumed to be computable. Drawing the samples is not counted.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange Arith CTQMC
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The sampled configurations of a dark form with `a` bright modes: for each monomial and each
    repetition a sequence of configurations. -/
abbrev Smp (m L a : ℕ) := cfgSpace ((Fin m ⊕ Fin L) × Fin 2) (a * 2)

/-- **The combinatorial type of an instance**: the type of its dark form (bands of the bath levels,
    generating vectors of the Krylov basis, vanishing dark couplings), and the pivots of the Krylov
    vectors `h^j V_α`, `j < N`, with positions for them. It contains no real numbers. -/
structure IType (m L N : ℕ) where
  τ : DType m L
  M : ℕ
  P : Fin M → Fin m × Fin N
  ι : Fin M ↪ Fin L

/-- The type fits the instance. -/
structure IType.Fits {L N : ℕ} (c : IType m L N) (I : Inst m L) : Prop where
  dark : c.τ.Fits I.D (freq L I.β)
  piv : I.D.Pivots c.P

/-- The indices of the sampled configurations: `sh S j` lists the insertions of the configuration
    `j` for the monomial `S`. -/
abbrev Shape (m L a : ℕ) := Finset ((Fin m ⊕ Fin L) × Fin 2) → ℕ → List (Fin (a * 2))

/-- The shape of a sample. -/
def shapeOf {L a : ℕ} (x : Smp m L a) : Shape m L a := fun S j => List.ofFn (x (S, 0) j).2.1

/-- **The points of one combinatorial type**: an instance `I` of the size class `θ` that fits `c`,
    and a sample `x` in its good event with the indices `sh`. One program serves all of them. -/
structure Point (θ : Par) (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a) where
  I : Inst m θ.L
  x : Smp m θ.L c.τ.a
  fits : c.Fits I
  within : I.Within θ
  shape : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m, shapeOf x S j = sh S j
  good : I.Good fits.piv c.ι (DType.form fits.dark) x

section Point

variable {θ : Par} (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a)

/-- **The inputs of the program**: the levels `ε_p`, the hybridizations `V_αp`, the entries of
    `Himp`, `A` and `B`, the inverse temperature, the weights of the continuation, and the jump
    times of the `Ms` configurations of each monomial. -/
noncomputable def progIn : Set (Point θ c sh → ℂ) :=
  modelIn (fun p => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ∪ {fun p => (p.I.β : ℂ)} ∪
    weightIn θ.N (fun k p => p.I.w θ.N k) ∪
      {z | ∃ S ∈ (frameSet (m := m) c.ι).powerset, ∃ j < θ.Ms m, ∃ l < (sh S j).length,
        z = fun p => (cfgTime (p.x (S, 0) j) l : ℂ)}

variable {c sh}

/-- The Monte Carlo estimate of the monomial `S` at a point. -/
noncomputable def Point.runVal (p : Point θ c sh)
    (S : Finset ((Fin m ⊕ Fin θ.L) × Fin 2)) : ℂ :=
  (DType.form p.fits.dark).monoEst (Par.freq_pos p.I.β_pos) p.I.E_nonneg p.I.energy p.I.herm
    p.I.even (p.I.D.majU (p.I.D.rot c.P c.ι p.fits.piv.indep)) θ.τ (θ.Tc m) p.I.β (θ.Ms m) S 0 p.x

end Point

/-- Every instance has a type. -/
theorem exists_itype {L : ℕ} (N : ℕ) (I : Inst m L) : ∃ c : IType m L N, c.Fits I := by
  obtain ⟨τ, hτ⟩ := exists_dtype I.D (freq L I.β)
  obtain ⟨M, P, hP⟩ := I.D.exists_pivots N
  obtain ⟨ι⟩ := hP.exists_emb
  exact ⟨⟨τ, M, P, ι⟩, hτ, hP⟩

/-- For short times `t ≤ β'` the exponent is bounded by the time alone: `κ(t) ≤ 1 + 6 (Λ t)²`. -/
theorem Inst.κ_le_of_short {L : ℕ} (I : Inst m L) (ht : |I.t| ≤ I.b) :
    I.κ ≤ 1 + 6 * (I.Λ * I.t) ^ 2 :=
  kappa_le I.β_pos.le I.Λ_pos rfl rfl ht

/-- The number of monomials and the operation count of everything except the runs are polynomial in
    `Q`. -/
lemma poly_rest (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (M : ℕ), M ≤ m * θ.N →
    (4 : ℝ) ^ (m + M) ≤ θ.Q ^ C ∧ (restCost m M θ.L θ.N : ℝ) ≤ θ.Q ^ C := by
  obtain ⟨C, hC⟩ := (Par.poly_const (c := 200) (by norm_num)).mul Par.two_le_Q
    (Par.poly_pow ((Par.poly_L.add Par.two_le_Q Par.poly_N).add Par.two_le_Q (Par.poly_pow4 m)) 4)
  refine ⟨C, fun θ M hM => ?_⟩
  set T : ℕ := θ.L + 2 + (θ.N + 1) + 4 ^ (m * (θ.N + 1)) with hT
  have hn : m + M ≤ m * (θ.N + 1) := by
    have : m * (θ.N + 1) = m * θ.N + m := by ring
    omega
  have h4 : 4 ^ (m + M) ≤ 4 ^ (m * (θ.N + 1)) := Nat.pow_le_pow_right (by norm_num) hn
  have h5 : m * (θ.N + 1) < 4 ^ (m * (θ.N + 1)) := Nat.lt_pow_self (by norm_num)
  have h6 : (200 * T ^ 4 : ℕ) ≤ θ.Q ^ C := by
    have h := (hC θ).2
    simp only [hT]; push_cast; exact h
  have h7 : T ≤ 200 * T ^ 4 := by
    have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
    omega
  refine ⟨le_trans ?_ h6, le_trans ?_ h6⟩
  · exact_mod_cast (show 4 ^ (m + M) ≤ T by omega).trans h7
  · exact_mod_cast restCost_le (T := T) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Powers of `Q` in the form of Theorem 5. -/
lemma Q_pow (θ : Par) (C : ℕ) : θ.Q ^ C =
    ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C * (16 * θ.κ / θ.δ) ^ (C * θ.κ) := by
  have h : 0 ≤ 16 * θ.κ / θ.δ := by linarith [θ.sixteen_le]
  rw [Par.Q, mul_pow, mul_comm (C : ℝ), rpow_mul h, rpow_natCast]

/-- The total count from the counts of the runs and of the rest. -/
lemma count_le (θ : Par) {C₁ C₂ n r : ℕ} (hQ : 2 ≤ θ.Q) (b1 : (4 : ℝ) ^ n ≤ θ.Q ^ C₂)
    (b2 : (r : ℝ) ≤ θ.Q ^ C₂) :
    ((4 ^ n * ⌊θ.Q ^ C₁⌋₊ + r : ℕ) : ℝ) ≤ θ.Q ^ (C₁ + C₂ + 1) := by
  have hf := Nat.floor_le (show 0 ≤ θ.Q ^ C₁ by positivity)
  push_cast
  have e1 : (4 : ℝ) ^ n * ⌊θ.Q ^ C₁⌋₊ ≤ θ.Q ^ C₂ * θ.Q ^ C₁ := by gcongr
  have e2 : θ.Q ^ C₂ ≤ θ.Q ^ C₂ * θ.Q ^ C₁ :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have e3 : θ.Q ^ (C₁ + C₂ + 1) = θ.Q ^ C₂ * θ.Q ^ C₁ * θ.Q := by ring
  rw [e3]
  nlinarith [show 0 ≤ θ.Q ^ C₂ * θ.Q ^ C₁ by positivity]

/-- The program for the points of a type, from the programs for its runs. -/
lemma cost_of_runs {θ : Par} (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a) {k : ℕ}
    (z : Finset ((Fin m ⊕ Fin θ.L) × Fin 2) → Point θ c sh → ℂ)
    (h3 : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ComputesRt (progIn c sh) {z S} k) :
    ComputesRt (progIn c sh)
      {fun p => corrEst p.I.D p.I.A p.I.B c.P p.fits.piv c.ι (p.I.w θ.N) fun S => z S p}
      (4 ^ (m + c.M) * k + restCost m c.M θ.L θ.N) := by
  have a1 : modelIn (fun p : Point θ c sh => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ⊆
      progIn c sh :=
    fun f hf => Or.inl (Or.inl (Or.inl hf))
  have a2 : weightIn θ.N (fun k (p : Point θ c sh) => p.I.w θ.N k) ⊆ progIn c sh :=
    fun f hf => Or.inl (Or.inr hf)
  have a3 : ∀ p : Point θ c sh, p.I.D.Pivots c.P := fun p => p.fits.piv
  have a4 : ∀ p : Point θ c sh, parity (Fin m) * p.I.D.Himp = p.I.D.Himp * parity (Fin m) :=
    fun p => p.I.even
  exact cost_from_runs _ _ _ c.P c.ι a4 a3 _ z a1 a2 h3

/-- **Operation count of the runs.** For the points of one type, one program computes the Monte
    Carlo estimate of the monomial `S` to accuracy `ε` in at most `Q ^ C` steps, with `C` depending
    on `m` only. -/
theorem run_cost (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a),
    ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∃ (z : Point θ c sh → ℂ) (k : ℕ),
      ComputesRt (progIn c sh) {z} k ∧ (k : ℝ) ≤ θ.Q ^ C ∧ ∀ p, ‖z p - p.runVal S‖ ≤ θ.ε m := by
  obtain ⟨C, hC⟩ := poly_famCost m
  refine ⟨C, fun θ c sh S hS => ?_⟩
  have hQ := θ.two_le_Q
  rcases isEmpty_or_nonempty (Point θ c sh) with _ | ⟨⟨p₀⟩⟩
  · exact ⟨fun p => (p.I.β : ℂ), 0, .of_subset (Set.singleton_subset_iff.mpr
      (Or.inl (Or.inl (Or.inr rfl)))) 0, by push_cast; positivity, fun p => isEmptyElim p⟩
  have hf : ∀ p : Point θ c sh, 0 < freq θ.L p.I.β := fun p => Par.freq_pos p.I.β_pos
  have hd : Fintype.card (c.τ.Cut θ.τ (θ.Tc m)) ≤ θ.d m :=
    Par.card_cut_le p₀.I.β_pos (DType.form p₀.fits.dark) p₀.I.E_nonneg p₀.I.energy p₀.I.herm
      p₀.I.even p₀.within.mul_E_le
  have hl := θ.log_L_pos
  obtain ⟨z, k, h1, h2, h3⟩ := cost_monoEst (fun p : Point θ c sh => p.I.D) (fun p => p.I.A)
    (fun p => p.I.B) (fun p => freq θ.L p.I.β) c.τ (fun p => p.fits.dark) hf
    (fun p => p.I.E_nonneg) (fun p => p.I.energy) (fun p => p.I.herm) (fun p => p.I.even) c.P c.ι
    (fun p => p.fits.piv.indep) (fun p => p.I.β) θ.τ (θ.Tc m) (fun p => p.I.β_pos) hS 0
    (fun p => p.x) (θ.Ms m) (sh S) (d := θ.d m) (K := θ.K m) (X := 3 * θ.X)
    (Y := 9 * log (θ.L + 2)) (g := θ.g m) (ε := θ.ε m) (by linarith [θ.X_nonneg]) (by positivity)
    (θ.g_pos m) (θ.g_le m) (θ.ε_pos m) (θ.ε_le m) (fun p => p.within.scales_le)
    (fun p => (Par.mul_freq p.I.β_pos).le) hd (fun j hj p => p.shape S hS j hj)
    (fun j hj => by
      rw [← p₀.shape S hS j hj, shapeOf, List.length_ofFn]
      exact ((p₀.good S hS).1 j).1)
    (fun j _ p => ((p.good S hS).1 j).2) (fun p => Par.g_le_gap p.I.β_pos (DType.form p.fits.dark))
    (fun p => (p.good S hS).2.1)
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.piv.indep.injective.of_comp)
    simpa using h
  refine ⟨z, k, h1.mono ?_ subset_rfl le_rfl, h2.trans (hC θ c.M S.card hM
    ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans
      (Inst.card_frame_le p₀.fits.piv c.ι))), h3⟩
  rintro f ((hf | hf) | ⟨j, hj, l, hl, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl hf))
  · exact Or.inl (Or.inl (Or.inr hf))
  · exact Or.inr ⟨S, hS, j, hj, l, hl, rfl⟩

/-- **One program for all points of a type**: it computes `C_AB(t)` to error `δ` at every instance
    and every good sample of the type, in at most `Q ^ C` steps. -/
theorem exists_program (m : ℕ) : ∃ C : ℕ, ∀ θ : Par,
    ∀ (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a),
      ∃ (est : Point θ c sh → ℂ) (k : ℕ), ComputesRt (progIn c sh) {est} k ∧
        (k : ℝ) ≤ θ.Q ^ C ∧ ∀ p, ‖est p - p.I.corr‖ ≤ θ.δ := by
  obtain ⟨C₁, h₁⟩ := run_cost m
  obtain ⟨C₂, h₂⟩ := poly_rest m
  refine ⟨C₁ + C₂ + 1, fun θ c sh => ?_⟩
  have hQ := θ.two_le_Q
  rcases isEmpty_or_nonempty (Point θ c sh) with _ | ⟨⟨p₀⟩⟩
  · exact ⟨fun p => (p.I.β : ℂ), 0, .of_subset (Set.singleton_subset_iff.mpr
      (Or.inl (Or.inl (Or.inr rfl)))) 0, by push_cast; positivity, fun p => isEmptyElim p⟩
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.piv.indep.injective.of_comp)
    simpa using h
  have hrun : ∀ S, ∃ z : Point θ c sh → ℂ, S ∈ (frameSet (m := m) c.ι).powerset →
      ComputesRt (progIn c sh) {z} ⌊θ.Q ^ C₁⌋₊ ∧ ∀ p, ‖z p - p.runVal S‖ ≤ θ.ε m := fun S => by
    by_cases hS : S ∈ (frameSet (m := m) c.ι).powerset
    · obtain ⟨z, k, h1, h2, h3⟩ := h₁ θ c sh S hS
      exact ⟨z, fun _ => ⟨h1.le (Nat.le_floor h2), h3⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose z hz using hrun
  refine ⟨_, _, cost_of_runs c sh z fun S hS => (hz S hS).1,
    count_le θ hQ (h₂ θ c.M hM).1 (h₂ θ c.M hM).2, fun p => ?_⟩
  exact p.within.corr_of_good p.fits.piv c.ι (DType.form p.fits.dark) p.good
    fun S hS => (hz S hS).2 p

/-- **Theorem 5, end to end.** Fix the number `m` of orbitals. There is a constant `C` such that for
    all bounds `θ = (L, X, κ, δ, η)` the following programs `prog c sh`, one for each combinatorial
    type, exist.

    * *Count.* `prog c sh` computes its value from the entries of the model, `β`, the weights of the
      continuation and the sampled jump times in at most
      `((L + 2) (2 + X) (2 + log (1/η))) ^ C (16 κ / δ) ^ (C κ)` arithmetic operations and square
      roots.
    * *Correctness.* Every instance with `L` bath modes, `β Λ ≤ X` and `κ(t) ≤ κ` has a type `c`,
      and for each of its types, with probability at least `1 - η` over configurations `x` drawn
      from the product law `cfgLaw`, the program of the type `(c, shapeOf x)` returns `C_AB(t)` to
      error `δ` at `(I, x)`. One run of `Ms` configurations per monomial is used; no medians. -/
theorem cost_theorem_five_final (m : ℕ) : ∃ C : ℕ, ∀ θ : Par,
    ∃ prog : ∀ (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a), Point θ c sh → ℂ,
      (∀ c sh, ∃ k : ℕ, ComputesRt (progIn c sh) {prog c sh} k ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ)) ∧
      ∀ I : Inst m θ.L, I.Within θ → (∃ c : IType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : IType m θ.L θ.N) (hc : c.Fits I), 1 - θ.η ≤
          (cfgLaw ((Fin m ⊕ Fin θ.L) × Fin 2) I.β (DType.form hc.dark).vw (θ.K m)).real
            {x : Smp m θ.L c.τ.a | ∃ p : Point θ c (shapeOf x),
              p.I = I ∧ p.x = x ∧ ‖prog c (shapeOf x) p - I.corr‖ ≤ θ.δ} := by
  obtain ⟨C, hC⟩ := exists_program m
  refine ⟨C, fun θ => ?_⟩
  choose prog k h1 h2 h3 using hC θ
  refine ⟨prog, fun c sh => ⟨k c sh, h1 c sh, by rw [← Q_pow]; exact h2 c sh⟩, fun I hI =>
    ⟨exists_itype θ.N I, fun c hc => ?_⟩⟩
  have : Fact (0 < I.β) := ⟨I.β_pos⟩
  refine (hI.good_prob hc.piv c.ι (DType.form hc.dark)).trans (MeasureTheory.measureReal_mono
    fun x hx => ⟨⟨I, x, hc, hI, fun _ _ _ _ => rfl, hx⟩, rfl, rfl, h3 c _ _⟩)

/-- For a fixed bound `κ = 1 + 6 s²` the count is polynomial in `1/δ` as well. -/
lemma poly_short (C : ℕ) (s : ℝ) : ∃ C' : ℕ, ∀ θ : Par, θ.κ = 1 + 6 * s ^ 2 →
    ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C * (16 * θ.κ / θ.δ) ^ (C * θ.κ) ≤
      ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) / θ.δ) ^ C' := by
  set κ := 1 + 6 * s ^ 2 with hκ
  set a := ⌈16 * κ⌉₊
  set e := ⌈C * κ⌉₊
  refine ⟨C + (a + 1) * e, fun θ h => ?_⟩
  rw [h]
  have hδ := θ.δ_pos
  have hκ1 : 1 ≤ κ := by rw [hκ]; nlinarith [sq_nonneg s]
  set R := (θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))
  have hR : 2 ≤ R := by
    have h1 : (2 : ℝ) ≤ θ.L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) θ.L]
    have h2 : 1 ≤ 2 + θ.X := by linarith [θ.X_nonneg]
    have h3 : 1 ≤ 2 + log (1 / θ.η) := by linarith [θ.log_η_nonneg]
    calc (2 : ℝ) = 2 * 1 * 1 := by norm_num
      _ ≤ (θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) := by gcongr
  have hRδ : R ≤ R / θ.δ := by rw [le_div_iff₀ hδ]; nlinarith [θ.δ_le]
  have hδR : 1 / θ.δ ≤ R / θ.δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  have h16 : 16 * κ ≤ (R / θ.δ) ^ a := by
    calc 16 * κ ≤ a := Nat.le_ceil _
      _ ≤ 2 ^ a := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ (R / θ.δ) ^ a := pow_le_pow_left₀ (by norm_num) (hR.trans hRδ) _
  have hb : 16 * κ / θ.δ ≤ (R / θ.δ) ^ (a + 1) := by
    rw [div_eq_mul_one_div, pow_succ]
    exact mul_le_mul h16 hδR (by positivity) (by positivity)
  have h1b : 1 ≤ 16 * κ / θ.δ := by rw [le_div_iff₀ hδ]; linarith [θ.δ_le]
  have hp : (16 * κ / θ.δ) ^ (C * κ) ≤ (R / θ.δ) ^ ((a + 1) * e) := by
    calc (16 * κ / θ.δ) ^ (C * κ) ≤ (16 * κ / θ.δ) ^ (e : ℝ) :=
          rpow_le_rpow_of_exponent_le h1b (Nat.le_ceil _)
      _ = (16 * κ / θ.δ) ^ e := rpow_natCast _ _
      _ ≤ ((R / θ.δ) ^ (a + 1)) ^ e := pow_le_pow_left₀ (by linarith) hb _
      _ = _ := (pow_mul _ _ _).symm
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) hRδ _) hp (by positivity) (by positivity)

/-- **Theorem 5 for short times.** For `t ≤ β'` and `Λ |t| ≤ s` with a fixed `s`, the correlator is
    computed to error `δ` with probability at least `1 - η` in at most
    `((L + 2) (2 + X) (2 + log (1/η)) / δ) ^ C` operations, at every temperature with `β Λ ≤ X`; `C`
    depends on `m` and `s` only. -/
theorem cost_theorem_five_short (m : ℕ) (s : ℝ) : ∃ C : ℕ, ∀ θ : Par, θ.κ = 1 + 6 * s ^ 2 →
    ∃ prog : ∀ (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a), Point θ c sh → ℂ,
      (∀ c sh, ∃ k : ℕ, ComputesRt (progIn c sh) {prog c sh} k ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) / θ.δ) ^ C) ∧
      ∀ I : Inst m θ.L, I.β * I.Λ ≤ θ.X → |I.t| ≤ I.b → I.Λ * |I.t| ≤ s →
        (∃ c : IType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : IType m θ.L θ.N) (hc : c.Fits I), 1 - θ.η ≤
          (cfgLaw ((Fin m ⊕ Fin θ.L) × Fin 2) I.β (DType.form hc.dark).vw (θ.K m)).real
            {x : Smp m θ.L c.τ.a | ∃ p : Point θ c (shapeOf x),
              p.I = I ∧ p.x = x ∧ ‖prog c (shapeOf x) p - I.corr‖ ≤ θ.δ} := by
  obtain ⟨C, hC⟩ := cost_theorem_five_final m
  obtain ⟨C', hC'⟩ := poly_short C s
  refine ⟨C', fun θ hθ => ?_⟩
  obtain ⟨prog, h1, h2⟩ := hC θ
  refine ⟨prog, fun c sh => ?_, fun I hX ht hs => h2 I ⟨hX, ?_⟩⟩
  · obtain ⟨k, hk, hk'⟩ := h1 c sh
    exact ⟨k, hk, hk'.trans (hC' θ hθ)⟩
  · refine (I.κ_le_of_short ht).trans ?_
    have h0 : 0 ≤ I.Λ * |I.t| := mul_nonneg I.Λ_pos.le (abs_nonneg _)
    have h3 : (I.Λ * I.t) ^ 2 = (I.Λ * |I.t|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hθ, h3]
    have := pow_le_pow_left₀ h0 hs 2
    linarith

end ImpurityComplexity.Jiang
