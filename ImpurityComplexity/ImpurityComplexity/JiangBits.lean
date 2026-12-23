import ImpurityComplexity.JiangBitsModel

/-!
# Bit complexity of Theorem 5

`bits_theorem_five`: for models with `B` bits (`Inst.Bits`), the programs of Theorem 5 can be run in
fixed-point arithmetic with `b ≤ (B + 1) P` bits after the point, where the number of steps is at
most `P = ((L + 2) (2 + X) (2 + log (1/η))) ^ C (16 κ / δ) ^ (C κ)`: every run that rounds each
input and the result of each step to `2^{-b}`, by any rule, stays within `δ` of the exact run, so
within `2 δ` of `C_AB(t)`. The number of bits is linear in the number `B` of input bits and
polynomial in the operation count.

The programs use arithmetic operations and square roots, one program for each combinatorial type of
an instance and each shape of a sample, as in `cost_theorem_five_final`. Their inputs are the
entries of the model, `β`, the weights of the continuation and the jump times. The type of the
instance, that is the pivots, the energy bands and the vanishing couplings, is given exactly.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange Arith CTQMC Folds Par BD
open scoped Matrix.Norms.L2Operator

/-! ## The size -/

namespace Par

variable (θ : Par) (m : ℕ)

/-- An upper bound of the logarithm that enters the numbers of Taylor terms. -/
noncomputable def ell : ℝ := 84 * ((4 : ℝ) ^ (2 * (m * (θ.N + 1))) + 1) ^ 2 *
    (1 / θ.g m) ^ 2 * (1 / θ.ε m)

/-- The scale `β ‖H_b‖` of the bright Hamiltonian. -/
noncomputable def sH : ℝ := ((θ.L : ℝ) ^ 2 + θ.L + 1) * (3 * θ.X) + 2 * m * (9 * log (θ.L + 2))

/-- The largest degree of a monomial. -/
noncomputable def sdeg : ℝ := 2 * (m * ((θ.N : ℝ) + 1))

/-- A bound of all sizes of the program. -/
noncomputable def W : ℝ :=
  2 + (θ.L + 1) + (θ.sdeg m + m + θ.L) + (θ.N + 1) +
    ((4 : ℝ) ^ m + 2 * m * θ.L + 4 * θ.L * θ.L + 1) + (4 : ℝ) ^ (2 * (m * (θ.N + 1))) + θ.d m +
    θ.Ms m + (θ.L + θ.K m + θ.sdeg m) + (θ.sH m + 2) +
    (2 * (θ.K m + 3 * θ.sH m + 1 + θ.ell m) + 2) +
    (2 * (12 * ((θ.L : ℝ) + θ.K m + θ.sdeg m + 1) ^ 2 * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 2) +
      θ.ell m) + 2) +
    (2 * (((θ.L : ℝ) + 1) ^ 2 + (θ.L + 2) * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 1) + θ.ell m) + 2) +
    1 / θ.g m + 1 / θ.δ

/-- The size `Z` of the program. -/
noncomputable def Z : ℕ := ⌈θ.W m⌉₊

/-- Closure of `PolyLe Q` under sums, products and powers. -/
local macro "poly" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact poly_const (by positivity)
  | with_reducible apply PolyLe.add two_le_Q
  | with_reducible apply PolyLe.mul two_le_Q
  | with_reducible apply poly_pow)

/-- **The size is polynomial in `Q`.** -/
theorem poly_Z : PolyLe Q fun θ => (θ.Z m : ℝ) := by
  refine poly_ceil ?_
  have hL := poly_nat_L
  have hN := poly_nat_N
  have hX := poly_real_X
  have hd := poly_d m
  have hK := poly_K m
  have hM := poly_Ms m
  have h4 := poly_pow_deg m
  have hl := poly_logL
  have hg := poly_g m
  have hε := poly_ε m
  have hδ : PolyLe Q fun θ => 1 / θ.δ := poly_base.mono fun θ =>
    ⟨by have := θ.δ_pos; positivity, θ.inv_δ_le.trans θ.base_le⟩
  unfold W ell sH sdeg
  poly

/-- The bounds of the sizes by `Z`. -/
structure Sizes (Z : ℕ) : Prop where
  two : 2 ≤ Z
  L1 : θ.L + 1 ≤ Z
  deg : 2 * (m * (θ.N + 1)) + (m + θ.L) ≤ Z
  N1 : θ.N + 1 ≤ Z
  lin : linN m θ.L ≤ Z
  pow : 4 ^ (2 * (m * (θ.N + 1))) ≤ Z
  d : θ.d m ≤ Z
  Ms : θ.Ms m ≤ Z
  K : θ.L + θ.K m + 2 * (m * (θ.N + 1)) ≤ Z
  sH : θ.sH m + 2 ≤ Z
  ch : 2 * (θ.K m + 3 * θ.sH m + 1 + θ.ell m) + 2 ≤ Z
  wo : 2 * (12 * ((θ.L : ℝ) + θ.K m + θ.sdeg m + 1) ^ 2 * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 2) +
      θ.ell m) + 2 ≤ Z
  gt : 2 * (((θ.L : ℝ) + 1) ^ 2 + (θ.L + 2) * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 1) + θ.ell m) + 2 ≤ Z
  g : 1 / θ.g m ≤ Z
  δ : 1 / θ.δ ≤ Z

theorem sizes : θ.Sizes m (θ.Z m) := by
  have hW : θ.W m ≤ θ.Z m := Nat.le_ceil _
  have a1 : (0 : ℝ) ≤ θ.L := Nat.cast_nonneg _
  have a2 : 0 ≤ θ.sdeg m := by unfold sdeg; positivity
  have a3 : (0 : ℝ) ≤ θ.N := Nat.cast_nonneg _
  have a4 : 0 ≤ (4 : ℝ) ^ m + 2 * m * θ.L + 4 * θ.L * θ.L + 1 := by positivity
  have a5 : 0 ≤ (4 : ℝ) ^ (2 * (m * (θ.N + 1))) := by positivity
  have a6 : (0 : ℝ) ≤ θ.d m := Nat.cast_nonneg _
  have a7 : (0 : ℝ) ≤ θ.Ms m := Nat.cast_nonneg _
  have a8 : (0 : ℝ) ≤ θ.K m := Nat.cast_nonneg _
  have x0 := θ.X_nonneg
  have g0 := θ.g_pos m
  have e0 := θ.ε_pos m
  have d0 := θ.δ_pos
  have a9 : 0 ≤ θ.sH m := by unfold sH; have := θ.log_L_pos; positivity
  have a10 : 0 ≤ θ.ell m := by unfold ell; positivity
  have a11 : 0 ≤ 12 * ((θ.L : ℝ) + θ.K m + θ.sdeg m + 1) ^ 2 * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 2) := by
    positivity
  have a12 : 0 ≤ ((θ.L : ℝ) + 1) ^ 2 + (θ.L + 2) * ((θ.L : ℝ) ^ 2 * (3 * θ.X) + 1) := by positivity
  have a13 : 0 ≤ 1 / θ.g m := by positivity
  have a14 : 0 ≤ 1 / θ.δ := by positivity
  have a15 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold W at hW
  have hs : θ.sdeg m = ((2 * (m * (θ.N + 1)) : ℕ) : ℝ) := by unfold sdeg; push_cast; ring
  constructor
  · exact_mod_cast (show ((2 : ℕ) : ℝ) ≤ θ.Z m by push_cast; linarith)
  · exact_mod_cast (show ((θ.L + 1 : ℕ) : ℝ) ≤ θ.Z m by push_cast; linarith)
  · have : ((2 * (m * (θ.N + 1)) + (m + θ.L) : ℕ) : ℝ) ≤ θ.Z m := by
      rw [Nat.cast_add, ← hs]; push_cast; linarith
    exact_mod_cast this
  · exact_mod_cast (show ((θ.N + 1 : ℕ) : ℝ) ≤ θ.Z m by push_cast; linarith)
  · exact_mod_cast (show ((linN m θ.L : ℕ) : ℝ) ≤ θ.Z m by unfold linN; push_cast; linarith)
  · exact_mod_cast (show ((4 ^ (2 * (m * (θ.N + 1))) : ℕ) : ℝ) ≤ θ.Z m by push_cast; linarith)
  · exact_mod_cast (show ((θ.d m : ℕ) : ℝ) ≤ θ.Z m by linarith)
  · exact_mod_cast (show ((θ.Ms m : ℕ) : ℝ) ≤ θ.Z m by linarith)
  · have : ((θ.L + θ.K m + 2 * (m * (θ.N + 1)) : ℕ) : ℝ) ≤ θ.Z m := by
      rw [Nat.cast_add, ← hs]; push_cast; linarith
    exact_mod_cast this
  all_goals linarith

end Par

/-! ## Points with `B` bits -/

variable {m : ℕ}

/-- **The points of one combinatorial type whose instance has `B` bits.** -/
structure BPoint (θ : Par) (B : ℕ) (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a) extends
    Point θ c sh where
  bits : I.Bits B

section Prog
variable {θ : Par} {B : ℕ} (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a)

/-- **The inputs of the program**, as `progIn`: the levels, the hybridizations, the entries of
    `Himp`, `A` and `B`, the inverse temperature, the weights of the continuation, and the jump
    times. -/
noncomputable def bitIn : Set (BPoint θ B c sh → ℂ) :=
  modelIn (fun p => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ∪ {fun p => (p.I.β : ℂ)} ∪
    weightIn θ.N (fun k p => p.I.w θ.N k) ∪
      {z | ∃ S ∈ (frameSet (m := m) c.ι).powerset, ∃ j < θ.Ms m, ∃ l < (sh S j).length,
        z = fun p => (cfgTime (p.x (S, 0) j) l : ℂ)}

/-- The lower bound of divisors and arguments of roots. -/
noncomputable def lowμ (B Z : ℕ) : ℝ := ((2 : ℝ) ^ Inst.Bits.lowE B Z)⁻¹

lemma lowμ_pos (B Z : ℕ) : 0 < lowμ B Z := by unfold lowμ; positivity

lemma lowμ_le {B Z e : ℕ} (h : e ≤ Inst.Bits.lowE B Z) : lowμ B Z ≤ ((2 : ℝ) ^ e)⁻¹ :=
  inv_anti₀ (by positivity) (Inst.Bits.pow2_le h)

variable {c sh}

lemma lowE_ge {B Z : ℕ} (hZ : 2 ≤ Z) : Z + 1 ≤ Inst.Bits.lowE B Z ∧ B ≤ Inst.Bits.lowE B Z ∧
    3 * Z + 2 ≤ Inst.Bits.lowE B Z ∧ (B + 1) * (6 * Z ^ 2) ≤ Inst.Bits.lowE B Z ∧
      B * Z + 4 * Z ≤ Inst.Bits.lowE B Z := by
  have h1 : 2 * Z ≤ Z ^ 2 := by nlinarith
  have h2 : 0 ≤ B * Z ^ 2 := Nat.zero_le _
  have h3 : B * Z ≤ B * Z ^ 2 := Nat.mul_le_mul_left B (by nlinarith)
  have h4 : B ≤ B * Z ^ 2 := Nat.le_mul_of_pos_right B (by positivity)
  unfold Inst.Bits.lowE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma log_le_ell {s : ℕ} (hs : s ≤ 2 * (m * (θ.N + 1))) :
    log (84 * (4 ^ s + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m)) ≤ θ.ell m := by
  have g0 := θ.g_pos m
  have e0 := θ.ε_pos m
  have h3 : (4 : ℝ) ^ s ≤ 4 ^ (2 * (m * (θ.N + 1))) := pow_le_pow_right₀ (by norm_num) hs
  calc log (84 * (4 ^ s + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m))
      ≤ 84 * (4 ^ s + 1) ^ 2 / (θ.g m ^ 2 * θ.ε m) :=
        (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    _ = 84 * (4 ^ s + 1) ^ 2 * (1 / θ.g m) ^ 2 * (1 / θ.ε m) := by field_simp
    _ ≤ _ := by unfold Par.ell; gcongr

lemma lowμ_run {Z : ℕ} (hs : θ.Sizes m Z) :
    lowμ B Z ≤ θ.g m / 4 * Real.exp (-θ.sH m) := by
  have g0 := θ.g_pos m
  have hZ0 : (0 : ℝ) < Z := by have := hs.two; exact_mod_cast (by omega : 0 < Z)
  refine (lowμ_le (lowE_ge (B := B) hs.two).2.2.1).trans ?_
  have h1 : ((2 : ℝ) ^ Z)⁻¹ ≤ θ.g m := by
    have h2 : (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
    refine inv_le_of_inv_le₀ g0 ?_
    rw [← one_div]; exact hs.g.trans h2
  have h2 : ((2 : ℝ) ^ (2 * Z))⁻¹ ≤ Real.exp (-θ.sH m) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    calc Real.exp (θ.sH m) ≤ Real.exp (Z * 1) := Real.exp_le_exp.mpr (by linarith [hs.sH])
      _ = Real.exp 1 ^ Z := by rw [Real.exp_natCast_mul]
      _ ≤ (2 ^ 2) ^ Z := pow_le_pow_left₀ (Real.exp_pos _).le
          (by linarith [Real.exp_one_lt_d9]) Z
      _ = 2 ^ (2 * Z) := (pow_mul _ _ _).symm
  calc ((2 : ℝ) ^ (3 * Z + 2))⁻¹ = ((2 : ℝ) ^ Z)⁻¹ / 4 * ((2 : ℝ) ^ (2 * Z))⁻¹ := by
        rw [show 3 * Z + 2 = Z + 2 + 2 * Z by ring, pow_add, pow_add]
        field_simp; norm_num
    _ ≤ _ := by gcongr

/-- **The programs of the runs**, with bounded values. -/
theorem run_size {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < lowμ B Z)] (hs : θ.Sizes m Z)
    (S : Finset ((Fin m ⊕ Fin θ.L) × Fin 2)) (hS : S ∈ (frameSet (m := m) c.ι).powerset) :
    ∃ z : BPoint θ B c sh → ℂ, SC Z (lowμ B Z) (bitIn c sh) {z} 5000 ∧
      ∀ p, ‖z p - p.toPoint.runVal S‖ ≤ θ.ε m := by
  rcases isEmpty_or_nonempty (BPoint θ B c sh) with _ | ⟨⟨p₀⟩⟩
  · exact ⟨fun p => (p.I.β : ℂ), .of_subset (Set.singleton_subset_iff.mpr
      (Or.inl (Or.inl (Or.inr rfl)))) _, fun p => isEmptyElim p⟩
  have hf : ∀ p : BPoint θ B c sh, 0 < freq θ.L p.I.β := fun p => Par.freq_pos p.I.β_pos
  have hd : Fintype.card (c.τ.Cut θ.τ (θ.Tc m)) ≤ θ.d m :=
    Par.card_cut_le p₀.I.β_pos (DType.form p₀.fits.dark) p₀.I.E_nonneg p₀.I.energy p₀.I.herm
      p₀.I.even p₀.within.mul_E_le
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.piv.indep.injective.of_comp)
    simpa using h
  have hSc : S.card ≤ 2 * (m * (θ.N + 1)) := (Finset.card_le_card (Finset.mem_powerset.mp hS)).trans
    (Inst.card_frame_le p₀.fits.piv c.ι)
  have hSd : (S.card : ℝ) ≤ θ.sdeg m := by
    have : (S.card : ℝ) ≤ ((2 * (m * (θ.N + 1)) : ℕ) : ℝ) := by exact_mod_cast hSc
    refine this.trans (le_of_eq ?_); unfold Par.sdeg; push_cast; ring
  have hell := log_le_ell (θ := θ) hSc
  have hl := θ.log_L_pos
  have hx0 := θ.X_nonneg
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
  have hmN : m * (θ.N + 1) = m * θ.N + m := by ring
  have b1 := hs.deg
  obtain ⟨z, h1, h3⟩ := sc_monoEst (Z := Z) (μ := lowμ B Z) (fun p : BPoint θ B c sh => p.I.D)
    (fun p => p.I.A)
    (fun p => p.I.B) (fun p => freq θ.L p.I.β) c.τ (fun p => p.fits.dark) hf
    (fun p => p.I.E_nonneg) (fun p => p.I.energy) (fun p => p.I.herm) (fun p => p.I.even) c.P c.ι
    (fun p => p.fits.piv.indep) (fun p => p.I.β) θ.τ (θ.Tc m) (fun p => p.I.β_pos) hS 0
    (fun p => p.x) (θ.Ms m) (sh S) (K := θ.K m) (X := 3 * θ.X)
    (Y := 9 * log (θ.L + 2)) (g := θ.g m) (ε := θ.ε m) (by linarith [θ.X_nonneg]) (by positivity)
    (θ.g_pos m) (θ.g_le m) (θ.ε_pos m) (θ.ε_le m) (fun p => p.within.scales_le)
    (fun p => (Par.mul_freq p.I.β_pos).le) (fun j hj p => p.shape S hS j hj)
    (fun j hj => by
      rw [← p₀.shape S hS j hj, shapeOf, List.length_ofFn]
      exact ((p₀.good S hS).1 j).1)
    (fun j _ p => ((p.good S hS).1 j).2) (fun p => Par.g_le_gap p.I.β_pos (DType.form p.fits.dark))
    (fun p => (p.good S hS).2.1)
    ((lowμ_le (show 1 ≤ _ by omega)).trans (by norm_num))
    (fun p => (lowμ_le l2).trans p.bits.le_β) (lowμ_run hs)
    (fun p k => (lowμ_le l4).trans (p.bits.gsw_lower hs.two hs.L1 p.fits.dark.fits k))
    (fun p j hj => p.bits.rb_lower hs.two hs.L1 p.fits.dark j hj)
    (fun p k => (lowμ_le l4).trans (p.bits.gsv_lower hs.two hs.L1 (by have := hs.N1; omega)
      (by omega) p.fits.piv.indep k))
    hs.L1 (by omega) (by omega) (by have := hs.N1; omega) hs.lin
    ((Nat.pow_le_pow_right (by norm_num) hSc).trans hs.pow) (hd.trans hs.d) hs.Ms
    (by have := hs.K; omega) hs.sH
    (by have := hs.ch; unfold Par.sH at this; linarith)
    (by
      refine le_trans ?_ hs.wo
      gcongr)
    (by have := hs.gt; linarith)
  refine ⟨z, h1.sub ?_ subset_rfl, h3⟩
  rintro f ((hf | hf) | ⟨j, hj, l, hl, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl hf))
  · exact Or.inl (Or.inl (Or.inr hf))
  · exact Or.inr ⟨S, hS, j, hj, l, hl, rfl⟩

/-- **One program of bounded size for all points of a type.** -/
theorem program_size {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < lowμ B Z)] (hs : θ.Sizes m Z)
    (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a) :
    ∃ est : BPoint θ B c sh → ℂ, SC Z (lowμ B Z) (bitIn c sh) {est} 5500 ∧
      ∀ p, ‖est p - p.I.corr‖ ≤ θ.δ := by
  rcases isEmpty_or_nonempty (BPoint θ B c sh) with _ | ⟨⟨p₀⟩⟩
  · exact ⟨fun p => (p.I.β : ℂ), .of_subset (Set.singleton_subset_iff.mpr
      (Or.inl (Or.inl (Or.inr rfl)))) _, fun p => isEmptyElim p⟩
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.piv.indep.injective.of_comp)
    simpa using h
  have hrun : ∀ S, ∃ z : BPoint θ B c sh → ℂ, S ∈ (frameSet (m := m) c.ι).powerset →
      SC Z (lowμ B Z) (bitIn c sh) {z} 5000 ∧ ∀ p, ‖z p - p.toPoint.runVal S‖ ≤ θ.ε m :=
    fun S => by
      by_cases hS : S ∈ (frameSet (m := m) c.ι).powerset
      · obtain ⟨z, h1, h3⟩ := run_size (B := B) (c := c) (sh := sh) hs S hS
        exact ⟨z, fun _ => ⟨h1, h3⟩⟩
      · exact ⟨0, fun h => absurd h hS⟩
  choose z hz using hrun
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
  have hmN : m * (θ.N + 1) = m * θ.N + m := by ring
  have b1 := hs.deg
  have b2 := hs.N1
  have b3 := hs.pow
  have hgs : ∀ (p : BPoint θ B c sh) k, ((2 : ℝ) ^ ((B + 1) * (6 * Z ^ 2)))⁻¹ ≤
      ‖p.I.D.gsv c.P k‖ ^ 2 := fun p k =>
    p.bits.gsv_lower hs.two hs.L1 (by omega) (by omega) p.fits.piv.indep k
  have h4 : 4 ^ (m + c.M) ≤ Z := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans b3
  refine ⟨_, sc_from_runs (fun p : BPoint θ B c sh => p.I.D) (fun p => p.I.A) (fun p => p.I.B)
    c.P c.ι hs.L1 (by omega) (by omega) hs.N1 ((lowμ_le (show 1 ≤ _ by omega)).trans (by norm_num))
    (fun p k => (lowμ_le l4).trans (hgs p k)) (fun p k k' => ?_)
    ((Nat.pow_le_pow_left (by norm_num) m |>.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m c.M))).trans h4) h4 (by omega)
    (fun p => p.I.even) (fun p => p.fits.piv) (fun k p => p.I.w θ.N k) z
    (fun f hf => Or.inl (Or.inl (Or.inl hf))) (fun f hf => Or.inl (Or.inr hf))
    fun S hS => (hz S hS).1, fun p => ?_⟩
  · refine (lowμ_le (e := (B + 1) * (6 * Z ^ 2) + (B + 1) * (6 * Z ^ 2)) ?_).trans ?_
    · unfold Inst.Bits.lowE; nlinarith [Nat.zero_le ((B + 1) * Z ^ 2)]
    · rw [pow_add, mul_inv]
      exact mul_le_mul (hgs p k) (hgs p k') (by positivity) (by positivity)
  · exact p.within.corr_of_good p.fits.piv c.ι (DType.form p.fits.dark) p.good
      fun S hS => (hz S hS).2 p

/-- The inputs are at most `2^{lowE}`. -/
lemma input_le {Z : ℕ} (hs : θ.Sizes m Z) :
    ∀ f ∈ bitIn (B := B) c sh, ∀ p, ‖f p‖ ≤ 2 ^ Inst.Bits.lowE B Z := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
  have hB : (2 : ℝ) ^ B ≤ 2 ^ Inst.Bits.lowE B Z := Inst.Bits.pow2_le l2
  have h1 : (1 : ℝ) ≤ 2 ^ Inst.Bits.lowE B Z := one_le_pow₀ (by norm_num)
  have hN := hs.N1
  rintro f (((((((⟨q, rfl⟩ | ⟨α, q, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) |
    rfl) | ⟨k, hk, rfl⟩) | ⟨S, hS, j, hj, l, hl, rfl⟩) p
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (p.bits.eps_le q).trans hB
  · exact (p.bits.hyb_le α q).trans hB
  · exact (p.bits.imp_le x y).trans hB
  · exact (norm_apply_le_l2_opNorm p.I.A x y).trans (p.I.norm_A.trans h1)
  · exact (norm_apply_le_l2_opNorm p.I.B x y).trans (p.I.norm_B.trans h1)
  · show ‖(p.I.β : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg p.I.β_pos.le]; exact p.bits.β_le.trans hB
  · refine (p.bits.weight_le hk).trans (Inst.Bits.pow2_le (le_trans ?_ l5))
    gcongr <;> omega
  · rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (p.bits.β_le.trans hB)
    have hsim := ((p.good S hS).1 j).2
    unfold cfgTime
    split_ifs with hl'
    · obtain ⟨a1, a2⟩ := desc_mem (desc_of_simplex p.I.β_pos.le hsim) _
        ((List.mem_ofFn' _ _).mpr ⟨⟨l, hl'⟩, rfl⟩)
      rwa [abs_of_nonneg a1]
    · rw [abs_zero]; exact p.I.β_pos.le

end Prog

/-- **Theorem 5 with its bit complexity.** Fix the number `m` of orbitals. There is a constant `C`
    such that for all bounds `θ = (L, X, κ, δ, η)` and every number `B` of input bits the following
    programs `prog c sh`, one for each combinatorial type, exist. Write `P = ((L + 2) (2 + X) (2 +
    log (1/η))) ^ C (16 κ / δ) ^ (C κ)`.

    * *Bits.* `prog c sh` takes at most `P` arithmetic operations and square roots from the entries
    of the model, `β`, the weights of the continuation and the sampled jump times. All its inputs
    and values have modulus at most `2^b`, `b ≤ (B + 1) P`, and every run that rounds the inputs and
    the result of each step to `2^{-b}`, by any rule, computes the value to error `δ`.
    * *Correctness.* Every instance with `L` bath modes, `β Λ ≤ X`, `κ(t) ≤ κ` and `B` bits has a
    type `c`, and for each of its types, with probability at least `1 - η` over configurations `x`
    drawn from `cfgLaw`, the exact value of the program of the type `(c, shapeOf x)` at `(I, x)` is
    within `δ` of `C_AB(t)`; so every rounded run gives `C_AB(t)` to error `2 δ`. -/
theorem bits_theorem_five (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (B : ℕ),
    ∃ prog : ∀ (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a), BPoint θ B c sh → ℂ,
      (∀ c sh, ∃ k b : ℕ, BitComputesRt (bitIn c sh) {prog c sh} k b θ.δ ∧
        (∀ f ∈ bitIn (B := B) c sh, ∀ p, ‖f p‖ ≤ 2 ^ b) ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ) ∧
        (b : ℝ) ≤ (B + 1) * (((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ))) ∧
      ∀ I : Inst m θ.L, I.Within θ → I.Bits B → (∃ c : IType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : IType m θ.L θ.N) (hc : c.Fits I), 1 - θ.η ≤
          (cfgLaw ((Fin m ⊕ Fin θ.L) × Fin 2) I.β (DType.form hc.dark).vw (θ.K m)).real
            {x : Smp m θ.L c.τ.a | ∃ p : BPoint θ B c (shapeOf x),
              p.I = I ∧ p.x = x ∧ ‖prog c (shapeOf x) p - I.corr‖ ≤ θ.δ} := by
  obtain ⟨C₀, hC₀⟩ := Par.poly_Z m
  refine ⟨C₀ * 11012, fun θ B => ?_⟩
  set Z := θ.Z m with hZdef
  have hs := θ.sizes m
  have : Fact (2 ≤ Z) := ⟨hs.two⟩
  have : Fact (0 < lowμ B Z) := ⟨lowμ_pos B Z⟩
  choose prog h1 h2 using fun (c : IType m θ.L θ.N) (sh : Shape m θ.L c.τ.a) =>
    program_size (B := B) hs c sh
  have hQ := θ.two_le_Q
  have hZQ : ∀ n ≤ 11012, (Z : ℝ) ^ n ≤ θ.Q ^ (C₀ * 11012) := fun n hn => by
    calc (Z : ℝ) ^ n ≤ (θ.Q ^ C₀) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (hC₀ θ).2 n
      _ = θ.Q ^ (C₀ * n) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hn)
  refine ⟨prog, fun c sh => ?_, fun I hI hB => ⟨exists_itype θ.N I, fun c hc => ?_⟩⟩
  · obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
    set E := Inst.Bits.lowE B Z with hE
    have l1' : Z + 1 ≤ E := l1
    have hZE : (Z : ℝ) ≤ 2 ^ E := by
      calc (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ 2 ^ E := Inst.Bits.pow2_le (a := Z) (b := E) ((Nat.le_succ Z).trans l1')
    obtain ⟨b, b1, b2, b3⟩ := (h1 c sh).bits (X := (2 : ℝ) ^ E) (ε := θ.δ) (lowμ_pos B Z)
      ((lowμ_le (e := 1) ((Nat.le_add_left 1 Z).trans l1)).trans (by norm_num))
      (by simpa using Inst.Bits.pow2_le (a := 1) (b := E) ((Nat.le_add_left 1 Z).trans l1))
      (by unfold lowμ; rw [inv_inv]) (input_le hs) θ.δ_pos θ.δ_le (hs.δ.trans hZE)
    refine ⟨_, b, b1, b2, ?_, ?_⟩
    · rw [← Q_pow]; push_cast; exact hZQ 5500 (by norm_num)
    · rw [← Q_pow]
      refine b3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hZQ 11012 le_rfl) (by positivity)))
      have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hs.two
      have e1 : Real.log ((2 : ℝ) ^ E) ≤ (B + 1) * (18 * (Z : ℝ) ^ 2) := by
        rw [Real.log_pow]
        have : (E : ℝ) = (B + 1) * (18 * (Z : ℝ) ^ 2) := by
          rw [hE, Inst.Bits.lowE]; push_cast; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      have e2 : (1 : ℝ) ≤ (B + 1) * (Z : ℝ) ^ 11002 :=
        one_le_mul_of_one_le_of_one_le (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
          (one_le_pow₀ (by linarith))
      have e3 : (721 : ℝ) ≤ (Z : ℝ) ^ 10 := by
        calc (721 : ℝ) ≤ 2 ^ 10 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hZ2 10
      calc 40 * (Z : ℝ) ^ (2 * 5500) * Real.log ((2 : ℝ) ^ E) + 1
          ≤ 40 * (Z : ℝ) ^ (2 * 5500) * ((B + 1) * (18 * (Z : ℝ) ^ 2)) +
              (B + 1) * (Z : ℝ) ^ 11002 := by
            gcongr
        _ = 721 * ((B + 1) * (Z : ℝ) ^ 11002) := by
            rw [show (11002 : ℕ) = 2 * 5500 + 2 by norm_num, pow_add]; ring
        _ ≤ (Z : ℝ) ^ 10 * ((B + 1) * (Z : ℝ) ^ 11002) := by gcongr
        _ = (B + 1) * (Z : ℝ) ^ 11012 := by
            rw [show (11012 : ℕ) = 10 + 11002 by norm_num, pow_add]; ring
  · have : Fact (0 < I.β) := ⟨I.β_pos⟩
    refine (hI.good_prob hc.piv c.ι (DType.form hc.dark)).trans (MeasureTheory.measureReal_mono
      fun x hx => ⟨⟨⟨I, x, hc, hI, fun _ _ _ _ => rfl, hx⟩, hB⟩, rfl, rfl, h2 c _ _⟩)

end ImpurityComplexity.Jiang
