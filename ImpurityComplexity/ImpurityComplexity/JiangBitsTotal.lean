import ImpurityComplexity.JiangBitsTotalDraw
import ImpurityComplexity.JiangBitsTotalMargin

/-!
# Bit complexity of Theorem 5 from uniform random numbers

`bits_theorem_five_total` combines `bits_theorem_five` and `cost_theorem_five_total`: from the
entries of a model with `B` bits, three elementary values and uniform random numbers, all rounded to
`b` bits after the point, `b ≤ (B + 1) P`, one program for each combinatorial type computes
`C_AB(t)` and both sides of all comparisons of the sampling, with at most `P` operations. With
probability at least `1 - η` the exact value is within `δ` of `C_AB(t)`, and every comparison that
is read has a margin above `2 ν`, where `ν` is the accuracy of the computed sides (`Margins`). So a
rounded run takes the same decisions, reaches the same type, and returns `C_AB(t)` to error `2 δ`.

The type (`VType`) is given exactly: the pivots, the energy bands, the vanishing couplings, the
orbitals without hybridization, and which of the two candidates is `Λ`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange Arith CTQMC MeasureTheory Quench BD
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-! ## Types and points -/

/-- **The combinatorial type of an instance**, with the orbitals `α` whose hybridization `V_α`
    vanishes. -/
structure VType (m L N : ℕ) extends TType m L N where
  vz : Fin m → Bool

/-- The type fits the instance. -/
structure VType.Fits {L N : ℕ} (c : VType m L N) (I : Inst m L) : Prop where
  total : c.toTType.Fits I
  vz : ∀ α, c.vz α = true ↔ ∀ p, I.D.V α p = 0

/-- Every instance has a type. -/
theorem exists_vtype {L : ℕ} (N : ℕ) (I : Inst m L) : ∃ c : VType m L N, c.Fits I := by
  classical
  obtain ⟨c, hc⟩ := exists_ttype N I
  exact ⟨⟨c, fun α => decide (∀ p, I.D.V α p = 0)⟩, hc, fun α => by simp⟩

/-- **The points of one combinatorial type**, as `TPoint`, whose instance has `B` bits, with random
    numbers in `[0, 1]`. -/
structure TBPoint (θ : Par) (B : ℕ) (c : VType m θ.L θ.N) (o : Outcome m θ.L c.τ.a) extends
    TPoint θ c.toTType o where
  bits : I.Bits B
  vz : ∀ α, c.vz α = true ↔ ∀ p, I.D.V α p = 0
  unit : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1

section Prog

variable {θ : Par} {B : ℕ} (c : VType m θ.L θ.N) (o : Outcome m θ.L c.τ.a)

/-- The point of `bits_theorem_five` with the drawn sample. -/
noncomputable def TBPoint.toBPoint (p : TBPoint θ B c o) : BPoint θ B c.toIType o.sh :=
  ⟨p.toTPoint.toPoint, p.bits⟩

/-- **The inputs of the program**: those of `cost_theorem_five_total` (`totIn`), that is the entries
    of the model, `β`, `Λi`, `E`, the values `π`, `e^{-iπ/(Λβ')}`, `e^{-πt/β'}`, and the uniform
    random numbers. -/
noncomputable def totBitIn : Set (TBPoint θ B c o → ℂ) :=
  pull TBPoint.toTPoint (totIn c.toTType o)

/-- **The compared numbers** (`cmpIn`). -/
noncomputable def cmpBitIn : Set (TBPoint θ B c o → ℂ) :=
  pull TBPoint.toTPoint (cmpIn c.toTType o)

variable {c o}

/-! ## Bounds for the inputs -/

omit c o in
lemma κ_le_size {Z : ℕ} (hs : θ.Sizes m Z) : θ.κ ≤ Z ∧ θ.X + 1 ≤ Z := by
  have h1 := θ.one_le_κ
  have h2 := θ.sixteen_le
  have h3 : 1 ≤ log (16 * θ.κ / θ.δ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h4 : 2 * θ.κ * log (16 * θ.κ / θ.δ) ≤ θ.N := Nat.le_ceil _
  have h5 : ((θ.N + 1 : ℕ) : ℝ) ≤ Z := by exact_mod_cast hs.N1
  push_cast at h5
  refine ⟨by nlinarith, ?_⟩
  have h6 := hs.sH
  have h7 := θ.log_L_pos
  have h8 := θ.X_nonneg
  unfold Par.sH at h6
  have h9 : 0 ≤ ((θ.L : ℝ) ^ 2 + θ.L) * (3 * θ.X) := by positivity
  have h10 : 0 ≤ 2 * (m : ℝ) * (9 * log (θ.L + 2)) := by positivity
  nlinarith

omit c o in
lemma log_η_size {Z : ℕ} (hs : θ.Sizes m Z) : 1 / θ.η ≤ 2 ^ (2 * Z) := by
  have hη := θ.η_pos
  have e0 := θ.ε_pos m
  have e1 := θ.ε_le m
  have g0 := θ.g_pos m
  have g1 := θ.g_le m
  have h1 : log (1 / θ.η) ≤ Z := by
    have h2 : 128 / (θ.ε m / 2 * θ.g m) ^ 2 * log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) ≤ θ.Ms m :=
      Nat.le_ceil _
    have h3 : log (1 / θ.η) ≤ log (4 * 4 ^ (m * (θ.N + 1)) / θ.η) := by
      refine log_le_log (by positivity) ?_
      gcongr
      have : (1 : ℝ) ≤ 4 ^ (m * (θ.N + 1)) := one_le_pow₀ (by norm_num)
      linarith
    have h4 : 1 ≤ 128 / (θ.ε m / 2 * θ.g m) ^ 2 := by
      have h5 : θ.ε m / 2 * θ.g m ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity), one_mul]
      have : (θ.ε m / 2 * θ.g m) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h5
      linarith
    have h6 : (θ.Ms m : ℝ) ≤ Z := by exact_mod_cast hs.Ms
    have h7 := θ.log_η_nonneg
    nlinarith
  calc 1 / θ.η = Real.exp (log (1 / θ.η)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (Z * 1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 ^ Z := by rw [Real.exp_natCast_mul]
    _ ≤ (2 ^ 2) ^ Z := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) Z
    _ = 2 ^ (2 * Z) := (pow_mul _ _ _).symm

omit c o in
/-- `Λ` is bounded for a model with `B` bits. -/
lemma Λ_le_size {Z : ℕ} (hs : θ.Sizes m Z) {I : Inst m θ.L} (hI : I.Within θ) (hB : I.Bits B) :
    I.Λ ≤ 2 ^ (Z + B) := by
  have h0 : 0 < I.Λ := I.Λ_pos
  have h1 : (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 := (κ_le_size hs).2
  have h3 := hI.βΛ_le
  have h4 := hB.le_β
  have h5 : (0 : ℝ) < 2 ^ B := by positivity
  have h6 : ((2 : ℝ) ^ B)⁻¹ * I.Λ ≤ Z :=
    (mul_le_mul_of_nonneg_right h4 h0.le).trans (by linarith)
  rw [inv_mul_le_iff₀ h5] at h6
  rw [pow_add]; nlinarith

omit c o in
lemma lowE_big {Z : ℕ} (hZ : 2 ≤ Z) : Z + B ≤ Inst.Bits.lowE B Z ∧ Z + 3 ≤ Inst.Bits.lowE B Z ∧
    7 * Z + 4 ≤ Inst.Bits.lowE B Z ∧ 2 * B ≤ Inst.Bits.lowE B Z := by
  have h1 : 2 * Z ≤ Z ^ 2 := by nlinarith
  have h4 : B ≤ B * Z ^ 2 := Nat.le_mul_of_pos_right B (by positivity)
  unfold Inst.Bits.lowE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

omit c o in
/-- `e^{-πt/β'}` is bounded, for either sign of `t`. -/
lemma exp_le_size {Z : ℕ} (hs : θ.Sizes m Z) {I : Inst m θ.L} (hI : I.Within θ) :
    Real.exp (-(Real.pi * I.t / I.b)) ≤ 2 ^ (Z + 3) := by
  have hb := I.b_pos
  set y := Real.pi * I.t / (2 * I.b) with hy
  have hsin : 0 < Real.sin I.ϑ :=
    Real.sin_pos_of_pos_of_lt_pi I.ϑ_pos (by linarith [I.ϑ_le, Real.pi_pos])
  have h1 : 1 + Real.sinh y ^ 2 / Real.sin I.ϑ ^ 2 ≤ Z := hI.κ_le.trans (κ_le_size hs).1
  have h2 : Real.sinh y ^ 2 ≤ Real.sinh y ^ 2 / Real.sin I.ϑ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hsin.le (Real.sin_le_one _))
  have h3 : Real.exp (-(Real.pi * I.t / I.b)) = (Real.cosh y - Real.sinh y) ^ 2 := by
    rw [Real.cosh_sub_sinh, ← Real.exp_natCast_mul]
    congr 1; rw [hy]; push_cast; field_simp
  have h4 := Real.cosh_sq y
  have h5 : (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [h3, pow_add]
  nlinarith [sq_nonneg (Real.cosh y + Real.sinh y)]

/-- **The inputs are at most `2^{lowE}`.** -/
lemma totIn_le {Z : ℕ} (hs : θ.Sizes m Z) :
    ∀ f ∈ totBitIn (B := B) c o, ∀ p, ‖f p‖ ≤ 2 ^ Inst.Bits.lowE B Z := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
  obtain ⟨k1, k2, k3, k4⟩ := lowE_big (B := B) hs.two
  have hB : (2 : ℝ) ^ B ≤ 2 ^ Inst.Bits.lowE B Z := Inst.Bits.pow2_le l2
  have h1 : (1 : ℝ) ≤ 2 ^ Inst.Bits.lowE B Z := one_le_pow₀ (by norm_num)
  rintro f ⟨g, hg, rfl⟩ p
  have hΛ : p.I.Λ ≤ 2 ^ Inst.Bits.lowE B Z :=
    (Λ_le_size hs p.within p.bits).trans (Inst.Bits.pow2_le k1)
  rcases hg with ((((((⟨q, rfl⟩ | ⟨α, q, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) | ⟨⟨x, y⟩, rfl⟩) |
    (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | ⟨S, hS, j, hj, (rfl | ⟨s, l, hl, rfl⟩)⟩
  · show ‖((p.I.D.ε q : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (p.bits.eps_le q).trans hB
  · exact (p.bits.hyb_le α q).trans hB
  · exact (p.bits.imp_le x y).trans hB
  · exact (norm_apply_le_l2_opNorm p.I.A x y).trans (p.I.norm_A.trans h1)
  · exact (norm_apply_le_l2_opNorm p.I.B x y).trans (p.I.norm_B.trans h1)
  · show ‖(p.I.β : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg p.I.β_pos.le]; exact p.bits.β_le.trans hB
  · show ‖(p.I.Λi : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg p.I.Λi_nonneg]; exact p.I.Λi_le.trans hΛ
  · show ‖(p.I.E : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg p.I.E_nonneg]; exact p.I.E_le.trans hΛ
  · show ‖(Real.pi : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (Real.pi_le_four.trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2)).trans (Inst.Bits.pow2_le ?_)
    omega
  · show ‖Complex.exp (-(2 * p.I.ϑ : ℝ) * Complex.I)‖ ≤ _
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]; exact h1
  · show ‖((Real.exp (-(Real.pi * p.I.t / p.I.b)) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (exp_le_size hs p.within).trans (Inst.Bits.pow2_le k2)
  · show ‖(p.u ((S, 0), j, none) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (p.unit _).1]; exact (p.unit _).2.trans h1
  · show ‖(p.u ((S, 0), j, some (s, l)) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (p.unit _).1]; exact (p.unit _).2.trans h1

/-! ## The program -/

omit c o in
/-- The gap of the denominator of `point`. -/
lemma point_gap {Z : ℕ} (hs : θ.Sizes m Z) {I : Inst m θ.L} (hI : I.Within θ) :
    lowμ B Z ≤ ‖((Real.exp (-(Real.pi * I.t / I.b)) : ℝ) : ℂ) -
      Complex.exp (-(2 * I.ϑ : ℝ) * Complex.I)‖ := by
  refine le_trans ?_ (phase_gap (Real.exp_pos _).le I.ϑ_pos I.ϑ_le)
  refine le_trans ?_ (Real.mul_le_sin I.ϑ_pos.le I.ϑ_le)
  have h0 : 0 < I.Λ := I.Λ_pos
  have hb := I.b_pos
  have hpi := Real.pi_pos
  have e : 2 / Real.pi * I.ϑ = (I.Λ * I.b)⁻¹ := by unfold Inst.ϑ; field_simp
  have h1 : I.Λ * I.b = I.β * I.Λ + 1 := by unfold Inst.b; field_simp
  have h2 : (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [e]
  refine (lowμ_le (B := B) (e := Z) (by have := (lowE_ge (B := B) hs.two).1; omega)).trans
    (inv_anti₀ (by positivity) ?_)
  rw [h1]
  linarith [hI.βΛ_le, (κ_le_size hs).2]

omit c o in
/-- A hybridization that does not vanish is not small. -/
lemma vsq_lower {Z : ℕ} (hs : θ.Sizes m Z) {I : Inst m θ.L} (hB : I.Bits B) {α : Fin m}
    (h : ¬ ∀ p, I.D.V α p = 0) : lowμ B Z ≤ I.D.vsq α := by
  push Not at h
  obtain ⟨q, hq⟩ := h
  obtain ⟨a, b, hab⟩ := hB.hyb α q
  have h1 : 1 ≤ ‖(2 : ℂ) ^ B * I.D.V α q‖ :=
    one_le_norm_gi ⟨a, b, hab⟩ (mul_ne_zero (pow_ne_zero _ two_ne_zero) hq)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at h1
  have h2 : ((2 : ℝ) ^ (2 * B))⁻¹ ≤ ‖I.D.V α q‖ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm 2 B, pow_mul]
    have := one_le_pow₀ (n := 2) h1
    rw [mul_pow] at this; linarith
  exact ((lowμ_le (lowE_big (B := B) hs.two).2.2.2).trans h2).trans
    (Finset.single_le_sum (f := fun p => ‖I.D.V α p‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ q))

variable (c o)

/-- **Size of the preparation**: from `totBitIn` the inputs of `bits_theorem_five` at the drawn
    sample, and all compared numbers. -/
theorem sc_draw {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < lowμ B Z)] (hs : θ.Sizes m Z)
    (p₀ : TBPoint θ B c o) : SC Z (lowμ B Z) (totBitIn (B := B) c o)
      (pull (TBPoint.toBPoint c o) (bitIn c.toIType o.sh) ∪ cmpBitIn c o) 800 := by
  set S0 := totBitIn (B := B) c o
  obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
  have hμ1 : lowμ B Z ≤ 1 := (lowμ_le (e := 0) (Nat.zero_le _)).trans (by norm_num)
  have hin : ∀ {z}, z ∈ totIn c.toTType o → (fun p : TBPoint θ B c o => z p.toTPoint) ∈ S0 :=
    fun hz => ⟨_, hz, rfl⟩
  have hmod : modelIn (fun p : TBPoint θ B c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ⊆
      S0 := by
    rintro z ((((⟨k, rfl⟩ | ⟨α, k, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hin (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨k, rfl⟩)))))))
    · exact hin (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨α, k, rfl⟩)))))))
    · exact hin (.inl (.inl (.inl (.inl (.inl (.inr ⟨i, rfl⟩))))))
    · exact hin (.inl (.inl (.inl (.inl (.inr ⟨i, rfl⟩)))))
    · exact hin (.inl (.inl (.inl (.inr ⟨i, rfl⟩))))
  have hβ0 : (fun p : TBPoint θ B c o => (p.I.β : ℂ)) ∈ S0 := hin (.inl (.inl (.inr (.inl rfl))))
  have hΛi0 : (fun p : TBPoint θ B c o => (p.I.Λi : ℂ)) ∈ S0 :=
    hin (.inl (.inl (.inr (.inr (.inl rfl)))))
  have hE0 : (fun p : TBPoint θ B c o => (p.I.E : ℂ)) ∈ S0 :=
    hin (.inl (.inl (.inr (.inr (.inr rfl)))))
  have hπ0 : (fun _ : TBPoint θ B c o => (Real.pi : ℂ)) ∈ S0 := hin (.inl (.inr (.inl rfl)))
  have hq0 : (fun p : TBPoint θ B c o => Complex.exp (-(2 * p.I.ϑ : ℝ) * Complex.I)) ∈ S0 :=
    hin (.inl (.inr (.inr (.inl rfl))))
  have hr0 : (fun p : TBPoint θ B c o =>
      ((Real.exp (-(Real.pi * p.I.t / p.I.b)) : ℝ) : ℂ)) ∈ S0 :=
    hin (.inl (.inr (.inr (.inr rfl))))
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.base.piv.indep.injective.of_comp)
    simpa using h
  have hmN : m * (θ.N + 1) = m * θ.N + m := by ring
  have b1 := hs.deg
  have hmZ : m ≤ Z := by omega
  have hKZ : θ.K m ≤ Z := by have := hs.K; omega
  have hcard : (frameSet (m := m) c.ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hs.pow
  have hK : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m,
      (o.sh S j).length ≤ θ.K m := fun S hS j hj => by
    rw [← (p₀.outcome S hS j hj).1]
    show (List.ofFn _).length ≤ _
    rw [List.length_ofFn]
    exact ((p₀.good S hS).1 j).1
  refine ((sc_v (fun p : TBPoint θ B c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B) hs.L1 hmZ
    c.vz (fun p α h => by
      rw [DiscreteModel.vsq]
      exact Finset.sum_eq_zero fun q _ => by rw [(p.vz α).mp h q]; simp)
    (fun p α h => vsq_lower hs p.bits fun h' => h ((p.vz α).mpr h')) hmod).bind (c' := 700)
      fun S1 s1 g1 => ?_).le (by norm_num)
  have hv1 := sub_single.mp g1
  have h4 : SC Z (lowμ B Z) S1 {fun _ : TBPoint θ B c o => (4 : ℂ)} 1 :=
    sc_gauss' ⟨4, 0, by simp⟩ (by
      rw [Complex.norm_ofNat, pow_one]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Inst.Bits.pow2_le hs.two)
  have c1 : SC Z (lowμ B Z) S1 {fun p : TBPoint θ B c o =>
      ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ)} 7 := by
    have e : (fun p : TBPoint θ B c o => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ)) = fun p =>
        (p.I.Λi : ℂ) + (4 : ℂ) * ((p.I.D.v : ℝ) : ℂ) := by funext p; push_cast; ring
    rw [e]
    exact ((SC.mem (s1 hΛi0)).add (h4.mul (SC.mem hv1))).le (by norm_num)
  have c2 : SC Z (lowμ B Z) S1 {fun p : TBPoint θ B c o => ((p.I.E + p.I.D.v : ℝ) : ℂ)} 1 := by
    have e : (fun p : TBPoint θ B c o => ((p.I.E + p.I.D.v : ℝ) : ℂ)) = fun p =>
        (p.I.E : ℂ) + ((p.I.D.v : ℝ) : ℂ) := by funext p; push_cast; ring
    rw [e]
    exact sc_add (s1 hE0) hv1
  refine ((c1.union c2).bind (c' := 650) fun S2 s2 g2 => ?_).le (by norm_num)
  have hΛ : (fun p : TBPoint θ B c o => ((p.I.Λ : ℝ) : ℂ)) ∈ S2 := by
    cases ht : c.top
    · have e : (fun p : TBPoint θ B c o => ((p.I.Λ : ℝ) : ℂ)) =
          fun p => ((p.I.E + p.I.D.v : ℝ) : ℂ) := by
        funext p
        have h3 : ¬ p.I.E + p.I.D.v ≤ p.I.Λi + 4 * p.I.D.v := fun h =>
          absurd (p.fits.top.mpr h) (by simp [ht])
        rw [Inst.Λ, max_eq_right (not_le.mp h3).le]
      rw [e]; exact g2 (.inr rfl)
    · have e : (fun p : TBPoint θ B c o => ((p.I.Λ : ℝ) : ℂ)) =
          fun p => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ) := by
        funext p; rw [Inst.Λ, max_eq_left (p.fits.top.mp ht)]
      rw [e]; exact g2 (.inl rfl)
  have c3 : SC Z (lowμ B Z) S2 {fun p : TBPoint θ B c o => ((p.I.b : ℝ) : ℂ)} 5 := by
    have e : (fun p : TBPoint θ B c o => ((p.I.b : ℝ) : ℂ)) =
        fun p => (p.I.β : ℂ) + 1 / ((p.I.Λ : ℝ) : ℂ) := by
      funext p; rw [Inst.b]; push_cast; ring
    rw [e]
    exact ((SC.mem (s2 (s1 hβ0))).add ((sc_one (S := S2)).bind fun S' s' g' =>
      sc_div (sub_single.mp g') (s' hΛ) fun p => by
        rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ p.I.Λ from le_of_lt p.I.Λ_pos)]
        exact (lowμ_le l2).trans p.bits.le_Λ)).le (by norm_num)
  refine (c3.bind (c' := 600) fun S3 s3 g3 => ?_).le (by norm_num)
  have s03 : S0 ⊆ S3 := s1.trans (s2.trans s3)
  refine ((sc_weight (b := fun p : TBPoint θ B c o => p.I.b) (ϑ := fun p => p.I.ϑ)
    (t := fun p => p.I.t) (N := θ.N) hs.N1 hμ1 (fun p => point_gap hs p.within)
    (sub_single.mp g3) (s03 hπ0) (s03 hq0) (s03 hr0)).bind (c' := 500) fun S4 s4 g4 => ?_).le
      (by norm_num)
  have s04 : S0 ⊆ S4 := s03.trans s4
  refine ((sc_cumulative (fun p : TBPoint θ B c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B)
    (fun p => freq θ.L p.I.β) c.τ (fun p => p.fits.base.dark) (fun p => p.I.β) (K := θ.K m)
    hs.L1 hmZ hKZ hμ1
    (fun p k => (lowμ_le l4).trans (p.bits.gsw_lower hs.two hs.L1 p.fits.base.dark.fits k))
    (fun p j hj => p.bits.rb_lower hs.two hs.L1 p.fits.base.dark j hj)
    (hmod.trans s04) (s04 hβ0)).bind (c' := 200) fun S5 s5 g5 => ?_).le (by norm_num)
  have s05 : S0 ⊆ S5 := s04.trans s5
  have hW : (fun p : TBPoint θ B c o => ((totalWeight (wtOf p.fits) : ℝ) : ℂ)) ∈ S5 :=
    g5 (.inl (.inl (.inl rfl)))
  have hCK : (fun p : TBPoint θ B c o =>
      ((expPartial (θ.K m) (p.I.β * totalWeight (wtOf p.fits)) : ℝ) : ℂ)) ∈ S5 :=
    g5 (.inl (.inl (.inr rfl)))
  let T : Finset (Mon m θ.L) → ℕ → Set (TBPoint θ B c o → ℂ) := fun S j =>
    pull TBPoint.toTPoint (confSet c.toTType o S j)
  have hT : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m,
      SC Z (lowμ B Z) S5 (T S j) 10 := fun S hS j hj => by
    have hlen : (Finset.range (o.sh S j).length).card ≤ Z ^ 1 := by
      rw [Finset.card_range, pow_one]; exact (hK S hS j hj).trans hKZ
    have hu : ∀ s, ∀ l < (o.sh S j).length,
        (fun p : TBPoint θ B c o => (p.u ((S, 0), j, some (s, l)) : ℂ)) ∈ S5 := fun s l hl =>
      s05 (hin (.inr ⟨S, hS, j, hj, .inr ⟨s, l, hl, rfl⟩⟩))
    have d1 : SC Z (lowμ B Z) S5 {fun p : TBPoint θ B c o => ((p.u ((S, 0), j, none) *
        expPartial (θ.K m) (p.I.β * totalWeight (wtOf p.fits)) : ℝ) : ℂ)} 1 := by
      simp only [Complex.ofReal_mul]
      exact sc_mul (s05 (hin (.inr ⟨S, hS, j, hj, .inl rfl⟩))) hCK
    have d2 := SC.biUnion (S := S5) (μ := lowμ B Z) (c := 1) (Finset.range (o.sh S j).length)
      (T := fun l => {fun p : TBPoint θ B c o =>
        ((p.u ((S, 0), j, some (false, l)) * totalWeight (wtOf p.fits) : ℝ) : ℂ)}) hlen
        fun l hl => by
          simp only [Complex.ofReal_mul]
          exact sc_mul (hu false l (Finset.mem_range.mp hl)) hW
    have d3 := SC.biUnion (S := S5) (μ := lowμ B Z) (c := 1) (Finset.range (o.sh S j).length)
      (T := fun l => {fun p : TBPoint θ B c o =>
        (cfgTime (p.toTPoint.toPoint.x (S, 0) j) l : ℂ)}) hlen fun l hl => by
          have hl' := Finset.mem_range.mp hl
          have e : (fun p : TBPoint θ B c o => (cfgTime (p.toTPoint.toPoint.x (S, 0) j) l : ℂ)) =
              fun p => (p.I.β : ℂ) * (p.u ((S, 0), j, some (true, o.pos S j l)) : ℂ) := by
            funext p
            rw [(TPoint.time_eq c.toTType o p.toTPoint hS hj hl').2, Complex.ofReal_mul]
          rw [e]
          exact sc_mul (s05 hβ0) (hu true _ (TPoint.time_eq c.toTType o p₀.toTPoint hS hj hl').1)
    refine (d1.union (d2.union d3)).mono subset_rfl ?_ (by norm_num)
    rintro _ ⟨z, (hz | hz | hz), rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]; exact .inl rfl
    · obtain ⟨l, hl, hz⟩ := Set.mem_iUnion₂.mp hz
      rw [Set.mem_singleton_iff.mp hz]
      exact .inr (.inl (Set.mem_biUnion (Finset.mem_coe.mpr hl) rfl))
    · obtain ⟨l, hl, hz⟩ := Set.mem_iUnion₂.mp hz
      rw [Set.mem_singleton_iff.mp hz]
      exact .inr (.inr (Set.mem_biUnion (Finset.mem_coe.mpr hl) rfl))
  have c6 := SC.biUnion (S := S5) (μ := lowμ B Z) (c := 11) (frameSet (m := m) c.ι).powerset
    (T := fun S => ⋃ j ∈ Finset.range (θ.Ms m), T S j) hcard fun S hS =>
      SC.biUnion (e := 1) (c := 10) (Finset.range (θ.Ms m))
        (by rw [Finset.card_range, pow_one]; exact hs.Ms) fun j hj =>
          hT S hS j (Finset.mem_range.mp hj)
  refine (c6.bind (c' := 0) fun S6 s6 g6 => .of_subset ?_ 0).le (by norm_num)
  have s06 : S0 ⊆ S6 := s05.trans s6
  have hconf : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m,
      ∀ z ∈ confSet c.toTType o S j, (fun p : TBPoint θ B c o => z p.toTPoint) ∈ S6 :=
    fun S hS j hj z hz => g6 (Set.mem_biUnion hS (Set.mem_biUnion
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) ⟨z, hz, rfl⟩))
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨z, (((hz | hz) | ⟨k, hk, rfl⟩) | ⟨S, hS, j, hj, l, hl, rfl⟩), rfl⟩
    · exact s06 (hmod (pull_modelIn (TBPoint.toBPoint (B := B) c o) (fun p => p.I.D)
        (fun p => p.I.A) (fun p => p.I.B) ⟨z, hz, rfl⟩))
    · rw [Set.mem_singleton_iff.mp hz]; exact s06 hβ0
    · exact s6 (s5 (g4 ⟨k, hk, rfl⟩))
    · exact hconf S hS j hj _ (.inr (.inr (Set.mem_biUnion
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)))
  · rintro _ ⟨z, ((((hz | hz) | hz) | hz) | ⟨S, hS, j, hj, hz⟩), rfl⟩
    · rw [hz]; exact s6 (s5 (s4 (s3 (g2 (.inl rfl)))))
    · rw [Set.mem_singleton_iff.mp hz]; exact s6 (s5 (s4 (s3 (g2 (.inr rfl)))))
    · obtain ⟨r, hr, rfl⟩ := hz
      exact s6 (g5 (.inl (.inr ⟨r, hr, rfl⟩)))
    · obtain ⟨b, hb, rfl⟩ := hz
      exact s6 (g5 (.inr ⟨b, hb, rfl⟩))
    · rcases hz with rfl | ⟨l, hl, rfl⟩
      · exact hconf S hS j hj _ (.inl rfl)
      · exact hconf S hS j hj _ (.inr (.inl (Set.mem_biUnion
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)))

/-- **One program of bounded size for all points of a type**, from the inputs `totBitIn`: the value
    and all compared numbers. -/
theorem total_program_size {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < lowμ B Z)]
    (hs : θ.Sizes m Z) : ∃ est : TBPoint θ B c o → ℂ,
      SC Z (lowμ B Z) (totBitIn (B := B) c o) ({est} ∪ cmpBitIn c o) 6400 ∧
        ∀ p, ‖est p - p.I.corr‖ ≤ θ.δ := by
  rcases isEmpty_or_nonempty (TBPoint θ B c o) with hem | ⟨⟨p₀⟩⟩
  · refine ⟨fun p => (p.I.β : ℂ), .of_subset (fun z _ => ?_) _, fun p => isEmptyElim p⟩
    rw [show z = fun p => (p.I.β : ℂ) from funext fun p => isEmptyElim p]
    exact ⟨_, .inl (.inl (.inr (.inl rfl))), rfl⟩
  obtain ⟨est, h1, h2⟩ := program_size (B := B) hs c.toIType o.sh
  have hinv : (lowμ B Z)⁻¹ = 2 ^ Inst.Bits.lowE B Z := by unfold lowμ; rw [inv_inv]
  have h3 := h1.comap (TBPoint.toBPoint c o) (by
      rw [hinv]
      simpa using Inst.Bits.pow2_le (a := 1) ((Nat.le_add_left 1 Z).trans (lowE_ge hs.two).1))
    (by rw [hinv]; exact input_le hs)
  refine ⟨fun p => est (p.toBPoint c o), ((sc_draw c o hs p₀).bind (c' := 5550) fun S' s' g' =>
    ((h3.sub (Set.subset_union_left.trans g') (U := {fun p => est (p.toBPoint c o)}) ?_).union
      (SC.of_subset (Set.subset_union_right.trans g') 0)).le (by norm_num)).le (by norm_num),
    fun p => h2 (p.toBPoint c o)⟩
  rintro z hz
  rw [Set.mem_singleton_iff.mp hz]
  exact ⟨est, rfl, rfl⟩

end Prog

/-! ## The margin -/

/-- The accuracy of the compared numbers. -/
noncomputable def margν (θ : Par) (B Z : ℕ) : ℝ :=
  θ.η / (12 * (Z : ℝ) ^ 5) * ((2 : ℝ) ^ Inst.Bits.lowE B Z)⁻¹

lemma margν_spec {θ : Par} {B Z : ℕ} (hs : θ.Sizes m Z) : 0 < margν θ B Z ∧ margν θ B Z ≤ 1 ∧
    1 / margν θ B Z ≤ 2 ^ (2 * Inst.Bits.lowE B Z) := by
  have hη := θ.η_pos
  have hZ : (2 : ℝ) ≤ Z := by exact_mod_cast hs.two
  have h1 : (1 : ℝ) ≤ (Z : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ Inst.Bits.lowE B Z := one_le_pow₀ (by norm_num)
  have h0 : 0 < margν θ B Z := by unfold margν; positivity
  refine ⟨h0, ?_, ?_⟩
  · unfold margν
    refine (mul_le_mul ?_ (inv_le_one_of_one_le₀ h2) (by positivity) zero_le_one).trans
      (one_mul _).le
    rw [div_le_one (by positivity)]; linarith [θ.η_le]
  · have h3 : (Z : ℝ) ^ 5 ≤ 2 ^ (5 * Z) := by
      calc (Z : ℝ) ^ 5 ≤ (2 ^ Z) ^ 5 := pow_le_pow_left₀ (by linarith)
            (by exact_mod_cast (Nat.lt_two_pow_self).le) 5
        _ = _ := by rw [← pow_mul]; ring_nf
    have h4 := log_η_size hs
    calc 1 / margν θ B Z = 12 * (Z : ℝ) ^ 5 * (1 / θ.η) * 2 ^ Inst.Bits.lowE B Z := by
          unfold margν; field_simp
      _ ≤ 2 ^ 4 * 2 ^ (5 * Z) * 2 ^ (2 * Z) * 2 ^ Inst.Bits.lowE B Z := by gcongr; norm_num
      _ = 2 ^ (4 + 5 * Z + 2 * Z + Inst.Bits.lowE B Z) := by simp only [pow_add]
      _ ≤ _ := Inst.Bits.pow2_le (by have := (lowE_big (B := B) hs.two).2.2.1; omega)

/-- **The good event**: the runs are good, the random numbers lie in `[0, 1]`, and all comparisons
    have a margin, with probability at least `1 - 2 η`. -/
theorem total_prob {θ : Par} {B Z : ℕ} (hs : θ.Sizes m Z) {I : Inst m θ.L} (hI : I.Within θ)
    (hB : I.Bits B) {c : TType m θ.L θ.N} (hc : c.Fits I) :
    1 - 2 * θ.η ≤ (uniLaw (Mon m θ.L)).real
      {u | I.Good hc.base.piv c.ι (DType.form hc.base.dark) (drawn hc u) ∧
        (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧ Margins I.β (wtOf hc) (θ.K m)
          (frameSet (m := m) c.ι).powerset (θ.Ms m) (margν θ B Z) u} := by
  have hZ := hs.two
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (hc.base.piv.indep.injective.of_comp)
    simpa using h
  have hmN : m * (θ.N + 1) = m * θ.N + m := by ring
  have hK := hs.K
  have hL := hs.L1
  have ha : c.τ.a ≤ θ.L := c.τ.le
  have hZ2 : 2 * Z ≤ Z ^ 2 := by nlinarith
  have hw : (0 : ℝ) < ((2 : ℝ) ^ Inst.Bits.lowE B Z)⁻¹ := by positivity
  have h1 := margin_prob (κ := Mon m θ.L) I.β_pos (v := wtOf hc) (K := θ.K m) (Ms := θ.Ms m)
    (Z := Z) (F := (frameSet (m := m) c.ι).powerset) (by omega) (by
      rw [Finset.card_powerset, card_frameSet, pow_mul]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hs.pow) hs.Ms (by omega)
    (by omega) (by omega) (ν := margν θ B Z) (margν_spec hs).1.le hw
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (hB.wt_lower hZ hL hc.base.dark)
  have h2 : 3 * (Z : ℝ) ^ 5 * (4 * margν θ B Z / ((2 : ℝ) ^ Inst.Bits.lowE B Z)⁻¹) = θ.η := by
    have : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    unfold margν; field_simp; ring
  rw [h2] at h1
  have h3 := hI.drawn_prob hc
  have h4 : (uniLaw (Mon m θ.L)).real {u | ¬ ∀ e, u e ∈ Set.Icc (0 : ℝ) 1} = 0 := by
    rw [measureReal_def, show (uniLaw (Mon m θ.L)) {u | ¬ ∀ e, u e ∈ Set.Icc (0 : ℝ) 1} = 0 from
      unit_ae, ENNReal.toReal_zero]
  have h5 : (uniLaw (Mon m θ.L)).real
      {u | I.Good hc.base.piv c.ι (DType.form hc.base.dark) (drawn hc u)} ≤ _ :=
    measureReal_mono (s₂ := {u | I.Good hc.base.piv c.ι (DType.form hc.base.dark) (drawn hc u) ∧
        (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧ Margins I.β (wtOf hc) (θ.K m)
          (frameSet (m := m) c.ι).powerset (θ.Ms m) (margν θ B Z) u} ∪
      ({u | (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Margins I.β (wtOf hc) (θ.K m)
          (frameSet (m := m) c.ι).powerset (θ.Ms m) (margν θ B Z) u} ∪
        {u | ¬ ∀ e, u e ∈ Set.Icc (0 : ℝ) 1})) fun u hu => by
      by_cases a1 : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1
      · by_cases a2 : Margins I.β (wtOf hc) (θ.K m)
          (frameSet (m := m) c.ι).powerset (θ.Ms m) (margν θ B Z) u
        · exact .inl ⟨hu, a1, a2⟩
        · exact .inr (.inl ⟨a1, a2⟩)
      · exact .inr (.inr a1)
  have h6 := h5.trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith

/-! ## The theorem -/

/-- The bounds `θ` with the failure probability `η/2`. -/
noncomputable def Par.half (θ : Par) : Par :=
  { θ with
    η := θ.η / 2
    η_pos := half_pos θ.η_pos
    η_le := by linarith [θ.η_le, θ.η_pos] }

lemma Par.half_Q (θ : Par) : θ.half.Q ≤ θ.Q ^ 2 := by
  have h1 : θ.half.Q ≤ 2 * θ.Q := by
    have hη := θ.η_pos
    have e : log (1 / (θ.η / 2)) = log 2 + log (1 / θ.η) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have h2 := θ.log_η_nonneg
    have h3 := Real.log_two_lt_d9
    have h4 : 0 ≤ (16 * θ.κ / θ.δ) ^ θ.κ := rpow_nonneg (by linarith [θ.sixteen_le]) _
    have h5 := θ.X_nonneg
    show (θ.L + 2) * (2 + θ.X) * (2 + log (1 / (θ.η / 2))) * (16 * θ.κ / θ.δ) ^ θ.κ ≤
      2 * ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) * (16 * θ.κ / θ.δ) ^ θ.κ)
    rw [e]
    have h6 : 2 + (log 2 + log (1 / θ.η)) ≤ 2 * (2 + log (1 / θ.η)) := by linarith
    calc _ ≤ (θ.L + 2) * (2 + θ.X) * (2 * (2 + log (1 / θ.η))) * (16 * θ.κ / θ.δ) ^ θ.κ := by
          gcongr
      _ = _ := by ring
  nlinarith [θ.two_le_Q]

/-- **Theorem 5 from uniform random numbers, with its bit complexity.** Fix the number `m` of
    orbitals. There is a constant `C` such that for all bounds `θ = (L, X, κ, δ, η)` and every
    number `B` of input bits there are an accuracy `ν > 0` and programs `prog c o`, one for each
    combinatorial type `c` and outcome `o` of the comparisons, as follows. Write `P = ((L + 2) (2 +
    X) (2 + log (1/η))) ^ C (16 κ / δ) ^ (C κ)`. The runs are sized for the failure probability
    `η/2` (`Par.half`).

    * *Bits.* The inputs (`totBitIn`) are the entries of the model, `β`, the bounds `Λi` and `E`,
    the values `π`, `e^{-iπ/(Λβ')}` and `e^{-πt/β'}`, and uniform random numbers. `prog c o` and
    both sides of all comparisons (`cmpBitIn`) take at most `P` arithmetic operations and square
    roots. All inputs and values have modulus at most `2^b`, `b ≤ (B + 1) P`, and every run that
    rounds the inputs, the random numbers included, and the result of each step to `2^{-b}`, by any
    rule, computes all of them to error `min δ ν`; also `2^{-b} ≤ ν`.
    * *Correctness.* Every instance with `L` bath modes, `β Λ ≤ X`, `κ(t) ≤ κ` and `B` bits has a
    type `c`. For each of its types, with probability at least `1 - η` over independent random
    numbers `u`, uniform in `[0, 1]`, two things hold. The exact value of the program of the type
    `(c, outcomeOf u)` at `(I, u)` is within `δ` of `C_AB(t)`, so every rounded run of it gives
    `C_AB(t)` to error `2 δ`. And every comparison that the drawing of the configurations reads has
    a margin above `2 ν` (`Margins`, `Decides`), so numbers within `ν` of its two sides compare in
    the same way: with rounding the same outcomes are found (`Margins.same`).

    The type `c` is given exactly: pivots, energy bands, vanishing couplings, orbitals without
    hybridization, and which of `Λi + 4 v` and `E + v` is `Λ`. -/
theorem bits_theorem_five_total (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (B : ℕ), ∃ ν : ℝ, 0 < ν ∧
    ∃ prog : ∀ (c : VType m θ.L θ.N) (o : Outcome m θ.L c.τ.a),
        TBPoint θ.half B c o → ℂ,
      (∀ c o, ∃ k b : ℕ,
        BitComputesRt (totBitIn (θ := θ.half) (B := B) c o)
          ({prog c o} ∪ cmpBitIn (θ := θ.half) (B := B) c o) k b (min θ.δ ν) ∧
        (∀ f ∈ totBitIn (θ := θ.half) (B := B) c o, ∀ p, ‖f p‖ ≤ 2 ^ b) ∧ (2 : ℝ)⁻¹ ^ b ≤ ν ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ) ∧
        (b : ℝ) ≤ (B + 1) * (((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ))) ∧
      ∀ I : Inst m θ.L, I.Within θ → I.Bits B →
        (∃ c : VType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : VType m θ.L θ.N) (hc : c.Fits I),
          1 - θ.η ≤ (uniLaw (Mon m θ.L)).real
            {u | (∃ p : TBPoint θ.half B c (outcomeOf (θ := θ.half) hc.total u),
                p.I = I ∧ p.u = u ∧
                  ‖prog c (outcomeOf (θ := θ.half) hc.total u) p - I.corr‖ ≤ θ.δ) ∧
              Margins I.β (wtOf (θ := θ.half) hc.total) (θ.half.K m)
                (frameSet (m := m) c.ι).powerset
                (θ.half.Ms m) ν u} := by
  obtain ⟨C₀, hC₀⟩ := Par.poly_Z m
  refine ⟨2 * (C₀ * 12813), fun θ B => ?_⟩
  set θ' := θ.half with hθ'
  set Z := θ'.Z m with hZdef
  have hs := θ'.sizes m
  have : Fact (2 ≤ Z) := ⟨hs.two⟩
  have : Fact (0 < lowμ B Z) := ⟨lowμ_pos B Z⟩
  obtain ⟨n1, n2, n3⟩ := margν_spec (B := B) hs
  choose prog h1 h2 using fun (c : VType m θ'.L θ'.N) (o : Outcome m θ'.L c.τ.a) =>
    total_program_size (B := B) c o hs
  have hQ := θ.two_le_Q
  have hZQ : ∀ n ≤ 12813, (Z : ℝ) ^ n ≤ θ.Q ^ (2 * (C₀ * 12813)) := fun n hn => by
    have h0 : 0 ≤ θ'.Q := by linarith [θ'.two_le_Q]
    calc (Z : ℝ) ^ n ≤ (θ'.Q ^ C₀) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (hC₀ θ').2 n
      _ = θ'.Q ^ (C₀ * n) := (pow_mul _ _ _).symm
      _ ≤ (θ.Q ^ 2) ^ (C₀ * n) := pow_le_pow_left₀ h0 θ.half_Q _
      _ = θ.Q ^ (2 * (C₀ * n)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))
  refine ⟨margν θ' B Z, n1, prog, fun c o => ?_, fun I hI hB =>
    ⟨exists_vtype θ'.N I, fun c hc => ?_⟩⟩
  · obtain ⟨l1, l2, l3, l4, l5⟩ := lowE_ge (B := B) hs.two
    set E := Inst.Bits.lowE B Z with hE
    have l1' : Z + 1 ≤ E := l1
    have hE2 : (2 : ℝ) ^ E ≤ 2 ^ (2 * E) := Inst.Bits.pow2_le (Nat.le_mul_of_pos_left E two_pos)
    have hZE : (Z : ℝ) ≤ 2 ^ (2 * E) := by
      calc (Z : ℝ) ≤ 2 ^ Z := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ 2 ^ E := Inst.Bits.pow2_le (a := Z) (b := E) ((Nat.le_succ Z).trans l1')
        _ ≤ _ := hE2
    have hE1 : (2 : ℝ) ≤ 2 ^ E := by
      simpa using Inst.Bits.pow2_le (a := 1) (b := E) ((Nat.le_add_left 1 Z).trans l1)
    have hε : 0 < min θ.δ (margν θ' B Z) := lt_min θ.δ_pos n1
    have hε' : 1 / min θ.δ (margν θ' B Z) ≤ 2 ^ (2 * E) := by
      rcases min_choice θ.δ (margν θ' B Z) with h | h <;> rw [h]
      · exact hs.δ.trans hZE
      · exact n3
    obtain ⟨b, b1, b2, b3, b4⟩ := (h1 c o).bits_acc (X := (2 : ℝ) ^ (2 * E))
      (ε := min θ.δ (margν θ' B Z)) (lowμ_pos B Z)
      ((lowμ_le (e := 1) ((Nat.le_add_left 1 Z).trans l1)).trans (by norm_num))
      (hE1.trans hE2)
      (by unfold lowμ; rw [inv_inv]; exact hE2) (fun f hf p => (totIn_le hs f hf p).trans hE2) hε
      ((min_le_left _ _).trans θ.δ_le) hε'
    refine ⟨_, b, b1, b2, b3.trans (min_le_right _ _), ?_, ?_⟩
    · rw [← Q_pow]; push_cast; exact hZQ 6400 (by norm_num)
    · rw [← Q_pow]
      refine b4.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hZQ 12813 le_rfl) (by positivity)))
      have hZ2 : (2 : ℝ) ≤ Z := by exact_mod_cast hs.two
      have e1 : Real.log ((2 : ℝ) ^ (2 * E)) ≤ (B + 1) * (36 * (Z : ℝ) ^ 2) := by
        rw [Real.log_pow]
        have : ((2 * E : ℕ) : ℝ) = (B + 1) * (36 * (Z : ℝ) ^ 2) := by
          rw [hE, Inst.Bits.lowE]; push_cast; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
      have e2 : (1 : ℝ) ≤ (B + 1) * (Z : ℝ) ^ 12802 :=
        one_le_mul_of_one_le_of_one_le (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
          (one_le_pow₀ (by linarith))
      have e3 : (1441 : ℝ) ≤ (Z : ℝ) ^ 11 := by
        calc (1441 : ℝ) ≤ 2 ^ 11 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hZ2 11
      calc 40 * (Z : ℝ) ^ (2 * 6400) * Real.log ((2 : ℝ) ^ (2 * E)) + 1
          ≤ 40 * (Z : ℝ) ^ (2 * 6400) * ((B + 1) * (36 * (Z : ℝ) ^ 2)) +
              (B + 1) * (Z : ℝ) ^ 12802 := by gcongr
        _ = 1441 * ((B + 1) * (Z : ℝ) ^ 12802) := by
            rw [show (12802 : ℕ) = 2 * 6400 + 2 by norm_num, pow_add]; ring
        _ ≤ (Z : ℝ) ^ 11 * ((B + 1) * (Z : ℝ) ^ 12802) := by gcongr
        _ = (B + 1) * (Z : ℝ) ^ 12813 := by
            rw [show (12813 : ℕ) = 11 + 12802 by norm_num, pow_add]; ring
  · have h3 := total_prob (θ := θ') hs ⟨hI.βΛ_le, hI.κ_le⟩ hB hc.total
    have h4 : 2 * θ'.η = θ.η := by show 2 * (θ.η / 2) = θ.η; ring
    rw [h4] at h3
    exact h3.trans (measureReal_mono fun u hu =>
      ⟨⟨⟨⟨I, u, hc.total, ⟨hI.βΛ_le, hI.κ_le⟩, fun _ _ _ _ => ⟨rfl, rfl⟩, hu.1⟩, hB, hc.vz, hu.2.1⟩,
        rfl, rfl,
        h2 c _ _⟩, hu.2.2⟩)

end ImpurityComplexity.Jiang
