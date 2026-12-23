import ImpurityComplexity.JiangCostFinal
import ImpurityComplexity.JiangSamplingCost

/-!
# Theorem 5 from uniform random numbers

`cost_theorem_five_final` takes the weights of the continuation and the sampled jump times as
inputs. Here both are computed. The inputs are the entries of the model, `β`, the bounds `Λi` and
`E` on the impurity and bath energies, three elementary values `π`, `e^{-iπ/(Λβ')}`, `e^{-πt/β'}`,
and independent uniform random numbers in `[0, 1]` (`totIn`). The configurations are drawn by
comparing the random numbers with cumulative weights; the program computes both sides of every one
of these comparisons (`cmpIn`), and their outcomes belong to the combinatorial type (`Outcome`,
`outcomeOf_congr`).
`cost_theorem_five_total`: error `δ` with probability at least `1 - η` over the random numbers, with
the operation count of `cost_theorem_five_final`. `cost_theorem_five_total_short`: a polynomial
count for short times.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Real Exchange Arith CTQMC MeasureTheory Quench
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The labels of the Majorana monomials. -/
abbrev Mon (m L : ℕ) := (Fin m ⊕ Fin L) × Fin 2

/-- **The combinatorial type of an instance**, with the outcome `top` of the comparison
    `E + v ≤ Λi + 4 v` that decides which of the two numbers is `Λ`. -/
structure TType (m L N : ℕ) extends IType m L N where
  top : Bool

/-- The type fits the instance. -/
structure TType.Fits {L N : ℕ} (c : TType m L N) (I : Inst m L) : Prop where
  base : c.toIType.Fits I
  top : c.top = true ↔ I.E + I.D.v ≤ I.Λi + 4 * I.D.v

/-- **The outcomes of the comparisons in the sampling**: the insertion indices `sh S j` of every
    configuration (their number is the order), and the positions `pos S j l` of the `l`-th largest
    of the uniform numbers for its jump times. -/
structure Outcome (m L a : ℕ) where
  sh : Shape m L a
  pos : Finset (Mon m L) → ℕ → ℕ → ℕ

section Defs

variable {θ : Par} {c : TType m θ.L θ.N} {I : Inst m θ.L}

/-- The insertion weights `v_b` of an instance of the type `c`. -/
noncomputable def wtOf (hc : c.Fits I) : Fin (c.τ.a * 2) → ℝ := (DType.form hc.base.dark).vw

/-- The sample drawn with the random numbers `u`. -/
noncomputable def drawn (hc : c.Fits I) (u : RIdx (Mon m θ.L) → ℝ) : Smp m θ.L c.τ.a :=
  smpOf I.β (wtOf hc) (θ.K m) u

/-- The outcomes of the comparisons for the random numbers `u`. -/
noncomputable def outcomeOf (hc : c.Fits I) (u : RIdx (Mon m θ.L) → ℝ) : Outcome m θ.L c.τ.a where
  sh := shapeOf (drawn hc u)
  pos S j l := posOf (drawn hc u (S, 0) j).1 (fun e => u ((S, 0), j, e)) l

end Defs

/-- **The outcomes are decided by the comparisons.** If for two instances of the type `c` and random
    numbers `u`, `u'` the comparisons of `u C_K` with the cumulative weights of the orders, of
    `u_l W` with those of the indices, and of the uniform numbers for the times among each other
    have the same results, then the outcomes are the same. -/
theorem outcomeOf_congr {θ : Par} {c : TType m θ.L θ.N} {I I' : Inst m θ.L} (hc : c.Fits I)
    (hc' : c.Fits I') {u u' : RIdx (Mon m θ.L) → ℝ}
    (h1 : ∀ q j, ∀ r ≤ θ.K m, ∑ i ∈ Finset.range (r + 1), ordWt I.β (wtOf hc) i <
        u (q, j, none) * expPartial (θ.K m) (I.β * totalWeight (wtOf hc)) ↔
      ∑ i ∈ Finset.range (r + 1), ordWt I'.β (wtOf hc') i <
        u' (q, j, none) * expPartial (θ.K m) (I'.β * totalWeight (wtOf hc')))
    (h2 : ∀ q j l, ∀ b < c.τ.a * 2, ∑ i ∈ Finset.range (b + 1), indWt (wtOf hc) i <
        u (q, j, some (false, l)) * totalWeight (wtOf hc) ↔
      ∑ i ∈ Finset.range (b + 1), indWt (wtOf hc') i <
        u' (q, j, some (false, l)) * totalWeight (wtOf hc'))
    (h3 : ∀ q j l l', u (q, j, some (true, l)) < u (q, j, some (true, l')) ↔
      u' (q, j, some (true, l)) < u' (q, j, some (true, l'))) :
    outcomeOf hc u = outcomeOf hc' u' := by
  have ho : ∀ q j, ordOf I.β (wtOf hc) (θ.K m) (fun e => u (q, j, e)) =
      ordOf I'.β (wtOf hc') (θ.K m) fun e => u' (q, j, e) := fun q j => ordOf_congr (h1 q j)
  have hi : ∀ q j l, indOf (wtOf hc) (fun e => u (q, j, e)) l =
      indOf (wtOf hc') (fun e => u' (q, j, e)) l := fun q j l => indOf_congr (h2 q j l)
  have hd : ∀ {J : Inst m θ.L} (hJ : c.Fits J) (y : RIdx (Mon m θ.L) → ℝ) (q j),
      drawn hJ y q j = cfgOf J.β (wtOf hJ) (θ.K m) fun e => y (q, j, e) := fun _ _ _ _ => rfl
  have hs : ∀ q j, List.ofFn (drawn hc u q j).2.1 =
      List.ofFn (drawn hc' u' q j).2.1 := fun q j => by
    rw [hd, hd]
    exact shape_congr (ho q j) fun l _ => hi q j l
  have hr : ∀ q j, (drawn hc u q j).1 = (drawn hc' u' q j).1 := fun q j => by
    rw [← List.length_ofFn (f := (drawn hc u q j).2.1), hs q j, List.length_ofFn]
  have e1 : (outcomeOf hc u).sh = (outcomeOf hc' u').sh := funext fun S => funext fun j =>
    hs (S, 0) j
  have e2 : (outcomeOf hc u).pos = (outcomeOf hc' u').pos := funext fun S => funext fun j =>
    funext fun l => by
      have h4 : ∀ r, posOf r (fun e => u ((S, 0), j, e)) l =
          posOf r (fun e => u' ((S, 0), j, e)) l := fun r =>
        posOf_congr (w := fun e => u ((S, 0), j, e)) (w' := fun e => u' ((S, 0), j, e))
          (h3 (S, 0) j) l
      exact (h4 _).trans (congrArg (fun r => posOf r (fun e => u' ((S, 0), j, e)) l) (hr (S, 0) j))
  calc outcomeOf hc u = ⟨(outcomeOf hc u).sh, (outcomeOf hc u).pos⟩ := rfl
    _ = ⟨(outcomeOf hc' u').sh, (outcomeOf hc' u').pos⟩ := by rw [e1, e2]
    _ = outcomeOf hc' u' := rfl

/-- **The points of one combinatorial type**: an instance of the size class `θ` that fits `c`, and
    random numbers `u` with the outcomes `o` for which all runs are good. -/
structure TPoint (θ : Par) (c : TType m θ.L θ.N) (o : Outcome m θ.L c.τ.a) where
  I : Inst m θ.L
  u : RIdx (Mon m θ.L) → ℝ
  fits : c.Fits I
  within : I.Within θ
  outcome : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m,
    (outcomeOf fits u).sh S j = o.sh S j ∧ (outcomeOf fits u).pos S j = o.pos S j
  good : I.Good fits.base.piv c.ι (DType.form fits.base.dark) (drawn fits u)

section Point

variable {θ : Par} {c : TType m θ.L θ.N} {o : Outcome m θ.L c.τ.a}

/-- The point of `cost_theorem_five_final` with the drawn sample. -/
noncomputable def TPoint.toPoint (p : TPoint θ c o) : Point θ c.toIType o.sh where
  I := p.I
  x := drawn p.fits p.u
  fits := p.fits.base
  within := p.within
  shape S hS j hj := (p.outcome S hS j hj).1
  good := p.good

variable (c o)

/-- **The inputs of the program**: the entries of the model (levels, hybridizations, `Himp`, `A`,
    `B`), the inverse temperature, the bounds `Λi` and `E` on the impurity and bath energies, the
    elementary values `π`, `e^{-2iϑ} = e^{-iπ/(Λβ')}` and `e^{-πt/β'}`, and the uniform random
    numbers for the orders, the insertion indices and the jump times. -/
noncomputable def totIn : Set (TPoint θ c o → ℂ) :=
  modelIn (fun p => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ∪
    {fun p => (p.I.β : ℂ), fun p => (p.I.Λi : ℂ), fun p => (p.I.E : ℂ)} ∪
    {fun _ => (Real.pi : ℂ), fun p => Complex.exp (-(2 * p.I.ϑ : ℝ) * Complex.I),
      fun p => ((Real.exp (-(Real.pi * p.I.t / p.I.b)) : ℝ) : ℂ)} ∪
    {z | ∃ S ∈ (frameSet (m := m) c.ι).powerset, ∃ j < θ.Ms m,
      z = (fun p => (p.u ((S, 0), j, none) : ℂ)) ∨ ∃ (s : Bool), ∃ l < (o.sh S j).length,
        z = fun p => (p.u ((S, 0), j, some (s, l)) : ℂ)}

/-- The insertion weights `v_b` at a point. -/
noncomputable def TPoint.wt (p : TPoint θ c o) : Fin (c.τ.a * 2) → ℝ := wtOf p.fits

/-- **The compared numbers**: the two candidates for `Λ`; the cumulative weights of the orders and
    of the indices; and for every configuration `u C_K` for the order and `u_l W` for the index of
    the insertion `l`. (The jump times are ordered by comparing the uniform numbers themselves.) -/
noncomputable def cmpIn : Set (TPoint θ c o → ℂ) :=
  {fun p => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ), fun p => ((p.I.E + p.I.D.v : ℝ) : ℂ)} ∪
    {z | ∃ r ≤ θ.K m, z = fun p =>
      ((∑ i ∈ Finset.range (r + 1), ordWt p.I.β (p.wt c o) i : ℝ) : ℂ)} ∪
    {z | ∃ b < c.τ.a * 2, z = fun p => ((∑ i ∈ Finset.range (b + 1), indWt (p.wt c o) i : ℝ) : ℂ)} ∪
    {z | ∃ S ∈ (frameSet (m := m) c.ι).powerset, ∃ j < θ.Ms m,
      z = (fun p => ((p.u ((S, 0), j, none) *
        expPartial (θ.K m) (p.I.β * totalWeight (p.wt c o)) : ℝ) : ℂ)) ∨
      ∃ l < (o.sh S j).length, z = fun p =>
        ((p.u ((S, 0), j, some (false, l)) * totalWeight (p.wt c o) : ℝ) : ℂ)}

end Point

/-! ## The program for the numbers that were inputs before -/

/-- The operation count of `v = ∑_α ‖V_α‖`. -/
def vCost (m L : ℕ) : ℕ := m * (3 * L + 3) + 1

/-- `v` from the hybridizations, with one square root for each orbital. -/
lemma cost_v {Ω : Type*} {S : Set (Ω → ℂ)} {L : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
    (hS : modelIn D A B ⊆ S) : ComputesRt S {fun ω => (((D ω).v : ℝ) : ℂ)} (vCost m L) := by
  have h1 := ComputesRt.range (S := S) (k := 3 * L + 2)
    (f := fun (α : Fin m) ω => ((√((D ω).vsq α) : ℝ) : ℂ)) fun α => by
      have e : (fun ω => (((D ω).vsq α : ℝ) : ℂ)) =
          fun ω => ∑ p, star ((D ω).V α p) * (D ω).V α p := by
        funext ω
        rw [DiscreteModel.vsq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have h2 := cost_sum (S := S) (k := 2) Finset.univ
        (f := fun p ω => star ((D ω).V α p) * (D ω).V α p) fun p _ =>
          ((comp_mem (hS (V_mem D A B α p))).star.mul (comp_mem (hS (V_mem D A B α p)))).le
            (by omega)
      rw [← e, Finset.card_univ, Fintype.card_fin] at h2
      exact (h2.toRt.bind fun S' _ g => cost_sqrt (sub_single.mp g) fun ω =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).le (by omega)
  rw [Fintype.card_fin] at h1
  refine (h1.bindA (k' := m * 1 + 1) fun S' _ g => ?_).le (by unfold vCost; ring_nf; omega)
  have h3 := cost_sum (S := S') (k := 0) Finset.univ
    (f := fun (α : Fin m) ω => ((√((D ω).vsq α) : ℝ) : ℂ)) fun α _ => comp_mem (g ⟨α, rfl⟩)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  simp only [DiscreteModel.v, Complex.ofReal_sum]
  exact h3

/-- The operation count of the preparation: `Λ` and `β'`, the weights of the continuation, the
    cumulative weights, and for each of the `Ms` configurations of the `4^n` monomials at most
    `2 K + 1` operations. -/
def drawCost (m L N K Ms n : ℕ) : ℕ :=
  vCost m L + (8 + (weightCost N + (cumCost m L K + 4 ^ n * (Ms * (2 * K + 1)))))

lemma Inst.b_pos {L : ℕ} (I : Inst m L) : 0 < I.b := by
  have := I.β_pos; have : 0 < I.Λ := I.Λ_pos; unfold Inst.b; positivity

lemma Inst.ϑ_pos {L : ℕ} (I : Inst m L) : 0 < I.ϑ := by
  have := I.b_pos; have : 0 < I.Λ := I.Λ_pos; have := Real.pi_pos; unfold Inst.ϑ; positivity

lemma Inst.ϑ_le {L : ℕ} (I : Inst m L) : I.ϑ ≤ Real.pi / 2 := by
  have h0 : 0 < I.Λ := I.Λ_pos
  have h1 : 1 ≤ I.Λ * I.b := by
    rw [Inst.b, mul_add, mul_one_div_cancel h0.ne']; nlinarith [mul_pos h0 I.β_pos]
  rw [Inst.ϑ, mul_assoc]
  have := Real.pi_pos
  gcongr
  linarith

/-- The entries of the model along a map of instances. -/
lemma pull_modelIn {Ω Ω' : Type*} {L : ℕ} (f : Ω' → Ω) (D : Ω → DiscreteModel m L)
    (A B : Ω → IOp m) :
    pull f (modelIn D A B) ⊆ modelIn (fun ω => D (f ω)) (fun ω => A (f ω)) fun ω => B (f ω) := by
  rintro z ⟨z', hz', rfl⟩
  rcases hz' with ((((⟨k, rfl⟩ | ⟨α, k, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact .inl (.inl (.inl (.inl ⟨k, rfl⟩)))
  · exact .inl (.inl (.inl (.inr ⟨α, k, rfl⟩)))
  · exact .inl (.inl (.inr ⟨i, rfl⟩))
  · exact .inl (.inr ⟨i, rfl⟩)
  · exact .inr ⟨i, rfl⟩

section Draw

variable {θ : Par} (c : TType m θ.L θ.N) (o : Outcome m θ.L c.τ.a) {S₁ : Set (TPoint θ c o → ℂ)}

/-- `Λ` by the comparison of its two candidates, and `β' = β + 1/Λ`. -/
lemma cost_b (hβ : (fun p : TPoint θ c o => (p.I.β : ℂ)) ∈ S₁)
    (hΛi : (fun p : TPoint θ c o => (p.I.Λi : ℂ)) ∈ S₁)
    (hE : (fun p : TPoint θ c o => (p.I.E : ℂ)) ∈ S₁)
    (hv : (fun p : TPoint θ c o => ((p.I.D.v : ℝ) : ℂ)) ∈ S₁) :
    Computes S₁ ({fun p : TPoint θ c o => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ),
      fun p => ((p.I.E + p.I.D.v : ℝ) : ℂ)} ∪ {fun p => ((p.I.b : ℝ) : ℂ)}) 8 := by
  have h1 : Computes S₁ {fun p : TPoint θ c o => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ)} 3 := by
    have h := cost_rat (S := S₁) 4
    have e : (fun p : TPoint θ c o => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ)) = fun p =>
        (p.I.Λi : ℂ) + ((4 : ℚ) : ℂ) * ((p.I.D.v : ℝ) : ℂ) := by funext p; push_cast; ring
    rw [e]
    have h' : Computes S₁ {fun p : TPoint θ c o => ((4 : ℚ) : ℂ) * ((p.I.D.v : ℝ) : ℂ)}
        (1 + 0 + 1) := h.mul (comp_mem hv)
    exact (comp_add (comp_mem hΛi) h').le (by omega)
  have h2 : Computes S₁ {fun p : TPoint θ c o => ((p.I.E + p.I.D.v : ℝ) : ℂ)} 1 := by
    have e : (fun p : TPoint θ c o => ((p.I.E + p.I.D.v : ℝ) : ℂ)) = fun p =>
        (p.I.E : ℂ) + ((p.I.D.v : ℝ) : ℂ) := by funext p; push_cast; ring
    rw [e]
    exact cost_add hE hv
  refine (h1.union h2).bind (k' := 4) fun S' s' g' => ?_
  have hΛ : (fun p : TPoint θ c o => ((p.I.Λ : ℝ) : ℂ)) ∈ S' := by
    cases ht : c.top
    · have e : (fun p : TPoint θ c o => ((p.I.Λ : ℝ) : ℂ)) =
          fun p => ((p.I.E + p.I.D.v : ℝ) : ℂ) := by
        funext p
        have h3 : ¬ p.I.E + p.I.D.v ≤ p.I.Λi + 4 * p.I.D.v := fun h =>
          absurd (p.fits.top.mpr h) (by simp [ht])
        rw [Inst.Λ, max_eq_right (not_le.mp h3).le]
      rw [e]; exact g' (.inr rfl)
    · have e : (fun p : TPoint θ c o => ((p.I.Λ : ℝ) : ℂ)) =
          fun p => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ) := by
        funext p; rw [Inst.Λ, max_eq_left (p.fits.top.mp ht)]
      rw [e]; exact g' (.inl rfl)
  have h3 : Computes S' {fun p : TPoint θ c o => ((p.I.b : ℝ) : ℂ)} 3 := by
    have h1' : Computes S' {fun _ : TPoint θ c o => (1 : ℂ)} 1 := by
      simpa using cost_rat (S := S') 1
    have h4 : Computes S' {fun p : TPoint θ c o => (1 : ℂ) / ((p.I.Λ : ℝ) : ℂ)} (1 + 1) :=
      h1'.bind fun S'' s'' g'' => .op (.div (sub_single.mp g'') (s'' hΛ) fun p =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt p.I.Λ_pos))
    have e : (fun p : TPoint θ c o => ((p.I.b : ℝ) : ℂ)) =
        fun p => (p.I.β : ℂ) + 1 / ((p.I.Λ : ℝ) : ℂ) := by
      funext p; rw [Inst.b]; push_cast; ring
    rw [e]
    exact (comp_add (comp_mem (s' hβ)) h4).le (by omega)
  have h5 : Computes S' {fun p : TPoint θ c o => ((p.I.Λi + 4 * p.I.D.v : ℝ) : ℂ),
      fun p => ((p.I.E + p.I.D.v : ℝ) : ℂ)} 0 := .of_subset (fun z hz => g' hz) 0
  exact (h5.union h3).le (by omega)

/-- The numbers computed for the configuration `j` of the monomial `S`: both kinds of compared
    numbers and the jump times. -/
noncomputable def confSet (S : Finset (Mon m θ.L)) (j : ℕ) : Set (TPoint θ c o → ℂ) :=
  {fun p => ((p.u ((S, 0), j, none) *
      expPartial (θ.K m) (p.I.β * totalWeight (p.wt c o)) : ℝ) : ℂ)} ∪
    ((⋃ l ∈ Finset.range (o.sh S j).length, {fun p =>
      ((p.u ((S, 0), j, some (false, l)) * totalWeight (p.wt c o) : ℝ) : ℂ)}) ∪
    ⋃ l ∈ Finset.range (o.sh S j).length, {fun p => (cfgTime (p.toPoint.x (S, 0) j) l : ℂ)})

/-- At every point of the type, a jump time is `β` times the uniform number at the recorded
    position. -/
lemma TPoint.time_eq (p : TPoint θ c o) {S : Finset (Mon m θ.L)}
    (hS : S ∈ (frameSet (m := m) c.ι).powerset) {j : ℕ} (hj : j < θ.Ms m) {l : ℕ}
    (hl : l < (o.sh S j).length) : o.pos S j l < (o.sh S j).length ∧
      cfgTime (p.toPoint.x (S, 0) j) l = p.I.β * p.u ((S, 0), j, some (true, o.pos S j l)) := by
  have hlen : (drawn p.fits p.u (S, 0) j).1 = (o.sh S j).length := by
    rw [← (p.outcome S hS j hj).1]
    exact (List.length_ofFn).symm
  have h4 : l < (drawn p.fits p.u (S, 0) j).1 := by rw [hlen]; exact hl
  have h5 := cfgTime_cfgOf p.I.β (wtOf p.fits) (θ.K m)
    (fun e => p.u ((S, 0), j, e)) h4
  have h6 : posOf (drawn p.fits p.u (S, 0) j).1 (fun e => p.u ((S, 0), j, e)) l =
    o.pos S j l := congrFun (p.outcome S hS j hj).2 l
  refine ⟨?_, ?_⟩
  · rw [← h6, ← hlen]; exact posOf_lt _ h4
  · rw [← h6]; exact h5

/-- Cost of one configuration: `2 K + 1` operations. -/
lemma cost_conf (hβ : (fun p : TPoint θ c o => (p.I.β : ℂ)) ∈ S₁)
    (hW : (fun p : TPoint θ c o => ((totalWeight (p.wt c o) : ℝ) : ℂ)) ∈ S₁)
    (hCK : (fun p : TPoint θ c o =>
      ((expPartial (θ.K m) (p.I.β * totalWeight (p.wt c o)) : ℝ) : ℂ)) ∈ S₁)
    {S : Finset (Mon m θ.L)} (hS : S ∈ (frameSet (m := m) c.ι).powerset) {j : ℕ}
    (hj : j < θ.Ms m) (hK : (o.sh S j).length ≤ θ.K m)
    (hn : (fun p : TPoint θ c o => (p.u ((S, 0), j, none) : ℂ)) ∈ S₁)
    (hu : ∀ s, ∀ l < (o.sh S j).length,
      (fun p : TPoint θ c o => (p.u ((S, 0), j, some (s, l)) : ℂ)) ∈ S₁) :
    Computes S₁ (confSet c o S j) (2 * θ.K m + 1) := by
  have h1 : Computes S₁ {fun p : TPoint θ c o => ((p.u ((S, 0), j, none) *
      expPartial (θ.K m) (p.I.β * totalWeight (p.wt c o)) : ℝ) : ℂ)} 1 := by
    simp only [Complex.ofReal_mul]
    exact cost_mul hn hCK
  have h2 := Computes.biUnion (S := S₁) (k := 1) (Finset.range (o.sh S j).length)
    (T := fun l => {fun p : TPoint θ c o =>
      ((p.u ((S, 0), j, some (false, l)) * totalWeight (p.wt c o) : ℝ) : ℂ)}) fun l hl => by
        simp only [Complex.ofReal_mul]
        exact cost_mul (hu false l (Finset.mem_range.mp hl)) hW
  have h3 := Computes.biUnion (S := S₁) (k := 1) (Finset.range (o.sh S j).length)
    (T := fun l => {fun p : TPoint θ c o => (cfgTime (p.toPoint.x (S, 0) j) l : ℂ)})
    fun l hl => by
      have hl' := Finset.mem_range.mp hl
      rcases isEmpty_or_nonempty (TPoint θ c o) with hem | ⟨⟨p₀⟩⟩
      · exact .of_subset (Set.singleton_subset_iff.mpr (by
          rw [show (fun p : TPoint θ c o => (cfgTime (p.toPoint.x (S, 0) j) l : ℂ)) =
            fun p => (p.I.β : ℂ) from funext fun p => isEmptyElim p]
          exact hβ)) 1
      · have e : (fun p : TPoint θ c o => (cfgTime (p.toPoint.x (S, 0) j) l : ℂ)) =
            fun p => (p.I.β : ℂ) * (p.u ((S, 0), j, some (true, o.pos S j l)) : ℂ) := by
          funext p; rw [(p.time_eq c o hS hj hl').2, Complex.ofReal_mul]
        rw [e]
        exact cost_mul hβ (hu true _ (p₀.time_eq c o hS hj hl').1)
  rw [Finset.card_range, mul_one] at h2 h3
  exact (h1.union (h2.union h3)).le (by omega)

/-- What has to be known to run the program of `cost_theorem_five_final` at the drawn sample. -/
lemma pull_progIn_sub
    (h1 : modelIn (fun p : TPoint θ c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ⊆ S₁)
    (h2 : (fun p : TPoint θ c o => (p.I.β : ℂ)) ∈ S₁)
    (h3 : ∀ k ≤ θ.N, (fun p : TPoint θ c o => p.I.w θ.N k) ∈ S₁)
    (h4 : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m, confSet c o S j ⊆ S₁) :
    pull (TPoint.toPoint (θ := θ) (c := c) (o := o)) (progIn c.toIType o.sh) ⊆ S₁ := by
  rintro z ⟨z', (((h | h) | ⟨k, hk, rfl⟩) | ⟨S, hS, j, hj, l, hl, rfl⟩), rfl⟩
  · exact h1 (pull_modelIn (TPoint.toPoint (θ := θ) (c := c) (o := o)) (fun p => p.I.D)
      (fun p => p.I.A) (fun p => p.I.B) ⟨z', h, rfl⟩)
  · rw [Set.mem_singleton_iff.mp h]; exact h2
  · exact h3 k hk
  · exact h4 S hS j hj (.inr (.inr (Set.mem_biUnion
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)))

/-- **The preparation.** From the inputs `totIn`, the inputs of `cost_theorem_five_final` at the
    drawn sample, and all compared numbers, in at most `drawCost` steps. -/
theorem cost_draw
    (hK : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m, (o.sh S j).length ≤ θ.K m) :
    ComputesRt (totIn c o)
      (pull (TPoint.toPoint (θ := θ) (c := c) (o := o)) (progIn c.toIType o.sh) ∪ cmpIn c o)
      (drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m + c.M)) := by
  set S0 := totIn c o
  have hmod : modelIn (fun p : TPoint θ c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B) ⊆ S0 :=
    fun z hz => .inl (.inl (.inl hz))
  have hβ0 : (fun p : TPoint θ c o => (p.I.β : ℂ)) ∈ S0 := .inl (.inl (.inr (.inl rfl)))
  have hΛi0 : (fun p : TPoint θ c o => (p.I.Λi : ℂ)) ∈ S0 := .inl (.inl (.inr (.inr (.inl rfl))))
  have hE0 : (fun p : TPoint θ c o => (p.I.E : ℂ)) ∈ S0 := .inl (.inl (.inr (.inr (.inr rfl))))
  have hπ0 : (fun _ : TPoint θ c o => (Real.pi : ℂ)) ∈ S0 := .inl (.inr (.inl rfl))
  have hq0 : (fun p : TPoint θ c o => Complex.exp (-(2 * p.I.ϑ : ℝ) * Complex.I)) ∈ S0 :=
    .inl (.inr (.inr (.inl rfl)))
  have hr0 : (fun p : TPoint θ c o => ((Real.exp (-(Real.pi * p.I.t / p.I.b)) : ℝ) : ℂ)) ∈ S0 :=
    .inl (.inr (.inr (.inr rfl)))
  unfold drawCost
  refine (cost_v (fun p : TPoint θ c o => p.I.D) _ _ hmod).bind fun S1 s1 g1 => ?_
  refine (cost_b c o (s1 hβ0) (s1 hΛi0) (s1 hE0) (sub_single.mp g1)).toRt.bind fun S2 s2 g2 => ?_
  have s02 : S0 ⊆ S2 := s1.trans s2
  refine (cost_weight (b := fun p : TPoint θ c o => p.I.b) (ϑ := fun p => p.I.ϑ)
    (t := fun p => p.I.t) (fun p => p.I.b_pos) (fun p => p.I.ϑ_pos) (fun p => p.I.ϑ_le) θ.N
    (g2 (.inr rfl)) (s02 hπ0) (s02 hq0) (s02 hr0)).toRt.bind fun S3 s3 g3 => ?_
  have s03 : S0 ⊆ S3 := s02.trans s3
  refine (cost_cumulative (fun p : TPoint θ c o => p.I.D) (fun p => p.I.A) (fun p => p.I.B)
    (fun p => freq θ.L p.I.β) c.τ (fun p => p.fits.base.dark) (fun p => p.I.β) (θ.K m)
    (hmod.trans s03) (s03 hβ0)).bindA fun S4 s4 g4 => ?_
  have s04 : S0 ⊆ S4 := s03.trans s4
  have c5 := Computes.biUnion (S := S4) (k := θ.Ms m * (2 * θ.K m + 1))
    (frameSet (m := m) c.ι).powerset
    (T := fun S => ⋃ j ∈ Finset.range (θ.Ms m), confSet c o S j) fun S hS => by
      have := Computes.biUnion (S := S4) (k := 2 * θ.K m + 1) (Finset.range (θ.Ms m))
        (T := fun j => confSet c o S j) fun j hj => by
          have hj' := Finset.mem_range.mp hj
          exact cost_conf c o (s04 hβ0) (g4 (.inl (.inl (.inl rfl)))) (g4 (.inl (.inl (.inr rfl))))
            hS hj' (hK S hS j hj') (s04 (.inr ⟨S, hS, j, hj', .inl rfl⟩))
            fun s l hl => s04 (.inr ⟨S, hS, j, hj', .inr ⟨s, l, hl, rfl⟩⟩)
      rwa [Finset.card_range] at this
  rw [Finset.card_powerset, card_frameSet, pow_mul, show 2 ^ 2 = 4 from rfl] at c5
  refine (c5.bind (k' := 0) fun S5 s5 g5 => .of_subset ?_ 0).le (by omega)
  have s05 : S0 ⊆ S5 := s04.trans s5
  have hT : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m, confSet c o S j ⊆ S5 :=
    fun S hS j hj z hz => g5 (Set.mem_biUnion hS
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hz))
  refine Set.union_subset (pull_progIn_sub c o (hmod.trans s05) (s05 hβ0)
    (fun k hk => s5 (s4 (g3 ⟨k, hk, rfl⟩))) hT) ?_
  rintro z (((hz | hz) | hz) | ⟨S, hS, j, hj, hz⟩)
  · exact s5 (s4 (s3 (g2 (.inl hz))))
  · obtain ⟨r, hr, rfl⟩ := hz
    exact s5 (g4 (.inl (.inr ⟨r, hr, rfl⟩)))
  · obtain ⟨b, hb, rfl⟩ := hz
    exact s5 (g4 (.inr ⟨b, hb, rfl⟩))
  · rcases hz with rfl | ⟨l, hl, rfl⟩
    · exact hT S hS j hj (.inl rfl)
    · exact hT S hS j hj (.inr (.inl (Set.mem_biUnion
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)))

end Draw

/-! ## Growth -/

open Folds Par in
/-- The preparation is polynomial in `Q`, with an exponent that depends on `m` only. -/
lemma poly_drawCost (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (M : ℕ), M ≤ m * θ.N →
    (drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m + M) : ℝ) ≤ θ.Q ^ C := by
  have hL := poly_nat_L
  have hN := poly_nat_N
  have hK := poly_K m
  have hM := poly_Ms m
  have h4 := poly_pow4 m
  have key : PolyLe Q fun θ =>
      (drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m * (θ.N + 1)) : ℝ) := by
    unfold drawCost vCost weightCost cumCost baCost
    push_cast
    repeat' first
      | with_reducible assumption
      | with_reducible exact poly_const (by positivity)
      | with_reducible apply PolyLe.add two_le_Q
      | with_reducible apply PolyLe.mul two_le_Q
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun θ M hM => le_trans ?_ (hC θ).2⟩
  have hn : m + M ≤ m * (θ.N + 1) := by
    have : m * (θ.N + 1) = m * θ.N + m := by ring
    omega
  have h5 : 4 ^ (m + M) ≤ 4 ^ (m * (θ.N + 1)) := Nat.pow_le_pow_right (by norm_num) hn
  have h6 : drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m + M) ≤
      drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m * (θ.N + 1)) := by
    unfold drawCost; gcongr
  exact Nat.cast_le.mpr h6

/-! ## The program and its probability -/

/-- **One program for all points of a type**, from the entries of the model and the uniform random
    numbers: it computes `C_AB(t)` to error `δ`, and both sides of all comparisons, in at most
    `Q ^ C` steps. -/
theorem exists_total_program (m : ℕ) : ∃ C : ℕ, ∀ (θ : Par) (c : TType m θ.L θ.N)
    (o : Outcome m θ.L c.τ.a), ∃ (est : TPoint θ c o → ℂ) (k : ℕ),
      ComputesRt (totIn c o) ({est} ∪ cmpIn c o) k ∧ (k : ℝ) ≤ θ.Q ^ C ∧
        ∀ p, ‖est p - p.I.corr‖ ≤ θ.δ := by
  obtain ⟨C₁, h₁⟩ := exists_program m
  obtain ⟨C₂, h₂⟩ := poly_drawCost m
  refine ⟨C₁ + C₂ + 1, fun θ c o => ?_⟩
  have hQ := θ.two_le_Q
  rcases isEmpty_or_nonempty (TPoint θ c o) with hem | ⟨⟨p₀⟩⟩
  · refine ⟨fun p => (p.I.β : ℂ), 0, .of_subset (fun z _ => ?_) 0, by push_cast; positivity,
      fun p => isEmptyElim p⟩
    rw [show z = fun p => (p.I.β : ℂ) from funext fun p => isEmptyElim p]
    exact .inl (.inl (.inr (.inl rfl)))
  have hM : c.M ≤ m * θ.N := by
    have h := Fintype.card_le_of_injective c.P (p₀.fits.base.piv.indep.injective.of_comp)
    simpa using h
  have hK : ∀ S ∈ (frameSet (m := m) c.ι).powerset, ∀ j < θ.Ms m,
      (o.sh S j).length ≤ θ.K m := fun S hS j hj => by
    rw [← (p₀.outcome S hS j hj).1]
    show (List.ofFn _).length ≤ _
    rw [List.length_ofFn]
    exact ((p₀.good S hS).1 j).1
  obtain ⟨est, k, e1, e2, e3⟩ := h₁ θ c.toIType o.sh
  refine ⟨fun p => est p.toPoint, drawCost m θ.L θ.N (θ.K m) (θ.Ms m) (m + c.M) + (k + 0),
    (cost_draw c o hK).bind fun S' s' g' => ?_, ?_, fun p => e3 p.toPoint⟩
  · refine ((e1.comap (TPoint.toPoint (θ := θ) (c := c) (o := o))).mono
      (Set.subset_union_left.trans g') ?_ le_rfl).union
        (.of_subset (Set.subset_union_right.trans g') 0)
    rintro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨est, rfl, rfl⟩
  · push_cast
    have h3 := h₂ θ c.M hM
    have p1 : θ.Q ^ C₁ ≤ θ.Q ^ (C₁ + C₂) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 : θ.Q ^ C₂ ≤ θ.Q ^ (C₁ + C₂) := pow_le_pow_right₀ (by linarith) (by omega)
    have p3 : 0 ≤ θ.Q ^ (C₁ + C₂) := by positivity
    rw [pow_succ]
    nlinarith

/-- Every instance has a type. -/
theorem exists_ttype {L : ℕ} (N : ℕ) (I : Inst m L) : ∃ c : TType m L N, c.Fits I := by
  classical
  obtain ⟨c, hc⟩ := exists_itype N I
  exact ⟨⟨c, decide (I.E + I.D.v ≤ I.Λi + 4 * I.D.v)⟩, hc, by simp⟩

/-- The good event is measurable. -/
lemma Inst.measurableSet_good {θ : Par} (I : Inst m θ.L) {M : ℕ} {P : Fin M → Fin m × Fin θ.N}
    (hP : I.D.Pivots P) (ι : Fin M ↪ Fin θ.L) (T : DarkForm I.D (freq θ.L I.β)) :
    MeasurableSet {x | I.Good hP ι T x} := by
  have hord : ∀ q j, MeasurableSet {x : cfgSpace (Mon m θ.L) (T.a * 2) | (x q j).1 ≤ θ.K m} :=
    fun q j => measurableSet_le ((measurable_cfg fun r => measurable_const).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply q))) measurable_const
  have hsim : ∀ q j, MeasurableSet {x : cfgSpace (Mon m θ.L) (T.a * 2) |
      (x q j).2.2 ∈ simplex (x q j).1 I.β} := fun q j => by
    have h1 : MeasurableSet {c : Cfg (T.a * 2) | c.2.2 ∈ simplex c.1 I.β} :=
      MeasurableSpace.measurableSet_iInf.mpr fun r =>
        measurable_snd (measurableSet_simplex r I.β)
    have h2 : Measurable fun x : cfgSpace (Mon m θ.L) (T.a * 2) => x q j :=
      (measurable_pi_apply j).comp (measurable_pi_apply q)
    exact h2 h1
  have e : {x | I.Good hP ι T x} = ⋂ S ∈ (frameSet (m := m) ι).powerset, {x | T.GoodRun
      (Par.freq_pos I.β_pos) I.E_nonneg I.energy I.herm I.even (I.D.majU (I.D.rot P ι hP.indep))
        θ.τ (θ.Tc m) I.β (θ.ε m) (θ.K m) (θ.Ms m) S x} := by
    ext x; simp [Inst.Good]
  rw [e]
  refine Finset.measurableSet_biInter _ fun S _ => ?_
  have m1 : MeasurableSet {x : cfgSpace (Mon m θ.L) (T.a * 2) | ∀ j, (x (S, 0) j).1 ≤ θ.K m ∧
      (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 I.β} := by
    have : {x : cfgSpace (Mon m θ.L) (T.a * 2) | ∀ j, (x (S, 0) j).1 ≤ θ.K m ∧
        (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 I.β} = ⋂ j, ({x | (x (S, 0) j).1 ≤ θ.K m} ∩
          {x | (x (S, 0) j).2.2 ∈ simplex (x (S, 0) j).1 I.β}) := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => (hord _ j).inter (hsim _ j)
  have m2 : MeasurableSet {x : cfgSpace (Mon m θ.L) (T.a * 2) | gap I.β T.vw / 2 <
      T.den (Par.freq_pos I.β_pos) I.E_nonneg I.energy I.herm I.even θ.τ (θ.Tc m) I.β
        (fun j y => y j) (θ.Ms m) (x (S, 0))} :=
    measurableSet_lt measurable_const ((T.measurable_den (Par.freq_pos I.β_pos) I.E_nonneg
      I.energy I.herm I.even θ.τ (θ.Tc m) I.β (fun j => measurable_pi_apply j) (θ.Ms m)).comp
        (measurable_pi_apply (S, 0)))
  have m3 : MeasurableSet {x : cfgSpace (Mon m θ.L) (T.a * 2) | ‖T.monoEst (Par.freq_pos I.β_pos)
      I.E_nonneg I.energy I.herm I.even (I.D.majU (I.D.rot P ι hP.indep)) θ.τ (θ.Tc m) I.β (θ.Ms m)
        S 0 x - thermalAvg I.D.Ham I.β (mono (I.D.majU (I.D.rot P ι hP.indep)) S)‖ ≤ θ.ε m} :=
    measurableSet_le ((T.measurable_monoEst (Par.freq_pos I.β_pos) I.E_nonneg I.energy I.herm
      I.even _ θ.τ (θ.Tc m) I.β (θ.Ms m) S 0).sub_const _).norm measurable_const
  exact m1.inter (m2.inter m3)

/-- **The good event for the uniform random numbers** has probability at least `1 - η`. -/
theorem Inst.Within.drawn_prob {θ : Par} {I : Inst m θ.L} (hI : I.Within θ)
    {c : TType m θ.L θ.N} (hc : c.Fits I) : 1 - θ.η ≤ (uniLaw (Mon m θ.L)).real
      {u | I.Good hc.base.piv c.ι (DType.form hc.base.dark) (drawn hc u)} := by
  have h := hI.good_prob hc.base.piv c.ι (DType.form hc.base.dark)
  rwa [← map_smpOf I.β_pos, measureReal_def, Measure.map_apply measurable_smpOf
    (I.measurableSet_good hc.base.piv c.ι _), ← measureReal_def] at h

/-- **Theorem 5 from uniform random numbers.** Fix the number `m` of orbitals. There is a constant
    `C` such that for all bounds `θ = (L, X, κ, δ, η)` the following programs `prog c o`, one for
    each combinatorial type, exist.

    * *Count.* The inputs (`totIn`) are the entries of the model, `β`, the bounds `Λi` and `E` on
      the impurity and bath energies, the three elementary values `π`, `e^{-iπ/(Λβ')}` and
      `e^{-πt/β'}`, and uniform random numbers. `prog c o`, and both sides of every comparison whose
      outcome is recorded in `o` or in the choice of `Λ` (`cmpIn`), take at most
      `((L + 2) (2 + X) (2 + log (1/η))) ^ C (16 κ / δ) ^ (C κ)` arithmetic operations and square
      roots.
    * *Correctness.* Every instance with `L` bath modes, `β Λ ≤ X` and `κ(t) ≤ κ` has a type `c`,
      and for each of its types, with probability at least `1 - η` over independent random numbers
      `u`, uniform in `[0, 1]` (`uniLaw`), the program of the type `(c, outcomeOf hc u)` returns
      `C_AB(t)` to error `δ` at `(I, u)`. -/
theorem cost_theorem_five_total (m : ℕ) : ∃ C : ℕ, ∀ θ : Par,
    ∃ prog : ∀ (c : TType m θ.L θ.N) (o : Outcome m θ.L c.τ.a), TPoint θ c o → ℂ,
      (∀ c o, ∃ k : ℕ, ComputesRt (totIn c o) ({prog c o} ∪ cmpIn c o) k ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η))) ^ C *
          (16 * θ.κ / θ.δ) ^ (C * θ.κ)) ∧
      ∀ I : Inst m θ.L, I.Within θ → (∃ c : TType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : TType m θ.L θ.N) (hc : c.Fits I), 1 - θ.η ≤ (uniLaw (Mon m θ.L)).real
          {u | ∃ p : TPoint θ c (outcomeOf hc u),
            p.I = I ∧ p.u = u ∧ ‖prog c (outcomeOf hc u) p - I.corr‖ ≤ θ.δ} := by
  obtain ⟨C, hC⟩ := exists_total_program m
  refine ⟨C, fun θ => ?_⟩
  choose prog k h1 h2 h3 using hC θ
  refine ⟨prog, fun c o => ⟨k c o, h1 c o, by rw [← Q_pow]; exact h2 c o⟩, fun I hI =>
    ⟨exists_ttype θ.N I, fun c hc => ?_⟩⟩
  exact (hI.drawn_prob hc).trans (measureReal_mono fun u hu =>
    ⟨⟨I, u, hc, hI, fun _ _ _ _ => ⟨rfl, rfl⟩, hu⟩, rfl, rfl, h3 c _ _⟩)

/-- **Theorem 5 for short times, from uniform random numbers.** For `t ≤ β'` and `Λ |t| ≤ s` with a
    fixed `s`, at most `((L + 2) (2 + X) (2 + log (1/η)) / δ) ^ C` operations suffice, at every
    temperature with `β Λ ≤ X`; `C` depends on `m` and `s` only. -/
theorem cost_theorem_five_total_short (m : ℕ) (s : ℝ) : ∃ C : ℕ, ∀ θ : Par, θ.κ = 1 + 6 * s ^ 2 →
    ∃ prog : ∀ (c : TType m θ.L θ.N) (o : Outcome m θ.L c.τ.a), TPoint θ c o → ℂ,
      (∀ c o, ∃ k : ℕ, ComputesRt (totIn c o) ({prog c o} ∪ cmpIn c o) k ∧
        (k : ℝ) ≤ ((θ.L + 2) * (2 + θ.X) * (2 + log (1 / θ.η)) / θ.δ) ^ C) ∧
      ∀ I : Inst m θ.L, I.β * I.Λ ≤ θ.X → |I.t| ≤ I.b → I.Λ * |I.t| ≤ s →
        (∃ c : TType m θ.L θ.N, c.Fits I) ∧
        ∀ (c : TType m θ.L θ.N) (hc : c.Fits I), 1 - θ.η ≤ (uniLaw (Mon m θ.L)).real
          {u | ∃ p : TPoint θ c (outcomeOf hc u),
            p.I = I ∧ p.u = u ∧ ‖prog c (outcomeOf hc u) p - I.corr‖ ≤ θ.δ} := by
  obtain ⟨C, hC⟩ := cost_theorem_five_total m
  obtain ⟨C', hC'⟩ := poly_short C s
  refine ⟨C', fun θ hθ => ?_⟩
  obtain ⟨prog, h1, h2⟩ := hC θ
  refine ⟨prog, fun c o => ?_, fun I hX ht hs => h2 I ⟨hX, ?_⟩⟩
  · obtain ⟨k, hk, hk'⟩ := h1 c o
    exact ⟨k, hk, hk'.trans (hC' θ hθ)⟩
  · refine (I.κ_le_of_short ht).trans ?_
    have h0 : 0 ≤ I.Λ * |I.t| := mul_nonneg I.Λ_pos.le (abs_nonneg _)
    have h3 : (I.Λ * I.t) ^ 2 = (I.Λ * |I.t|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hθ, h3]
    have := pow_le_pow_left₀ h0 hs 2
    linarith

end ImpurityComplexity.Jiang
