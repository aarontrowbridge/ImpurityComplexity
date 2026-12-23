import ImpurityComplexity.GappedSquaringModel
import ImpurityComplexity.BitGapped

/-!
# The parts of the program for gapped discrete baths, with squarings only

Bounded programs (`BComputes`) for the pieces: `bcost_keepHQ_sgn` forms the truncated Hamiltonian
for all signs of the levels at once, with the sign bits of the levels as inputs; `bcost_low`
estimates the lowest energy with the power state and projects onto the low energies by the sign
iteration; `bcost_sqExp` evolves by repeated squaring. All values stay bounded by a polynomial in
the data and the dimension, uniformly in the time.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix NormedSpace Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

/-! ## Products and traces -/

section basics

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma bcost_matmul {P Q : Ω → Matrix ι ι ℂ} (hP : mEnt P ⊆ S) (hQ : mEnt Q ⊆ S) {p q : ℝ}
    (hPn : ∀ ω, ‖P ω‖ ≤ p) (hQn : ∀ ω, ‖Q ω‖ ≤ q) (hR : Fintype.card ι * (p * q) ≤ R) :
    BComputes R μ S (mEnt fun ω => P ω * Q ω)
      (Fintype.card ι * Fintype.card ι * (2 * Fintype.card ι + 1)) := by
  have h := BComputes.range (S := S) (R := R) (μ := μ)
    (f := fun p : ι × ι => fun ω => (P ω * Q ω) p.1 p.2) fun a => by
      have e : (fun ω => (P ω * Q ω) a.1 a.2) =
          fun ω => (fun x => P ω a.1 x) ⬝ᵥ (fun x => Q ω x a.2) := by
        funext ω; rw [Matrix.mul_apply']
      rw [e]
      refine bcost_dot (vEnt_sub.mpr fun x => mEnt_sub.mp hP _ _)
        (vEnt_sub.mpr fun x => mEnt_sub.mp hQ _ _) fun ω => ?_
      refine (Finset.sum_le_sum (g := fun _ => p * q) fun x _ => ?_).trans
        ((le_of_eq ?_).trans hR)
      · rw [norm_mul]
        exact mul_le_mul (entry_le (hPn ω) _ _) (entry_le (hQn ω) _ _) (norm_nonneg _)
          ((norm_nonneg _).trans (hPn ω))
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [Fintype.card_prod] at h

lemma bcost_trace {P : Ω → Matrix ι ι ℂ} (hP : mEnt P ⊆ S) {p : ℝ} (hPn : ∀ ω, ‖P ω‖ ≤ p)
    (hR : Fintype.card ι * p ≤ R) :
    BComputes R μ S {fun ω => (P ω).trace} (Fintype.card ι * (0 + 1) + 1) := by
  refine bcost_sum Finset.univ (fun i _ => BComputes.of_subset
    (sub_single.mpr (mEnt_sub.mp hP i i)) 0) fun ω => ?_
  refine (Finset.sum_le_sum (g := fun _ => p) fun i _ => entry_le (hPn ω) i i).trans
    ((le_of_eq ?_).trans hR)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma bcost_conjT {P : Ω → Matrix ι ι ℂ} (hP : mEnt P ⊆ S) {p : ℝ} (hPn : ∀ ω, ‖P ω‖ ≤ p)
    (hR : p ≤ R) : BComputes R μ S (mEnt fun ω => (P ω)ᴴ)
      (Fintype.card ι * Fintype.card ι * 1) := by
  have h := BComputes.range (S := S) (R := R) (μ := μ)
    (f := fun p : ι × ι => fun ω => (P ω)ᴴ p.1 p.2) fun a =>
      .op (.conj (mEnt_sub.mp hP a.2 a.1)) fun ω => by
        show ‖star (P ω a.2 a.1)‖ ≤ R
        rw [norm_star]; exact (entry_le (hPn ω) _ _).trans hR
  rwa [Fintype.card_prod] at h

/-- The sign iteration, two products and five operations per entry in each step. -/
lemma bcost_sgnMat {X : Ω → Matrix ι ι ℂ} (hX : mEnt X ⊆ S) (N : ℕ)
    (hXn : ∀ ω j, ‖sgnMat (X ω) j‖ ≤ 1) (h4 : 4 ≤ R) (hd : (Fintype.card ι : ℝ) ≤ R) :
    BComputes R μ S (mEnt fun ω => sgnMat (X ω) N) (N *
      (Fintype.card ι * Fintype.card ι * (2 * Fintype.card ι + 1) +
        (Fintype.card ι * Fintype.card ι * (2 * Fintype.card ι + 1) +
          Fintype.card ι * Fintype.card ι * 5))) := by
  refine BComputes.loop (T := fun j => mEnt fun ω => sgnMat (X ω) j) N hX fun j _ S₁ _ hj => ?_
  set Y : Ω → Matrix ι ι ℂ := fun ω => sgnMat (X ω) j with hY
  have hY1 : ∀ ω, ‖Y ω‖ ≤ 1 := fun ω => hXn ω j
  have hY2 : ∀ ω, ‖Y ω * Y ω‖ ≤ 1 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (hY1 ω) (hY1 ω) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hY3 : ∀ ω, ‖Y ω * Y ω * Y ω‖ ≤ 1 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (hY2 ω) (hY1 ω) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  refine (bcost_matmul hj hj hY1 hY1 (by simpa using hd)).bind fun S₂ s2 g2 =>
    (bcost_matmul g2 (hj.trans s2) hY2 hY1 (by simpa using hd)).bind fun S₃ s3 g3 => ?_
  have h := BComputes.range (S := S₃) (R := R) (μ := μ) (k := 5)
    (f := fun p : ι × ι => fun ω => sgnMat (X ω) (j + 1) p.1 p.2) fun a => by
      have e : (fun ω => sgnMat (X ω) (j + 1) a.1 a.2) = fun ω =>
          (((1 / 2 : ℚ) : ℂ)) * ((((3 : ℚ) : ℂ)) * Y ω a.1 a.2 - (Y ω * Y ω * Y ω) a.1 a.2) := by
        funext ω
        simp only [sgnMat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hY]; norm_num
      have b1 : ∀ ω, ‖(((3 : ℚ) : ℂ)) * Y ω a.1 a.2‖ ≤ 3 := fun ω => by
        rw [norm_mul]
        have := entry_le (hY1 ω) a.1 a.2
        have h3 : ‖((3 : ℚ) : ℂ)‖ = 3 := by norm_num
        rw [h3]; linarith
      rw [e]
      refine ((bcost_rat (3 : ℚ) (by norm_num; linarith)).bind fun S₄ s4 g4 =>
        (bcost_mul (sub_single.mp g4) (s4 (s3 (s2 (mEnt_sub.mp hj a.1 a.2)))) fun ω =>
          (b1 ω).trans (by linarith)).bind fun S₅ s5 g5 =>
        (BComputes.op (.sub (sub_single.mp g5) (s5 (s4 (mEnt_sub.mp g3 a.1 a.2)))) fun ω =>
          (norm_sub_le _ _).trans ((add_le_add (b1 ω) (entry_le (hY3 ω) a.1 a.2)).trans
            (by linarith))).bind fun S₆ s6 g6 =>
        (bcost_rat (1 / 2 : ℚ) (by norm_num; linarith)).bind fun S₇ s7 g7 =>
          bcost_mul (sub_single.mp g7) (s7 (sub_single.mp g6)) fun ω => ?_).le (le_refl 5)
      have e' := congrFun e ω
      rw [← e']
      exact (entry_le (hXn ω (j + 1)) a.1 a.2).trans (by linarith)
  rwa [Fintype.card_prod] at h

/-- Operations of the evolution by squarings. -/
def evCost (d s R' : ℕ) : ℕ :=
  2 + 2 + (d * ((R' + 2) * (2 * (d + 1) ^ 2)) + s * (d * d * (2 * d + 1)))

/-- **Evolution by repeated squaring, with bounded values.** -/
theorem bcost_sqExp [Nonempty ι] {H : Ω → Matrix ι ι ℂ} {t : Ω → ℝ} (hHS : mEnt H ⊆ S)
    (htS : (fun ω => (t ω : ℂ)) ∈ S) {s R' : ℕ} {T h : ℝ} (hT : ∀ ω, |t ω| ≤ T)
    (hH : ∀ ω, ‖H ω‖ ≤ h) (hs : T * h ≤ 2 ^ s)
    (h2 : ∀ ω, ∀ j ≤ s, ‖sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' j‖ ≤ 2) (h1 : 1 ≤ R)
    (hTR : T ≤ R) (hd : 4 * (Fintype.card ι : ℝ) ≤ R)
    (hdh : Fintype.card ι * (h * (Fintype.card ι * 1)) ≤ R) :
    BComputes R μ S (mEnt fun ω => sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' s)
      (evCost (Fintype.card ι) s R') := by
  have htI : ∀ ω, ‖-(Complex.I * (t ω : ℂ))‖ ≤ T := fun ω => by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hT ω
  have c01 : BComputes R μ S ({fun _ => (0 : ℂ)} ∪ {fun _ => (1 : ℂ)}) 2 := by
    have a := (bcost_rat (S := S) (R := R) (μ := μ) 0 (by simp; linarith)).union
      (bcost_rat 1 (by simpa using h1))
    simpa using a
  have cz : BComputes R μ S {fun ω => -(Complex.I * (t ω : ℂ))} 2 := by
    have e1 : (fun ω => -(Complex.I * (t ω : ℂ))) = fun ω => (-Complex.I) * (t ω : ℂ) := by
      funext ω; ring
    rw [e1]
    exact (bcost_gauss (gauss.neg_mem I_mem_gauss) (by simpa using h1)).bind (k' := 1)
      fun S' a b => bcost_mul (sub_single.mp b) (a htS) fun ω => by
        rw [neg_mul]; exact (htI ω).trans hTR
  refine (c01.union cz).bind fun S₁ s1 g1 => ?_
  have z0 : (fun _ => (0 : ℂ)) ∈ S₁ := g1 (by simp)
  have z1 : (fun _ => (1 : ℂ)) ∈ S₁ := g1 (by simp)
  have hzS : (fun ω => -(Complex.I * (t ω : ℂ))) ∈ S₁ := g1 (by simp)
  have c0 : BComputes R μ S₁ (mEnt fun ω => sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' 0)
      (Fintype.card ι * ((R' + 2) * (2 * (Fintype.card ι + 1) ^ 2))) := by
    refine (BComputes.iUnion (T := fun j : ι => vEnt fun ω => tay R'
      ((-(Complex.I * (t ω : ℂ)) / ((2 ^ s : ℕ) : ℂ)) • H ω) *ᵥ (Pi.single j 1 : ι → ℂ))
      fun j => ?_).mono subset_rfl ?_ le_rfl le_rfl
    · refine bcost_tay hzS (hHS.trans s1) (vEnt_sub.mpr fun i => ?_) (2 ^ s) R' htI hH
        (fun ω => norm_scaled_le ?_) (V := 1) (fun ω => by simp [Pi.norm_single]) h1 hTR
        (by linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]) hdh
      · by_cases hj : i = j
        · subst hj; simpa using z1
        · simpa [Pi.single_apply, hj] using z0
      · refine le_trans ?_ hs
        exact mul_le_mul (hT ω) (hH ω) (norm_nonneg _) ((abs_nonneg _).trans (hT ω))
    · rintro _ ⟨p, rfl⟩
      refine Set.mem_iUnion.mpr ⟨p.2, p.1, ?_⟩
      funext ω
      simp [sqExp]
  refine c0.bind fun S₂ s2 g2 => ?_
  refine BComputes.loop (T := fun j => mEnt fun ω => sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' j)
    s g2 fun j hj S₃ _ g3 => ?_
  simp only [sqExp_succ]
  exact bcost_matmul g3 g3 (fun ω => h2 ω j hj.le) (fun ω => h2 ω j hj.le) (by linarith)

end basics

/-! ## The Hamiltonian for all signs of the levels -/

section data

/-- The sign bit of a level: `1` for `ε_p > 0` and `0` otherwise. -/
noncomputable def sgnBit (D : DiscreteModel m L) (p : Fin L) : ℂ := if 0 < D.ε p then 1 else 0

/-- The level a number of the data belongs to. -/
def lvl : Ix m L → Option (Fin L)
  | .inl _ => none
  | .inr (.inl p) => some p.2
  | .inr (.inr (.inl p)) => some p.2
  | .inr (.inr (.inr p)) => some p

/-- The share of a number of the data in the part for positive (`true`) and for negative levels. -/
noncomputable def wgt (D : DiscreteModel m L) (a : Ix m L) (b : Bool) : ℂ :=
  match lvl a with
  | none => if b then 1 else 0
  | some p => if b then sgnBit D p else 1 - sgnBit D p

/-- With the sign bits, the Hamiltonian is a combination of the data for all signs at once. -/
theorem HQ_sgn (D : DiscreteModel m L) : HQ D = ∑ x : Ix m L × Bool,
    (dat D x.1 * wgt D x.1 x.2) • coef (fun _ => x.2 = true) x.1 := by
  rw [HQ_lin (fun p => 0 < D.ε p) fun _ => Iff.rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, mul_smul, mul_smul, ← smul_add]
  congr 1
  rcases a with p | p | p | p
  · simp [coef, wgt, lvl]
  · by_cases h : 0 < D.ε p.2 <;> simp [coef, wgt, lvl, sgnBit, cs, h]
  · by_cases h : 0 < D.ε p.2 <;> simp [coef, wgt, lvl, sgnBit, cs, h]
  · by_cases h : 0 < D.ε p <;> simp [coef, wgt, lvl, sgnBit, cs, h]

lemma norm_wgt_le (D : DiscreteModel m L) (a : Ix m L) (b : Bool) : ‖wgt D a b‖ ≤ 1 := by
  rcases a with p | p | p | p <;> cases b <;> simp only [wgt, lvl, sgnBit] <;> split_ifs <;> simp

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ}

/-- The input numbers: impurity Hamiltonian, hybridizations, levels, impurity operators, time, and
    the sign bits of the levels. -/
noncomputable def gapInS (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ) : Set (Ω → ℂ) :=
  gapIn D A B t ∪ vEnt fun ω p => sgnBit (D ω) p

lemma bcost_wgt {D : Ω → DiscreteModel m L} (hσ : vEnt (fun ω p => sgnBit (D ω) p) ⊆ S)
    (h1 : 1 ≤ R) (a : Ix m L) (b : Bool) : BComputes R μ S {fun ω => wgt (D ω) a b} 2 := by
  have hc : ∀ q : ℚ, |(q : ℝ)| ≤ 1 → BComputes R μ S {fun _ => (q : ℂ)} 2 := fun q hq =>
    (bcost_rat q (by rw [Complex.norm_ratCast]; exact hq.trans h1)).le (by norm_num)
  have h0 : BComputes R μ S {fun _ => (0 : ℂ)} 2 := by simpa using hc 0 (by simp)
  have h1' : BComputes R μ S {fun _ => (1 : ℂ)} 2 := by simpa using hc 1 (by simp)
  have hp : ∀ p, BComputes R μ S {fun ω => sgnBit (D ω) p} 2 := fun p =>
    .of_subset (sub_single.mpr (vEnt_sub.mp hσ p)) 2
  have hm : ∀ p, BComputes R μ S {fun ω => 1 - sgnBit (D ω) p} 2 := fun p =>
    (bcost_rat (1 : ℚ) (by simpa using h1)).bind (k' := 1) fun S' s1 g1 => by
      have e : (fun ω => 1 - sgnBit (D ω) p) = fun ω => ((1 : ℚ) : ℂ) - sgnBit (D ω) p := by
        funext ω; simp
      rw [e]
      refine .op (.sub (sub_single.mp g1) (s1 (vEnt_sub.mp hσ p))) fun ω => ?_
      refine le_trans ?_ h1
      unfold sgnBit; split_ifs <;> simp
  rcases a with p | p | p | p <;> cases b <;> simp only [wgt, lvl, ite_true, Bool.false_eq_true,
    ite_false]
  exacts [h0, h1', hm _, hp _, hm _, hp _, hm _, hp _]

/-- Operations of the truncated Hamiltonian from the data. -/
def hamCost (I d : ℕ) : ℕ := I * 2 * 4 + d * d * (3 * (I * 2) + 1)

lemma bcost_keepHQ_sgn {D : Ω → DiscreteModel m L} (K : ℕ)
    (hH : mEnt (fun ω => (D ω).Himp) ⊆ S) (hV : mEnt (fun ω => Matrix.of (D ω).V) ⊆ S)
    (hε : vEnt (fun ω p => ((D ω).ε p : ℂ)) ⊆ S) (hσ : vEnt (fun ω p => sgnBit (D ω) p) ⊆ S)
    {c₀ : ℝ} (hdat : ∀ ω a, ‖dat (D ω) a‖ ≤ c₀) (h2 : 2 ≤ R) (hc : c₀ ≤ R)
    (hR : Fintype.card (Ix m L) * (4 * c₀) ≤ R) :
    BComputes R μ S (mEnt fun ω => keep K (HQ (D ω)))
      (hamCost (Fintype.card (Ix m L)) (Fintype.card (Kept m L K))) := by
  have e : (fun ω => keep K (HQ (D ω))) = fun ω => ∑ x : Ix m L × Bool,
      (dat (D ω) x.1 * wgt (D ω) x.1 x.2) • keep K (coef (fun _ => x.2 = true) x.1) := by
    funext ω; rw [HQ_sgn, keep_sum]
  have hxb : ∀ (x : Ix m L × Bool) ω, ‖dat (D ω) x.1 * wgt (D ω) x.1 x.2‖ ≤ c₀ := fun x ω => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_wgt_le _ _ _)).trans (hdat ω x.1)
  have hdc : ∀ a : Ix m L, BComputes R μ S {fun ω => dat (D ω) a} 1 := by
    intro a
    rcases a with p | p | p | p
    · exact .of_subset (sub_single.mpr (mEnt_sub.mp hH p.1 p.2)) 1
    · exact .of_subset (sub_single.mpr (mEnt_sub.mp hV p.1 p.2)) 1
    · exact .op (.conj (mEnt_sub.mp hV p.1 p.2)) fun ω =>
        (hdat ω (.inr (.inr (.inl p)))).trans hc
    · exact .of_subset (sub_single.mpr (vEnt_sub.mp hε p)) 1
  rw [e]
  have h := bcost_lincomb (S := S) (R := R) (μ := μ) (k := 4)
    (x := fun (x : Ix m L × Bool) ω => dat (D ω) x.1 * wgt (D ω) x.1 x.2)
    (Q := fun x => keep K (coef (fun _ => x.2 = true) x.1))
    (fun x => (hdc x.1).mul (bcost_wgt hσ (by linarith) x.1 x.2) fun ω => (hxb x ω).trans hc)
    (fun x i j => gmat_coef _ x.1 i.1 j.1) (c := c₀) (q := 2) hxb
    (fun x i j => (norm_apply_le_l2_opNorm (coef _ x.1) i.1 j.1).trans (norm_coef_le _ x.1)) h2
    (by rw [Fintype.card_prod, Fintype.card_bool]; push_cast; linarith)
  rwa [Fintype.card_prod, Fintype.card_bool] at h

end data

/-! ## The low-energy projection -/

section low

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operations of the low-energy projection: `k` squarings for the lowest energy and `N` steps of
    the sign iteration. -/
def lowCost (d k N : ℕ) : ℕ :=
  bpowCost d k + (d * d * (2 * d + 1) + ((d * (0 + 1) + 1) + (2 + (1 + (d * d * 4 +
    (N * (d * d * (2 * d + 1) + (d * d * (2 * d + 1) + d * d * 5)) + d * d * 2))))))

/-- The start of the sign iteration: a multiple of `θ - H`, where `θ` is `q` above the energy of
    the power state. -/
noncomputable def sgnStart (H : Matrix ι ι ℂ) (c : ℝ) (r : ℕ) (q ρ : ℚ) : Matrix ι ι ℂ :=
  (ρ : ℂ) • (((H * powState c H r).trace + (q : ℂ)) • 1 - H)

/-- **The low-energy projection by squarings, with bounded values.** -/
theorem bcost_low [Nonempty ι] {H : Ω → Matrix ι ι ℂ} (hHS : mEnt H ⊆ S) (c q ρ : ℚ) (k N : ℕ)
    {g h : ℝ} (hg : 0 < g) (hh0 : 0 ≤ h) (hH : ∀ ω, (H ω).IsHermitian) (hHn : ∀ ω, ‖H ω‖ ≤ h)
    (hc : h + g ≤ c) (hq0 : (0 : ℝ) ≤ q) (hqg : (q : ℝ) ≤ g) (hρ0 : (0 : ℝ) ≤ ρ) (hρR : (ρ : ℝ) ≤ R)
    (he : ∀ ω, ‖(H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ)‖ ≤ h + g)
    (hX : ∀ ω j, ‖sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) j‖ ≤ 1)
    (hR : 2 * (Fintype.card ι : ℝ) ^ 2 * (c + 2) ≤ R) (hμ1 : μ * Fintype.card ι ≤ 1)
    (hμg : μ ≤ g) :
    BComputes R μ S (mEnt fun ω => 1 + sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) N)
      (lowCost (Fintype.card ι) k N) := by
  set d := Fintype.card ι with hd
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hdd : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have r1 : (d : ℝ) * (2 * c + 1) ≤ R := by nlinarith
  have r2 : (d : ℝ) * c ≤ R := by nlinarith
  have r3 : (d : ℝ) ≤ R := by nlinarith
  have r4 : 2 * (c + 2) ≤ R := by nlinarith
  have hσn : ∀ ω, ‖powState c (H ω) (2 ^ k)‖ ≤ 1 := fun ω =>
    (powState_props (hH ω) hg ((add_le_add (hHn ω) le_rfl).trans hc) (2 ^ k)).2.2.2
  refine (bcost_powState hHS c k hg hH (fun ω => (add_le_add (hHn ω) le_rfl).trans hc) hc0 r1 hμ1
    hμg).bind fun S₁ s1 g1 => ?_
  refine (bcost_matmul (hHS.trans s1) g1 hHn hσn (by rw [← hd]; nlinarith)).bind
    fun S₂ s2 g2 => ?_
  refine (bcost_trace g2 (p := h) (fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (hHn ω) (hσn ω) (norm_nonneg _) hh0).trans (mul_one h).le))
    (by rw [← hd]; nlinarith)).bind fun S₃ s3 g3 => ?_
  have hHS₃ : mEnt H ⊆ S₃ := hHS.trans (s1.trans (s2.trans s3))
  -- the threshold
  have cθ : BComputes R μ S₃ {fun ω => (H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ)} 2 :=
    (bcost_rat q (by rw [Complex.norm_ratCast, abs_of_nonneg hq0]; linarith)).bind (k' := 1)
      fun S' a b => bcost_add (a (sub_single.mp g3)) (sub_single.mp b) fun ω =>
        (he ω).trans (by linarith)
  refine cθ.bind fun S₄ s4 g4 => ?_
  refine (bcost_rat ρ (by rw [Complex.norm_ratCast, abs_of_nonneg hρ0]; exact hρR)).bind
    fun S₅ s5 g5 => ?_
  -- the start
  have cX : BComputes R μ S₅ (mEnt fun ω => sgnStart (H ω) c (2 ^ k) q ρ) (d * d * 4) := by
    have h := BComputes.range (S := S₅) (R := R) (μ := μ) (k := 4)
      (f := fun p : ι × ι => fun ω => sgnStart (H ω) c (2 ^ k) q ρ p.1 p.2) fun p => by
        have e : (fun ω => sgnStart (H ω) c (2 ^ k) q ρ p.1 p.2) = fun ω => (ρ : ℂ) *
            (((if p.1 = p.2 then 1 else 0 : ℚ) : ℂ) *
              ((H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ)) - H ω p.1 p.2) := by
          funext ω
          simp only [sgnStart, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp
        have b1 : ∀ ω, ‖((if p.1 = p.2 then 1 else 0 : ℚ) : ℂ) *
            ((H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ))‖ ≤ h + g := fun ω => by
          split_ifs
          · rw [Rat.cast_one, one_mul]; exact he ω
          · rw [Rat.cast_zero, zero_mul, norm_zero]; linarith
        rw [e]
        refine ((bcost_rat _ ?_).bind fun S₆ s6 g6 =>
          (bcost_mul (sub_single.mp g6) (s6 (s5 (sub_single.mp g4))) fun ω =>
            (b1 ω).trans (by linarith)).bind fun S₇ s7 g7 =>
          (BComputes.op (.sub (sub_single.mp g7)
            (s7 (s6 (s5 (s4 (mEnt_sub.mp hHS₃ p.1 p.2)))))) fun ω =>
              (norm_sub_le _ _).trans ((add_le_add (b1 ω) (entry_le (hHn ω) p.1 p.2)).trans
                (by linarith))).bind fun S₈ s8 g8 =>
          bcost_mul (s8 (s7 (s6 (sub_single.mp g5)))) (sub_single.mp g8) fun ω => ?_).le
            (le_refl 4)
        · split_ifs <;> simp <;> linarith
        · have e' := congrFun e ω
          rw [← e']
          exact (entry_le (hX ω 0) p.1 p.2).trans (by linarith)
    rwa [Fintype.card_prod] at h
  refine cX.bind fun S₆ s6 g6 => ?_
  refine (bcost_sgnMat g6 N hX (by linarith) (by rw [← hd]; exact r3)).bind fun S₇ s7 g7 => ?_
  have h := BComputes.range (S := S₇) (R := R) (μ := μ) (k := 2)
    (f := fun p : ι × ι => fun ω => (1 + sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) N) p.1 p.2)
      fun p => by
        have e : (fun ω => (1 + sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) N) p.1 p.2) = fun ω =>
            ((if p.1 = p.2 then 1 else 0 : ℚ) : ℂ) +
              sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) N p.1 p.2 := by
          funext ω
          simp only [Matrix.add_apply, Matrix.one_apply]
          split_ifs <;> simp
        rw [e]
        have b1 : ‖((if p.1 = p.2 then 1 else 0 : ℚ) : ℂ)‖ ≤ 1 := by split_ifs <;> simp
        exact (bcost_rat _ (b1.trans (by linarith))).bind (k' := 1) fun S' a b =>
          bcost_add (sub_single.mp b) (a (mEnt_sub.mp g7 p.1 p.2)) fun ω =>
            (norm_add_le _ _).trans ((add_le_add b1 (entry_le (hX ω N) p.1 p.2)).trans
              (by linarith))
  rwa [Fintype.card_prod] at h

end low

end ImpurityComplexity.Quench
