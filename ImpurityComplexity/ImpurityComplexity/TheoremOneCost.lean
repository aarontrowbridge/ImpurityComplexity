import ImpurityComplexity.Folds
import ImpurityComplexity.AxisRule
import ImpurityComplexity.QuenchCounter
import ImpurityComplexity.TaylorEvolution

/-!
# The number of operations in Theorem 1

The correlator of the auxiliary model is a quotient of two products of matrix exponentials of dimension
`N = 4^((P + 1) m (M + 1))`. This file bounds the generators, computes their entries from the input
numbers and applies `Arith.evolution_cost`.

`partition_lower`: the partition function is at least `exp(-β‖h₀‖)`, so the quotient is stable.
`theorem_one_cost`: the correlators of a continuous bath are computed up to `2δ` in at most
`N³ ((J + 1)(P + 1)(1 + B) W/δ)^K` operations, `M ≤ K log²(W/δ)`.
`theorem_one_cost_exp`: the same bound as `exp(K (P + 1) log²(W/δ)) ((J + 1)(1 + B))^K`.

The model of computation is that of `ArithmeticCost`: exact arithmetic, one program for all impurities.
The program may depend on `Γ`, `P`, `β`, `T`, `δ`, `B`, the number of steps and the kind of each operator
(side, parity, fold), not on the entries of the matrices or on the times.
-/

/-! ## Constant matrices -/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix hiding ext
open Thermofield Exchange Folds
open scoped Kronecker

section
variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

lemma gsum {α : Type*} {s : Finset α} {f : α → ℂ} (h : ∀ a ∈ s, f a ∈ gauss) : ∑ a ∈ s, f a ∈ gauss :=
  Subring.sum_mem _ h

lemma g_ite {p : Prop} [Decidable p] {a b : ℂ} (ha : a ∈ gauss) (hb : b ∈ gauss) :
    (if p then a else b) ∈ gauss := by split_ifs <;> assumption
lemma g_neg1 : (-1 : ℂ) ∈ gauss := gauss.neg_mem gauss.one_mem
lemma g_pow (k : ℕ) : (-1 : ℂ) ^ k ∈ gauss := gauss.pow_mem g_neg1 k

namespace GMat

lemma mul {X Y : Matrix n n ℂ} (hX : GMat X) (hY : GMat Y) : GMat (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact gsum fun k _ => gauss.mul_mem (hX i k) (hY k j)
lemma smul {X : Matrix n n ℂ} {c : ℂ} (hc : c ∈ gauss) (hX : GMat X) : GMat (c • X) := fun i j =>
  gauss.mul_mem hc (hX i j)
lemma sub {X Y : Matrix n n ℂ} (hX : GMat X) (hY : GMat Y) : GMat (X - Y) := fun i j =>
  gauss.sub_mem (hX i j) (hY i j)
lemma neg {X : Matrix n n ℂ} (hX : GMat X) : GMat (-X) := fun i j => gauss.neg_mem (hX i j)
lemma sum {α : Type*} {s : Finset α} {X : α → Matrix n n ℂ} (h : ∀ a, GMat (X a)) :
    GMat (∑ a ∈ s, X a) := fun i j => by rw [Matrix.sum_apply]; exact gsum fun a _ => h a i j
lemma one : GMat (1 : Matrix n n ℂ) := fun i j => by
  rw [Matrix.one_apply]; exact g_ite gauss.one_mem gauss.zero_mem
lemma kron {X : Matrix n n ℂ} {Y : Matrix n' n' ℂ} (hX : GMat X) (hY : GMat Y) :
    GMat (X ⊗ₖ Y) := fun i j => gauss.mul_mem (hX i.1 j.1) (hY i.2 j.2)
lemma T {X : Matrix n n ℂ} (hX : GMat X) : GMat Xᵀ := fun i j => hX j i
lemma H {X : Matrix n n ℂ} (hX : GMat X) : GMat Xᴴ := fun i j => star_mem_gauss (hX j i)
lemma single (i j : n) : GMat (Matrix.single i j (1 : ℂ)) := fun a b => by
  rw [Matrix.single_apply]; exact g_ite gauss.one_mem gauss.zero_mem
lemma jw {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) : GMat (jw p) := fun S T => by
  rw [ImpurityComplexity.jw]; exact g_ite (g_pow _) gauss.zero_mem
lemma parity {κ : Type*} [Fintype κ] [LinearOrder κ] : GMat (parity κ) := fun S T => by
  rw [ImpurityComplexity.parity, diagonal_apply]; exact g_ite (g_pow _) gauss.zero_mem

lemma sl {X : Matrix n n ℂ} (hX : GMat X) : GMat (sl X) := hX.kron .one
lemma sr {X : Matrix n n ℂ} (hX : GMat X) : GMat (sr X) := GMat.one.kron hX.T
lemma sp {X : Matrix n n ℂ} (hX : GMat X) : GMat (sp X) := hX.kron hX.T
lemma Pr {p : ℕ} {M : Fin p → Matrix n n ℂ} (h : ∀ j, GMat (M j)) : GMat (Pr M) := fun _ _ =>
  Subring.prod_mem _ fun j _ => h j _ _
lemma dr {p : ℕ} {Q X : Matrix n n ℂ} (hQ : GMat Q) (hX : GMat X) (o : Bool) (k : Fin p) :
    GMat (dr Q o k X) := .Pr fun j => by unfold dc; split_ifs; exacts [hX, hQ, .one]
lemma ext {κ : Type*} [Fintype κ] [LinearOrder κ] {X : Matrix n n ℂ} (hX : GMat X) :
    GMat (ext κ X) := hX.kron .one
lemma ef {κ : Type*} [Fintype κ] [LinearOrder κ] {Q : Matrix n n ℂ} (hQ : GMat Q) (k : κ) :
    GMat (ef Q k) := hQ.kron (.jw k)
lemma efd {κ : Type*} [Fintype κ] [LinearOrder κ] {Q : Matrix n n ℂ} (hQ : GMat Q) (k : κ) :
    GMat (efd Q k) := hQ.kron (GMat.jw k).H

variable {m P : ℕ}

lemma eo {A : IOp m} (hA : GMat A) (left o : Bool) : GMat (eo A left o) := by
  cases left
  · cases o
    · exact hA.sr
    · exact (GMat.parity.sp).mul hA.sr
  · exact hA.sl
lemma dd (α : Fin m) (b : Bool) : GMat (dd α b) := by
  cases b
  · exact .jw α
  · exact (GMat.jw α).H
lemma lgen {h : IOp m} (hh : GMat h) (re : Bool) : GMat (lgen re h) := by
  cases re
  · exact hh.sl.neg
  · exact .smul (gauss.neg_mem I_mem_gauss) (hh.sl.sub hh.sr)
lemma LF {κ : Type*} [Fintype κ] [DecidableEq κ] {Q X : Matrix κ κ ℂ} (hQ : GMat Q) (hX : GMat X)
    (re : Bool) : GMat (LF P Q re X) :=
  .sum fun _ => .smul (g_ite gauss.one_mem gauss.zero_mem) (hQ.dr hX _ _)

end GMat

end

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-! ## A lower bound for the partition function -/

section partition

section peierls
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Peierls' inequality `∑ e^{-β H_ii} ≤ tr e^{-βH}`. -/
lemma peierls {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    ∑ i, Real.exp (-β * (H i i).re) ≤ (heat H (β : ℂ)).trace.re := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  set E := hH.eigenvalues
  have h2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have h1 : Vᴴ * V = 1 := mul_eq_one_comm.mp h2
  have hs : H = V * diagonal (fun i => (E i : ℂ)) * Vᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have he : heat H (β : ℂ) = V * diagonal (fun i => ((Real.exp (-β * E i) : ℝ) : ℂ)) * Vᴴ := by
    have e1 : (β : ℂ) • -H = V * diagonal (fun i => ((-β * E i : ℝ) : ℂ)) * V⁻¹ := by
      have e2 : (diagonal fun i => ((-β * E i : ℝ) : ℂ)) =
          (-β : ℂ) • diagonal fun i => (E i : ℂ) := by
        rw [← diagonal_smul]; congr 1; funext i; simp
      rw [Matrix.inv_eq_right_inv h2, e2, Matrix.mul_smul, Matrix.smul_mul, ← hs, smul_neg, neg_smul]
    rw [heat, e1, Matrix.exp_conj _ _ ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal,
      Matrix.inv_eq_right_inv h2]
    congr 3
    funext i
    rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
    exact Pi.coe_exp _ _
  have hd : ∀ (f : n → ℝ) (i : n), ((V * diagonal (fun k => (f k : ℂ)) * Vᴴ) i i).re =
      ∑ k, Complex.normSq (V i k) * f k := by
    intro f i
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (V * diagonal fun k => (f k : ℂ)) i k * Vᴴ k i =
        ((Complex.normSq (V i k) * f k : ℝ) : ℂ) := by
      rw [Matrix.mul_diagonal, conjTranspose_apply]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]; ring
    rw [this, Complex.ofReal_re]
  have hone : ∀ i, ∑ k, Complex.normSq (V i k) = 1 := by
    intro i
    have := hd (fun _ => 1) i
    have e3 : (diagonal fun _ : n => ((1 : ℝ) : ℂ)) = 1 := by simp
    rw [e3, Matrix.mul_one, h2] at this
    simpa using this.symm
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, he, hd]
  have hHi : (H i i).re = ∑ k, Complex.normSq (V i k) * E k := by
    conv_lhs => rw [hs]
    exact hd E i
  have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun k => Complex.normSq (V i k))
    (p := fun k => -β * E k) (fun k _ => Complex.normSq_nonneg _) (hone i) (fun _ _ => trivial)
  simp only [smul_eq_mul] at this
  rw [hHi, Finset.mul_sum]
  convert this using 2
  exact Finset.sum_congr rfl fun k _ => by ring

end peierls

variable {m L : ℕ} (D : DiscreteModel m L)

lemma c₀_diag (p : Fin L) (R : Finset (Fin L)) : D.c₀ p R R = 0 := by
  have h : jw p R R = 0 := by
    rw [jw, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h1 (h2 ▸ Finset.mem_insert_self p R)
  rw [DiscreteModel.c₀]
  split_ifs
  · exact h
  · rw [conjTranspose_apply, h, star_zero]

lemma HW_diag (h : IOp m) (S : Finset (Fin m)) (R : Finset (Fin L)) :
    HW D h (fun _ => 1) (S, R) (S, R) = h S S + eB D R := by
  have h1 : ∀ α : Fin m, ((d α)ᴴ * D.B α : Matrix (Occ m L) (Occ m L) ℂ) (S, R) (S, R) = 0 := by
    intro α
    have : (d α)ᴴ * D.B α = ∑ p, D.V α p • (((jw α)ᴴ * parity (Fin m)) ⊗ₖ D.c₀ p) := by
      rw [DiscreteModel.B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_smul, d, imp, DiscreteModel.c, conjTranspose_kronecker, conjTranspose_one,
        ← mul_kronecker_mul, Matrix.one_mul]
    rw [this, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.smul_apply, kronecker_apply, c₀_diag, mul_zero, smul_zero]
  have h2 : ∀ α : Fin m, ((D.B α)ᴴ * d α : Matrix (Occ m L) (Occ m L) ℂ) (S, R) (S, R) = 0 := by
    intro α
    have : (D.B α)ᴴ * d α = ((d α)ᴴ * D.B α)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [this, conjTranspose_apply, h1, star_zero]
  have h3 : HD D (fun _ => 1) (S, R) (S, R) = 0 := by
    rw [HD, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1, h2]; simp
  rw [HW, Matrix.add_apply, Matrix.add_apply, h3, add_zero, Hbath_diag, imp, kronecker_apply,
    kronecker_apply]
  simp

/-- **Lower bound for the partition function** of impurity and bath relative to the bath. -/
theorem partition_lower {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m} (hh : h₀.IsHermitian) :
    Real.exp (-β * ‖h₀‖) ≤ (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have hb := Zb_pos D β
  rw [← div_eq_inv_mul, le_div_iff₀ hb]
  refine le_trans ?_ (peierls (herm_HW D hh _) β)
  rw [Fintype.sum_prod_type]
  have h1 : ∀ S : Finset (Fin m), Real.exp (-β * ‖h₀‖) * Zb D β ≤
      ∑ R, Real.exp (-β * (HW D h₀ (fun _ => 1) (S, R) (S, R)).re) := by
    intro S
    rw [Zb, Finset.mul_sum]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [← Real.exp_add, HW_diag, Complex.add_re, Complex.ofReal_re]
    refine Real.exp_le_exp.mpr ?_
    have := (Complex.re_le_norm (h₀ S S)).trans (norm_apply_le_l2_opNorm h₀ S S)
    nlinarith
  refine (h1 ∅).trans (Finset.single_le_sum (f := fun S : Finset (Fin m) =>
    ∑ R, Real.exp (-β * (HW D h₀ (fun _ => 1) (S, R) (S, R)).re))
    (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ ∅))

/-! ## Sizes of numerator and denominator -/

section sizes
variable {P : ℕ} {β : ℝ} {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The denominator of the auxiliary correlator is not small, the numerator at most twice as large. -/
theorem auxValF_bounds {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hβ : 0 < β) (l : List (FStep m P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ} (hT : (l.map fun s => s.t).sum ≤ T)
    (hη : 0 ≤ η) (hc : Fam.Close (physFam D) G' β T η)
    (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValF G' β h₀ l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hW
  set Z : ℝ := (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hs0 : ∀ l' : List (FStep m P), 0 ≤ (l'.map fun s => s.t).sum := fun l' =>
    List.sum_nonneg (by intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
  have hexp : Real.exp (η * W ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds (by positivity : 0 ≤ η * W ^ 2) hsmall
    linarith
  have main : ∀ l' : List (FStep m P), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      (l'.map fun s => s.t).sum ≤ T →
      ‖auxValF G' β h₀ l' - sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤ Z * (1 / 3) ∧
        ‖sgnF l' * (Cw D l' * thermal D β h₀).trace‖ ≤ Z := by
    intro l' hl' hT'
    have h0 := hs0 l'
    have h1 := exchange (contourF D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_boundF D G' H hh hβ l' hl') (kb_contourF D G' hc hη hβ.le H l' hT')
    rw [contourF_value, small_eq_auxF] at h1
    constructor
    · refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hexp) hZpos.le)
      rw [Wt_contourF]
      have : (4 * m * (P + 1) * ((l'.map fun s => s.t).sum + β)) ^ 2 ≤ W ^ 2 := by
        rw [hW]; gcongr
      gcongr
    · rw [← contourF_value D G' h₀ H hβ.le l']
      exact sys_boundF D G' H hh hβ l' hl' _ (bare_sysWord _)
  obtain ⟨a1, a2⟩ := main l hl hT
  obtain ⟨b1, -⟩ := main [] (by simp) (by simpa using (hs0 l).trans hT)
  have e0 : sgnF ([] : List (FStep m P)) * (Cw D ([] : List (FStep m P)) * thermal D β h₀).trace =
      (Z : ℂ) := by
    have h2 : sgnF ([] : List (FStep m P)) = 1 := rfl
    rw [h2, one_mul, Cw_nil, Matrix.one_mul, thermal, trace_smul, smul_eq_mul, him, hZ]
    push_cast; rfl
  rw [e0] at b1
  have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZpos.le]
  have c1 : 2 / 3 * Z ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
    have := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m P)))
    rw [hZn, norm_sub_rev] at this
    linarith
  have c2 : ‖auxValF G' β h₀ l‖ ≤ 4 / 3 * Z := by
    have := norm_le_norm_add_norm_sub' (auxValF G' β h₀ l)
      (sgnF l * (Cw D l * thermal D β h₀).trace)
    linarith
  have c3 := partition_lower D hβ.le hh
  exact ⟨by linarith, by linarith⟩

end sizes

end partition

/-! ## The quadrature rule with bounds on nodes and weights -/

section nodes

/-- Theorem 1 together with the sizes that enter the cost: nodes, weights and the denominator. -/
theorem rule_folds {m : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, |p.1.im| ≤ |p.1.re| ∧
          ‖p.1‖ ≤ Real.exp (K * Real.log (4 * m * (P + 1) * (T + β) / δ))) ∧
        mass Γ q ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (h₀ : IOp m) (l : List (FStep m P)), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          (∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) → (l.map fun s => s.t).sum ≤ T →
          ∃ c, IsCorrF Γ β T h₀ l c ∧ ‖auxCorrF (ruleFam Γ q) β h₀ l - c‖ ≤ δ ∧
            Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ ∧
            ‖auxValF (ruleFam Γ q) β h₀ l‖ ≤
              2 * ‖auxValF (ruleFam Γ q) β h₀ ([] : List (FStep m P))‖ := by
  have hi : Integrable fun x : ℝ => Γ x := by
    obtain ⟨_, -, hq⟩ := quadrature G
    obtain ⟨_, -, -, -, h⟩ := hq (1 / 4) (by norm_num) (by norm_num)
    have := (h (fun _ => 1) ⟨differentiableOn_const _, fun _ _ _ => by simp⟩).1
    simpa using this
  obtain ⟨_, -, hex⟩ := theorem_one_folds G hp
  obtain ⟨K, hK, hq⟩ := quadrature G
  refine ⟨25 * K, by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hW0 : 0 < W := by linarith
  set ε : ℝ := δ / (8 * W ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    rw [hε, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨q, h1, h2, h3, h4⟩ := hq ε hε0 hε1
  have hx : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  have hx0 : 0 < W / δ := by positivity
  have hlog : Real.log (1 / ε) ≤ 5 * Real.log (W / δ) := by
    have e : (5 : ℝ) * Real.log (W / δ) = Real.log ((W / δ) ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have e2 : 1 / ε = 8 * W ^ 2 / δ := by rw [hε, one_div_div]
    have e4 : (8 : ℝ) ≤ (W / δ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    have e5 : W ^ 2 / δ ≤ (W / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff_of_pos_left (by positivity) hδ (by positivity)]
      nlinarith
    calc 1 / ε = 8 * (W ^ 2 / δ) := by rw [e2]; ring
      _ ≤ (W / δ) ^ 3 * (W / δ) ^ 2 := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hl0 : 0 ≤ Real.log (W / δ) := Real.log_nonneg (by linarith)
  have hK5 : K * Real.log (1 / ε) ≤ 25 * K * Real.log (W / δ) := by
    calc _ ≤ K * (5 * Real.log (W / δ)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK.le hl0]
  refine ⟨q, ?_, fun p hp => ⟨(dom_sub G.zero_mem G.σ_pos G.σ_le (h2 p hp).1).le,
    (h2 p hp).2.2.trans (Real.exp_le_exp.mpr hK5)⟩, h3.trans hK5, fun h₀ l H hh hl hlT => ?_⟩
  · refine h1.trans ?_
    calc K * Real.log (1 / ε) ^ 2 ≤ K * (5 * Real.log (W / δ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hη : (0 : ℝ) ≤ 2 * ε := by positivity
  have hval : 2 * ε * W ^ 2 = δ / 4 := by rw [hε]; field_simp; norm_num
  have hc : ∀ (L : ℕ) (D : DiscreteModel m L), Approximates D Γ β T ε →
      Fam.Close (physFam D) (ruleFam Γ q) β T (2 * ε) := by
    intro L D hD α α' s u hs hsT hu huβ
    have a1 := hD α α' s u hs hsT hu huβ
    obtain ⟨-, a2⟩ := h4 _ (adm_kernel hu huβ hs)
    have a3 : ‖KΓ Γ β s u α α' - (ruleFam Γ q).K β α α' s u‖ ≤ ε := by
      rw [ruleFam_K, ← Matrix.sub_apply]
      exact (norm_apply_le_l2_opNorm _ α α').trans a2
    calc _ = ‖((ruleFam Γ q).K β α α' s u - KΓ Γ β s u α α') +
          (KΓ Γ β s u α α' - (physFam D).K β α α' s u)‖ := by congr 1; ring
      _ ≤ ε + ε := norm_add_le_of_le (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
      _ = _ := by ring
  have hsm : 2 * ε * W ^ 2 ≤ 1 / 4 := by rw [hval]; linarith
  obtain ⟨_, -, -, hex⟩ := hex P β T δ hβ hT hδ hδ2 hW
  obtain ⟨c, hcorr, -, -⟩ := hex h₀ l H hh hl hlT
  refine ⟨c, hcorr, ?_, ?_⟩
  · refine le_of_forall_pos_le_add fun κ hκ => ?_
    obtain ⟨ε', hε', h⟩ := hcorr κ hκ
    obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) (lt_min hε' hε0)
    have a1 := (folds (ruleFam Γ q) D H hh hβ l hl hlT hη (hc L D (hD.mono (min_le_right _ _)))
      hsm).2
    rw [← hWdef, hval] at a1
    have a2 := h L D (hD.mono (min_le_left _ _))
    calc _ = ‖(auxCorrF (ruleFam Γ q) β h₀ l - corrF D β h₀ l) + (corrF D β h₀ l - c)‖ := by
          congr 1; ring
      _ ≤ 4 * (δ / 4) + κ := norm_add_le_of_le a1 a2
      _ = _ := by ring
  · obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) hε0
    exact auxValF_bounds D (ruleFam Γ q) H hh hβ l hl hlT hη (hc L D hD) hsm

end nodes

section generator

variable {m P : ℕ}

lemma g_co (re : Bool) (k : Fin 4) : co re k ∈ gauss := by
  have h1 := I_mem_gauss
  have h2 := gauss.neg_mem h1
  have h3 := g_neg1
  have h4 := gauss.one_mem
  have h5 := gauss.zero_mem
  cases re <;> fin_cases k <;> simp [co, *]

/-! ## The generator is a combination of constant matrices -/

variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- The auxiliary modes on all folds. -/
abbrev Mode (P : ℕ) (J : Type*) := Lex (Fin (P + 1) × Lex (J ⊕ J))

/-- The impurity part of the generator, as a linear map. -/
noncomputable def impPart (P m : ℕ) (κ : Type*) [Fintype κ] [LinearOrder κ] (re : Bool) : IOp m →ₗ[ℂ]
    Matrix ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ)
      ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ) ℂ where
  toFun h := ext _ (LF P (sp (pp m)) re (lgen re h))
  map_add' h h' := by
    have : lgen re (h + h') = lgen re h + lgen re h' := by
      cases re
      · simp only [lgen, sl_add]; simp [add_comm]
      · simp only [lgen, sl_add, sr_add, ite_true, ← smul_add]; congr 1; abel
    rw [this, ← ext_add]; congr 1
    simp only [LF, dr_add, smul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    have : lgen re (c • h) = c • lgen re h := by
      cases re
      · simp [lgen, sl_smul]
      · simp only [lgen, sl_smul, sr_smul, ite_true, ← smul_sub]; rw [smul_comm]
    rw [this, RingHom.id_apply, ← ext_smul]; congr 1
    simp only [LF, dr_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The external operator of a step, as a linear map. -/
noncomputable def opPart (P m : ℕ) (κ : Type*) [Fintype κ] [LinearOrder κ] (left o : Bool)
    (k : Fin (P + 1)) : IOp m →ₗ[ℂ]
    Matrix ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ)
      ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ) ℂ where
  toFun A := ext _ (dr (sp (pp m)) o k (eo A left o))
  map_add' A A' := by
    have : eo (A + A') left o = eo A left o + eo A' left o := by
      cases left <;> cases o <;> simp [eo, eop, sl_add, sr_add, tw, mul_add]
    rw [this, dr_add, ext_add]
  map_smul' c A := by
    have : eo (c • A) left o = c • eo A left o := by
      cases left <;> cases o <;> simp [eo, eop, sl_smul, sr_smul, tw]
    rw [this, dr_smul, ext_smul]; rfl

/-- The impurity operator of a coupling. -/
noncomputable def cplOp (P m : ℕ) (κ : Type*) [Fintype κ] [LinearOrder κ]
    (c : Fin ((P + 1) * (4 * m))) :
    Matrix ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ)
      ((Fin (P + 1) → Finset (Fin m) × Finset (Fin m)) × Finset κ) ℂ :=
  ext _ (dr (sp (pp m)) true (decF c).1
    (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true))

/-- Amplitude emitted by a coupling. -/
noncomputable def ampX (c : Fin ((P + 1) * (4 * m))) : Mode P J → ℂ :=
  fx G' (decF c).1 (Fam.ty (dec (decF c).2).1) (dec (decF c).2).2 1 0 0
/-- Amplitude absorbed by a coupling. -/
noncomputable def ampY (β : ℝ) (re : Bool) (c : Fin ((P + 1) * (4 * m))) : Mode P J → ℂ :=
  fy G' β re (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2
/-- Prefactor of a coupling. -/
noncomputable def pre (lam : Fin m → ℂ) (re : Bool) (c : Fin ((P + 1) * (4 * m))) : ℂ :=
  clF lam re (decF c).1 (dec (decF c).2)

lemma auxGenF_eq (β : ℝ) (re : Bool) (h : IOp m) (lam : Fin m → ℂ) : auxGenF G' P β re h lam =
    impPart P m (Mode P J) re h +
      ((∑ k, fz G' P re k • (efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)) +
      ((∑ p : Fin ((P + 1) * (4 * m)) × Mode P J, pre lam re p.1 •
          (ampX G' p.1 p.2 • (cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2))) +
        ∑ p : Fin ((P + 1) * (4 * m)) × Mode P J, (pre lam re p.1 * ampY G' β re p.1 p.2) •
          (cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, auxGenF, add_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun c _ => ?_))
  rw [ext_smul, smul_mul_assoc, mul_add, smul_add, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [mul_smul_comm]; rfl
  · rw [mul_smul_comm, smul_smul]; rfl

end generator

section size

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## Norm of the generator -/

lemma pp_conj : (sp (pp m))ᴴ = sp (pp m) := by
  rw [sp, conjTranspose_kronecker, parity_conj]
  congr 1
  ext i j; exact congrFun (congrFun parity_conj j) i

lemma norm_Prsp : ‖Pr fun _ : Fin (P + 1) => sp (pp m)‖ ≤ 1 := by
  refine norm_le_one_of_unitary ?_
  rw [Pr_conj, Pr_mul]
  simp only [pp_conj, sp_sq pp_isParity]
  exact Pr_one

lemma norm_eo_le (A : IOp m) (left o : Bool) : ‖eo A left o‖ ≤ ‖A‖ := by
  have h : ‖sr A‖ ≤ ‖A‖ := (norm_sr_le A).trans (Quench.norm_T A)
  cases left
  · cases o
    · exact h
    · refine (norm_mul_le (sp (pp m)) (sr A)).trans ?_
      exact (mul_le_mul (norm_sp_le pp_isParity parity_conj) h (norm_nonneg _) zero_le_one).trans
        (one_mul _).le
  · exact norm_sl_le A

lemma norm_opPart_le (κ : Type*) [Fintype κ] [LinearOrder κ] (left o : Bool) (k : Fin (P + 1))
    (A : IOp m) : ‖opPart P m κ left o k A‖ ≤ ‖A‖ :=
  (norm_ext_le _).trans ((norm_dr_le _ _ (sp_sq pp_isParity) pp_conj _).trans (norm_eo_le _ _ _))

lemma norm_cplOp_le (κ : Type*) [Fintype κ] [LinearOrder κ] (c : Fin ((P + 1) * (4 * m))) :
    ‖cplOp P m κ c‖ ≤ 1 :=
  (norm_opPart_le κ (lft (dec (decF c).2).1) true (decF c).1 _).trans (norm_dd _ _)

lemma norm_lgen_le (re : Bool) (h : IOp m) : ‖lgen re h‖ ≤ 2 * ‖h‖ := by
  have h1 := norm_sl_le h
  have h2 : ‖sr h‖ ≤ ‖h‖ := (norm_sr_le h).trans (Quench.norm_T h)
  have h3 := norm_nonneg h
  cases re
  · show ‖-sl h‖ ≤ _
    rw [norm_neg]; linarith
  · show ‖(-Complex.I) • (sl h - sr h)‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (by linarith)

lemma norm_impPart_le (κ : Type*) [Fintype κ] [LinearOrder κ] (re : Bool) (h : IOp m) :
    ‖impPart P m κ re h‖ ≤ 2 * (P + 1) * ‖h‖ := by
  refine (norm_ext_le _).trans ?_
  rw [LF]
  have h1 : ∀ j ∈ Finset.univ, ‖(if re = true ∨ j = (0 : Fin (P + 1)) then (1 : ℂ) else 0) •
      dr (sp (pp m)) false j (lgen re h)‖ ≤ 2 * ‖h‖ := by
    intro j _
    have h2 := (norm_dr_le false j (sp_sq pp_isParity) pp_conj (lgen re h)).trans (norm_lgen_le re h)
    have h3 := norm_nonneg h
    rw [norm_smul]
    split_ifs
    · rwa [norm_one, one_mul]
    · rw [norm_zero, zero_mul]; linarith
  refine (norm_sum_le_of_le _ h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

section comb
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

lemma norm_mul_one' {X Y : Matrix ν ν ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hX hY (norm_nonneg _) zero_le_one).trans (one_mul _).le)

lemma norm_smul_one' {X : Matrix ν ν ℂ} {c : ℂ} {r : ℝ} (hc : ‖c‖ ≤ r) (hX : ‖X‖ ≤ 1) :
    ‖c • X‖ ≤ r := by
  rw [norm_smul]
  exact (mul_le_mul hc hX (norm_nonneg _) ((norm_nonneg _).trans hc)).trans (mul_one _).le

lemma norm_comb_le {α : Type*} [Fintype α] {x : α → ℂ} {X : α → Matrix ν ν ℂ} {r : ℝ}
    (hx : ∀ a, ‖x a‖ ≤ r) (hX : ∀ a, ‖X a‖ ≤ 1) : ‖∑ a, x a • X a‖ ≤ Fintype.card α * r := by
  refine (norm_sum_le_of_le _ fun a _ => norm_smul_one' (hx a) (hX a)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end comb

/-- Norm of the generator, with bounds `R` for the energies and `a` for the absorbed amplitudes. -/
lemma norm_gen_le (β : ℝ) (re : Bool) (h : IOp m) {lam : Fin m → ℂ} (hlam : ∀ α, ‖lam α‖ ≤ 1)
    {R a : ℝ} (hR : ∀ k, ‖fz G' P re k‖ ≤ R) (hx : ∀ c k, ‖ampX (P := P) G' c k‖ ≤ 1)
    (hy : ∀ c k, ‖ampY (P := P) G' β re c k‖ ≤ a) {κ C : ℕ} (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) : ‖auxGenF G' P β re h lam‖ ≤
      2 * (P + 1) * ‖h‖ + (κ * R + C * κ * (1 + a)) := by
  subst hC
  have hf : ∀ k : Mode P J, ‖ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 := fun k =>
    Quench.norm_kron_le norm_Prsp (norm_jw_le k)
  have hfd : ∀ k : Mode P J, ‖efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 := fun k =>
    Quench.norm_kron_le norm_Prsp (by rw [l2_opNorm_conjTranspose]; exact norm_jw_le k)
  have hp : ∀ c, ‖pre (P := P) lam re c‖ ≤ 1 := fun c => norm_clF hlam _ _ _
  have b2 := norm_comb_le hR fun k => norm_mul_one' (hfd k) (hf k)
  have b3 := norm_comb_le (fun p : Fin ((P + 1) * (4 * m)) × Mode P J => hp p.1)
    fun p => norm_smul_one' (hx p.1 p.2) (norm_mul_one' (norm_cplOp_le (Mode P J) p.1) (hf p.2))
  have b4 := norm_comb_le (r := a) (x := fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      pre lam re p.1 * ampY G' β re p.1 p.2) (fun p => by
        rw [norm_mul]
        exact (mul_le_mul (hp p.1) (hy p.1 p.2) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    fun p => norm_mul_one' (norm_cplOp_le (Mode P J) p.1) (hfd p.2)
  rw [Fintype.card_prod, Fintype.card_fin, hκ] at b3 b4
  rw [hκ] at b2
  have b5 := norm_add_le_of_le (norm_impPart_le (Mode P J) re h)
    (norm_add_le_of_le b2 (norm_add_le_of_le b3 b4))
  rw [auxGenF_eq]
  refine b5.trans_eq ?_
  push_cast; ring

/-! ## Cost of the generator -/

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The numbers that describe the auxiliary modes are known. -/
structure Known (S : Set (Ω → ℂ)) (β : ℝ) : Prop where
  w : ∀ i, (fun _ => G'.w i) ∈ S
  a : ∀ α i, G'.a α i ∈ gauss
  b : ∀ α i, Computes S {fun _ => G'.b α i} 1
  g0 : ∀ i, (fun _ => gu β 0 (G'.w i)) ∈ S
  g1 : ∀ i, (fun _ => gu β β (G'.w i)) ∈ S

variable {G'} {β : ℝ}

lemma Known.mono {S' : Set (Ω → ℂ)} (K : Known G' S β) (h : S ⊆ S') : Known G' S' β :=
  ⟨fun i => h (K.w i), K.a, fun α i => (K.b α i).mono h subset_rfl le_rfl, fun i => h (K.g0 i),
    fun i => h (K.g1 i)⟩

lemma mem0 {a : Ω → ℂ} (h : a ∈ S) : Computes S {a} 0 := .of_subset (sub_single.mpr h) 0
lemma known0 : Computes S {fun _ => (0 : ℂ)} 6 := cost_zero.le (by norm_num)

lemma cost_fz (K : Known G' S β) (re : Bool) (k : Mode P J) :
    Computes S {fun _ => fz G' P re k} 3 := by
  have h1 : ∀ i, Computes S {fun _ => -Complex.I * G'.w i} 2 := fun i =>
    (cost_gauss (gauss.neg_mem I_mem_gauss)).mul (mem0 (K.w i))
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · exact (mem0 (K.w i)).neg.le (by norm_num)
  · exact (h1 i).le (by norm_num)
  · exact (mem0 (K.w i)).star.le (by norm_num)
  · exact (h1 i).star

lemma ampX_gauss (K : Known G' S β) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    ampX G' c k ∈ gauss := by
  have h0 := gauss.zero_mem
  have h1 : ∀ α i, G'.a α i * Complex.exp (-Complex.I * G'.w i * (0 : ℝ) - G'.w i * (0 : ℝ)) =
      G'.a α i := by intro α i; simp
  have h2 : ∀ α i, G'.a α i * Complex.exp (-Complex.I * G'.w i * (0 : ℝ) + G'.w i * (0 : ℝ)) =
      G'.a α i := by intro α i; simp
  obtain ⟨j, i⟩ := k
  unfold ampX fx
  split_ifs
  · rcases i with i | i
    · refine g_ite ?_ h0
      rw [one_mul, h1]; exact K.a _ _
    · refine g_ite h0 ?_
      rw [one_mul, h2]; exact star_mem_gauss (K.a _ _)
  · exact h0

lemma cost_ampY (K : Known G' S β) (re : Bool) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    Computes S {fun _ => ampY G' β re c k} 6 := by
  have h0 := fun α i => (K.b α i).mul (mem0 (K.g0 i))
  have h1 := fun α i => (K.b α i).mul (mem0 (K.g1 i))
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = r
  generalize (dec (decF c).2).2 = α
  rcases i with i | i <;> fin_cases r
  · exact known0
  · exact (h1 α i).le (by norm_num)
  · exact known0
  · cases re
    · exact known0
    · exact (h0 α i).neg.le (by norm_num)
  · exact (h0 α i).star.le (by norm_num)
  · exact known0
  · cases re
    · exact known0
    · exact (h1 α i).star.neg.le (by norm_num)
  · exact known0

lemma cost_pre {lam : Ω → Fin m → ℂ} (hlam : ∀ α, (fun ω => lam ω α) ∈ S) (re : Bool)
    (c : Fin ((P + 1) * (4 * m))) : Computes S {fun ω => pre (P := P) (lam ω) re c} 5 := by
  unfold pre clF cl
  refine (cost_gauss (g_ite gauss.one_mem gauss.zero_mem)).mul
    (k' := 3) ((cost_gauss (g_co _ _)).mul (k' := 1) ?_)
  split_ifs
  · exact (mem0 (hlam _)).le (by norm_num)
  · exact (mem0 (hlam _)).star

/-- The entries of the generator. -/
lemma cost_gen (K : Known G' S β) (re : Bool) {h : Ω → IOp m} {lam : Ω → Fin m → ℂ}
    (hh : mEnt h ⊆ S) (hlam : ∀ α, (fun ω => lam ω α) ∈ S) {N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) :
    Computes S (mEnt fun ω => auxGenF G' P β re (h ω) (lam ω))
      (N * N * (3 * (d * d) + 1) + (κ * 3 + N * N * (3 * κ + 1) +
        (C * κ * 5 + N * N * (3 * (C * κ) + 1) +
        (C * κ * 12 + N * N * (3 * (C * κ) + 1) + N * N) + N * N) + N * N)) := by
  subst hC
  have hQ : GMat (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => GMat.parity.sp
  have hD : ∀ c, GMat (cplOp P m (Mode P J) c) := fun c =>
    ((GMat.parity.sp).dr ((GMat.dd _ _).eo _ _) _ _).ext
  have h1 := cost_linear (impPart P m (Mode P J) re) (fun i j =>
    ((GMat.parity.sp).LF ((GMat.single i j).lgen re) re).ext) hh
  have h2 := cost_lincomb (S := S) (fun k => cost_fz (P := P) K re k)
    (R := fun k => efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)
    (fun k => (hQ.efd k).mul (hQ.ef k))
  have h3 := cost_lincomb (S := S)
    (fun p : Fin ((P + 1) * (4 * m)) × Mode P J => cost_pre (P := P) hlam re p.1)
    (R := fun p => ampX G' p.1 p.2 • (cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2))
    (fun p => .smul (ampX_gauss K p.1 p.2) ((hD p.1).mul (hQ.ef p.2)))
  have h4 := cost_lincomb (S := S)
    (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (cost_pre (P := P) hlam re p.1).mul (cost_ampY K re p.1 p.2))
    (R := fun p => cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2)
    (fun p => (hD p.1).mul (hQ.efd p.2))
  have h5 := cost_madd h1 (cost_madd h2 (cost_madd h3 h4))
  simp only [auxGenF_eq]
  rw [hN, hd, Fintype.card_prod, Fintype.card_fin, hκ] at h5
  refine h5.le (le_of_eq ?_)
  ring

end size

section program

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J] {G' : Fam J m}
variable {Ω : Type*} {S : Set (Ω → ℂ)} {β : ℝ}

/-! ## The program -/

/-- Side, parity and fold of the operator of a step are the same for all instances. -/
def SameKind (s : Ω → FStep m P) : Prop :=
  ∃ (left o : Bool) (k : Fin (P + 1)), ∀ ω, (s ω).left = left ∧ (s ω).o = o ∧ (s ω).fold = k

/-- The input numbers of a step: time, entries of the Hamiltonian and of the operator, couplings. -/
def stepIn (s : Ω → FStep m P) : Set (Ω → ℂ) :=
  {fun ω => ((s ω).t : ℂ)} ∪ (mEnt (fun ω => (s ω).h) ∪ (mEnt (fun ω => (s ω).A) ∪
    Set.range fun α ω => (s ω).lam α))

variable (G') in
/-- A step of the contour in the auxiliary model. -/
noncomputable def stage (β : ℝ) (s : Ω → FStep m P) : Stage Ω (AuxIxF m P J) where
  t ω := (s ω).t
  G ω := auxGenF G' P β true (s ω).h (s ω).lam
  X ω := ext _ (dr (sp (pp m)) (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o))

variable (G' P) in
/-- The preparation in the auxiliary model. -/
noncomputable def stage₀ (β : ℝ) (h₀ : Ω → IOp m) : Stage Ω (AuxIxF m P J) where
  t _ := β
  G ω := auxGenF G' P β false (h₀ ω) fun _ => 1
  X _ := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false))

variable (m P J) in
/-- The final functional. -/
noncomputable def vL : AuxIxF m P J → ℂ := vac _ (rr (Finset (Fin m)) (P + 1))
variable (m P J) in
/-- The initial state. -/
noncomputable def vR : AuxIxF m P J → ℂ := vac _ (gg (1 : IOp m) fun _ => 1)

lemma auxValF_evo (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)) (ω : Ω) :
    auxValF G' β (h₀ ω) (l.map fun s => s ω) =
      vL m P J ⬝ᵥ (evo (l.map (stage G' β) ++ [stage₀ P G' β h₀]) ω *ᵥ vR m P J) := by
  have : auxProdF G' β (h₀ ω) (l.map fun s => s ω) =
      evo (l.map (stage G' β) ++ [stage₀ P G' β h₀]) ω := by
    rw [auxProdF, evo, List.foldr_append, List.foldr_map, List.foldr_map]
    rfl
  rw [auxValF, this]; rfl

/-- Cost of the entries of one stage. -/
def stageCost (N d κ C : ℕ) : ℕ :=
  1 + (N * N * (3 * (d * d) + 1) + (κ * 3 + N * N * (3 * κ + 1) +
        (C * κ * 5 + N * N * (3 * (C * κ) + 1) +
        (C * κ * 12 + N * N * (3 * (C * κ) + 1) + N * N) + N * N) + N * N) +
      N * N * (3 * (d * d) + 1))

section program
variable {N d κ C : ℕ} (hN : Fintype.card (AuxIxF m P J) = N)
    (hd : Fintype.card (Finset (Fin m)) = d) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C)
include hN hd hκ hC

lemma cost_stage (K : Known G' S β) {s : Ω → FStep m P} (hs : stepIn s ⊆ S) (hk : SameKind s) :
    Computes S (stage G' β s).ent (stageCost N d κ C) := by
  obtain ⟨left, o, k, hk⟩ := hk
  have h1 : (fun ω => ((s ω).t : ℂ)) ∈ S := hs (.inl rfl)
  have h2 : mEnt (fun ω => (s ω).h) ⊆ S := fun x hx => hs (.inr (.inl hx))
  have h3 : mEnt (fun ω => (s ω).A) ⊆ S := fun x hx => hs (.inr (.inr (.inl hx)))
  have h4 : ∀ α, (fun ω => (s ω).lam α) ∈ S := fun α => hs (.inr (.inr (.inr ⟨α, rfl⟩)))
  have a1 := cost_gen (P := P) K true h2 h4 hN hd hκ hC
  have a2 := cost_linear (opPart P m (Mode P J) left o k) (fun i j =>
    ((GMat.parity.sp).dr ((GMat.single i j).eo left o) o k).ext) h3
  have e : (stage G' β s).X = fun ω => opPart P m (Mode P J) left o k (s ω).A := by
    funext ω
    obtain ⟨e1, e2, e3⟩ := hk ω
    show ext _ (dr _ (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o)) = _
    rw [e1, e2, e3]; rfl
  rw [hN, hd] at a2
  rw [Stage.ent, e]
  exact ((mem0 h1).union (a1.union a2)).le (by unfold stageCost; omega)

omit hd hκ hC in
lemma cost_constMat {M : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ} (hM : GMat M) :
    Computes S (mEnt fun _ => M) (N * N) := by
  have := Computes.range (S := S) fun p : AuxIxF m P J × AuxIxF m P J => cost_gauss (hM p.1 p.2)
  rw [Fintype.card_prod, hN, mul_one] at this
  exact this

lemma cost_stage₀ (K : Known G' S β) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S) : Computes S (stage₀ P G' β h₀).ent (stageCost N d κ C) := by
  refine ((cost_gauss (S := S) gauss.one_mem).bind fun S' h1 h2 => ?_).le le_rfl
  have a1 := cost_gen (P := P) (K.mono h1) false (hh.trans h1) (lam := fun _ _ => 1)
    (fun _ => sub_single.mp h2) hN hd hκ hC
  have a2 := cost_constMat (S := S') hN (M := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1))
    (eo 1 true false))) (((GMat.parity.sp).dr (GMat.one.eo _ _) _ _).ext)
  refine ((mem0 (h1 hβ)).union (a1.union a2)).le ?_
  have : N * N ≤ N * N * (3 * (d * d) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- All entries of the auxiliary model. -/
lemma cost_stages (K : Known G' S β) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S) {l : List (Ω → FStep m P)} (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s) :
    Computes S {a | ∃ s ∈ l.map (stage G' β) ++ [stage₀ P G' β h₀], a ∈ s.ent}
      ((l.length + 1) * stageCost N d κ C) := by
  have := Computes.list (S := S) (T := fun s => Stage.ent s) (k := stageCost N d κ C)
    (l.map (stage G' β) ++ [stage₀ P G' β h₀]) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact cost_stage hN hd hκ hC K (hl s' hs').1 (hl s' hs').2
      · rw [List.mem_singleton.mp hs]
        exact cost_stage₀ hN hd hκ hC K hβ hh)
  rwa [List.length_append, List.length_map, List.length_singleton] at this

end program

/-! ## The boundary vectors -/

lemma vL_mem (x : AuxIxF m P J) : vL m P J x ∈ gauss := by
  refine g_ite ?_ gauss.zero_mem
  rw [rr, Pv]
  exact Subring.prod_mem _ fun j _ => GMat.one (x.1 j).1 (x.1 j).2
lemma vR_mem (x : AuxIxF m P J) : vR m P J x ∈ gauss :=
  g_ite (gauss.mul_mem (GMat.one _ _) (Subring.prod_mem _ fun _ _ => GMat.one _ _)) gauss.zero_mem

lemma norm_one_apply {n : Type*} [DecidableEq n] (i j : n) : ‖(1 : Matrix n n ℂ) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma norm_vL : ‖vL m P J‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  unfold vL vac
  split_ifs
  · rw [rr, Pv, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_one_apply _ _
  · simp
lemma norm_vR : ‖vR m P J‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  unfold vR vac
  split_ifs
  · rw [gg, norm_mul, norm_prod]
    exact (mul_le_mul (norm_one_apply _ _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => norm_one_apply _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      zero_le_one).trans (one_mul 1).le
  · simp

/-! ## The sign -/

lemma sgn_const (l : List (Ω → FStep m P)) (hl : ∀ s ∈ l, SameKind s) :
    (∃ f, ∀ ω, cov (l.map fun s => s ω) = f) ∧
      ∃ c ∈ gauss, ∀ ω, sgnF (l.map fun s => s ω) = c := by
  induction l with
  | nil => exact ⟨⟨_, fun _ => rfl⟩, 1, gauss.one_mem, fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨⟨f, hf⟩, c, hc, hcω⟩ := ih fun s' h => hl s' (List.mem_cons_of_mem _ h)
    obtain ⟨left, o, k, hk⟩ := hl s List.mem_cons_self
    refine ⟨⟨fun j => xor (f j) (o && (decide (j < k) || (decide (j = k) && !left))), fun ω => ?_⟩,
      (if o then sg (f k) else 1) * c, gauss.mul_mem (g_ite ?_ gauss.one_mem) hc, fun ω => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := hk ω
      funext j
      rw [List.map_cons, cov, hf ω, e1, e2, e3]
    · exact g_ite g_neg1 gauss.one_mem
    · obtain ⟨e1, e2, e3⟩ := hk ω
      rw [List.map_cons, sgnF, hf ω, hcω ω, e2, e3]

/-! ## Numerator and denominator -/

lemma order_mono {N J J' : ℕ} (h : J ≤ J') (g T δ : ℝ) : order N J g T 1 1 δ ≤ order N J' g T 1 1 δ := by
  unfold order
  rw [Real.log_one, add_zero, add_zero, mul_one, mul_one]
  have : (J : ℝ) ≤ J' := by exact_mod_cast h
  linarith

/-- One program computes numerator and denominator of the auxiliary correlator up to `δ`. -/
theorem cost_values (K : Known G' S β) (hβ0 : 0 ≤ β) (hβ : (fun _ => (β : ℂ)) ∈ S)
    {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ S) {l : List (Ω → FStep m P)}
    (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s) {N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) {g T δ : ℝ} (hg : 0 ≤ g)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ‖auxGenF G' P β false (h₀ ω) fun _ => 1‖ ≤ g)
    (h2 : ∀ ω, ∀ s ∈ l, ‖auxGenF G' P β true (s ω).h (s ω).lam‖ ≤ g ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T) :
    ∃ (za zb : Ω → ℂ) (k : ℕ), Computes S ({za} ∪ {zb}) k ∧
      (k : ℝ) ≤ (l.length + 1) * stageCost N d κ C + 2 * N +
        2 * (4 * (l.length + 2) * (g * (T + β) + 2) *
          (order N (l.length + 1) g (T + β) 1 1 δ + 3) * (N + 1) ^ 2) ∧
      ∀ ω, ‖za ω - auxValF G' β (h₀ ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF G' β (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  have n1 : ‖(1 : IOp m)‖ ≤ 1 := norm_one_matrix_le
  have b0 : ∀ ω, 0 ≤ (stage₀ P G' β h₀).t ω ∧ ‖(stage₀ P G' β h₀).G ω‖ ≤ g ∧
      ‖(stage₀ P G' β h₀).X ω‖ ≤ 1 := fun ω =>
    ⟨hβ0, h1 ω, (norm_opPart_le (Mode P J) true false (0 : Fin (P + 1)) (1 : IOp m)).trans n1⟩
  have hv : ∀ _ : Ω, ‖vL m P J‖ * ‖vR m P J‖ ≤ 1 := fun _ =>
    (mul_le_mul norm_vL norm_vR (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have hTβ : 0 ≤ T + β := by linarith
  have t0 : ∀ ω, 0 ≤ (l.map fun s => (s ω).t).sum := fun ω => List.sum_nonneg (by
    intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact (q ω).t_nonneg)
  obtain ⟨za, ka, ca, na, ea⟩ := evolution_cost (l.map (stage G' β) ++ [stage₀ P G' β h₀])
    (fun _ => vL m P J) (fun _ => vR m P J) (V := 1) hg le_rfl hTβ le_rfl hδ hδ1 (by
      intro ω s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact ⟨(s' ω).t_nonneg, (h2 ω s' hs').1,
          (norm_opPart_le (Mode P J) _ _ _ _).trans (h2 ω s' hs').2⟩
      · rw [List.mem_singleton.mp hs]; exact b0 ω) (by
      intro ω
      rw [List.map_append, List.sum_append, List.map_map]
      have := h3 ω
      simp only [List.map_cons, List.map_nil, List.sum_singleton]
      exact add_le_add this le_rfl) hv
  obtain ⟨zb, kb, cb, nb, eb⟩ := evolution_cost [stage₀ P G' β h₀]
    (fun _ => vL m P J) (fun _ => vR m P J) (V := 1) hg le_rfl hTβ le_rfl hδ hδ1 (by
      intro ω s hs
      rw [List.mem_singleton.mp hs]; exact b0 ω) (by
      intro ω
      show ([β] : List ℝ).sum ≤ T + β
      rw [List.sum_singleton]; linarith) hv
  rw [hN] at na nb
  rw [List.length_append, List.length_map, List.length_singleton] at na
  rw [List.length_singleton] at nb
  have cv : ∀ S' : Set (Ω → ℂ), Computes S' (vEnt (fun _ => vL m P J) ∪ vEnt fun _ => vR m P J)
      (N + N) := fun S' => by
    have e1 := Computes.range (S := S') fun x => cost_gauss (vL_mem (m := m) (P := P) (J := J) x)
    have e2 := Computes.range (S := S') fun x => cost_gauss (vR_mem (m := m) (P := P) (J := J) x)
    rw [hN, mul_one] at e1 e2
    exact e1.union e2
  refine ⟨za, zb, (l.length + 1) * stageCost N d κ C + ((N + N) + (ka + kb)), ?_, ?_, fun ω => ?_⟩
  · refine (cost_stages hN hd hκ hC K hβ hh hl).bind fun S₁ s1 g1 => (cv S₁).bind fun S₂ s2 g2 => ?_
    refine (ca.mono (Set.union_subset g2 (g1.trans s2)) subset_rfl le_rfl).union
      (cb.mono (Set.union_subset g2 ?_) subset_rfl le_rfl)
    rintro a ⟨s, hs, ha⟩
    exact s2 (g1 ⟨s, List.mem_append_right _ hs, ha⟩)
  · have o1 := order_mono (N := N) (Nat.succ_le_succ (Nat.zero_le l.length)) g (T + β) δ
    have hgT : 0 ≤ g * (T + β) := mul_nonneg hg hTβ
    have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have o0 : 0 ≤ order N 1 g (T + β) 1 1 δ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith [N.cast_nonneg (α := ℝ)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 / δ by rw [le_div_iff₀ hδ]; linarith)
      unfold order; rw [Real.log_one]; push_cast; linarith
    have hb : (kb : ℝ) ≤ 4 * (l.length + 2) * (g * (T + β) + 2) *
        (order N (l.length + 1) g (T + β) 1 1 δ + 3) * (N + 1) ^ 2 := by
      have h4 : (4 : ℝ) * ((1 : ℕ) + 1) ≤ 4 * (l.length + 2) := by push_cast; linarith
      refine nb.trans ?_
      gcongr ?_ * _ * (?_ + _) * _
    have ha : (ka : ℝ) ≤ 4 * (l.length + 2) * (g * (T + β) + 2) *
        (order N (l.length + 1) g (T + β) 1 1 δ + 3) * (N + 1) ^ 2 := by
      refine na.trans (le_of_eq ?_)
      push_cast; ring
    push_cast
    linarith
  · refine ⟨?_, ?_⟩
    · rw [auxValF_evo]; exact ea ω
    · have := auxValF_evo (G' := G') (β := β) h₀ ([] : List (Ω → FStep m P)) ω
      rw [List.map_nil, List.map_nil, List.nil_append] at this
      rw [this]; exact eb ω

end program

/-! ## Polynomial growth -/

section growth_and_inputs

section growth
variable {Θ : Type*} {X f g : Θ → ℝ}

/-- `f` is nonnegative and bounded by a power of `X`. -/
def PolyLe (X f : Θ → ℝ) : Prop := ∃ k : ℕ, ∀ θ, 0 ≤ f θ ∧ f θ ≤ X θ ^ k

lemma PolyLe.mono (hg : PolyLe X g) (h : ∀ θ, 0 ≤ f θ ∧ f θ ≤ g θ) : PolyLe X f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, fun θ => ⟨(h θ).1, (h θ).2.trans (hk θ).2⟩⟩

lemma PolyLe.of_le (h : ∀ θ, 0 ≤ f θ ∧ f θ ≤ X θ) : PolyLe X f := ⟨1, by simpa using h⟩

variable (hX : ∀ θ, 2 ≤ X θ)
include hX

lemma PolyLe.const {c : ℝ} (hc : 0 ≤ c) : PolyLe X fun _ => c := by
  refine ⟨⌈c⌉₊, fun θ => ⟨hc, (Nat.le_ceil c).trans ?_⟩⟩
  have h1 : ((⌈c⌉₊ : ℕ) : ℝ) ≤ 2 ^ ⌈c⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) (hX θ) _)

lemma PolyLe.mul (hf : PolyLe X f) (hg : PolyLe X g) : PolyLe X fun θ => f θ * g θ := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, fun θ => ⟨mul_nonneg (hk θ).1 (hl θ).1, ?_⟩⟩
  rw [pow_add]
  exact mul_le_mul (hk θ).2 (hl θ).2 (hl θ).1 (pow_nonneg (by linarith [hX θ]) _)

lemma PolyLe.add (hf : PolyLe X f) (hg : PolyLe X g) : PolyLe X fun θ => f θ + g θ := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l + 1, fun θ => ⟨add_nonneg (hk θ).1 (hl θ).1, ?_⟩⟩
  have h1 : 1 ≤ X θ := by linarith [hX θ]
  have h2 : X θ ^ k ≤ X θ ^ (k + l) := pow_le_pow_right₀ h1 (by omega)
  have h3 : X θ ^ l ≤ X θ ^ (k + l) := pow_le_pow_right₀ h1 (by omega)
  have h4 : 0 ≤ X θ ^ (k + l) := by positivity
  rw [pow_succ]
  nlinarith [(hk θ).2, (hl θ).2, hX θ]

end growth

/-! ## The size of the parameters -/

/-- Parameters of a family of instances: `J` steps on `P + 1` folds, `M` nodes, `β`, `T`, the error `δ`
    and the bound `B` on the impurity Hamiltonians. -/
structure Par (m : ℕ) (K : ℝ) where
  J : ℕ
  P : ℕ
  M : ℕ
  β : ℝ
  T : ℝ
  δ : ℝ
  B : ℝ
  β_pos : 0 < β
  T_nonneg : 0 ≤ T
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  W_ge : 1 ≤ 4 * m * (P + 1) * (T + β)
  B_nonneg : 0 ≤ B
  M_le : (M : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2

namespace Par
variable {m : ℕ} {K : ℝ} (θ : Par m K)

/-- `W/δ`. -/
noncomputable def Y : ℝ := 4 * m * (θ.P + 1) * (θ.T + θ.β) / θ.δ
/-- The quantity in which the cost is polynomial. -/
noncomputable def X : ℝ := (θ.J + 1) * (θ.P + 1) * (1 + θ.B) * θ.Y
/-- Bound on the norm of the generator. -/
noncomputable def g : ℝ := 2 * (θ.P + 1) * θ.B +
  (((θ.P + 1) * (2 * (θ.M * m)) : ℕ) * Real.exp (K * Real.log θ.Y) +
    ((θ.P + 1) * (4 * m) : ℕ) * ((θ.P + 1) * (2 * (θ.M * m)) : ℕ) * (1 + 2 * (K * Real.log θ.Y)))
/-- The polynomial factor of the cost. -/
noncomputable def F : ℝ := 216 * (θ.J + 1) + 32 * (θ.J + 2) * (θ.g * (θ.T + θ.β) + 2) *
  (θ.J + 2 * (θ.g * (θ.T + θ.β)) + θ.β * θ.B + Real.log (1 / θ.δ) + 12)

lemma Y_ge : 2 ≤ θ.Y := by
  have h1 := θ.W_ge
  have h2 := θ.δ_pos
  have h3 := θ.δ_lt
  rw [Y, le_div_iff₀ h2]; linarith

lemma le_X {c : ℝ} (h : c ≤ (θ.J + 1) * (θ.P + 1) * (1 + θ.B)) : c * θ.Y ≤ θ.X :=
  mul_le_mul_of_nonneg_right h (by linarith [θ.Y_ge])

lemma fac_ge : 1 ≤ ((θ.J : ℝ) + 1) * (θ.P + 1) * (1 + θ.B) := by
  have h1 : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have h3 := θ.B_nonneg
  have h4 : (1 : ℝ) ≤ (θ.J + 1) * (θ.P + 1) := by nlinarith
  nlinarith

lemma Y_le_X : θ.Y ≤ θ.X := by simpa using θ.le_X θ.fac_ge

lemma X_ge : 2 ≤ θ.X := θ.Y_ge.trans θ.Y_le_X

lemma fac_le_X : ((θ.J : ℝ) + 1) * (θ.P + 1) * (1 + θ.B) ≤ θ.X := by
  have := θ.fac_ge
  have := θ.Y_ge
  rw [X]; nlinarith

lemma J_le : (θ.J : ℝ) ≤ θ.X := by
  refine le_trans ?_ θ.fac_le_X
  have h1 : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have h3 := θ.B_nonneg
  calc (θ.J : ℝ) ≤ (θ.J + 1) * 1 * 1 := by linarith
    _ ≤ _ := by gcongr <;> linarith

lemma P_le : (θ.P : ℝ) + 1 ≤ θ.X := by
  refine le_trans ?_ θ.fac_le_X
  have h1 : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have h3 := θ.B_nonneg
  calc (θ.P : ℝ) + 1 = 1 * (θ.P + 1) * 1 := by ring
    _ ≤ _ := by gcongr <;> linarith

lemma B_le : θ.B ≤ θ.X := by
  refine le_trans ?_ θ.fac_le_X
  have h1 : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have h3 := θ.B_nonneg
  calc θ.B ≤ 1 * 1 * (1 + θ.B) := by linarith
    _ ≤ _ := by gcongr <;> linarith

lemma time_le : θ.T + θ.β ≤ θ.Y := by
  have h1 := θ.W_ge
  have h2 := θ.δ_pos
  have h3 := θ.δ_lt
  have h4 := θ.β_pos
  have h5 := θ.T_nonneg
  have hP : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have hm : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 : (m : ℝ) = 0 := by exact_mod_cast h
      rw [h0] at h1; norm_num at h1
    · exact_mod_cast h
  have h6 : θ.T + θ.β ≤ 4 * m * (θ.P + 1) * (θ.T + θ.β) := by
    refine le_mul_of_one_le_left (by linarith) ?_
    nlinarith
  rw [Y, le_div_iff₀ h2]
  nlinarith

lemma log_nonneg : 0 ≤ Real.log θ.Y := Real.log_nonneg (by linarith [θ.Y_ge])

lemma log_δ : 0 ≤ Real.log (1 / θ.δ) ∧ Real.log (1 / θ.δ) ≤ θ.X := by
  have h2 := θ.δ_pos
  have h3 := θ.δ_lt
  have h1 : (1 : ℝ) ≤ 1 / θ.δ := by rw [le_div_iff₀ h2]; linarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  have h4 : 1 / θ.δ ≤ θ.Y := by rw [Y]; have := θ.W_ge; gcongr
  have h5 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 / θ.δ)
  linarith [θ.Y_le_X]

/-- The polynomial factor is bounded by a power of `(J + 1) (P + 1) (1 + B) W/δ`. -/
lemma F_poly (hK : 0 < K) : ∃ k : ℕ, ∀ θ : Par m K, θ.F ≤ θ.X ^ k := by
  have hX : ∀ θ : Par m K, 2 ≤ θ.X := X_ge
  have c : ∀ {c : ℝ}, 0 ≤ c → PolyLe (X (m := m) (K := K)) fun _ => c := .const hX
  have pJ : PolyLe (X (m := m) (K := K)) fun θ => (θ.J : ℝ) :=
    .of_le fun θ => ⟨Nat.cast_nonneg _, θ.J_le⟩
  have pP : PolyLe (X (m := m) (K := K)) fun θ => (θ.P : ℝ) + 1 :=
    .of_le fun θ => ⟨by positivity, θ.P_le⟩
  have pB : PolyLe (X (m := m) (K := K)) fun θ => θ.B := .of_le fun θ => ⟨θ.B_nonneg, θ.B_le⟩
  have pT : PolyLe (X (m := m) (K := K)) fun θ => θ.T + θ.β :=
    .of_le fun θ => ⟨by linarith [θ.T_nonneg, θ.β_pos], θ.time_le.trans θ.Y_le_X⟩
  have pβ : PolyLe (X (m := m) (K := K)) fun θ => θ.β :=
    pT.mono fun θ => ⟨θ.β_pos.le, by linarith [θ.T_nonneg]⟩
  have pδ : PolyLe (X (m := m) (K := K)) fun θ => Real.log (1 / θ.δ) := .of_le fun θ => θ.log_δ
  have pL : PolyLe (X (m := m) (K := K)) fun θ => Real.log θ.Y := .of_le fun θ => ⟨θ.log_nonneg, by
    linarith [Real.log_le_sub_one_of_pos (by linarith [θ.Y_ge] : 0 < θ.Y), θ.Y_le_X]⟩
  have pμ : PolyLe (X (m := m) (K := K)) fun θ => K * Real.log θ.Y := (c hK.le).mul hX pL
  have pM : PolyLe (X (m := m) (K := K)) fun θ => (θ.M : ℝ) :=
    ((c hK.le).mul hX (pL.mul hX pL)).mono fun θ => ⟨Nat.cast_nonneg _, by
      have := θ.M_le
      rw [← Y] at this
      linarith [sq (Real.log θ.Y)]⟩
  have pR : PolyLe (X (m := m) (K := K)) fun θ => Real.exp (K * Real.log θ.Y) := by
    refine ⟨⌈K⌉₊, fun θ => ⟨(Real.exp_pos _).le, ?_⟩⟩
    have hY : 0 < θ.Y := by linarith [θ.Y_ge]
    calc Real.exp (K * Real.log θ.Y) ≤ Real.exp (⌈K⌉₊ * Real.log θ.Y) := by
          have := θ.log_nonneg
          gcongr
          exact Nat.le_ceil K
      _ = θ.Y ^ ⌈K⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log hY]
      _ ≤ _ := by gcongr; exact θ.Y_le_X
  have pκ : PolyLe (X (m := m) (K := K)) fun θ => (((θ.P + 1) * (2 * (θ.M * m)) : ℕ) : ℝ) := by
    have := pP.mul hX ((c zero_le_two).mul hX (pM.mul hX (c (Nat.cast_nonneg (α := ℝ) m))))
    refine this.mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    push_cast; ring
  have pC : PolyLe (X (m := m) (K := K)) fun θ => (((θ.P + 1) * (4 * m) : ℕ) : ℝ) := by
    have := pP.mul hX (c (by positivity : (0 : ℝ) ≤ 4 * m))
    refine this.mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    push_cast; ring
  have pg : PolyLe (X (m := m) (K := K)) fun θ => θ.g :=
    (((c zero_le_two).mul hX pP).mul hX pB).add hX ((pκ.mul hX pR).add hX
      ((pC.mul hX pκ).mul hX ((c zero_le_one).add hX ((c zero_le_two).mul hX pμ))))
  have pgT := pg.mul hX pT
  obtain ⟨k, hk⟩ := ((c (by norm_num : (0 : ℝ) ≤ 216)).mul hX (pJ.add hX (c zero_le_one))).add hX
    ((((c (by norm_num : (0 : ℝ) ≤ 32)).mul hX (pJ.add hX (c zero_le_two))).mul hX
      (pgT.add hX (c zero_le_two))).mul hX
        ((((pJ.add hX ((c zero_le_two).mul hX pgT)).add hX (pβ.mul hX pB)).add hX pδ).add hX
          (c (by norm_num : (0 : ℝ) ≤ 12))))
  exact ⟨k, fun θ => (hk θ).2⟩

lemma g_nonneg (hK : 0 < K) : 0 ≤ θ.g := by
  have := θ.B_nonneg
  have := θ.log_nonneg
  unfold g; positivity

end Par

/-! ## Counting -/

lemma stageCost_le {N d κ C E : ℕ} (hE : E * E ≤ N) (hE1 : E ≤ N) (hN : 1 ≤ N) (hd : d * d ≤ N)
    (hκ : κ ≤ 2 * E) (hC : C ≤ 4 * E) : stageCost N d κ C ≤ 211 * N ^ 3 := by
  have h1 : C * κ ≤ 8 * N := by nlinarith [Nat.mul_le_mul hC hκ]
  have h2 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
  have h3 : N * N ≤ N ^ 3 := by nlinarith [Nat.mul_le_mul_left (N * N) hN]
  have h4 : ∀ {a b : ℕ}, a ≤ b * N → N * N * (3 * a + 1) ≤ (3 * b + 1) * N ^ 3 := by
    intro a b h
    calc N * N * (3 * a + 1) ≤ N * N * (3 * (b * N) + 1 * N) := by gcongr; omega
      _ = _ := by ring
  have a1 := h4 (b := 1) (by simpa using hd)
  have a2 := h4 (b := 2) (hκ.trans (by omega))
  have a3 := h4 (b := 8) h1
  unfold stageCost
  omega

lemma steps_le {m : ℕ} {K : ℝ} (hK : 0 < K) (θ : Par m K) {N : ℕ} (hN : 1 ≤ N) {s : ℕ}
    (hs : s ≤ 211 * N ^ 3) {k : ℕ}
    (hk : (k : ℝ) ≤ (θ.J + 1) * s + 2 * N + 2 * (4 * (θ.J + 2) * (θ.g * (θ.T + θ.β) + 2) *
      (order N (θ.J + 1) θ.g (θ.T + θ.β) 1 1 (Real.exp (-θ.β * θ.B) / 2 * θ.δ / 8) + 3) *
        (N + 1) ^ 2)) : (k : ℝ) + 3 ≤ N ^ 3 * θ.F := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : (s : ℝ) ≤ 211 * N ^ 3 := by exact_mod_cast hs
  have hJ : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have hδ := θ.δ_pos
  have hgT : 0 ≤ θ.g * (θ.T + θ.β) :=
    mul_nonneg (θ.g_nonneg hK) (by linarith [θ.T_nonneg, θ.β_pos])
  have hβB : 0 ≤ θ.β * θ.B := mul_nonneg θ.β_pos.le θ.B_nonneg
  have hlδ := θ.log_δ.1
  set G := θ.g * (θ.T + θ.β) with hG
  set U := θ.J + 2 * G + θ.β * θ.B + Real.log (1 / θ.δ) + 12 with hU
  have hU0 : 0 ≤ U := by positivity
  have h1 : Real.log (1 / (Real.exp (-θ.β * θ.B) / 2 * θ.δ / 8)) ≤
      4 + θ.β * θ.B + Real.log (1 / θ.δ) := by
    have e : 1 / (Real.exp (-θ.β * θ.B) / 2 * θ.δ / 8) =
        2 ^ 4 * Real.exp (θ.β * θ.B) * (1 / θ.δ) := by
      rw [neg_mul, Real.exp_neg]; field_simp; norm_num
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    push_cast; linarith
  have h2 : order N (θ.J + 1) θ.g (θ.T + θ.β) 1 1 (Real.exp (-θ.β * θ.B) / 2 * θ.δ / 8) + 3 ≤
      N * U := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N + 1)
    have h3 : U ≤ N * U - (N - 1) * 12 := by nlinarith
    unfold order
    rw [Real.log_one, ← hG]
    push_cast
    nlinarith
  have h3 : ((N : ℝ) + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have h4 : (1 : ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
  have h5 : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
  calc (k : ℝ) + 3 ≤ (θ.J + 1) * (211 * N ^ 3) + 2 * N ^ 3 + 2 * (4 * (θ.J + 2) * (G + 2) *
        (N * U) * (4 * N ^ 2)) + 3 * N ^ 3 := by
        have : (θ.J + 1) * (s : ℝ) ≤ (θ.J + 1) * (211 * N ^ 3) := by gcongr
        have h6 : 4 * (θ.J + 2) * (G + 2) * (order N (θ.J + 1) θ.g (θ.T + θ.β) 1 1
            (Real.exp (-θ.β * θ.B) / 2 * θ.δ / 8) + 3) * (N + 1) ^ 2 ≤
            4 * (θ.J + 2) * (G + 2) * (N * U) * (4 * N ^ 2) := by gcongr
        linarith
    _ ≤ N ^ 3 * (216 * (θ.J + 1) + 32 * (θ.J + 2) * (G + 2) * U) := by
        have h7 : 0 ≤ (N : ℝ) ^ 3 * θ.J := by positivity
        linear_combination 5 * h7
    _ = _ := by rw [Par.F, ← hG]

/-! ## The rule as an input -/

section rule
variable {m P : ℕ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {β : ℝ}

lemma node_mem (i : Fin q.length) : q.get i ∈ q := List.get_mem _ _

lemma le_mass {p : ℂ × ℂ} (hp : p ∈ q) : ‖p.2‖ * ‖Γ p.1‖ ≤ mass Γ q := by
  have h1 : ‖p.2‖ * ‖Γ p.1‖ ∈ q.map fun p => ‖p.2‖ * ‖Γ p.1‖ := List.mem_map.mpr ⟨p, hp, rfl⟩
  refine List.single_le_sum (fun x hx => ?_) _ h1
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  positivity

lemma norm_b_le {μ : ℝ} (hμ : mass Γ q ≤ μ) (α : Fin m) (i : Lex (Fin q.length × Fin m)) :
    ‖(ruleFam Γ q).b α i‖ ≤ μ := by
  refine le_trans ?_ ((le_mass (node_mem (ofLex i).1)).trans hμ)
  show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _)

lemma norm_fz_le {R : ℝ} (hR : ∀ p ∈ q, ‖p.1‖ ≤ R) (re : Bool)
    (k : Mode P (Lex (Fin q.length × Fin m))) : ‖fz (ruleFam Γ q) P re k‖ ≤ R := by
  obtain ⟨j, i⟩ := k
  have h : ∀ i : Lex (Fin q.length × Fin m), ‖(ruleFam Γ q).w i‖ ≤ R := fun i => hR _ (node_mem _)
  rcases i with i | i <;> cases re
  · show ‖-(ruleFam Γ q).w i‖ ≤ R
    rw [norm_neg]; exact h i
  · show ‖-Complex.I * (ruleFam Γ q).w i‖ ≤ R
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact h i
  · show ‖conj ((ruleFam Γ q).w i)‖ ≤ R
    rw [Complex.norm_conj]; exact h i
  · show ‖conj (-Complex.I * (ruleFam Γ q).w i)‖ ≤ R
    rw [Complex.norm_conj, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact h i

lemma norm_ampX_le (c : Fin ((P + 1) * (4 * m))) (k : Mode P (Lex (Fin q.length × Fin m))) :
    ‖ampX (ruleFam Γ q) c k‖ ≤ 1 := by
  have ha : ∀ α i, ‖(ruleFam Γ q).a α i‖ ≤ 1 := fun _ _ => by
    show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  obtain ⟨j, i⟩ := k
  unfold ampX fx
  split_ifs
  · rcases i with i | i
    · show ‖if _ then 1 * ((ruleFam Γ q).a _ i * Complex.exp _) else 0‖ ≤ 1
      split_ifs
      · simpa using ha _ i
      · simp
    · show ‖if _ then 0 else 1 * conj ((ruleFam Γ q).a _ i * Complex.exp _)‖ ≤ 1
      split_ifs
      · simp
      · simpa using ha _ i
  · simp

lemma norm_ampY_le {μ : ℝ} (hμ : mass Γ q ≤ μ) (hβ : 0 ≤ β) (hq : ∀ p ∈ q, |p.1.im| ≤ |p.1.re|)
    (re : Bool) (c : Fin ((P + 1) * (4 * m))) (k : Mode P (Lex (Fin q.length × Fin m))) :
    ‖ampY (ruleFam Γ q) β re c k‖ ≤ 2 * μ := by
  have hμ0 : 0 ≤ μ := le_trans (List.sum_nonneg fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; positivity) hμ
  have h0 : ∀ α i, ‖(ruleFam Γ q).b α i * gu β 0 ((ruleFam Γ q).w i)‖ ≤ 2 * μ := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_gu_le le_rfl hβ (hq _ (node_mem _))) (norm_b_le hμ α i) (norm_nonneg _)
      zero_le_two
  have h1 : ∀ α i, ‖(ruleFam Γ q).b α i * gu β β ((ruleFam Γ q).w i)‖ ≤ 2 * μ := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_gu_le hβ le_rfl (hq _ (node_mem _))) (norm_b_le hμ α i) (norm_nonneg _)
      zero_le_two
  have hz : ‖(0 : ℂ)‖ ≤ 2 * μ := by rw [norm_zero]; positivity
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = r
  generalize (dec (decF c).2).2 = α
  rcases i with i | i <;> fin_cases r
  · exact hz
  · exact h1 α i
  · exact hz
  · cases re
    · exact hz
    · show ‖-(_ * _)‖ ≤ _
      rw [norm_neg]; exact h0 α i
  · show ‖conj (_ * _)‖ ≤ _
    rw [Complex.norm_conj]; exact h0 α i
  · exact hz
  · cases re
    · exact hz
    · show ‖-conj (_ * _)‖ ≤ _
      rw [norm_neg, Complex.norm_conj]; exact h1 α i
  · exact hz

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The input numbers of the bath: nodes, weights, thermal factors and densities at the nodes. -/
def ruleIn (Ω : Type*) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) : Set (Ω → ℂ) :=
  {f | ∃ p ∈ q, (f = fun _ => p.1) ∨ (f = fun _ => p.2) ∨ (f = fun _ => gu β 0 p.1) ∨
    (f = fun _ => gu β β p.1) ∨ ∃ α α', f = fun _ => Γ p.1 α α'}

lemma known_rule (h : ruleIn Ω Γ q β ⊆ S) : Known (ruleFam Γ q) S β where
  w i := h ⟨_, node_mem (ofLex i).1, .inl rfl⟩
  a _ _ := g_ite gauss.one_mem gauss.zero_mem
  b α i := cost_mul (h ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩)
    (h ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨(ofLex i).2, α, rfl⟩)))⟩)
  g0 i := h ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩
  g1 i := h ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩

end rule

end growth_and_inputs

section main

variable {m P : ℕ} {Ω : Type u}

/-! ## Theorem 1 as a statement about the number of operations -/

/-- The input numbers: `β`, the data of the bath at the nodes, the entries of `h₀` and the steps. -/
def inputs (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) (h₀ : Ω → IOp m)
    (l : List (Ω → FStep m P)) : Set (Ω → ℂ) :=
  {fun _ => (β : ℂ)} ∪ (ruleIn Ω Γ q β ∪ (mEnt h₀ ∪ {f | ∃ s ∈ l, f ∈ stepIn s}))

/-- There are finitely many input numbers. -/
lemma inputs_finite (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ) (h₀ : Ω → IOp m)
    (l : List (Ω → FStep m P)) : (inputs Γ q β h₀ l).Finite := by
  have hM : ∀ A : Ω → IOp m, (mEnt A).Finite := fun A => Set.finite_range _
  refine (Set.finite_singleton _).union (Set.Finite.union ?_ ((hM _).union ?_))
  · have h : ∀ p : ℂ × ℂ, {f : Ω → ℂ | (f = fun _ => p.1) ∨ (f = fun _ => p.2) ∨
        (f = fun _ => gu β 0 p.1) ∨ (f = fun _ => gu β β p.1) ∨
        ∃ α α', f = fun _ => Γ p.1 α α'}.Finite := fun p => by
      refine (((((Set.finite_range fun x : Fin m × Fin m => fun _ : Ω => Γ p.1 x.1 x.2).insert
        fun _ => gu β β p.1).insert fun _ => gu β 0 p.1).insert fun _ => p.2).insert
          fun _ => p.1).subset ?_
      rintro f (h | h | h | h | ⟨α, α', h⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr ⟨(α, α'), h.symm⟩)))
    refine ((List.finite_toSet q).biUnion fun p _ => h p).subset ?_
    rintro f ⟨p, hp, hf⟩
    exact Set.mem_biUnion hp hf
  · have h : ∀ s : Ω → FStep m P, (stepIn s).Finite := fun s =>
      (Set.finite_singleton _).union ((hM _).union ((hM _).union (Set.finite_range _)))
    refine ((List.finite_toSet l).biUnion fun s _ => h s).subset ?_
    rintro f ⟨s, hs, hf⟩
    exact Set.mem_biUnion hs hf

/-- What is asked of a family of instances: side, parity and fold of the operators do not depend on the
    instance, the Hamiltonians have norm at most `B`, the operators norm at most one, and the total time
    is at most `T`. -/
structure Admissible (T B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)) : Prop where
  kind : ∀ s ∈ l, SameKind s
  prep : ∀ ω, pp m * h₀ ω = h₀ ω * pp m ∧ (h₀ ω).IsHermitian ∧ ‖h₀ ω‖ ≤ B
  step : ∀ ω, ∀ s ∈ l, (s ω).h.IsHermitian ∧ ‖(s ω).h‖ ≤ B ∧ ‖(s ω).A‖ ≤ 1
  time : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T

/-- Error of a quotient. -/
lemma norm_div_sub_div_le {a b a' b' : ℂ} {z δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hb : z ≤ ‖b‖) (hab : ‖a‖ ≤ 2 * ‖b‖) (ha' : ‖a' - a‖ ≤ z * δ / 8) (hb' : ‖b' - b‖ ≤ z * δ / 8) :
    b' ≠ 0 ∧ ‖a' / b' - a / b‖ ≤ δ := by
  have h1 : 15 / 16 * z ≤ ‖b'‖ := by
    have := norm_sub_norm_le b (b - b')
    rw [sub_sub_cancel, norm_sub_rev] at this
    nlinarith
  have hb0 : 0 < ‖b‖ := hz.trans_le hb
  have hb1 : 0 < ‖b'‖ := lt_of_lt_of_le (by positivity) h1
  have n0 : b ≠ 0 := norm_pos_iff.mp hb0
  have n1 : b' ≠ 0 := norm_pos_iff.mp hb1
  refine ⟨n1, ?_⟩
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b' * b) := by field_simp; ring
  have h2 : ‖(a' - a) * b - a * (b' - b)‖ ≤ 3 * (z * δ / 8) * ‖b‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 : ‖a' - a‖ * ‖b‖ ≤ z * δ / 8 * ‖b‖ := by gcongr
    have h4 : ‖a‖ * ‖b' - b‖ ≤ 2 * ‖b‖ * (z * δ / 8) := by gcongr
    linarith
  rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  have h5 : 3 * (z * δ / 8) ≤ δ * ‖b'‖ := by nlinarith
  calc _ ≤ δ * ‖b'‖ * ‖b‖ := by gcongr
    _ = _ := by ring

lemma card_mode (m P M : ℕ) :
    Fintype.card (Mode P (Lex (Fin M × Fin m))) = (P + 1) * (2 * (M * m)) := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_lex,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Cost of the entries of one stage, in terms of the dimension of the auxiliary model. -/
lemma stageCost_dim (m P M : ℕ) : stageCost (4 ^ ((P + 1) * m * (M + 1))) (2 ^ m)
    ((P + 1) * (2 * (M * m))) ((P + 1) * (4 * m)) ≤ 211 * (4 ^ ((P + 1) * m * (M + 1))) ^ 3 := by
  have e : ∀ n : ℕ, 4 ^ n = 2 ^ n * 2 ^ n := fun n => by rw [← mul_pow]; rfl
  set E := (P + 1) * m * (M + 1) with hE
  have h1 : E < 2 ^ E := Nat.lt_two_pow_self
  have h2 : m ≤ E := by
    calc m = 1 * m * 1 := by ring
      _ ≤ _ := by rw [hE]; gcongr <;> omega
  refine stageCost_le (E := E) ?_ ?_ (Nat.one_le_pow _ _ (by norm_num)) ?_ ?_ ?_
  · rw [e]; exact Nat.mul_le_mul h1.le h1.le
  · rw [e]; nlinarith
  · rw [← e]; exact Nat.pow_le_pow_right (by norm_num) h2
  · rw [hE]; nlinarith [Nat.zero_le ((P + 1) * m)]
  · rw [hE]; nlinarith [Nat.zero_le ((P + 1) * m * M)]

/-- Theorem 1 with the number of operations. Let the spectral density `Γ` be sectorial and positive on
    the real axis. There is a constant `K`, which depends only on `Γ`, such that for all `P`, `β`, `T`
    and `δ` one rule with `M ≤ K log²(W/δ)` nodes serves all impurities: for every family `Ω` of
    instances with `J` steps on `P + 1` folds, total time at most `T` and impurity Hamiltonians of norm
    at most `B`, one program without branches computes the correlators of the continuous bath up to `2δ`
    from the finitely many `inputs`, in at most `N³ ((J + 1)(P + 1)(1 + B) W/δ)^K` operations, where
    `N = 4^((P + 1) m (M + 1))` is the dimension of the auxiliary model. -/
theorem theorem_one_cost {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, hmain⟩ := rule_folds G hp
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  refine ⟨max ⌈K₀⌉₊ k₀, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hmain P β T δ hβ hT hδ hδ1 hW
  refine ⟨q, q1.trans ?_, fun Ω B h₀ l hB ⟨hk, H0, H1, H2⟩ => ?_⟩
  · have : K₀ ≤ (max ⌈K₀⌉₊ k₀ : ℕ) := (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left _ _)
    gcongr
  let θ : Par m K₀ := ⟨l.length, P, q.length, β, T, δ, B, hβ, hT, hδ, hδ1, hW, hB, q1⟩
  have hin : ruleIn Ω Γ q β ⊆ inputs Γ q β h₀ l := fun x hx => .inr (.inl hx)
  have gen : ∀ (re : Bool) (h : IOp m) (lam : Fin m → ℂ), ‖h‖ ≤ B → (∀ α, ‖lam α‖ ≤ 1) →
      ‖auxGenF (ruleFam Γ q) P β re h lam‖ ≤ θ.g := fun re h lam hh hlam => by
    refine (norm_gen_le _ β re h hlam (norm_fz_le (fun p hp => (q2 p hp).2) re) norm_ampX_le
      (norm_ampY_le q3 hβ.le (fun p hp => (q2 p hp).1) re) (card_mode m P _) rfl).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := cost_values (known_rule hin) hβ.le (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inl hx))) (l := l)
    (fun s hs => ⟨fun x hx => .inr (.inr (.inr ⟨s, hs, hx⟩)), hk s hs⟩) (card_auxF m P q.length)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_mode m P _) rfl (g := θ.g)
    (θ.g_nonneg hK₀) hT (δ := z₀ * δ / 8) (by positivity) (by nlinarith)
    (fun ω => gen _ _ _ (H0 ω).2.2 fun _ => by simp)
    (fun ω s hs => ⟨gen _ _ _ (H1 ω s hs).2.1 (s ω).lam_le, (H1 ω s hs).2.2⟩) H2
  obtain ⟨-, c₀, hc₀, hsgn⟩ := sgn_const l hk
  have key : ∀ ω, zb ω ≠ 0 ∧ ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧
      ‖c₀ * (za ω / zb ω) - c‖ ≤ 2 * δ := fun ω => by
    obtain ⟨c, c1, c2, c3, c4⟩ := q4 (h₀ ω) (l.map fun s => s ω) (H0 ω).1 (H0 ω).2.1 (fun s hs => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(H1 ω s' hs').1, (H1 ω s' hs').2.2⟩) (by rw [List.map_map]; exact H2 ω)
    have hz2 : z₀ ≤ ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ c3
      rw [hz₀]
      have := (H0 ω).2.2
      gcongr ?_ / 2
      exact Real.exp_le_exp.mpr (by nlinarith)
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 hz2 c4 (hval ω).1 (hval ω).2
    refine ⟨d1, c, c1, ?_⟩
    have hs1 : ‖c₀‖ ≤ 1 := by rw [← hsgn ω]; exact (norm_sgnF _).le
    have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (ruleFam Γ q) β (h₀ ω)
        (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) +
        (auxCorrF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) - c) := by
      rw [auxCorrF, hsgn ω]; ring
    rw [e, two_mul]
    refine norm_add_le_of_le ?_ c2
    rw [norm_mul]
    exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul δ).le
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, ?_, ?_, fun ω => (key ω).2⟩
  · refine hc.bind fun S₁ s1 g1 => ((cost_gauss hc₀).mul (k' := 1) (.op (.div (g1 (.inl rfl))
      (g1 (.inr rfl)) fun ω => (key ω).1))).le (by omega)
  · have hN : 1 ≤ 4 ^ ((P + 1) * m * (q.length + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have h1 := steps_le hK₀ θ hN (stageCost_dim m P q.length) hkle
    push_cast at h1 ⊢
    refine h1.trans (mul_le_mul_of_nonneg_left ((hk₀ θ).trans ?_) (by positivity))
    exact pow_le_pow_right₀ (by linarith [θ.X_ge]) (le_max_right _ _)

/-- The bound of `theorem_one_cost` as an exponential of `(P + 1) log² Y`. -/
lemma cost_exp {K J P M : ℕ} {B Y : ℝ} (hB : 0 ≤ B) (hY : 2 ≤ Y) (hM : (M : ℝ) ≤ K * Real.log Y ^ 2) :
    ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((J + 1) * (P + 1) * (1 + B) * Y) ^ K ≤
      Real.exp ((6 * m * (K + 4) + 6 * K : ℕ) * (P + 1) * Real.log Y ^ 2) *
        ((J + 1) * (1 + B)) ^ (6 * m * (K + 4) + 6 * K) := by
  set L := Real.log Y with hLdef
  have hL2 : 1 / 2 ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
    have := Real.log_le_log two_pos hY
    norm_num at *; linarith
  have hL : 1 ≤ 4 * L ^ 2 := by nlinarith
  have hL1 : L ≤ 2 * L ^ 2 := by nlinarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by gcongr <;> linarith
      _ = _ := by rw [← Real.exp_add]; norm_num
  have a1 : ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 ≤
      Real.exp (6 * m * (K + 4) * ((P + 1) * L ^ 2)) := by
    calc _ ≤ (Real.exp 2 ^ ((P + 1) * m * (M + 1))) ^ 3 := by gcongr
      _ = Real.exp (6 * m * (P + 1) * (M + 1)) := by
        rw [← pow_mul, ← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ Real.exp (6 * m * (P + 1) * (K * L ^ 2 + 4 * L ^ 2)) := by gcongr
      _ = _ := by ring_nf
  have a2 : ((P : ℝ) + 1) * Y ≤ Real.exp (6 * ((P + 1) * L ^ 2)) := by
    have e1 : (P : ℝ) + 1 ≤ Real.exp (P + 1) := by linarith [Real.add_one_le_exp ((P : ℝ) + 1)]
    calc _ ≤ Real.exp (P + 1) * Real.exp L := by
          rw [hLdef, Real.exp_log (by linarith)]; gcongr
      _ = Real.exp ((P + 1) * 1 + L) := by rw [← Real.exp_add, mul_one]
      _ ≤ Real.exp ((P + 1) * (4 * L ^ 2) + (P + 1) * (2 * L ^ 2)) := by
          gcongr
          exact hL1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      _ = _ := by ring_nf
  have a3 : (1 : ℝ) ≤ (J + 1) * (1 + B) := by nlinarith
  calc _ = ((4 : ℝ) ^ ((P + 1) * m * (M + 1))) ^ 3 * ((((P : ℝ) + 1) * Y) ^ K *
        ((J + 1) * (1 + B)) ^ K) := by rw [← mul_pow]; ring_nf
    _ ≤ Real.exp (6 * m * (K + 4) * ((P + 1) * L ^ 2)) * (Real.exp (6 * ((P + 1) * L ^ 2)) ^ K *
        ((J + 1) * (1 + B)) ^ (6 * m * (K + 4) + 6 * K)) := by
        have a4 : ((P : ℝ) + 1) * Y ≥ 0 := by positivity
        gcongr ?_ * (?_ ^ K * ?_)
        exact pow_le_pow_right₀ a3 (by omega)
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf

/-- **Theorem 1 as a statement about cost.** Let the spectral density `Γ` be sectorial and positive on
    the real axis. With a constant `K` that depends only on `Γ`, one program without branches computes
    the correlators of the continuous bath up to `2δ` in at most
    `exp(K (P + 1) log²(W/δ)) ((J + 1)(1 + B))^K` operations, `W = 4m(P + 1)(T + β) ≥ 1`. The inputs are
    `β`, the data of the bath at `K log²(W/δ)` nodes, and the entries of `h₀` and of the `J` steps. -/
theorem theorem_one_cost_exp {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k : ℕ), Computes (inputs Γ q β h₀ l) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B)) ^ K ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K, h⟩ := theorem_one_cost.{u} G hp
  refine ⟨6 * m * (K + 4) + 6 * K, fun P β T δ hβ hT hδ hδ1 hW => ?_⟩
  obtain ⟨q, q1, q2⟩ := h P β T δ hβ hT hδ hδ1 hW
  refine ⟨q, q1.trans ?_, fun Ω B h₀ l hB H => ?_⟩
  · gcongr
    omega
  · obtain ⟨z, k, k1, k2, k3⟩ := q2 Ω B h₀ l hB H
    exact ⟨z, k, k1, k2.trans (cost_exp hB (by rw [le_div_iff₀ hδ]; linarith) q1), k3⟩

end main

end ImpurityComplexity.Folds
