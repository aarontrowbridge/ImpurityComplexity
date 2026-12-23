import ImpurityComplexity.AuxContinuousExact
import ImpurityComplexity.AuxContinuousTrace

/-!
# The auxiliary model represents its kernel exactly

The hybridization expansion of the impurity on `P + 1` folds for a kernel `K_{αα'}(s, u)`: `hybTerm
K n` is the integral over `n` couplings `d†`, `d` at ordered times on the contour of the sum over
the pairings of the kernel in folded order (`foldKer K`) times the contour-ordered correlator of the
impurity alone (`impVal`). `aux_exact`: for auxiliary modes of arbitrary complex frequencies and
couplings the value of the auxiliary model is the sum of this series for the kernel `K(s, u) = ∑ W_m
g_u(ω_m) e^{-iω_m s}` that they generate. `aux_representation` is the quotient, eq. `eq:algorithm`,
and `phys_representation` the same series for a discrete bath, whose value is the correlator of
impurity and bath.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

/-! ## The pairings depend on ordered pairs only -/

section congr
variable {ι : Type*} {k k' : ι → ι → ℂ}

lemma absorb_congr (x : ι) : ∀ w : List (ι × Bool), (∀ p ∈ w, k x p.1 = k' x p.1) →
    absorb k x w = absorb k' x w
  | [], _ => rfl
  | p :: w, h => by
    rw [absorb, absorb, h p List.mem_cons_self,
      absorb_congr x w fun q hq => h q (List.mem_cons_of_mem _ hq)]

lemma psum_congr : ∀ (n : ℕ) (w : List (ι × Bool)),
    (w.map Prod.fst).Pairwise (fun x y => k x y = k' x y) → psum k n w = psum k' n w
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, (x, b) :: w, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    cases b
    · exact psum_congr n w h.2
    · rw [psum, psum, absorb_congr x w fun p hp => h.1 p.1 (List.mem_map_of_mem hp)]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      rw [psum_congr n q.2 (by rw [absorb_fst k' x w q hq]; exact h.2)]

lemma pairings_congr (l : List ι) (h : l.Pairwise fun x y => k x y = k' x y) :
    pairings k l = pairings k' l :=
  psum_congr _ _ (by simpa [Function.comp_def] using h)

end congr

lemma Ordered.pairwise : ∀ {T : ℝ} {vs : List (ℝ × ℕ)}, Ordered T vs →
    (∀ v ∈ vs, 0 < v.1 ∧ v.1 ≤ T) ∧
      vs.Pairwise fun x y => 0 < y.1 ∧ y.1 ≤ x.1 ∧ x.1 ≤ T
  | _, [], _ => by simp
  | T, v :: vs, ⟨h1, h2, h3⟩ => by
    obtain ⟨a1, a2⟩ := h3.pairwise
    refine ⟨fun w hw => ?_, List.pairwise_cons.mpr ⟨fun w hw => ⟨(a1 w hw).1, (a1 w hw).2, h2⟩,
      a2.imp fun h => ⟨h.1, h.2.1, h.2.2.trans h2⟩⟩⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨h1, h2⟩
    · exact ⟨(a1 w hw).1, (a1 w hw).2.trans h2⟩

/-! ## Words under a homomorphism -/

section hom
open NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}
variable {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] [CompleteSpace R']
variable {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {M' : Modes R' κ'}

/-- The operators of `s` are the images of those of `s'`. -/
def ExtOf (ε : R' →ₐ[ℂ] R) (s : Seg M) (s' : Seg M') : Prop :=
  s.L = ε s'.L ∧ s.X = ε s'.X ∧ s.t = s'.t ∧ ∀ c, vD s c = ε (vD s' c)

variable {ε : R' →ₐ[ℂ] R}

lemma extOf_cut {l : List (Seg M)} {l' : List (Seg M')} (h : List.Forall₂ (ExtOf ε) l l') :
    len l = len l' ∧ ∀ τ, List.Forall₂ (ExtOf ε) (cut l τ) (cut l' τ) ∧
      List.Forall₂ (ExtOf ε) (late l τ) (late l' τ) ∧ ∀ c, dAt l τ c = ε (dAt l' τ c) := by
  induction h with
  | nil => exact ⟨rfl, fun τ => ⟨.nil, .nil, fun c => (map_zero ε).symm⟩⟩
  | @cons s s' r r' h hr ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨by rw [len, len, i1, h.2.2.1], fun τ => ?_⟩
    rw [cut, cut, late, late, i1]
    simp only [dAt, i1]
    split_ifs
    · exact ⟨(i2 τ).1, .cons h (i2 τ).2.1, (i2 τ).2.2⟩
    · refine ⟨.cons ⟨h.1, (map_one ε).symm, rfl, h.2.2.2⟩ hr,
        .cons ⟨h.1, h.2.1, ?_, h.2.2.2⟩ .nil, h.2.2.2⟩
      show max (s.t - _) 0 = max (s'.t - _) 0
      rw [h.2.2.1]

variable (hε : ∀ X, ε (exp X) = exp (ε X))
include hε

lemma extOf_bare {l : List (Seg M)} {l' : List (Seg M')} (h : List.Forall₂ (ExtOf ε) l l') :
    bareC l = ε (bareC l') := by
  induction h with
  | nil => exact (map_one ε).symm
  | cons h _ ih =>
    rw [bareC, bareC, ih, h.1, h.2.1, h.2.2.1, map_mul, map_mul, hε, map_smul]

lemma extOf_sysW : ∀ (vs : List (ℝ × ℕ)) {l : List (Seg M)} {l' : List (Seg M')},
    List.Forall₂ (ExtOf ε) l l' → sysW vs l = ε (sysW vs l')
  | [], _, _, h => extOf_bare hε h
  | v :: vs, _, _, h => by
    obtain ⟨-, h2⟩ := extOf_cut h
    rw [sysW, sysW, extOf_bare hε (h2 v.1).2.1, (h2 v.1).2.2, extOf_sysW vs (h2 v.1).1, map_mul,
      map_mul]

end hom

end ImpurityComplexity.ModeWords

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## The impurity alone -/

/-- States of the impurity on all folds. -/
abbrev IF (m P : ℕ) := Fin (P + 1) → IS m

/-- No modes: the functional `X ↦ ⟨⟨1| X |init⟩⟩` on the impurity copies. -/
noncomputable def noModes (m P : ℕ) : Modes (Matrix (IF m P) (IF m P) ℂ) PEmpty.{1} where
  f := fun k => k.elim
  fd := fun k => k.elim
  φ := fn (rr (Finset (Fin m)) (P + 1)) (gg (1 : IOp m) fun _ => 1)
  car := fun k => k.elim
  ff := fun k => k.elim
  fdfd := fun k => k.elim
  left := fun k => k.elim
  right := fun k => k.elim

/-- A segment of the contour of the impurity: the generator `-i[h, ·]` on all folds (`-h` on the
    first fold in imaginary time), the couplings `λ d†`, `λ̄ d` from the left and from the right on
    every fold with their prefactors, and the external operator. -/
noncomputable def segI (re : Bool) (s : FStep m P) : Seg (noModes m P) where
  L := LF P (sp (pp m)) re (lgen re s.h)
  z := fun k => k.elim
  C := (P + 1) * (4 * m)
  D c := clF s.lam re (decF c).1 (dec (decF c).2) • dr (sp (pp m)) true (decF c).1
    (eo (dd (dec (decF c).2).2 (dag (dec (decF c).2).1)) (lft (dec (decF c).2).1) true)
  α _ := fun k => k.elim
  β _ := fun k => k.elim
  t := s.t
  X := dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)
  σ := sg s.o
  t_nonneg := s.t_nonneg
  fL := fun k => k.elim
  Lfd := fun k => k.elim
  fD := fun _ k => k.elim
  Dfd := fun _ k => k.elim
  fX := fun k => k.elim
  Xfd := fun k => k.elim

/-- The contour of the impurity: the steps, latest first, after the preparation. -/
noncomputable def impContour (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) {β : ℝ} (hβ : 0 ≤ β)
    (l : List (FStep m P)) : List (Seg (noModes m P)) :=
  l.map (segI true) ++ [segI false (prepF h₀ H hβ)]

/-- **The contour-ordered correlator of the impurity alone** with the couplings `D(x)` inserted at
    the vertices `x = (τ, c)`; the times `τ ≤ β` lie on the imaginary leg, `τ - β` is the physical
    time. -/
noncomputable def impVal (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) {β : ℝ} (hβ : 0 ≤ β)
    (l : List (FStep m P)) (vs : List (ℝ × ℕ)) : ℂ :=
  (noModes m P).φ (sysW vs (impContour h₀ H hβ l))

/-! ## The kernel in folded order -/

/-- The kernel between an operator of type `t` (`d†` if `true`) that is later by the physical time
    `s` and the imaginary time `τ`, and a coupling `k` (`d†`, `d` from the left, `d†`, `d` from the
    right): `±K(s, u)` or `±K(s, u)*`, with `u ∈ [0, β]`. -/
noncomputable def legK (K : Fin m → Fin m → ℝ → ℝ → ℂ) (β : ℝ) (re t : Bool) (k : Fin 4)
    (α α' : Fin m) (σ : ℂ) (s τ : ℝ) : ℂ := match t, k with
  | true, 0 => 0
  | true, 1 => σ * K α α' s (β - τ)
  | true, 2 => 0
  | true, 3 => if re then -(σ * K α α' s (-τ)) else 0
  | false, 0 => σ * conj (K α α' s τ)
  | false, 1 => 0
  | false, 2 => if re then -(σ * conj (K α α' s (β + τ))) else 0
  | false, 3 => 0

/-- Length of the contour: `β` and the times of the steps. -/
noncomputable def lenF (β : ℝ) : List (FStep m P) → ℝ
  | [] => β
  | s :: l => lenF β l + s.t

/-- Sign of the odd external operators after the time `τ'`. -/
noncomputable def sgAll (β : ℝ) : List (FStep m P) → ℝ → ℂ
  | [], _ => 1
  | s :: l, τ' => sg s.o * if τ' ≤ lenF β l then sgAll β l τ' else 1

/-- Sign of the odd external operators between the times `τ'` and `τ`. -/
noncomputable def sgB (β : ℝ) : List (FStep m P) → ℝ → ℝ → ℂ
  | [], _, _ => 1
  | _ :: l, τ, τ' => if τ ≤ lenF β l then sgB β l τ τ' else
      if τ' ≤ lenF β l then sgAll β l τ' else 1

/-- Physical time of a point of the contour. -/
noncomputable def ptF (β τ : ℝ) : ℝ := max (τ - β) 0
/-- Imaginary time of a point of the contour. -/
noncomputable def itF (β τ : ℝ) : ℝ := min τ β

/-- **The kernel `K` in folded order** (`eq:blocks`), between the later vertex `x` and the earlier
    vertex `y`: `±K(s, u)` or `±K(s, u)*` at the difference `s` of the physical times. The fold of
    `x` and the branch and fold of `y` decide between `g_β` and `g_0` (`kk`). -/
noncomputable def foldKer (K : Fin m → Fin m → ℝ → ℝ → ℂ) (β : ℝ) (l : List (FStep m P))
    (x y : ℝ × ℕ) : ℂ :=
  if hx : x.2 < (P + 1) * (4 * m) then
    if hy : y.2 < (P + 1) * (4 * m) then
      -legK K β (decide (β < y.1)) (tyF ⟨x.2, hx⟩)
        (kk (decF ⟨x.2, hx⟩).1 (decF ⟨y.2, hy⟩).1 (dec (decF ⟨y.2, hy⟩).2).1)
        (dec (decF ⟨x.2, hx⟩).2).2 (dec (decF ⟨y.2, hy⟩).2).2 (sgB β l x.1 y.1)
        (ptF β x.1 - ptF β y.1) (itF β x.1 - itF β y.1)
    else 0
  else 0

/-- **The term of order `n` of the hybridization expansion** for the kernel `K`. -/
noncomputable def hybTerm (K : Fin m → Fin m → ℝ → ℝ → ℂ) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m)
    {β : ℝ} (hβ : 0 ≤ β) (l : List (FStep m P)) (n : ℕ) : ℂ :=
  oint ((P + 1) * (4 * m)) n (lenF β l) fun vs =>
    pairings (foldKer K β l) vs * impVal h₀ H hβ l vs

/-! ## The contour of the auxiliary model -/

section contour
variable (G' : Fam J m) {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {M : Modes R (Lex (Fin (P + 1) × Lex (J ⊕ J)))}

/-- Segments whose modes have the energies and amplitudes of the auxiliary model. -/
structure AuxSeg (β : ℝ) (S : Bool → FStep m P → Seg M) : Prop where
  z : ∀ re s, (S re s).z = fz G' P re
  t : ∀ re s, (S re s).t = s.t
  σ : ∀ re s, (S re s).σ = sg s.o
  α : ∀ re s (c : ℕ), vα (S re s) c = if h : c < (P + 1) * (4 * m) then
    fx G' (decF ⟨c, h⟩).1 (tyF ⟨c, h⟩) (dec (decF ⟨c, h⟩).2).2 1 0 0 else 0
  β : ∀ re s (c : ℕ), vβ (S re s) c = if h : c < (P + 1) * (4 * m) then
    fy G' β re (decF ⟨c, h⟩).1 (dec (decF ⟨c, h⟩).2).1 (dec (decF ⟨c, h⟩).2).2 else 0

/-- The contour: steps, latest first, after the preparation. -/
def cS (S : Bool → FStep m P → Seg M) (l : List (FStep m P)) : List (Seg M) :=
  l.map (S true) ++ [S false (prepF h₀ H hβ)]

lemma le_lenF : ∀ l : List (FStep m P), β ≤ lenF β l
  | [] => le_rfl
  | s :: l => (le_lenF l).trans (le_add_of_nonneg_right s.t_nonneg)

variable {G'} {S : Bool → FStep m P → Seg M} (A : AuxSeg G' β S)
include A

lemma len_cS : ∀ l : List (FStep m P), len (cS hβ H S l) = lenF β l
  | [] => by
    show len [S false (prepF h₀ H hβ)] = β
    rw [len, len, A.t]; exact zero_add β
  | s :: l => by
    show len (S true s :: cS hβ H S l) = _
    rw [len, len_cS l, A.t, lenF]

/-- Evolution of an emitted amplitude. -/
lemma fx_go (re : Bool) (s : FStep m P) (j : Fin (P + 1)) (t : Bool) (α : Fin m) (σ : ℂ)
    (s₀ τ₀ u : ℝ) (v : Lex (Fin (P + 1) × Lex (J ⊕ J))) :
    fx G' j t α σ s₀ τ₀ v * Complex.exp (u * (S re s).z v) =
      if re then fx G' j t α σ (s₀ + u) τ₀ v else fx G' j t α σ s₀ (τ₀ + u) v := by
  rw [A.z]; exact fx_flow G' re t j α σ s₀ τ₀ u v

/-- An amplitude on its way from the end of the contour to the time `τ'`. -/
lemma late_amp (j : Fin (P + 1)) (t : Bool) (α : Fin m) : ∀ (l : List (FStep m P)) {τ' : ℝ},
    0 < τ' → τ' ≤ lenF β l → ∀ (σ : ℂ) (s₀ : ℝ) (v : Lex (Fin (P + 1) × Lex (J ⊕ J))),
      fx G' j t α σ s₀ 0 v * lamB (late (cS hβ H S l) τ') v =
        fx G' j t α (sgAll β l τ' * σ) (s₀ + (lenF β l - β) - ptF β τ') (β - itF β τ') v
  | [], τ', h0, h1, σ, s₀, v => by
    have h1' : τ' ≤ β := h1
    have h2 : ¬ τ' ≤ len ([] : List (Seg M)) := by rw [len]; linarith
    have h3 := fx_go A false (prepF (P := P) h₀ H hβ) j t α σ s₀ 0 (β - τ') v
    simp only [Bool.false_eq_true, ite_false, zero_add] at h3
    have e1 : lamB (late (cS hβ H S ([] : List (FStep m P))) τ') v =
        Complex.exp (((β - τ' : ℝ) : ℂ) * (S false (prepF h₀ H hβ)).z v) := by
      show lamB (late [S false (prepF h₀ H hβ)] τ') v = _
      rw [late, ite_eq_right h2, lamB, lamB]
      show (S false (prepF h₀ H hβ)).σ * Complex.exp
        ((max ((S false (prepF h₀ H hβ)).t - (τ' - len ([] : List (Seg M)))) 0 : ℝ) * _) * 1 = _
      rw [A.σ, A.t, len, sub_zero]
      show sg false * Complex.exp ((max (β - τ') 0 : ℝ) * _) * 1 = _
      rw [max_eq_left (by linarith), mul_one]
      exact one_mul _
    rw [e1, h3, sgAll, one_mul, lenF, ptF, itF, max_eq_right (by linarith), min_eq_left h1']
    congr 1; ring
  | s :: l, τ', h0, h1, σ, s₀, v => by
    have hβl := le_lenF (P := P) (β := β) l
    have hsm := fun (σ' : ℂ) (a b : ℝ) => fx_smul G' t j α (sg s.o) σ' a b v
    show _ * lamB (late (S true s :: cS hβ H S l) τ') v = _
    rw [late, len_cS hβ H A l]
    by_cases h2 : τ' ≤ lenF β l
    · rw [ite_eq_left h2, lamB, A.σ, A.t]
      have h3 := fx_go A true s j t α σ s₀ 0 s.t v
      simp only [ite_true] at h3
      have h4 := late_amp j t α l h0 h2 (sg s.o * σ) (s₀ + s.t) v
      calc _ = sg s.o * (fx G' j t α σ s₀ 0 v * Complex.exp (s.t * (S true s).z v)) *
            lamB (late (cS hβ H S l) τ') v := by ring
        _ = _ := by
          rw [h3, hsm, h4, sgAll, ite_eq_left h2, lenF]
          have e1 : sgAll β l τ' * (sg s.o * σ) = sg s.o * sgAll β l τ' * σ := by ring
          have e2 : s₀ + s.t + (lenF β l - β) - ptF β τ' =
              s₀ + (lenF β l + s.t - β) - ptF β τ' := by ring
          rw [e1, e2]
    · have h5 : τ' ≤ lenF β l + s.t := h1
      have h6 : lenF β l < τ' := not_le.mp h2
      rw [ite_eq_right h2, lamB, lamB]
      show _ * ((S true s).σ * Complex.exp ((max ((S true s).t - (τ' - lenF β l)) 0 : ℝ) *
        (S true s).z v) * 1) = _
      rw [A.σ, A.t, max_eq_left (by linarith)]
      have h3 := fx_go A true s j t α σ s₀ 0 (s.t - (τ' - lenF β l)) v
      simp only [ite_true] at h3
      calc _ = sg s.o * (fx G' j t α σ s₀ 0 v * Complex.exp (((s.t - (τ' - lenF β l) : ℝ) : ℂ) *
            (S true s).z v)) := by ring
        _ = _ := by
          rw [h3, hsm, sgAll, ite_eq_right h2, mul_one, lenF, ptF, itF,
            max_eq_left (by linarith), min_eq_right (by linarith)]
          have e2 : s₀ + (s.t - (τ' - lenF β l)) = s₀ + (lenF β l + s.t - β) - (τ' - β) := by ring
          rw [e2, sub_self]

/-- The amplitude emitted at `τ` and evolved to `τ'`. -/
lemma amp (c : Fin ((P + 1) * (4 * m))) : ∀ (l : List (FStep m P)) {τ τ' : ℝ}, 0 < τ' → τ' ≤ τ →
    τ ≤ lenF β l → ∀ v : Lex (Fin (P + 1) × Lex (J ⊕ J)),
      aAt (cS hβ H S l) τ c v * lamB (late (cut (cS hβ H S l) τ) τ') v =
        fx G' (decF c).1 (tyF c) (dec (decF c).2).2 (sgB β l τ τ') (ptF β τ - ptF β τ')
          (itF β τ - itF β τ') v
  | [], τ, τ', h0, h1, h2, v => by
    have h2' : τ ≤ β := h2
    have e0 : ∀ {x : ℝ}, 0 < x → ¬ x ≤ len ([] : List (Seg M)) := fun hx => by
      rw [len]; linarith
    show aAt [S false (prepF h₀ H hβ)] τ c v *
      lamB (late (cut [S false (prepF h₀ H hβ)] τ) τ') v = _
    rw [aAt, ite_eq_right (e0 (h0.trans_le h1)), cut, ite_eq_right (e0 (h0.trans_le h1)),
      late, ite_eq_right (e0 h0), A.α, dite_eq_left c.isLt, lamB, lamB]
    show _ * (1 * Complex.exp ((max (max (τ - len ([] : List (Seg M))) 0 -
      (τ' - len ([] : List (Seg M)))) 0 : ℝ) * (S false (prepF (P := P) h₀ H hβ)).z v) * 1) = _
    rw [len, sub_zero, sub_zero, max_eq_left (h0.le.trans h1), max_eq_left (by linarith)]
    have h3 := fx_go A false (prepF (P := P) h₀ H hβ) (decF c).1 (tyF c)
      (dec (decF c).2).2 1 0 0 (τ - τ') v
    simp only [Bool.false_eq_true, ite_false, zero_add] at h3
    rw [one_mul, mul_one, h3, sgB, ptF, ptF, itF, itF, max_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_left h2', min_eq_left (h1.trans h2'), sub_self]
  | s :: l, τ, τ', h0, h1, h2, v => by
    have hβl := le_lenF (P := P) (β := β) l
    have h2' : τ ≤ lenF β l + s.t := h2
    show aAt (S true s :: cS hβ H S l) τ c v *
      lamB (late (cut (S true s :: cS hβ H S l) τ) τ') v = _
    rw [aAt, cut, len_cS hβ H A l]
    by_cases h3 : τ ≤ lenF β l
    · rw [ite_eq_left h3, ite_eq_left h3, sgB, ite_eq_left h3]
      exact amp c l h0 h1 h3 v
    · have h4 : lenF β l < τ := not_le.mp h3
      rw [ite_eq_right h3, ite_eq_right h3, sgB, ite_eq_right h3, A.α, dite_eq_left c.isLt,
        late, len_cS hβ H A l]
      by_cases h5 : τ' ≤ lenF β l
      · rw [ite_eq_left h5, ite_eq_left h5, lamB]
        show _ * (1 * Complex.exp ((max (τ - lenF β l) 0 : ℝ) * (S true s).z v) *
          lamB (late (cS hβ H S l) τ') v) = _
        rw [max_eq_left (by linarith), one_mul, ← mul_assoc]
        have h6 := fx_go A true s (decF c).1 (tyF c) (dec (decF c).2).2 1 0 0
          (τ - lenF β l) v
        simp only [ite_true, zero_add] at h6
        have e1 : ptF β τ = τ - β := max_eq_left (by linarith)
        have e2 : itF β τ = β := min_eq_right (by linarith)
        rw [h6, late_amp hβ H A _ _ _ l h0 h5, mul_one, e1, e2]
        congr 1; ring
      · have h6 : lenF β l < τ' := not_le.mp h5
        rw [ite_eq_right h5, ite_eq_right h5, lamB, lamB]
        show _ * (1 * Complex.exp ((max (max (τ - lenF β l) 0 - (τ' - lenF β l)) 0 : ℝ) *
          (S true s).z v) * 1) = _
        rw [max_eq_left (by linarith : 0 ≤ τ - lenF β l), max_eq_left (by linarith)]
        have h7 := fx_go A true s (decF c).1 (tyF c) (dec (decF c).2).2 1 0 0
          (τ - lenF β l - (τ' - lenF β l)) v
        simp only [ite_true, zero_add] at h7
        rw [one_mul, mul_one, h7, ptF, ptF, itF, itF, max_eq_left (by linarith),
          max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
          sub_self]
        congr 1; ring

/-- The amplitude absorbed at `τ'`. -/
lemma absorbed (c : Fin ((P + 1) * (4 * m))) : ∀ (l : List (FStep m P)) {τ' : ℝ}, 0 < τ' →
    τ' ≤ lenF β l → bAt (cS hβ H S l) τ' c =
      fy G' β (decide (β < τ')) (decF c).1 (dec (decF c).2).1 (dec (decF c).2).2
  | [], τ', h0, h1 => by
    have h1' : τ' ≤ β := h1
    have h2 : ¬ τ' ≤ len ([] : List (Seg M)) := by rw [len]; linarith
    show bAt [S false (prepF h₀ H hβ)] τ' c = _
    rw [bAt, ite_eq_right h2, A.β, dite_eq_left c.isLt, decide_eq_false (not_lt.mpr h1')]
  | s :: l, τ', h0, h1 => by
    have hβl := le_lenF (P := P) (β := β) l
    show bAt (S true s :: cS hβ H S l) τ' c = _
    rw [bAt, len_cS hβ H A l]
    split_ifs with h3
    · exact absorbed c l h0 h3
    · rw [A.β, dite_eq_left c.isLt, decide_eq_true (hβl.trans_lt (not_le.mp h3))]

lemma at_out {c : ℕ} (hc : ¬ c < (P + 1) * (4 * m)) : ∀ (l : List (FStep m P)) (τ : ℝ),
    aAt (cS hβ H S l) τ c = 0 ∧ bAt (cS hβ H S l) τ c = 0
  | [], τ => by
    show aAt [S false (prepF h₀ H hβ)] τ c = 0 ∧ bAt [S false (prepF h₀ H hβ)] τ c = 0
    rw [aAt, bAt]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨(A.α _ _ _).trans (dite_eq_right hc), (A.β _ _ _).trans (dite_eq_right hc)⟩
  | s :: l, τ => by
    show aAt (S true s :: cS hβ H S l) τ c = 0 ∧ bAt (S true s :: cS hβ H S l) τ c = 0
    rw [aAt, bAt]
    split_ifs
    · exact at_out hc l τ
    · exact ⟨(A.α _ _ _).trans (dite_eq_right hc), (A.β _ _ _).trans (dite_eq_right hc)⟩

/-- **The kernel of the auxiliary modes is `K` in folded order.** -/
lemma ker_eq (l : List (FStep m P)) {x y : ℝ × ℕ} (h0 : 0 < y.1) (h1 : y.1 ≤ x.1)
    (h2 : x.1 ≤ lenF β l) : ker (cS hβ H S l) x y = foldKer (G'.K β) β l x y := by
  unfold ker foldKer
  by_cases hx : x.2 < (P + 1) * (4 * m)
  · by_cases hy : y.2 < (P + 1) * (4 * m)
    · rw [dite_eq_left hx, dite_eq_left hy]
      congr 1
      have e1 := absorbed hβ H A ⟨y.2, hy⟩ l h0 (h1.trans h2)
      have e3 := amp hβ H A ⟨x.2, hx⟩ l h0 h1 h2
      simp only at e1 e3
      rw [e1, pair, Finset.sum_congr rfl fun v _ => by rw [e3 v]]
      exact (pair_fold β G' _ _ _ _ _ _ _ _ _ _).trans (Fam.pair_eq G' β _ _ _ _ _ _ _ _)
    · rw [dite_eq_left hx, dite_eq_right hy, (at_out hβ H A hy l y.1).2, pair_zero, neg_zero]
  · rw [dite_eq_right hx, (at_out hβ H A hx l x.1).1]
    simp [pair]

end contour

/-! ## The contour of the auxiliary model on the impurity copies -/

section small
variable (D : DiscreteModel m L) (G' : Fam J m) {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m}
  (H : pp m * h₀ = h₀ * pp m)

/-- A step of the auxiliary model. -/
noncomputable def sS (β : ℝ) (re : Bool) (s : FStep m P) :
    Seg (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))) := segS (pieceF D β G' re s)

lemma auxSeg_sS : AuxSeg G' β (sS D G' β (P := P)) where
  z _ _ := rfl
  t _ _ := rfl
  σ _ _ := rfl
  α _ _ _ := rfl
  β _ _ _ := rfl

lemma extOf_step (re : Bool) (s : FStep m P) :
    ExtOf (extHom _) (sS D G' β re s) (segI re s) := by
  refine ⟨rfl, rfl, rfl, fun c => ?_⟩
  show (if h : c < (P + 1) * (4 * m) then (sS D G' β re s).D ⟨c, h⟩ else 0) =
    ext _ (if h : c < (P + 1) * (4 * m) then (segI re s).D ⟨c, h⟩ else 0)
  split_ifs
  · rfl
  · exact ext_zero.symm

lemma extOf_contour : ∀ l : List (FStep m P),
    List.Forall₂ (ExtOf (extHom _)) (cS hβ H (sS D G' β) l) (impContour h₀ H hβ l)
  | [] => .cons (extOf_step D G' false _) .nil
  | s :: l => .cons (extOf_step D G' true s) (extOf_contour l)

lemma phi_ext (X : Matrix (IF m P) (IF m P) ℂ) :
    (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ (extHom _ X) =
      (noModes m P).φ X := by
  show fn (vac _ (rr (Occ m L) (P + 1) ᵥ* JF D β P)) (vac _ (gg (1 : IOp m) fun _ => 1))
    (ext _ X) = _
  rw [rr_JF, fn_vac_ext]; rfl

end small

/-! ## The representation -/

/-- **The auxiliary model represents its kernel exactly, in continuous time** (Proposition
    `prop:auxiliary`). Let the auxiliary modes have arbitrary complex frequencies and couplings
    `G'`, on any number of folds, with driven steps `l` and external operators on any branch. The
    value of the auxiliary model, vacuum to vacuum, is the sum of the hybridization expansion of the
    impurity for the kernel `K_{αα'}(s, u) = ∑_i a_{αi} b_{α'i} g_u(w_i) e^{-iw_i s}` of the modes
    in folded order. No bath with this kernel need exist. -/
theorem aux_exact (G' : Fam J m) {β : ℝ} (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m)
    (l : List (FStep m P)) : HasSum (hybTerm (G'.K β) h₀ H hβ l) (auxValF G' β h₀ l) := by
  let D : DiscreteModel m 0 := ⟨0, fun p => p.elim0, fun _ p => p.elim0⟩
  have hφ : Continuous (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ :=
    continuous_fn _ _
  have hC : ∀ s ∈ cS hβ H (sS D G' β) l, s.C ≤ (P + 1) * (4 * m) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs; exact le_rfl
    · rw [List.mem_singleton.mp hs]; exact le_rfl
  have h1 := modes_exact hφ (cS hβ H (sS D G' β) l) hC
  have h2 : (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
      (full (cS hβ H (sS D G' β) l)) = auxValF G' β h₀ l := by
    rw [← small_eq_auxF G' D h₀ H hβ l]
    congr 2
    simp only [cS, contourF, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  have A := auxSeg_sS (P := P) (β := β) D G'
  have h3 : ∀ n, oint ((P + 1) * (4 * m)) n (len (cS hβ H (sS D G' β) l)) (fun vs =>
      pairings (ker (cS hβ H (sS D G' β) l)) vs *
        (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
          (sysW vs (cS hβ H (sS D G' β) l))) = hybTerm (G'.K β) h₀ H hβ l n := by
    intro n
    rw [len_cS hβ H A l, hybTerm]
    refine oint_congr _ n (hβ.trans (le_lenF l)) fun vs hvs => ?_
    have e1 : pairings (ker (cS hβ H (sS D G' β) l)) vs =
        pairings (foldKer (G'.K β) β l) vs :=
      pairings_congr vs (hvs.pairwise.2.imp fun h => ker_eq hβ H A l h.1 h.2.1 h.2.2)
    have e2 : (MS (setupF D β P) (Lex (Fin (P + 1) × Lex (J ⊕ J)))).φ
        (sysW vs (cS hβ H (sS D G' β) l)) = impVal h₀ H hβ l vs := by
      have h4 := extOf_sysW (fun X => ext_exp X) vs (extOf_contour D G' hβ H l)
      exact (congrArg _ h4).trans (phi_ext D _)
    exact congrArg₂ (· * ·) e1 e2
  exact (congrArg₂ (fun f a => HasSum f a) (funext h3) h2).mp h1

/-- **Equation `eq:algorithm`.** For nodes `z` and matrix weights `W`, all complex, the auxiliary
    correlator is the quotient of the hybridization expansions with and without the external
    operators for the kernel `K̃(s, u) = ∑_i g_u(z_i) e^{-iz_i s} W_i`, with the sign `sgnF` between
    the folded order and the order on the contour. -/
theorem aux_representation {M : ℕ} (z : Fin M → ℂ) (W : Fin M → Matrix (Fin m) (Fin m) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (l : List (FStep m P)) :
    let K : Fin m → Fin m → ℝ → ℝ → ℂ := fun α α' s u =>
      (∑ i, (gu β u (z i) * Complex.exp (-Complex.I * z i * s)) • W i) α α'
    auxCorrF (nodeFam z W) β h₀ l = sgnF l * ((∑' n, hybTerm K h₀ H hβ l n) /
      ∑' n, hybTerm K h₀ H hβ ([] : List (FStep m P)) n) := by
  intro K
  have hK : (nodeFam z W).K β = K := by
    funext α α' s u; exact nodeFam_K z W β α α' s u
  rw [auxCorrF, ← (aux_exact (nodeFam z W) hβ H l).tsum_eq,
    ← (aux_exact (nodeFam z W) hβ H ([] : List (FStep m P))).tsum_eq, hK]

/-- **A discrete bath has the same representation.** The contour-ordered correlator of impurity and
    bath in the thermal state is the quotient of the same expansions for the kernel `K_{αα'}(s, u) =
    ∑_p V_{αp} V̄_{α'p} g_u(ε_p) e^{-iε_p s}` of the bath. So the auxiliary correlator is the
    correlator with the kernel `K` replaced by `K̃`. -/
theorem phys_representation (D : DiscreteModel m L) {β : ℝ} (hβ : 0 < β) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (l : List (FStep m P))
    (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    corrF D β h₀ l = sgnF l * ((∑' n, hybTerm ((physFam D).K β) h₀ H hβ.le l n) /
      ∑' n, hybTerm ((physFam D).K β) h₀ H hβ.le ([] : List (FStep m P)) n) := by
  rw [(aux_exact (physFam D) hβ.le H l).tsum_eq,
    (aux_exact (physFam D) hβ.le H ([] : List (FStep m P))).tsum_eq]
  have hc : Fam.Close (physFam D) (physFam D) β (l.map fun s => s.t).sum 0 := by
    intro α α' s u _ _ _ _; simp
  have h := (folds_sharp D (physFam D) H hh hβ l hl le_rfl le_rfl hc (by norm_num)).2
  rw [zero_mul, mul_zero] at h
  have := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  rw [← this, auxCorrF]

end ImpurityComplexity.Folds
