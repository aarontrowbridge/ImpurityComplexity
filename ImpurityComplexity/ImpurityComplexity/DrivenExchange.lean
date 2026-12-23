import ImpurityComplexity.OneFold

/-!
# Exchanging a driven bath for auxiliary modes

On each real-time step the bath levels have energies `e`, `Σ_p e_p c_p† c_p`, and the system starts
in the thermal state of the levels at `s = 0`. The thermofield modes keep the occupations of
`s = 0`; only their frequencies follow the levels (`pgen_realD`). `one_foldD` is `one_fold` for
this bath: an auxiliary family whose frequencies follow the drive on the real legs and are frozen on
the imaginary leg gives the error `4 η W²` if it reproduces the driven kernel
`∑ a b g_u(w(0)) e^{-i(Φ(s) - Φ(s'))}` up to `η`. With the bath's own modes it is exact
(`thermofield_driven`). The driven correlator is a thermal contour correlator, so Lemma 2 holds
for it (`driven_contour_stability`).
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

section levels
variable {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : IsParity P)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Bath P ι) (β : ℝ)
include hP

/-- `[Σ_p e_p c_p† c_p, ·]` counts the thermofield modes for any levels `e`, with the occupations
    of the levels of `b`. -/
theorem sl_sub_sr_levels (e : ι → ℝ) :
    sl (∑ p, (e p : ℂ) • ((b.c p)ᴴ * b.c p)) - sr (∑ p, (e p : ℂ) • ((b.c p)ᴴ * b.c p)) =
      ∑ p, (e p : ℂ) • (b.fd p * b.f β p - b.gd p * b.g β p) := by
  rw [sl_sum, sr_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sl_smul, sr_smul, ← smul_sub]
  congr 1
  have h1 : sr ((b.c p)ᴴ * b.c p) = -(tw P (b.c p) * tw P (b.c p)ᴴ) := by
    rw [tw_tw hP (b.odd p), neg_neg]
  have c1 := b.F_car hP β (.inl p) (.inl p)
  have c2 := b.F_car hP β (.inr p) (.inr p)
  have c3 := b.F_F hP β (.inl p) (.inr p)
  have c4 := b.Fd_Fd hP (.inl p) (.inr p)
  simp only [Bath.F, Bath.Fd, Sum.elim_inl, Sum.elim_inr, ite_true] at c1 c2 c3 c4
  have d1 : b.f β p * b.fd p = 1 - b.fd p * b.f β p := eq_sub_of_add_eq c1
  have d2 : b.g β p * b.gd p = 1 - b.gd p * b.g β p := eq_sub_of_add_eq c2
  have d3 : b.f β p * b.g β p = -(b.g β p * b.f β p) := eq_neg_of_add_eq_zero_left c3
  have d4 : b.gd p * b.fd p = -(b.fd p * b.gd p) := eq_neg_of_add_eq_zero_right c4
  rw [← sl_mul, h1, b.sl_c β, b.sl_cH β, b.tw_c β, b.tw_cH β, sub_neg_eq_add]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, d1, d2, d3, d4]
  module

end levels

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ)
variable {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-! ## The driven model -/

/-- The bath with levels `e`: `Σ_p e_p c_p† c_p`. -/
noncomputable def Hlev (e : Fin L → ℝ) : Matrix (Occ m L) (Occ m L) ℂ :=
  ∑ p, (e p : ℂ) • ((D.c p)ᴴ * D.c p)

/-- The Hamiltonian with impurity part `h`, couplings `lam` and bath levels `e`. -/
noncomputable def HL (e : Fin L → ℝ) (h : IOp m) (lam : Fin m → ℂ) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  imp h + HD D lam + Hlev D e

/-- At the levels of `D` it is the Hamiltonian of `D`. -/
lemma HL_eps (h : IOp m) (lam : Fin m → ℂ) : HL D D.ε h lam = HW D h lam := rfl

/-- A real-time step during which bath level `p` has energy `e p`. -/
structure LStep (m L : ℕ) extends Step m where
  e : Fin L → ℝ

/-- A step that also gives the frequency `w j` of auxiliary mode `j`. -/
structure DStep (m L : ℕ) (J : Type*) extends LStep m L where
  w : J → ℂ

/-- The family `G` with the frequencies `w`. -/
def Fam.tune {I : Type*} (G : Fam I m) (w : I → ℂ) : Fam I m := { G with w := w }

/-- A driven real-time segment: the frequencies of the physical modes are the levels `e`, those of
    the auxiliary modes are `w`; the couplings, and with them the thermal factors, are those of
    `s = 0`. -/
noncomputable def pieceD (s : DStep m L J) : Piece' (setup D β) (Lex (J ⊕ J)) :=
  { piece D β G' true s.toStep with
    z := ((physFam D).tune fun p => (s.e p : ℂ)).z true
    z' := (G'.tune s.w).z true }

lemma pfree_levels (e : Fin L → ℝ) :
    pfree (setup D β) (((physFam D).tune fun p => (e p : ℂ)).z true) =
      (-Complex.I) • (sl (Hlev D e) - sr (Hlev D e)) := by
  have h := sl_sub_sr_levels PP_isParity (bathOf D) β e
  have e1 : ∑ p, (e p : ℂ) • (((bathOf D).c p)ᴴ * (bathOf D).c p) = Hlev D e := rfl
  rw [e1] at h
  rw [h, pfree, sum_two, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (-Complex.I * (e p : ℂ)) • ((bathOf D).fd p * (bathOf D).f β p) +
    conj (-Complex.I * (e p : ℂ)) • ((bathOf D).gd p * (bathOf D).g β p) =
    (-Complex.I) • ((e p : ℂ) • ((bathOf D).fd p * (bathOf D).f β p -
      (bathOf D).gd p * (bathOf D).g β p))
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  module

/-- **In real time the driven generator is `-i[H(s), ·]`**, with the levels of the step. -/
theorem pgen_realD (s : DStep m L J) :
    pgen (pieceD D β G' s) =
      (-Complex.I) • (sl (HL D s.e s.h s.lam) - sr (HL D s.e s.h s.lam)) := by
  have hc := couplings_eq D β G' true s.toStep
  rw [pgen]
  show lgen true (imp s.h) + pfree (setup D β) (((physFam D).tune fun p => (s.e p : ℂ)).z true) +
    ∑ c, (piece D β G' true s.toStep).D c * plin (setup D β) ((piece D β G' true s.toStep).x c)
      ((piece D β G' true s.toStep).y c) = _
  rw [hc, pfree_levels]
  show (-Complex.I) • (sl (imp s.h) - sr (imp s.h)) + _ +
    ((-Complex.I) • cs D 0 _ + Complex.I • cs D 1 _ + Complex.I • cs D 2 _ +
      (-Complex.I) • cs D 3 _) = _
  rw [HL, sl_add, sl_add, sr_add, sr_add, sl_HD, sr_HD]
  generalize cs D 0 _ = a0, cs D 1 _ = a1, cs D 2 _ = a2, cs D 3 _ = a3, sl (imp s.h) = b0,
    sr (imp s.h) = b1, sl (Hlev D s.e) = b2, sr (Hlev D s.e) = b3
  module

lemma herm_Hlev (e : Fin L → ℝ) : (Hlev D e).IsHermitian := by
  show (Hlev D e)ᴴ = Hlev D e
  rw [Hlev, conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp

lemma herm_HL (e : Fin L → ℝ) {h : IOp m} (hh : h.IsHermitian) (lam : Fin m → ℂ) :
    (HL D e h lam).IsHermitian := by
  have h1 : HL D e h lam = HW D h lam + (Hlev D e - Hlev D D.ε) := by
    rw [HL, HW]; show _ = _ + _ + Hlev D D.ε + _; abel
  rw [h1]
  exact (herm_HW D hh lam).add ((herm_Hlev D e).sub (herm_Hlev D D.ε))

/-! ## The value of the driven contour -/

/-- The state after the driven steps `l`, latest first: evolve with the levels of the step, then
    act. -/
noncomputable def stateL (l : List (LStep m L)) (ρ : Matrix (Occ m L) (Occ m L) ℂ) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  l.foldr (fun s Y => act s.toStep (exp ((-(Complex.I * s.t)) • HL D s.e s.h s.lam) * Y *
    exp ((Complex.I * s.t) • HL D s.e s.h s.lam))) ρ

/-- **The correlator of the driven bath**: prepare the thermal state of `H(0)`, run the driven
    steps `l` (latest first), take the trace. -/
noncomputable def corrL (β : ℝ) (h₀ : IOp m) (l : List (LStep m L)) : ℂ :=
  (stateL D l (heat (HW D h₀ fun _ => 1) β)).trace / (heat (HW D h₀ fun _ => 1) β).trace

/-- Undriven steps. -/
def Step.lev (s : Step m) (e : Fin L → ℝ) : LStep m L := { s with e := e }

/-- With the levels of `D` on every step the driven correlator is `corr`. -/
lemma corrL_eps (h₀ : IOp m) (l : List (Step m)) :
    corrL D β h₀ (l.map fun s => s.lev D.ε) = corr D β h₀ l := by
  have : ∀ ρ, stateL D (l.map fun s => s.lev D.ε) ρ = state D l ρ := by
    intro ρ
    induction l with
    | nil => rfl
    | cons s l ih =>
      have e1 : stateL D ((s :: l).map fun s => s.lev D.ε) ρ =
          act s (exp ((-(Complex.I * s.t)) • HW D s.h s.lam) *
            stateL D (l.map fun s => s.lev D.ε) ρ * exp ((Complex.I * s.t) • HW D s.h s.lam)) := rfl
      have e2 : state D (s :: l) ρ = act s (exp ((-(Complex.I * s.t)) • HW D s.h s.lam) *
          state D l ρ * exp ((Complex.I * s.t) • HW D s.h s.lam)) := rfl
      rw [e1, e2, ih]
  rw [corrL, corr, this]

variable {β}

/-- The driven contour: real-time segments, latest first, after the preparation in the thermal
    state of `H(0)`. -/
noncomputable def contourD (l : List (DStep m L J)) (h : IOp m) (H : pp m * h = h * pp m)
    (hβ : 0 ≤ β) : List (Piece' (setup D β) (Lex (J ⊕ J))) :=
  l.map (pieceD D β G') ++ [piece D β G' false (prep h H hβ)]

/-- Unnormalized driven correlator of the impurity with the modes `G'`. -/
noncomputable def smallD (β : ℝ) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (DStep m L J)) : ℂ :=
  (MS (setup D β) (Lex (J ⊕ J))).φ (full ((contourD D G' l h₀ H hβ).map segS))

/-- Without real-time steps nothing is driven. -/
lemma smallD_nil (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β) :
    smallD D G' β h₀ H hβ [] = small D G' β h₀ H hβ [] := rfl

lemma evol_realD (s : DStep m L J) (t : ℝ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    exp ((t : ℂ) • pgen (pieceD D β G' s)) *ᵥ vc Y =
      vc (exp ((-(Complex.I * t)) • HL D s.e s.h s.lam) * Y *
        exp ((Complex.I * t) • HL D s.e s.h s.lam)) := by
  rw [pgen_realD]
  have : (t : ℂ) • (-Complex.I) • (sl (HL D s.e s.h s.lam) - sr (HL D s.e s.h s.lam)) =
      sl ((-(Complex.I * t)) • HL D s.e s.h s.lam) + sr ((Complex.I * t) • HL D s.e s.h s.lam) := by
    rw [sl_smul, sr_smul]; module
  rw [this, exp_sl_sr_vc]

lemma bare_stateD (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β) (l : List (DStep m L J)) :
    ∃ U, bareC ((contourD D G' l h H hβ).map segA) = ext _ U ∧
      U *ᵥ (setup D β).c = vc (stateL D (l.map (·.toLStep)) (thermal D β h)) := by
  induction l with
  | nil =>
    refine ⟨Eop L (1 : IOp m) true false *
      exp ((β : ℂ) • pgen (piece D β G' false (prep h H hβ))), ?_, prep_value D G' h H hβ⟩
    exact ext_e1 _ _ _
  | cons s l ih =>
    obtain ⟨U, h1, h2⟩ := ih
    refine ⟨Eop L s.A s.left s.o * exp ((s.t : ℂ) • pgen (pieceD D β G' s)) * U, ?_, ?_⟩
    · show ext _ _ * exp ((s.t : ℂ) • ext _ _) * bareC ((contourD D G' l h H hβ).map segA) = _
      rw [h1]; exact ext_e3 _ _ _ _
    · rw [← mulVec_mulVec, h2, ← mulVec_mulVec, evol_realD, Eop_vc]; rfl

/-- **The driven contour without added modes is the driven correlator.** -/
theorem contour_valueD (h : IOp m) (H : pp m * h = h * pp m) (hβ : 0 ≤ β)
    (l : List (DStep m L J)) :
    (MA (setup D β) (Lex (J ⊕ J))).φ (bareC ((contourD D G' l h H hβ).map segA)) =
      (stateL D (l.map (·.toLStep)) (thermal D β h)).trace := by
  obtain ⟨U, h1, h2⟩ := bare_stateD D G' h H hβ l
  rw [h1]
  refine (fn_vac_ext _ _ _).trans ?_
  rw [fn_apply, h2]
  exact trace_vc _

/-! ## The bound on the driven system -/

variable {H₀ : Matrix (Occ m L) (Occ m L) ℂ}

/-- Words of a driven real segment preserve the class of states. -/
lemma piece_realD {s : DStep m L J} (hs : s.h.IsHermitian) {t : ℝ}
    {U : Big (Occ m L × Occ m L) (Two L) (Lex (J ⊕ J))}
    (h : Piece (segA (pieceD D β G' s)) t U) : ∃ V, U = ext _ V ∧
      ∀ Y, ReSt D H₀ β Y → ∃ Y', V *ᵥ vc Y = vc Y' ∧ ReSt D H₀ β Y' := by
  induction h with
  | nil => exact ⟨1, ext_one.symm, fun Y hY => ⟨Y, by rw [one_mulVec], hY⟩⟩
  | @prop t τ U _ _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨exp ((τ : ℂ) • pgen (pieceD D β G' s)) * V, ?_, fun Y hY => ?_⟩
    · show exp ((τ : ℂ) • ext _ _) * _ = _
      exact ext_e2 _ _ _
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      refine ⟨_, by rw [← mulVec_mulVec, h1, evol_realD],
        h2.sandwich ?_ (norm_unit (herm_HL D s.e hs _) τ)⟩
      have := norm_unit (herm_HL D s.e hs s.lam) (-τ)
      push_cast at this
      rwa [mul_neg] at this
  | @ins t U c _ ih =>
    obtain ⟨V, rfl, hV⟩ := ih
    refine ⟨(pieceD D β G' s).D c * V, ?_, fun Y hY => ?_⟩
    · show ext _ _ * _ = _
      rw [← ext_mul]
    · obtain ⟨Y', h1, h2⟩ := hV Y hY
      have hco := norm_cl s.lam_le true (dec c)
      have hd := norm_impdd (L := L) (dec c).2 (dag (dec c).1)
      by_cases hl : lft (dec c).1 = true
      · refine ⟨(cl s.lam true (dec c) • imp (dd (dec c).2 (dag (dec c).1))) * Y' * 1, ?_,
          h2.sandwich (norm_smul_contr hco hd) norm_one_matrix_le⟩
        rw [← mulVec_mulVec, h1]
        show (cl s.lam true (dec c) • Eop L _ (lft (dec c).1) true) *ᵥ _ = _
        rw [hl, smul_mulVec]
        show _ • (sl _ *ᵥ _) = _
        rw [sl_vc, Matrix.mul_one, Matrix.smul_mul]; rfl
      · refine ⟨(cl s.lam true (dec c) • PP m L) * Y' *
          (imp (dd (dec c).2 (dag (dec c).1)) * PP m L), ?_,
          h2.sandwich (norm_smul_contr hco norm_PP) (mul_contr hd norm_PP)⟩
        rw [← mulVec_mulVec, h1]
        show (cl s.lam true (dec c) • Eop L _ (lft (dec c).1) true) *ᵥ _ = _
        rw [Bool.not_eq_true] at hl
        rw [hl, smul_mulVec]
        show _ • (tw _ _ *ᵥ _) = _
        rw [tw_vc, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]; rfl

/-- **Every word of the driven system is bounded by the partition function of `H(0)`.** -/
theorem sys_boundD {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (DStep m L J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    ∀ Y, SysWord ((contourD D G' l h₀ H hβ.le).map segA) Y →
      ‖(MA (setup D β) (Lex (J ⊕ J))).φ Y‖ ≤
        (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re := by
  have key : ∀ Y, SysWord ((contourD D G' l h₀ H hβ.le).map segA) Y → ∃ V, Y = ext _ V ∧
      ∃ Z, V *ᵥ (setup D β).c = vc Z ∧ ReSt D (HW D h₀ fun _ => 1) β Z := by
    induction l with
    | nil =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        cases hY'
        obtain ⟨V, rfl, Z, h1, h2⟩ := piece_imag D G' h₀ H hβ.le hU
        refine ⟨Eop L (1 : IOp m) true false * V, ?_, Z, ?_, h2.done⟩
        · exact ext_m1 _ _
        · rw [← mulVec_mulVec, h1]
          show sl (imp 1) *ᵥ _ = _
          rw [imp, one_kronecker_one, sl_one, one_mulVec]
    | cons s l ih =>
      intro Y hY
      cases hY with
      | @cons _ _ U Y' hU hY' =>
        obtain ⟨V', rfl, Z, h1, h2⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) Y' hY'
        obtain ⟨V, rfl, h3⟩ :=
          piece_realD D G' (H₀ := HW D h₀ fun _ => 1) (hl s List.mem_cons_self).1 hU
        obtain ⟨Z', h4, h5⟩ := h3 Z h2
        refine ⟨Eop L s.A s.left s.o * V * V', ?_, act s.toStep Z', ?_,
          act_ReSt D (hl s List.mem_cons_self).2 h5⟩
        · show ext _ _ * _ * _ = _
          rw [← ext_mul, ← ext_mul]; rfl
        · rw [← mulVec_mulVec, h1, ← mulVec_mulVec, h4, Eop_vc]
  intro Y hY
  obtain ⟨V, rfl, Z, h1, h2⟩ := key Y hY
  have e : (MA (setup D β) (Lex (J ⊕ J))).φ (ext _ V) = Z.trace := by
    refine (fn_vac_ext _ _ _).trans ?_
    rw [fn_apply, h1]
    exact trace_vc _
  rw [e]
  exact h2.trace_le (herm_HW D hh _) hβ

/-! ## The driven kernel -/

namespace Fam
variable {I : Type*} [Fintype I] (G : Fam I m) (β)

/-- A vector `x` that has evolved: type `f` (`ty = true`) or `g`, sign `σ`, real-time phases `θ`
    and imaginary time `τ`. -/
noncomputable def fvp (ty : Bool) (α : Fin m) (σ : ℂ) (θ : I → ℂ) (τ : ℝ) :
    Lex (I ⊕ I) → ℂ := fun k => Sum.elim
  (fun i => if ty then σ * (G.a α i * Complex.exp (-Complex.I * θ i - G.w i * τ)) else 0)
  (fun i => if ty then 0 else σ * conj (G.a α i * Complex.exp (-Complex.I * θ i + G.w i * τ)))
  (ofLex k)

/-- The driven kernel `K_{αα'}(θ, u) = ∑ a_α b_α' g_u(w) e^{-iθ}`. -/
noncomputable def KD (α α' : Fin m) (θ : I → ℂ) (u : ℝ) : ℂ :=
  ∑ i, G.a α i * G.b α' i * (gu β u (G.w i) * Complex.exp (-Complex.I * θ i))

/-- Without drive the phases are `w s`. -/
lemma KD_const (α α' : Fin m) (s u : ℝ) : G.KD β α α' (fun i => G.w i * s) u = G.K β α α' s u := by
  simp only [KD, K, mul_assoc]

lemma fvp_real (t : Bool) (α : Fin m) (σ : ℂ) (θ w' : I → ℂ) (τ u : ℝ) :
    (fun k => G.fvp t α σ θ τ k * Complex.exp (u * (G.tune w').z true k)) =
      G.fvp t α σ (θ + (u : ℂ) • w') τ := by
  funext k
  rcases h : ofLex k with i | i <;> cases t <;>
    simp only [fvp, z, tune, h, Sum.elim_inl, Sum.elim_inr, ite_true, zero_mul,
      Bool.false_eq_true, ite_false, map_mul, ← Complex.exp_conj, map_add, map_neg,
      Complex.conj_ofReal, mul_assoc, ← Complex.exp_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;>
    (congr 3; ring)

lemma fvp_imag (t : Bool) (α : Fin m) (σ : ℂ) (θ : I → ℂ) (τ u : ℝ) :
    (fun k => G.fvp t α σ θ τ k * Complex.exp (u * G.z false k)) = G.fvp t α σ θ (τ + u) := by
  funext k
  rcases h : ofLex k with i | i <;> cases t <;>
    simp only [fvp, z, h, Sum.elim_inl, Sum.elim_inr, ite_true, zero_mul,
      Bool.false_eq_true, ite_false, map_mul, ← Complex.exp_conj, map_add, map_neg,
      Complex.conj_ofReal, mul_assoc, ← Complex.exp_add] <;>
    (congr 3; push_cast; ring)

lemma fvp_smul (t : Bool) (α : Fin m) (σ' σ : ℂ) (θ : I → ℂ) (τ : ℝ) :
    σ' • G.fvp t α σ θ τ = G.fvp t α (σ' * σ) θ τ := by
  funext k
  rcases h : ofLex k with i | i <;> cases t <;>
    simp [fvp, h, Pi.smul_apply, mul_assoc]

lemma fv_zero (t : Bool) (α : Fin m) (σ : ℂ) : G.fv t α σ 0 0 = G.fvp t α σ 0 0 := by
  funext k
  rcases h : ofLex k with i | i <;> cases t <;> simp [fv, fvp, h]

lemma pair_eqP (re t : Bool) (α α' : Fin m) (σ : ℂ) (θ : I → ℂ) (τ : ℝ) (k : Fin 4) :
    ∑ q, G.fvp t α σ θ τ q * G.y β re k α' q = match t, k with
      | true, 0 => 0
      | true, 1 => σ * G.KD β α α' θ (β - τ)
      | true, 2 => 0
      | true, 3 => if re then -(σ * G.KD β α α' θ (-τ)) else 0
      | false, 0 => σ * conj (G.KD β α α' θ τ)
      | false, 1 => 0
      | false, 2 => if re then -(σ * conj (G.KD β α α' θ (β + τ))) else 0
      | false, 3 => 0 := by
  have hs : ∀ h : Lex (I ⊕ I) → ℂ, ∑ q, h q = ∑ i, h (toLex (.inl i)) + ∑ i, h (toLex (.inr i)) :=
    fun h => Fintype.sum_sum_type (fun q : I ⊕ I => h (toLex q))
  have e1 : ∀ (w θ : ℂ) (u τ : ℝ), Complex.exp (-Complex.I * θ - w * τ) * gu β u w =
      gu β (u - τ) w * Complex.exp (-Complex.I * θ) := by
    intro w θ u τ
    rw [sub_eq_add_neg u, ← gu_shift, sub_eq_add_neg, Complex.exp_add]
    push_cast; ring_nf
  have e2 : ∀ (w θ : ℂ) (u τ : ℝ), Complex.exp (-Complex.I * θ + w * τ) * gu β u w =
      gu β (u + τ) w * Complex.exp (-Complex.I * θ) := by
    intro w θ u τ
    rw [← gu_shift, Complex.exp_add]; ring_nf
  rw [hs]
  cases t <;> fin_cases k
  · simp only [fvp, y, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, zero_add, Bool.false_eq_true, ite_false, KD, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := e2 (G.w i) (θ i) 0 τ
    rw [zero_add] at this
    rw [mul_assoc, ← map_mul, ← this]; congr 2; ring
  · simp [fvp, y]
  · cases re
    · simp [fvp, y]
    · simp only [fvp, y, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, mul_zero, ite_true,
        Finset.sum_const_zero, zero_add, Bool.false_eq_true, ite_false, KD, map_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg, mul_assoc, ← map_mul, ← e2 (G.w i) (θ i) β τ]; congr 3; ring
  · simp [fvp, y]
  · simp [fvp, y]
  · simp only [fvp, y, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, mul_zero, ite_true,
      Finset.sum_const_zero, add_zero, KD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e1 (G.w i) (θ i) β τ]; ring
  · simp [fvp, y]
  · cases re
    · simp [fvp, y]
    · simp only [fvp, y, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, mul_zero, ite_true,
        Finset.sum_const_zero, add_zero, KD, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := e1 (G.w i) (θ i) 0 τ
      rw [zero_sub] at this
      rw [← this]; ring

lemma pair_closeP {I' : Type*} [Fintype I'] {G : Fam I m} {G' : Fam I' m} {θ : I → ℂ}
    {θ' : I' → ℂ} {η : ℝ}
    (h : ∀ α α' u, 0 ≤ u → u ≤ β → ‖G'.KD β α α' θ' u - G.KD β α α' θ u‖ ≤ η) (hη : 0 ≤ η)
    (re t : Bool) (α α' : Fin m) {σ : ℂ} (hσ : ‖σ‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ) (hτβ : τ ≤ β)
    (hre : re = true → τ = 0) (k : Fin 4) :
    ‖-(∑ q, G.fvp t α σ θ τ q * G.y β re k α' q) + ∑ q, G'.fvp t α σ θ' τ q * G'.y β re k α' q‖
      ≤ η := by
  rw [pair_eqP, pair_eqP]
  have hβ : 0 ≤ β := hτ.trans hτβ
  have k1 : ∀ u, 0 ≤ u → u ≤ β →
      ‖-(σ * G.KD β α α' θ u) + σ * G'.KD β α α' θ' u‖ ≤ η := by
    intro u h1 h2
    have : -(σ * G.KD β α α' θ u) + σ * G'.KD β α α' θ' u =
      σ * (G'.KD β α α' θ' u - G.KD β α α' θ u) := by ring
    rw [this, norm_mul, hσ, one_mul]; exact h α α' u h1 h2
  have k2 : ∀ u, 0 ≤ u → u ≤ β →
      ‖-(σ * conj (G.KD β α α' θ u)) + σ * conj (G'.KD β α α' θ' u)‖ ≤ η := by
    intro u h1 h2
    have : -(σ * conj (G.KD β α α' θ u)) + σ * conj (G'.KD β α α' θ' u) =
      σ * conj (G'.KD β α α' θ' u - G.KD β α α' θ u) := by rw [map_sub]; ring
    rw [this, norm_mul, hσ, one_mul, Complex.norm_conj]; exact h α α' u h1 h2
  have k3 : ∀ x y : ℂ, ‖-(σ * x) + σ * y‖ ≤ η → ‖- -(σ * x) + -(σ * y)‖ ≤ η := by
    intro x y h
    rw [← norm_neg]; convert h using 2; ring
  cases t <;> fin_cases k
  · exact k2 τ hτ hτβ
  · simpa using hη
  · cases re
    · simpa using hη
    · obtain rfl := hre rfl
      simpa using k3 _ _ (k2 β hβ le_rfl)
  · simpa using hη
  · simpa using hη
  · exact k1 _ (by linarith) (by linarith)
  · simpa using hη
  · cases re
    · simpa using hη
    · obtain rfl := hre rfl
      simpa using k3 _ _ (k1 0 le_rfl hβ)

end Fam

/-! ## The kernel along the driven contour -/

variable (β)

/-- Duration of the steps `l`. -/
def dur (l : List (DStep m L J)) : ℝ := (l.map (·.t)).sum

lemma dur_cons (d : DStep m L J) (l : List (DStep m L J)) : dur (d :: l) = d.t + dur l := by
  simp [dur]

lemma dur_nonneg (l : List (DStep m L J)) : 0 ≤ dur l := List.sum_nonneg (by
  intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)

/-- Phase accumulated up to time `s`, counted from the start of real time, with the rates `f` of
    the steps `l` (latest first). -/
noncomputable def phase {I : Type*} (f : DStep m L J → I → ℂ) :
    List (DStep m L J) → ℝ → I → ℂ
  | [], _ => 0
  | d :: r, s => phase f r s + ((min (max (s - dur r) 0) d.t : ℝ) : ℂ) • f d

section phase
variable {I : Type*} (f : DStep m L J → I → ℂ)

lemma phase_of_le (d : DStep m L J) (r : List (DStep m L J)) {s : ℝ} (hs : s ≤ dur r) :
    phase f (d :: r) s = phase f r s := by
  have : min (max (s - dur r) 0) d.t = 0 := by
    rw [max_eq_right (by linarith)]; exact min_eq_left d.t_nonneg
  simp [phase, this]

lemma phase_top : ∀ (r : List (DStep m L J)) {s : ℝ}, dur r ≤ s → phase f r s = phase f r (dur r)
  | [], _, _ => rfl
  | d :: r, s, hs => by
    rw [dur_cons] at hs
    have ht := d.t_nonneg
    have hr := dur_nonneg r
    have e1 : min (max (s - dur r) 0) d.t = d.t :=
      min_eq_right (le_max_of_le_left (by linarith))
    have e2 : min (max (dur (d :: r) - dur r) 0) d.t = d.t :=
      min_eq_right (le_max_of_le_left (by rw [dur_cons]; linarith))
    simp only [phase]
    rw [phase_top r (by linarith), phase_top r (s := dur (d :: r)) (by rw [dur_cons]; linarith),
      e1, e2]

lemma phase_mid (d : DStep m L J) (r : List (DStep m L J)) {u : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ d.t) : phase f (d :: r) (dur r + u) = phase f r (dur r) + (u : ℂ) • f d := by
  simp only [phase]
  rw [phase_top f r (by linarith), add_sub_cancel_left, max_eq_left hu, min_eq_left hut]

lemma phase_congr {g : DStep m L J → I → ℂ} :
    ∀ (r : List (DStep m L J)), (∀ d ∈ r, f d = g d) → ∀ s, phase f r s = phase g r s
  | [], _, _ => rfl
  | d :: r, h, s => by
    simp only [phase]
    rw [phase_congr r (fun d' hd => h d' (List.mem_cons_of_mem _ hd)) s, h d List.mem_cons_self]

lemma phase_cons_dur (d : DStep m L J) (r : List (DStep m L J)) :
    phase f (d :: r) (dur (d :: r)) = phase f r (dur r) + (d.t : ℂ) • f d := by
  rw [dur_cons, add_comm, phase_mid f d r d.t_nonneg le_rfl]

lemma phase_back (d : DStep m L J) (r : List (DStep m L J)) {u : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ d.t) (x : I → ℂ) :
    x + phase f (d :: r) (dur (d :: r)) - phase f (d :: r) (dur r + (d.t - u)) =
      x + (u : ℂ) • f d := by
  rw [phase_cons_dur, phase_mid f d r (by linarith) (by linarith)]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

lemma phase_rest (d : DStep m L J) (r : List (DStep m L J)) {s : ℝ} (hs : s ≤ dur r)
    (x : I → ℂ) :
    x + phase f (d :: r) (dur (d :: r)) - phase f (d :: r) s =
      x + (d.t : ℂ) • f d + phase f r (dur r) - phase f r s := by
  rw [phase_cons_dur, phase_of_le f d r hs]; abel

lemma phase_step (d : DStep m L J) (r : List (DStep m L J)) {u : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ d.t) :
    phase f (d :: r) (dur r + u) - phase f (d :: r) (dur r) = (u : ℂ) • f d := by
  rw [phase_mid f d r hu hut, phase_of_le f d r le_rfl]; abel

lemma phase_from (d : DStep m L J) (r : List (DStep m L J)) {u s : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ d.t) (hs : s ≤ dur r) :
    phase f (d :: r) (dur r + u) - phase f (d :: r) s =
      (u : ℂ) • f d + phase f r (dur r) - phase f r s := by
  rw [phase_mid f d r hu hut, phase_of_le f d r hs]; abel

end phase

/-- Phases of the bath levels. -/
noncomputable def phE (l : List (DStep m L J)) (s : ℝ) : Fin L → ℂ :=
  phase (fun d p => (d.e p : ℂ)) l s

/-- Phases of the auxiliary modes. -/
noncomputable def phW (l : List (DStep m L J)) (s : ℝ) : J → ℂ := phase (fun d => d.w) l s

/-- The driven kernels of `G'` and of the bath agree up to `η` at the phases `θ'` and `θ`. -/
def KClose (θ : Fin L → ℂ) (θ' : J → ℂ) (η : ℝ) : Prop :=
  ∀ α α' u, 0 ≤ u → u ≤ β → ‖G'.KD β α α' θ' u - (physFam D).KD β α α' θ u‖ ≤ η

/-- **The driven kernels agree up to `η`** between any two times `s' ≤ s` of the steps `l`:
    `‖∑ a' b' g_u(w'(0)) e^{-i(Φ'(s) - Φ'(s'))} - ∑ a b g_u(ε(0)) e^{-i(Φ(s) - Φ(s'))}‖ ≤ η`. -/
def DClose (η : ℝ) (l : List (DStep m L J)) : Prop :=
  ∀ s s', 0 ≤ s' → s' ≤ s → s ≤ dur l →
    KClose D β G' (phE l s - phE l s') (phW l s - phW l s') η

lemma DClose.nil {η : ℝ} {l : List (DStep m L J)} (hc : DClose D β G' η l) :
    DClose D β G' η [] := by
  intro s s' h1 h2 h3
  have hs : s = 0 := by simp [dur] at h3; linarith
  obtain rfl : s' = 0 := by linarith
  subst hs
  have := hc 0 0 le_rfl le_rfl (dur_nonneg l)
  simpa only [sub_self] using this

/-- An evolved vector on the physical copy and the auxiliary modes. -/
noncomputable def vvP (t : Bool) (α : Fin m) (σ : ℂ) (θ : Fin L → ℂ) (θ' : J → ℂ) (τ : ℝ) :
    All (Two L) (Lex (J ⊕ J)) → ℂ :=
  el ((physFam D).fvp t α σ θ τ) (G'.fvp t α σ θ' τ)

lemma flow_vvP_real (s : DStep m L J) (t : Bool) (α : Fin m) (σ : ℂ) (θ : Fin L → ℂ)
    (θ' : J → ℂ) (τ u : ℝ) :
    flow (segA (pieceD D β G' s)) (vvP D G' t α σ θ θ' τ) u =
      vvP D G' t α σ (θ + (u : ℂ) • fun p => (s.e p : ℂ)) (θ' + (u : ℂ) • s.w) τ := by
  have h1 := (physFam D).fvp_real t α σ θ (fun p => (s.e p : ℂ)) τ u
  have h2 := G'.fvp_real t α σ θ' s.w τ u
  funext k
  rcases h : ofLex k with i | i
  · have := congrFun h1 i
    have e : flow (segA (pieceD D β G' s)) (vvP D G' t α σ θ θ' τ) u k =
        (physFam D).fvp t α σ θ τ i *
          Complex.exp (u * ((physFam D).tune fun p => (s.e p : ℂ)).z true i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e]; refine this.trans ?_
    simp [vvP, el, h]
  · have := congrFun h2 i
    have e : flow (segA (pieceD D β G' s)) (vvP D G' t α σ θ θ' τ) u k =
        G'.fvp t α σ θ' τ i * Complex.exp (u * (G'.tune s.w).z true i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e]; refine this.trans ?_
    simp [vvP, el, h]

lemma flow_vvP_imag (p : Step m) (t : Bool) (α : Fin m) (σ : ℂ) (θ : Fin L → ℂ) (θ' : J → ℂ)
    (τ u : ℝ) :
    flow (segA (piece D β G' false p)) (vvP D G' t α σ θ θ' τ) u =
      vvP D G' t α σ θ θ' (τ + u) := by
  have h1 := (physFam D).fvp_imag t α σ θ τ u
  have h2 := G'.fvp_imag t α σ θ' τ u
  funext k
  rcases h : ofLex k with i | i
  · have := congrFun h1 i
    have e : flow (segA (piece D β G' false p)) (vvP D G' t α σ θ θ' τ) u k =
        (physFam D).fvp t α σ θ τ i * Complex.exp (u * (physFam D).z false i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inl]; rfl
    rw [e]; refine this.trans ?_
    simp [vvP, el, h]
  · have := congrFun h2 i
    have e : flow (segA (piece D β G' false p)) (vvP D G' t α σ θ θ' τ) u k =
        G'.fvp t α σ θ' τ i * Complex.exp (u * G'.z false i) := by
      show el _ _ k * Complex.exp (u * el _ _ k) = _
      simp only [el, h, Sum.elim_inr]; rfl
    rw [e]; refine this.trans ?_
    simp [vvP, el, h]

lemma smul_vvP (t : Bool) (α : Fin m) (σ' σ : ℂ) (θ : Fin L → ℂ) (θ' : J → ℂ) (τ : ℝ) :
    σ' • vvP D G' t α σ θ θ' τ = vvP D G' t α (σ' * σ) θ θ' τ := by
  funext k
  rcases h : ofLex k with i | i
  · have := congrFun ((physFam D).fvp_smul t α σ' σ θ τ) i
    simpa [vvP, el, h] using this
  · have := congrFun (G'.fvp_smul t α σ' σ θ' τ) i
    simpa [vvP, el, h] using this

lemma start_vvP (c : Fin (4 * m)) :
    el ((physFam D).fv (Fam.ty (dec c).1) (dec c).2 1 0 0)
        (G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0) =
      vvP D G' (Fam.ty (dec c).1) (dec c).2 1 0 0 0 := by
  rw [vvP, Fam.fv_zero, Fam.fv_zero]

lemma pair_vvP (re t : Bool) (α : Fin m) {σ : ℂ} (hσ : ‖σ‖ = 1) {θ : Fin L → ℂ} {θ' : J → ℂ}
    {η τ : ℝ} (hK : KClose D β G' θ θ' η) (hη : 0 ≤ η) (hτ : 0 ≤ τ) (hτβ : τ ≤ β)
    (hre : re = true → τ = 0) (c : Fin (4 * m)) :
    ‖pair (vvP D G' t α σ θ θ' τ)
      (el (-(physFam D).y β re (dec c).1 (dec c).2) (G'.y β re (dec c).1 (dec c).2))‖ ≤ η := by
  have h := Fam.pair_closeP β hK hη re t α (dec c).2 hσ hτ hτβ hre (dec c).1
  convert h using 2
  rw [pair, sum_all, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show (physFam D).fvp t α σ θ τ i * -((physFam D).y β re _ _ i) = _
  rw [mul_neg]

lemma flow_startD (s : DStep m L J) (c : Fin (segA (pieceD D β G' s)).C) (u : ℝ) :
    flow (segA (pieceD D β G' s)) ((segA (pieceD D β G' s)).α c) u =
      vvP D G' (Fam.ty (dec c).1) (dec c).2 1 ((u : ℂ) • fun p => (s.e p : ℂ)) ((u : ℂ) • s.w)
        0 := by
  have e : (segA (pieceD D β G' s)).α c = vvP D G' (Fam.ty (dec c).1) (dec c).2 1 0 0 0 :=
    start_vvP D G' c
  rw [e, flow_vvP_real, zero_add, zero_add]

lemma flow_start_imag (p : Step m) (c : Fin (segA (piece D β G' false p)).C) (u : ℝ) :
    flow (segA (piece D β G' false p)) ((segA (piece D β G' false p)).α c) u =
      vvP D G' (Fam.ty (dec c).1) (dec c).2 1 0 0 u := by
  have e : (segA (piece D β G' false p)).α c = vvP D G' (Fam.ty (dec c).1) (dec c).2 1 0 0 0 :=
    start_vvP D G' c
  rw [e, flow_vvP_imag, zero_add]

section kernel
variable {β} (hβ : 0 ≤ β) {h : IOp m} (H : pp m * h = h * pp m)

lemma into_contourD {η : ℝ} (hη : 0 ≤ η) : ∀ (r : List (DStep m L J)) (t : Bool) (α : Fin m)
    (σ : ℂ) (θ : Fin L → ℂ) (θ' : J → ℂ), ‖σ‖ = 1 →
    (∀ s, 0 ≤ s → s ≤ dur r →
      KClose D β G' (θ + phE r (dur r) - phE r s) (θ' + phW r (dur r) - phW r s) η) →
    Into η (vvP D G' t α σ θ θ' 0) ((contourD D G' r h H hβ).map segA)
  | [], t, α, σ, θ, θ', hσ, hK => by
    have hK0 : KClose D β G' θ θ' η := by
      simpa [phE, phW, phase] using hK 0 le_rfl (by simp [dur])
    refine ⟨fun c u hu => ?_, trivial⟩
    rw [smul_vvP, flow_vvP_imag, zero_add]
    exact pair_vvP D β G' false t α (by rw [norm_mul, hσ, mul_one]; exact norm_sg _) hK0 hη hu.1
      hu.2 (by simp) c
  | d :: r, t, α, σ, θ, θ', hσ, hK => by
    have ht := d.t_nonneg
    have hr := dur_nonneg r
    have hσ' : ‖(segA (pieceD D β G' d)).σ * σ‖ = 1 := by
      rw [norm_mul, hσ, mul_one]; exact norm_sg _
    refine ⟨fun c u hu => ?_, ?_⟩
    · have hu2 : u ≤ d.t := hu.2
      rw [smul_vvP, flow_vvP_real]
      have hK1 := hK (dur r + (d.t - u)) (by linarith [hu.1]) (by rw [dur_cons]; linarith [hu.1])
      simp only [phE, phW] at hK1
      rw [phase_back _ d r hu.1 hu2, phase_back _ d r hu.1 hu2] at hK1
      exact pair_vvP D β G' true t α hσ' hK1 hη le_rfl hβ (fun _ => rfl) c
    · rw [smul_vvP, flow_vvP_real]
      refine into_contourD hη r t α _ _ _ hσ' fun s hs1 hs2 => ?_
      have hK1 := hK s hs1 (by rw [dur_cons]; linarith)
      simp only [phE, phW] at hK1 ⊢
      rwa [phase_rest _ d r hs2, phase_rest _ d r hs2] at hK1

/-- **The added modes generate a small kernel along the driven contour.** -/
theorem kb_contourD {η : ℝ} (hη : 0 ≤ η) : ∀ (l : List (DStep m L J)), DClose D β G' η l →
    KB η ((contourD D G' l h H hβ).map segA)
  | [], hc => by
    have hK0 : KClose D β G' 0 0 η := by
      simpa only [sub_self] using hc 0 0 le_rfl le_rfl le_rfl
    refine ⟨fun c u hu => ⟨fun c' => ?_, trivial⟩, trivial⟩
    rw [flow_start_imag]
    exact pair_vvP D β G' false _ _ (by simp) hK0 hη hu.1 hu.2 (by simp) c'
  | d :: r, hc => by
    have ht := d.t_nonneg
    have hr := dur_nonneg r
    refine ⟨fun c u hu => ?_, kb_contourD hη r fun s s' h1 h2 h3 => ?_⟩
    · have hu2 : u ≤ d.t := hu.2
      rw [flow_startD]
      refine ⟨fun c' => ?_, ?_⟩
      · have hK1 := hc (dur r + u) (dur r) hr (by linarith [hu.1])
          (by rw [dur_cons]; linarith)
        simp only [phE, phW] at hK1
        rw [phase_step _ d r hu.1 hu2, phase_step _ d r hu.1 hu2] at hK1
        exact pair_vvP D β G' true _ _ (by simp) hK1 hη le_rfl hβ (fun _ => rfl) c'
      · refine into_contourD D G' hβ H hη r _ _ 1 _ _ (by simp) fun s hs1 hs2 => ?_
        have hK1 := hc (dur r + u) s hs1 (by linarith [hu.1]) (by rw [dur_cons]; linarith)
        simp only [phE, phW] at hK1 ⊢
        rwa [phase_from _ d r hu.1 hu2 hs2, phase_from _ d r hu.1 hu2 hs2] at hK1
    · have hK1 := hc s s' h1 h2 (by rw [dur_cons]; linarith)
      simp only [phE, phW] at hK1 ⊢
      rwa [phase_of_le _ d r h3, phase_of_le _ d r h3, phase_of_le _ d r (h2.trans h3),
        phase_of_le _ d r (h2.trans h3)] at hK1

lemma Wt_contourD (l : List (DStep m L J)) :
    Wt ((contourD D G' l h H hβ).map segA) = 4 * m * (dur l + β) := by
  have h4 : ((4 * m : ℕ) : ℝ) = 4 * m := by push_cast; ring
  induction l with
  | nil =>
    show ((4 * m : ℕ) : ℝ) * β + 0 = 4 * m * (dur [] + β)
    rw [h4]; simp [dur]
  | cons p l ih =>
    show ((4 * m : ℕ) : ℝ) * p.t + Wt ((contourD D G' l h H hβ).map segA) = _
    rw [ih, h4, dur_cons]; ring

end kernel

variable {β}

/-! ## The driven exchange -/

omit [Fintype J] [LinearOrder J] in
lemma stateL_smul (l : List (LStep m L)) (k : ℂ) (Y : Matrix (Occ m L) (Occ m L) ℂ) :
    stateL D l (k • Y) = k • stateL D l Y := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e : ∀ Y, stateL D (s :: l) Y = act s.toStep (exp ((-(Complex.I * s.t)) •
        HL D s.e s.h s.lam) * stateL D l Y * exp ((Complex.I * s.t) • HL D s.e s.h s.lam)) :=
      fun _ => rfl
    rw [e, e, ih, Matrix.mul_smul, Matrix.smul_mul, act_smul]

/-- **The driven bath can be exchanged for auxiliary modes.** If the frequencies of the auxiliary
    family follow the drive on the real legs, stay at `s = 0` on the imaginary leg, and its driven
    kernel is within `η` of that of the bath, the correlators differ by at most `4 η W²`,
    `W = 4 m (T + β)`. -/
theorem one_foldD {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hβ : 0 < β)
    (l : List (DStep m L J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) {T η : ℝ}
    (hT : dur l ≤ T) (hη : 0 ≤ η) (hc : DClose D β G' η l)
    (hsmall : η * (4 * m * (T + β)) ^ 2 ≤ 1 / 4) :
    smallD D G' β h₀ H hβ.le [] ≠ 0 ∧
      ‖smallD D G' β h₀ H hβ.le l / smallD D G' β h₀ H hβ.le [] -
        corrL D β h₀ (l.map (·.toLStep))‖ ≤ 4 * (η * (4 * m * (T + β)) ^ 2) := by
  set W : ℝ := 4 * m * (T + β) with hW
  set P : ℝ := (heat (HW D h₀ fun _ => 1) β).trace.re with hP
  set Z : ℝ := (Zb D β)⁻¹ * P with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have main : ∀ l' : List (DStep m L J), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      dur l' ≤ T → DClose D β G' η l' →
      ‖smallD D G' β h₀ H hβ.le l' -
        (stateL D (l'.map (·.toLStep)) (thermal D β h₀)).trace‖ ≤
        Z * (Real.exp (η * W ^ 2) - 1) := by
    intro l' hl' hT' hc'
    have h1 := exchange (contourD D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_boundD D G' H hh hβ l' hl') (kb_contourD D G' hβ.le H hη l' hc')
    rw [contour_valueD] at h1
    refine h1.trans ?_
    rw [Wt_contourD]
    have h0 := dur_nonneg l'
    have : (4 * m * (dur l' + β)) ^ 2 ≤ W ^ 2 := by
      rw [hW]; gcongr
    gcongr
  have e : ∀ l' : List (LStep m L), (stateL D l' (thermal D β h₀)).trace =
      ((Zb D β : ℂ))⁻¹ * (stateL D l' (heat (HW D h₀ fun _ => 1) β)).trace := by
    intro l'; rw [thermal, stateL_smul, trace_smul, smul_eq_mul]
  have e0 : (stateL D [] (thermal D β h₀)).trace = (Z : ℂ) := by
    rw [e]; show _ * (heat (HW D h₀ fun _ => 1) β).trace = _
    rw [him, hZ]; push_cast; rfl
  have hcorr : corrL D β h₀ (l.map (·.toLStep)) =
      (stateL D (l.map (·.toLStep)) (thermal D β h₀)).trace / (Z : ℂ) := by
    rw [← e0, e, e, corrL]
    show _ = _ / (_ * (heat (HW D h₀ fun _ => 1) β).trace)
    rw [mul_div_mul_left]
    exact inv_ne_zero (by exact_mod_cast hb.ne')
  have hle : ‖(stateL D (l.map (·.toLStep)) (thermal D β h₀)).trace‖ ≤ Z := by
    rw [← contour_valueD D G' h₀ H hβ.le l]
    exact sys_boundD D G' H hh hβ l hl _ (bare_sysWord _)
  rw [hcorr]
  refine ratio_stability hZpos (by positivity) hsmall ?_ ?_ ?_
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
    exact (div_le_one hZpos).mpr hle
  · rw [div_le_iff₀ hZpos, mul_comm]; exact main l hl hT hc
  · rw [← e0, div_le_iff₀ hZpos, mul_comm]
    exact main [] (by simp) (by simp [dur]; linarith [dur_nonneg l]) hc.nil

/-- The bath's own modes, with frequencies that follow the levels. -/
def LStep.self (s : LStep m L) : DStep m L (Fin L) := { s with w := fun p => (s.e p : ℂ) }

/-- **A driven discrete bath is exactly its own thermofield bath**, with the frequencies of the
    modes following the levels on the real legs and fixed at `s = 0` on the imaginary leg. -/
theorem thermofield_driven {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 < β) (l : List (LStep m L)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) :
    smallD D (physFam D) β h₀ H hβ.le [] ≠ 0 ∧
      smallD D (physFam D) β h₀ H hβ.le (l.map LStep.self) /
        smallD D (physFam D) β h₀ H hβ.le [] = corrL D β h₀ l := by
  have hc : DClose D β (physFam D) 0 (l.map LStep.self) := by
    have e : ∀ s, phW (l.map LStep.self) s = phE (l.map LStep.self) s := fun s =>
      phase_congr _ _ (fun d hd => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd; rfl) s
    intro s s' _ _ _ α α' u _ _
    rw [e, e, sub_self, norm_zero]
  have hm : (l.map LStep.self).map (·.toLStep) = l := by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) l
  have h := one_foldD D (physFam D) H hh hβ (l.map LStep.self)
    (fun s hs => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hl q hq) le_rfl le_rfl hc
    (by simp)
  rw [hm, zero_mul, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-! ## Contour stability for the driven bath -/

/-- The propagator of a driven step. -/
noncomputable def propL (s : LStep m L) : Matrix (Occ m L) (Occ m L) ℂ :=
  exp ((-(Complex.I * s.t)) • HL D s.e s.h s.lam)

omit [Fintype J] [LinearOrder J] in
lemma propL_unitary {s : LStep m L} (hs : s.h.IsHermitian) : (propL D s)ᴴ * propL D s = 1 := by
  rw [propL, ← Matrix.exp_conjTranspose, conjTranspose_smul, (herm_HL D s.e hs s.lam).eq]
  have : star (-(Complex.I * (s.t : ℂ))) = Complex.I * s.t := by simp
  rw [this, ← exp_add_commute (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
  simp

/-- The Kadanoff–Baym contour of the driven steps `l` in the thermal state at `β`. -/
noncomputable def contourL (l : List (LStep m L)) (β : ℝ) :
    List (ℝ × Matrix (Occ m L) (Occ m L) ℂ) :=
  kadanoffBaym (l.map (propL D)) [β]

omit [Fintype J] [LinearOrder J] in
/-- **The driven correlator is a thermal contour correlator**: its propagators are unitary and
    the imaginary leg is that of `H(0)`, so `thermal_contour_stability` applies to it. -/
theorem driven_isContour (h₀ : IOp m) (hβ : 0 ≤ β) (l : List (LStep m L))
    (hl : ∀ s ∈ l, s.h.IsHermitian) : IsContour (HW D h₀ fun _ => 1) β (contourL D l β) := by
  have h := kadanoffBaym_isContour (HW D h₀ fun _ => 1) (Us := l.map (propL D)) (τs := [β])
    (fun U hU => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hU; exact propL_unitary D (hl s hs))
    (by simpa using hβ) (by simp)
  rw [List.sum_singleton] at h
  exact h

omit [Fintype J] [LinearOrder J] in
/-- **Contour stability for the driven bath.** A kernel perturbation with `‖δK‖_ℓ¹ ≤ 1/4` moves
    every normalized correlator of the driven bath by at most `4 ‖δK‖_ℓ¹`. -/
theorem driven_contour_stability {P : Type*} [Fintype P] {h₀ : IOp m} (hh : h₀.IsHermitian)
    (hβ : 0 ≤ β) (l : List (LStep m L)) (hl : ∀ s ∈ l, s.h.IsHermitian)
    (dag ann : P → Insertion (contourL D l β).length (Occ m L))
    (hdag : ∀ a, ‖(dag a).op‖ ≤ 1) (hann : ∀ a, ‖(ann a).op‖ ≤ 1)
    (X : List (Insertion (contourL D l β).length (Occ m L))) (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    (δK : P × P → ℂ) (hδ : ∑ q, ‖δK q‖ ≤ (1 : ℝ) / 4) :
    perturbed (HW D h₀ fun _ => 1) (contourL D l β) dag ann δK [] ≠ 0 ∧
      ‖perturbed (HW D h₀ fun _ => 1) (contourL D l β) dag ann δK X /
          perturbed (HW D h₀ fun _ => 1) (contourL D l β) dag ann δK [] -
        ordered (HW D h₀ fun _ => 1) (contourL D l β) X /
          ordered (HW D h₀ fun _ => 1) (contourL D l β) []‖ ≤ 4 * ∑ q, ‖δK q‖ :=
  thermal_contour_stability (herm_HW D hh _) (driven_isContour D h₀ hβ l hl) dag ann hdag hann X hX
    δK hδ

end ImpurityComplexity.Exchange
