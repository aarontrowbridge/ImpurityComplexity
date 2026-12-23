import ImpurityComplexity.TheoremOneCost
import ImpurityComplexity.DrivenFolds

/-!
# The number of operations for steps with their own frequencies and couplings

On a `GStep` the auxiliary modes have the frequencies `w` and couplings `a`, `b` of the step, so
the generator changes from step to step; its coefficients are computed from the numbers of the
step. `cost_valuesG`: numerator and denominator of `auxCorrG` up to `δ`; `cost_auxCorrG`: the
correlator up to `δ` in at most `N³ (J + 2)(c' + 32 (g(T + β) + 2) U)` operations, with `N` the
dimension, `J` the number of steps, `c` the cost of one coefficient and
`U = J + 2 g(T + β) + log(1/z₀) + log(1/δ) + 12`, `z₀` a lower bound for the denominator.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

section general

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## Generators with given coefficients -/

/-- The generator with energies `z` and emitted and absorbed amplitudes `x`, `y` of the couplings,
    prefactors included. -/
noncomputable def genW (re : Bool) (h : IOp m) (z : Mode P J → ℂ)
    (x y : Fin ((P + 1) * (4 * m)) × Mode P J → ℂ) : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ :=
  impPart P m (Mode P J) re h +
    ((∑ k, z k • (efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)) +
    ((∑ p, x p • (cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2)) +
      ∑ p, y p • (cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2)))

lemma auxGenF_genW (G' : Fam J m) (β : ℝ) (re : Bool) (h : IOp m) (lam : Fin m → ℂ) :
    auxGenF G' P β re h lam = genW re h (fz G' P re)
      (fun p => pre lam re p.1 * ampX G' p.1 p.2)
      (fun p => pre lam re p.1 * ampY G' β re p.1 p.2) := by
  rw [auxGenF_eq, genW]
  simp only [smul_smul]

lemma auxGenG_genW (G' : Fam J m) (β : ℝ) (h : IOp m) (lam : Fin m → ℂ) (w : J → ℂ)
    (a b : Fin m → J → ℂ) : auxGenG G' β P h lam w a b = genW true h (fz (G'.tune w) P true)
      (fun p => pre lam true p.1 * ampX (G'.cpl a b) p.1 p.2)
      (fun p => pre lam true p.1 * ampY (G'.cpl a b) β true p.1 p.2) := by
  rw [genW, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, auxGenG,
    add_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun c _ => ?_))
  rw [ext_smul, smul_mul_assoc, mul_add, smul_add, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [mul_smul_comm, smul_smul]; rfl
  · rw [mul_smul_comm, smul_smul]; rfl

/-! ## Cost and norm of the generator -/

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- Entries of a generator whose coefficients are computed in at most `c` operations each. -/
lemma cost_genW (re : Bool) {h : Ω → IOp m} (hh : mEnt h ⊆ S) {z : Mode P J → Ω → ℂ}
    {x y : Fin ((P + 1) * (4 * m)) × Mode P J → Ω → ℂ} {c : ℕ} (hz : ∀ k, Computes S {z k} c)
    (hx : ∀ p, Computes S {x p} c) (hy : ∀ p, Computes S {y p} c) {N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) :
    Computes S (mEnt fun ω => genW re (h ω) (fun k => z k ω) (fun p => x p ω) (fun p => y p ω))
      (N * N * (3 * (d * d) + 1) + (κ * c + N * N * (3 * κ + 1) +
        (C * κ * c + N * N * (3 * (C * κ) + 1) +
        (C * κ * c + N * N * (3 * (C * κ) + 1) + N * N) + N * N) + N * N)) := by
  subst hC
  have hQ : GMat (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => GMat.parity.sp
  have hD : ∀ c, GMat (cplOp P m (Mode P J) c) := fun c =>
    ((GMat.parity.sp).dr ((GMat.dd _ _).eo _ _) _ _).ext
  have h1 := cost_linear (impPart P m (Mode P J) re) (fun i j =>
    ((GMat.parity.sp).LF ((GMat.single i j).lgen re) re).ext) hh
  have h2 := cost_lincomb (S := S) hz
    (R := fun k => efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)
    (fun k => (hQ.efd k).mul (hQ.ef k))
  have h3 := cost_lincomb (S := S) hx
    (R := fun p => cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2)
    (fun p => (hD p.1).mul (hQ.ef p.2))
  have h4 := cost_lincomb (S := S) hy
    (R := fun p => cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2)
    (fun p => (hD p.1).mul (hQ.efd p.2))
  have h5 := cost_madd h1 (cost_madd h2 (cost_madd h3 h4))
  rw [hN, hd, Fintype.card_prod, Fintype.card_fin, hκ] at h5
  exact h5

/-- Norm of a generator with bounds `R`, `rx`, `ry` on its coefficients. -/
lemma norm_genW_le (re : Bool) (h : IOp m) {z : Mode P J → ℂ}
    {x y : Fin ((P + 1) * (4 * m)) × Mode P J → ℂ} {R rx ry : ℝ} (hz : ∀ k, ‖z k‖ ≤ R)
    (hx : ∀ p, ‖x p‖ ≤ rx) (hy : ∀ p, ‖y p‖ ≤ ry) {κ C : ℕ}
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) :
    ‖genW re h z x y‖ ≤ 2 * (P + 1) * ‖h‖ + (κ * R + C * κ * (rx + ry)) := by
  subst hC
  have hf : ∀ k : Mode P J, ‖ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 := fun k =>
    Quench.norm_kron_le norm_Prsp (norm_jw_le k)
  have hfd : ∀ k : Mode P J, ‖efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 := fun k =>
    Quench.norm_kron_le norm_Prsp (by rw [l2_opNorm_conjTranspose]; exact norm_jw_le k)
  have b2 := norm_comb_le hz fun k => norm_mul_one' (hfd k) (hf k)
  have b3 := norm_comb_le hx
    fun p => norm_mul_one' (norm_cplOp_le (Mode P J) p.1) (hf p.2)
  have b4 := norm_comb_le hy
    fun p => norm_mul_one' (norm_cplOp_le (Mode P J) p.1) (hfd p.2)
  rw [Fintype.card_prod, Fintype.card_fin, hκ] at b3 b4
  rw [hκ] at b2
  have b5 := norm_add_le_of_le (norm_impPart_le (Mode P J) re h)
    (norm_add_le_of_le b2 (norm_add_le_of_le b3 b4))
  refine b5.trans_eq ?_
  push_cast; ring

/-! ## Cost of the coefficients -/

section coef

variable {F : Ω → Fam J m} {c : ℕ}

lemma cost_fzW (hw : ∀ i, Computes S {fun ω => (F ω).w i} c) (re : Bool) (k : Mode P J) :
    Computes S {fun ω => fz (F ω) P re k} (c + 3) := by
  have h1 : ∀ i, Computes S {fun ω => -Complex.I * (F ω).w i} (c + 2) := fun i =>
    ((cost_gauss (gauss.neg_mem I_mem_gauss)).mul (hw i)).le (by omega)
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · exact (hw i).neg.le (by omega)
  · exact (h1 i).le (by omega)
  · exact (hw i).star.le (by omega)
  · exact (h1 i).star

lemma fv_zero (G : Fam J m) (t : Bool) (α : Fin m) : G.fv t α 1 0 0 = fun v => Sum.elim
    (fun i => if t then G.a α i else 0) (fun i => if t then 0 else conj (G.a α i)) (ofLex v) := by
  funext v
  unfold Fam.fv
  generalize ofLex v = u
  obtain i | i := u <;> cases t <;> simp

lemma ampX_eq (G : Fam J m) (q : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    ampX G q k = if (ofLex k).1 = (decF q).1 then Sum.elim
      (fun i => if Fam.ty (dec (decF q).2).1 then G.a (dec (decF q).2).2 i else 0)
      (fun i => if Fam.ty (dec (decF q).2).1 then 0 else conj (G.a (dec (decF q).2).2 i))
      (ofLex (ofLex k).2) else 0 := by
  unfold ampX fx
  rw [fv_zero]

lemma cost_ampXW (ha : ∀ α i, Computes S {fun ω => (F ω).a α i} c)
    (q : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    Computes S {fun ω => ampX (F ω) q k} (c + 1) := by
  rcases em ((ofLex k).1 = (decF q).1) with hk | hk
  · simp only [ampX_eq, hk, ↓reduceIte]
    generalize Fam.ty (dec (decF q).2).1 = t
    generalize (dec (decF q).2).2 = α
    obtain ⟨j, i⟩ := k
    rcases i with i | i <;> cases t
    · exact cost_zero.le (by omega)
    · exact (ha α i).le (by omega)
    · exact (ha α i).star
    · exact cost_zero.le (by omega)
  · simp only [ampX_eq, hk, ↓reduceIte]
    exact cost_zero.le (by omega)

lemma cost_ampYW {β : ℝ} (hb : ∀ α i, Computes S {fun ω => (F ω).b α i} c)
    (h0 : ∀ i, Computes S {fun ω => gu β 0 ((F ω).w i)} c)
    (h1 : ∀ i, Computes S {fun ω => gu β β ((F ω).w i)} c) (re : Bool)
    (q : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    Computes S {fun ω => ampY (F ω) β re q k} (2 * c + 6) := by
  have g0 := fun α i => (hb α i).mul (h0 i)
  have g1 := fun α i => (hb α i).mul (h1 i)
  have z0 : Computes S {fun _ => (0 : ℂ)} (2 * c + 6) := cost_zero.le (by omega)
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF q).1 (dec (decF q).2).1 = r
  generalize (dec (decF q).2).2 = α
  rcases i with i | i <;> fin_cases r
  · exact z0
  · exact (g1 α i).le (by omega)
  · exact z0
  · cases re
    · exact z0
    · exact (g0 α i).neg.le (by omega)
  · exact (g0 α i).star.le (by omega)
  · exact z0
  · cases re
    · exact z0
    · exact (g1 α i).star.neg.le (by omega)
  · exact z0

end coef

/-! ## The program -/

section program

variable {L : ℕ} {β : ℝ}

/-- A step with its own frequencies and couplings, in the auxiliary model of the base modes
    `G' ω`. -/
noncomputable def stageG (G' : Ω → Fam J m) (β : ℝ) (s : Ω → GStep m L P J) :
    Stage Ω (AuxIxF m P J) where
  t ω := (s ω).t
  G ω := auxGenG (G' ω) β P (s ω).h (s ω).lam (s ω).w (s ω).cp.a (s ω).cp.b
  X ω := ext _ (dr (sp (pp m)) (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o))

variable (P) in
/-- The preparation in the auxiliary model of the base modes `G' ω`. -/
noncomputable def stage₀G (G' : Ω → Fam J m) (β : ℝ) (h₀ : Ω → IOp m) :
    Stage Ω (AuxIxF m P J) where
  t _ := β
  G ω := auxGenF (G' ω) P β false (h₀ ω) fun _ => 1
  X _ := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false))

lemma auxValG_evo (G' : Ω → Fam J m) (h₀ : Ω → IOp m) (l : List (Ω → GStep m L P J)) (ω : Ω) :
    auxValG (G' ω) β (h₀ ω) (l.map fun s => s ω) =
      vL m P J ⬝ᵥ (evo (l.map (stageG G' β) ++ [stage₀G P G' β h₀]) ω *ᵥ vR m P J) := by
  have : auxProdG (G' ω) β (h₀ ω) (l.map fun s => s ω) =
      evo (l.map (stageG G' β) ++ [stage₀G P G' β h₀]) ω := by
    rw [auxProdG, evo, List.foldr_append, List.foldr_map, List.foldr_map]
    rfl
  rw [auxValG, this]; rfl

/-- What the program is given about the base modes and the steps: each frequency, coupling and
    thermal factor is computed in at most `c` operations. -/
structure KnownG (S : Set (Ω → ℂ)) (c : ℕ) (β : ℝ) (G' : Ω → Fam J m)
    (l : List (Ω → GStep m L P J)) : Prop where
  w : ∀ i, Computes S {fun ω => (G' ω).w i} c
  a : ∀ α i, Computes S {fun ω => (G' ω).a α i} c
  b : ∀ α i, Computes S {fun ω => (G' ω).b α i} c
  g0 : ∀ i, Computes S {fun ω => gu β 0 ((G' ω).w i)} c
  g1 : ∀ i, Computes S {fun ω => gu β β ((G' ω).w i)} c
  sw : ∀ s ∈ l, ∀ i, Computes S {fun ω => (s ω).w i} c
  sa : ∀ s ∈ l, ∀ α i, Computes S {fun ω => (s ω).cp.a α i} c
  sb : ∀ s ∈ l, ∀ α i, Computes S {fun ω => (s ω).cp.b α i} c

/-- Cost of the entries of one stage, coefficients in at most `c` operations. -/
def gcost (N d κ C c : ℕ) : ℕ :=
  1 + (N * N * (3 * (d * d) + 1) + (κ * c + N * N * (3 * κ + 1) +
        (C * κ * c + N * N * (3 * (C * κ) + 1) +
        (C * κ * c + N * N * (3 * (C * κ) + 1) + N * N) + N * N) + N * N) +
      N * N * (3 * (d * d) + 1))

section stages
variable {G' : Ω → Fam J m} {l : List (Ω → GStep m L P J)} {c N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C)
include hN hd hκ hC

lemma cost_stageG (K : KnownG S c β G' l) {s : Ω → GStep m L P J} (hs0 : s ∈ l)
    (hs : stepIn (fun ω => (s ω).toFStep) ⊆ S) (hk : SameKind fun ω => (s ω).toFStep) :
    Computes S (stageG G' β s).ent (gcost N d κ C (2 * c + 12)) := by
  obtain ⟨left, o, k, hk⟩ := hk
  have h1 : (fun ω => ((s ω).t : ℂ)) ∈ S := hs (.inl rfl)
  have h2 : mEnt (fun ω => (s ω).h) ⊆ S := fun x hx => hs (.inr (.inl hx))
  have h3 : mEnt (fun ω => (s ω).A) ⊆ S := fun x hx => hs (.inr (.inr (.inl hx)))
  have h4 : ∀ α, (fun ω => (s ω).lam α) ∈ S := fun α => hs (.inr (.inr (.inr ⟨α, rfl⟩)))
  have hz : ∀ k, Computes S {fun ω => fz ((G' ω).tune (s ω).w) P true k} (2 * c + 12) :=
    fun k => (cost_fzW (F := fun ω => (G' ω).tune (s ω).w) (K.sw s hs0) true k).le (by omega)
  have hx : ∀ p : Fin ((P + 1) * (4 * m)) × Mode P J, Computes S {(fun ω =>
      pre ((s ω).lam) true p.1 * ampX ((G' ω).cpl (s ω).cp.a (s ω).cp.b) p.1 p.2)}
        (2 * c + 12) := fun p =>
    ((cost_pre (P := P) h4 true p.1).mul (cost_ampXW (F := fun ω => (G' ω).cpl (s ω).cp.a
      (s ω).cp.b) (K.sa s hs0) p.1 p.2)).le (by omega)
  have hy : ∀ p : Fin ((P + 1) * (4 * m)) × Mode P J, Computes S {(fun ω =>
      pre ((s ω).lam) true p.1 * ampY ((G' ω).cpl (s ω).cp.a (s ω).cp.b) β true p.1 p.2)}
        (2 * c + 12) := fun p =>
    ((cost_pre (P := P) h4 true p.1).mul (cost_ampYW (F := fun ω => (G' ω).cpl (s ω).cp.a
      (s ω).cp.b) (K.sb s hs0) K.g0 K.g1 true p.1 p.2)).le (by omega)
  have a1 := cost_genW true h2 hz hx hy hN hd hκ hC
  have a2 := cost_linear (opPart P m (Mode P J) left o k) (fun i j =>
    ((GMat.parity.sp).dr ((GMat.single i j).eo left o) o k).ext) h3
  have e : (stageG G' β s).X = fun ω => opPart P m (Mode P J) left o k (s ω).A := by
    funext ω
    obtain ⟨e1, e2, e3⟩ := hk ω
    show ext _ (dr _ (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o)) = _
    rw [show (s ω).o = (s ω).toFStep.o from rfl, show (s ω).fold = (s ω).toFStep.fold from rfl,
      show (s ω).left = (s ω).toFStep.left from rfl, e1, e2, e3]; rfl
  have eG : (stageG G' β s).G = fun ω => genW true (s ω).h
      (fun k => fz ((G' ω).tune (s ω).w) P true k)
      (fun p => pre ((s ω).lam) true p.1 * ampX ((G' ω).cpl (s ω).cp.a (s ω).cp.b) p.1 p.2)
      (fun p => pre ((s ω).lam) true p.1 * ampY ((G' ω).cpl (s ω).cp.a (s ω).cp.b) β true p.1
        p.2) := by
    funext ω; exact auxGenG_genW _ _ _ _ _ _ _
  rw [hN, hd] at a2
  rw [Stage.ent, e, eG]
  exact ((mem0 h1).union (a1.union a2)).le (by unfold gcost; omega)

lemma cost_stage₀G (K : KnownG S c β G' l) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S) : Computes S (stage₀G P G' β h₀).ent (gcost N d κ C (2 * c + 12)) := by
  refine ((cost_gauss (S := S) gauss.one_mem).bind fun S' h1 h2 => ?_).le le_rfl
  have K' : ∀ {f : Ω → ℂ} {k : ℕ}, Computes S {f} k → Computes S' {f} k := fun h =>
    h.mono h1 subset_rfl le_rfl
  have h4 : ∀ α : Fin m, (fun _ : Ω => (1 : ℂ)) ∈ S' := fun _ => sub_single.mp h2
  have hz : ∀ k, Computes S' {fun ω => fz (G' ω) P false k} (2 * c + 12) :=
    fun k => (cost_fzW (fun i => K' (K.w i)) false k).le (by omega)
  have hx : ∀ p : Fin ((P + 1) * (4 * m)) × Mode P J, Computes S' {(fun ω =>
      pre (fun _ => (1 : ℂ)) false p.1 * ampX (G' ω) p.1 p.2)} (2 * c + 12) := fun p =>
    ((cost_pre (P := P) (lam := fun _ _ => 1) h4 false p.1).mul
      (cost_ampXW (fun α i => K' (K.a α i)) p.1 p.2)).le (by omega)
  have hy : ∀ p : Fin ((P + 1) * (4 * m)) × Mode P J, Computes S' {(fun ω =>
      pre (fun _ => (1 : ℂ)) false p.1 * ampY (G' ω) β false p.1 p.2)} (2 * c + 12) := fun p =>
    ((cost_pre (P := P) (lam := fun _ _ => 1) h4 false p.1).mul
      (cost_ampYW (fun α i => K' (K.b α i)) (fun i => K' (K.g0 i)) (fun i => K' (K.g1 i)) false
        p.1 p.2)).le (by omega)
  have a1 := cost_genW false (hh.trans h1) hz hx hy hN hd hκ hC
  have a2 := cost_constMat (S := S') hN (M := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1))
    (eo 1 true false))) (((GMat.parity.sp).dr (GMat.one.eo _ _) _ _).ext)
  have eG : (stage₀G P G' β h₀).G = fun ω => genW false (h₀ ω) (fun k => fz (G' ω) P false k)
      (fun p => pre (fun _ => (1 : ℂ)) false p.1 * ampX (G' ω) p.1 p.2)
      (fun p => pre (fun _ => (1 : ℂ)) false p.1 * ampY (G' ω) β false p.1 p.2) := by
    funext ω; exact auxGenF_genW _ _ _ _ _
  rw [Stage.ent, eG]
  refine ((mem0 (h1 hβ)).union (a1.union a2)).le ?_
  have : N * N ≤ N * N * (3 * (d * d) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- All entries of the auxiliary model. -/
lemma cost_stagesG (K : KnownG S c β G' l) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S)
    (hl : ∀ s ∈ l, stepIn (fun ω => (s ω).toFStep) ⊆ S ∧ SameKind fun ω => (s ω).toFStep) :
    Computes S {a | ∃ s ∈ l.map (stageG G' β) ++ [stage₀G P G' β h₀], a ∈ s.ent}
      ((l.length + 1) * gcost N d κ C (2 * c + 12)) := by
  have := Computes.list (S := S) (T := fun s => Stage.ent s) (k := gcost N d κ C (2 * c + 12))
    (l.map (stageG G' β) ++ [stage₀G P G' β h₀]) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact cost_stageG hN hd hκ hC K hs' (hl s' hs').1 (hl s' hs').2
      · rw [List.mem_singleton.mp hs]
        exact cost_stage₀G hN hd hκ hC K hβ hh)
  rwa [List.length_append, List.length_map, List.length_singleton] at this

end stages

end program

/-! ## Numerator and denominator -/

section values

variable {L : ℕ} {β : ℝ}

/-- One program computes numerator and denominator of the auxiliary correlator up to `δ`, for
    steps with their own frequencies and couplings. -/
theorem cost_valuesG {G' : Ω → Fam J m} {l : List (Ω → GStep m L P J)} {c : ℕ}
    (K : KnownG S c β G' l) (hβ0 : 0 ≤ β) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S)
    (hl : ∀ s ∈ l, stepIn (fun ω => (s ω).toFStep) ⊆ S ∧ SameKind fun ω => (s ω).toFStep)
    {N d κ C : ℕ} (hN : Fintype.card (AuxIxF m P J) = N)
    (hd : Fintype.card (Finset (Fin m)) = d) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) {g T δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hδ1 : δ < 1) (h1 : ∀ ω, ‖auxGenF (G' ω) P β false (h₀ ω) fun _ => 1‖ ≤ g)
    (h2 : ∀ ω, ∀ s ∈ l, ‖auxGenG (G' ω) β P (s ω).h (s ω).lam (s ω).w (s ω).cp.a (s ω).cp.b‖ ≤
      g ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T) :
    ∃ (za zb : Ω → ℂ) (k : ℕ), Computes S ({za} ∪ {zb}) k ∧
      (k : ℝ) ≤ (l.length + 1) * gcost N d κ C (2 * c + 12) + 2 * N +
        2 * (4 * (l.length + 2) * (g * (T + β) + 2) *
          (order N (l.length + 1) g (T + β) 1 1 δ + 3) * (N + 1) ^ 2) ∧
      ∀ ω, ‖za ω - auxValG (G' ω) β (h₀ ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF (G' ω) β (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  have n1 : ‖(1 : IOp m)‖ ≤ 1 := norm_one_matrix_le
  have b0 : ∀ ω, 0 ≤ (stage₀G P G' β h₀).t ω ∧ ‖(stage₀G P G' β h₀).G ω‖ ≤ g ∧
      ‖(stage₀G P G' β h₀).X ω‖ ≤ 1 := fun ω =>
    ⟨hβ0, h1 ω, (norm_opPart_le (Mode P J) true false (0 : Fin (P + 1)) (1 : IOp m)).trans n1⟩
  have hv : ∀ _ : Ω, ‖vL m P J‖ * ‖vR m P J‖ ≤ 1 := fun _ =>
    (mul_le_mul norm_vL norm_vR (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have hTβ : 0 ≤ T + β := by linarith
  obtain ⟨za, ka, ca, na, ea⟩ := evolution_cost (l.map (stageG G' β) ++ [stage₀G P G' β h₀])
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
  obtain ⟨zb, kb, cb, nb, eb⟩ := evolution_cost [stage₀G P G' β h₀]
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
  refine ⟨za, zb, (l.length + 1) * gcost N d κ C (2 * c + 12) + ((N + N) + (ka + kb)), ?_, ?_,
    fun ω => ?_⟩
  · refine (cost_stagesG hN hd hκ hC K hβ hh hl).bind fun S₁ s1 g1 =>
      (cv S₁).bind fun S₂ s2 g2 => ?_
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
    · rw [auxValG_evo]; exact ea ω
    · have := auxValG_evo (β := β) G' h₀ ([] : List (Ω → GStep m L P J)) ω
      rw [List.map_nil, List.map_nil, List.nil_append, auxValG_nil] at this
      rw [this]; exact eb ω

end values

/-! ## Counting -/

lemma gcost_le {N d κ C E c : ℕ} (hE : E * E ≤ N) (hE1 : E ≤ N) (hN : 1 ≤ N) (hd : d * d ≤ N)
    (hκ : κ ≤ 2 * E) (hC : C ≤ 4 * E) : gcost N d κ C c ≤ (211 + 18 * c) * N ^ 3 := by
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
  have a4 : κ * c ≤ 2 * (c * N ^ 3) := by
    have : κ ≤ 2 * N ^ 3 := by omega
    calc κ * c ≤ 2 * N ^ 3 * c := Nat.mul_le_mul_right c this
      _ = _ := by ring
  have a5 : C * κ * c ≤ 8 * (c * N ^ 3) := by
    have : C * κ ≤ 8 * N ^ 3 := by omega
    calc C * κ * c ≤ 8 * N ^ 3 * c := Nat.mul_le_mul_right c this
      _ = _ := by ring
  have e : (211 + 18 * c) * N ^ 3 = 211 * N ^ 3 + 18 * (c * N ^ 3) := by ring
  rw [e]
  unfold gcost
  omega

/-- **Dimension of the auxiliary model** for `n` channels at `M` nodes on `P + 1` folds. -/
lemma card_auxG (m P M n : ℕ) :
    Fintype.card (AuxIxF m P (Lex (Fin M × Fin n))) = 4 ^ ((P + 1) * (m + M * n)) := by
  have h1 : Fintype.card (Lex (Fin M × Fin n)) = M * n := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h : Fintype.card (Lex (Fin (P + 1) × Lex (Lex (Fin M × Fin n) ⊕ Lex (Fin M × Fin n)))) =
      (P + 1) * (2 * (M * n)) := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, h1,
      Fintype.card_fin]; ring
  rw [Fintype.card_prod, Fintype.card_finset, h, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_add, ← pow_mul, ← pow_add,
    show 4 = 2 ^ 2 from rfl, ← pow_mul]
  congr 1; ring

lemma card_modeG (P M n : ℕ) :
    Fintype.card (Mode P (Lex (Fin M × Fin n))) = (P + 1) * (2 * (M * n)) := by
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_lex,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

lemma gcost_dim (m P M n c : ℕ) : gcost (4 ^ ((P + 1) * (m + M * n))) (2 ^ m)
    ((P + 1) * (2 * (M * n))) ((P + 1) * (4 * m)) c ≤
      (211 + 18 * c) * (4 ^ ((P + 1) * (m + M * n))) ^ 3 := by
  have e : ∀ n : ℕ, 4 ^ n = 2 ^ n * 2 ^ n := fun n => by rw [← mul_pow]; rfl
  set E := (P + 1) * (m + M * n) with hE
  have h1 : E < 2 ^ E := Nat.lt_two_pow_self
  have h2 : m ≤ E := by
    calc m = 1 * (m + 0) := by ring
      _ ≤ _ := by rw [hE]; gcongr <;> omega
  refine gcost_le (E := E) ?_ ?_ (Nat.one_le_pow _ _ (by norm_num)) ?_ ?_ ?_
  · rw [e]; exact Nat.mul_le_mul h1.le h1.le
  · rw [e]; nlinarith
  · rw [← e]; exact Nat.pow_le_pow_right (by norm_num) h2
  · rw [hE]; nlinarith [Nat.zero_le ((P + 1) * m)]
  · rw [hE]; nlinarith [Nat.zero_le ((P + 1) * (M * n))]

/-- The count of the program as a closed expression. -/
lemma stepsG_le {N J s₀ s : ℕ} (hN : 1 ≤ N) (h5 : 5 ≤ s₀) (hs : s ≤ s₀ * N ^ 3) {g Tb z δ : ℝ}
    (hg : 0 ≤ g * Tb) (hz : 0 < z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : (k : ℝ) ≤ (J + 1) * s + 2 * N + 2 * (4 * (J + 2) * (g * Tb + 2) *
      (order N (J + 1) g Tb 1 1 (z * δ / 8) + 3) * (N + 1) ^ 2)) :
    (k : ℝ) + 3 ≤ N ^ 3 * ((J + 2) * (s₀ + 32 * (g * Tb + 2) *
      (J + 2 * (g * Tb) + Real.log (1 / z) + Real.log (1 / δ) + 12))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs1 : (s : ℝ) ≤ s₀ * N ^ 3 := by exact_mod_cast hs
  have h50 : (5 : ℝ) ≤ s₀ := by exact_mod_cast h5
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hlz : 0 ≤ Real.log (1 / z) := Real.log_nonneg (by rw [le_div_iff₀ hz]; linarith)
  have hlδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set G := g * Tb with hG
  set U := J + 2 * G + Real.log (1 / z) + Real.log (1 / δ) + 12 with hU
  have hU0 : 0 ≤ U := by positivity
  have h1 : Real.log (1 / (z * δ / 8)) ≤ 3 + Real.log (1 / z) + Real.log (1 / δ) := by
    have e : 1 / (z * δ / 8) = 2 ^ 3 * (1 / z) * (1 / δ) := by field_simp; norm_num
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    push_cast; linarith
  have h2 : order N (J + 1) g Tb 1 1 (z * δ / 8) + 3 ≤ N * U := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N + 1)
    have h3 : U ≤ N * U - (N - 1) * 12 := by nlinarith
    unfold order
    rw [Real.log_one, ← hG]
    push_cast
    nlinarith
  have h3 : ((N : ℝ) + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have h4 : (1 : ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
  have h5' : (N : ℝ) ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
  calc (k : ℝ) + 3 ≤ (J + 1) * (s₀ * N ^ 3) + 2 * N ^ 3 + 2 * (4 * (J + 2) * (G + 2) *
        (N * U) * (4 * N ^ 2)) + 3 * N ^ 3 := by
        have : (J + 1) * (s : ℝ) ≤ (J + 1) * (s₀ * N ^ 3) := by gcongr
        have h6 : 4 * (J + 2) * (G + 2) * (order N (J + 1) g Tb 1 1 (z * δ / 8) + 3) *
            (N + 1) ^ 2 ≤ 4 * (J + 2) * (G + 2) * (N * U) * (4 * N ^ 2) := by gcongr
        linarith
    _ ≤ _ := by
        have h7 : 0 ≤ (N : ℝ) ^ 3 * (s₀ - 5) := by
          have : (0 : ℝ) ≤ s₀ - 5 := by linarith
          positivity
        nlinarith

/-- **Cost of the auxiliary correlator for steps with their own frequencies and couplings.** Let
    the frequencies, couplings and thermal factors of the base modes `G' ω` and of the steps be
    computed in at most `c` operations each, the generators have norm at most `g`, the total time
    be at most `T`, and the denominator be at least `z` and at least half the numerator. Then one
    program without branches computes `auxCorrG` up to `δ` for all instances, in at most
    `N³ (J + 2)(c' + 32 (g(T + β) + 2) U)` operations, `c' = 211 + 18 (2c + 12)`,
    `U = J + 2 g(T + β) + log(1/z) + log(1/δ) + 12`, `N = 4^((P + 1)(m + M n))` the dimension and
    `J` the number of steps. -/
theorem cost_auxCorrG {M n L : ℕ} {β : ℝ} {G' : Ω → Fam (Lex (Fin M × Fin n)) m}
    {l : List (Ω → GStep m L P (Lex (Fin M × Fin n)))} {c : ℕ} (K : KnownG S c β G' l)
    (hβ0 : 0 ≤ β) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ S)
    (hl : ∀ s ∈ l, stepIn (fun ω => (s ω).toFStep) ⊆ S ∧ SameKind fun ω => (s ω).toFStep)
    {g T z δ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hz : 0 < z) (hz1 : z ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (h1 : ∀ ω, ‖auxGenF (G' ω) P β false (h₀ ω) fun _ => 1‖ ≤ g)
    (h2 : ∀ ω, ∀ s ∈ l, ‖auxGenG (G' ω) β P (s ω).h (s ω).lam (s ω).w (s ω).cp.a (s ω).cp.b‖ ≤
      g ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T)
    (h4 : ∀ ω, z ≤ ‖auxValF (G' ω) β (h₀ ω) ([] : List (FStep m P))‖ ∧
      ‖auxValG (G' ω) β (h₀ ω) (l.map fun s => s ω)‖ ≤
        2 * ‖auxValF (G' ω) β (h₀ ω) ([] : List (FStep m P))‖) :
    ∃ (zc : Ω → ℂ) (k : ℕ), Computes S {zc} k ∧
      (k : ℝ) ≤ ((4 : ℝ) ^ ((P + 1) * (m + M * n))) ^ 3 * ((l.length + 2) *
        ((211 + 18 * (2 * c + 12) : ℕ) + 32 * (g * (T + β) + 2) *
          (l.length + 2 * (g * (T + β)) + Real.log (1 / z) + Real.log (1 / δ) + 12))) ∧
      ∀ ω, ‖zc ω - auxCorrG (G' ω) β (h₀ ω) (l.map fun s => s ω)‖ ≤ δ := by
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := cost_valuesG K hβ0 hβ hh hl (card_auxG m P M n)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_modeG P M n) rfl hg hT
    (δ := z * δ / 8) (by positivity) (by nlinarith) h1 h2 h3
  obtain ⟨-, c₀, hc₀, hsgn⟩ := sgn_const (l.map fun s ω => (s ω).toFStep) (by
    intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact (hl s' hs').2)
  have hsg : ∀ ω, sgnG (l.map fun s => s ω) = c₀ := fun ω => by
    rw [← hsgn ω, sgnG, List.map_map, List.map_map]; rfl
  have key : ∀ ω, zb ω ≠ 0 ∧ ‖c₀ * (za ω / zb ω) -
      auxCorrG (G' ω) β (h₀ ω) (l.map fun s => s ω)‖ ≤ δ := fun ω => by
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 (h4 ω).1 (h4 ω).2 (hval ω).1 (hval ω).2
    refine ⟨d1, ?_⟩
    have hs1 : ‖c₀‖ ≤ 1 := by rw [← hsgn ω]; exact (norm_sgnF _).le
    rw [auxCorrG, hsg ω, ← mul_sub, norm_mul]
    exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul δ).le
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, ?_, ?_, fun ω => (key ω).2⟩
  · refine hc.bind fun S₁ s1 g1 => ((cost_gauss hc₀).mul (k' := 1) (.op (.div (g1 (.inl rfl))
      (g1 (.inr rfl)) fun ω => (key ω).1))).le (by omega)
  · have hN : 1 ≤ 4 ^ ((P + 1) * (m + M * n)) := Nat.one_le_pow _ _ (by norm_num)
    have := stepsG_le (J := l.length) hN (by omega) (gcost_dim m P M n (2 * c + 12))
      (mul_nonneg hg (by linarith)) hz hz1 hδ (by linarith) hkle
    push_cast at this ⊢
    linarith

end general

/-! ## Norms of the generators -/

section norms

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

lemma norm_fz_leW {F : Fam J m} {r : ℝ} (hw : ∀ i, ‖F.w i‖ ≤ r) (re : Bool) (k : Mode P J) :
    ‖fz F P re k‖ ≤ r := by
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · show ‖-F.w i‖ ≤ r
    rw [norm_neg]; exact hw i
  · show ‖-Complex.I * F.w i‖ ≤ r
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hw i
  · show ‖conj (F.w i)‖ ≤ r
    rw [Complex.norm_conj]; exact hw i
  · show ‖conj (-Complex.I * F.w i)‖ ≤ r
    rw [Complex.norm_conj, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hw i

lemma norm_ampX_leW {F : Fam J m} {r : ℝ} (hr : 0 ≤ r) (ha : ∀ α i, ‖F.a α i‖ ≤ r)
    (q : Fin ((P + 1) * (4 * m))) (k : Mode P J) : ‖ampX F q k‖ ≤ r := by
  rcases em ((ofLex k).1 = (decF q).1) with hk | hk
  · simp only [ampX_eq, hk, ↓reduceIte]
    generalize Fam.ty (dec (decF q).2).1 = t
    generalize (dec (decF q).2).2 = α
    obtain ⟨j, i⟩ := k
    rcases i with i | i <;> cases t
    · show ‖(0 : ℂ)‖ ≤ r
      simpa using hr
    · exact ha α i
    · show ‖conj (F.a α i)‖ ≤ r
      rw [Complex.norm_conj]; exact ha α i
    · show ‖(0 : ℂ)‖ ≤ r
      simpa using hr
  · simp only [ampX_eq, hk, ↓reduceIte]
    simpa using hr

lemma norm_ampY_leW {F : Fam J m} {β r : ℝ} (hr : 0 ≤ r) (hb : ∀ α i, ‖F.b α i‖ ≤ r)
    (hg : ∀ i, ‖gu β 0 (F.w i)‖ ≤ 2 ∧ ‖gu β β (F.w i)‖ ≤ 2) (re : Bool)
    (q : Fin ((P + 1) * (4 * m))) (k : Mode P J) : ‖ampY F β re q k‖ ≤ 2 * r := by
  have h0 : ∀ α i, ‖F.b α i * gu β 0 (F.w i)‖ ≤ 2 * r := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hg i).1 (hb α i) (norm_nonneg _) zero_le_two
  have h1 : ∀ α i, ‖F.b α i * gu β β (F.w i)‖ ≤ 2 * r := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hg i).2 (hb α i) (norm_nonneg _) zero_le_two
  have hz : ‖(0 : ℂ)‖ ≤ 2 * r := by rw [norm_zero]; positivity
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF q).1 (dec (decF q).2).1 = u
  generalize (dec (decF q).2).2 = α
  rcases i with i | i <;> fin_cases u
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

/-- Norm of the generator of a step with its own frequencies and couplings. -/
lemma norm_auxGenG_le (G' : Fam J m) (β : ℝ) (h : IOp m) {lam : Fin m → ℂ}
    (hlam : ∀ α, ‖lam α‖ ≤ 1) {w : J → ℂ} {a b : Fin m → J → ℂ} {rw ra rb : ℝ} (ha0 : 0 ≤ ra)
    (hb0 : 0 ≤ rb) (hw : ∀ i, ‖w i‖ ≤ rw) (ha : ∀ α i, ‖a α i‖ ≤ ra) (hb : ∀ α i, ‖b α i‖ ≤ rb)
    (hg : ∀ i, ‖gu β 0 (G'.w i)‖ ≤ 2 ∧ ‖gu β β (G'.w i)‖ ≤ 2) {κ C : ℕ}
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) :
    ‖auxGenG G' β P h lam w a b‖ ≤ 2 * (P + 1) * ‖h‖ + (κ * rw + C * κ * (ra + 2 * rb)) := by
  have hp : ∀ q, ‖pre (P := P) lam true q‖ ≤ 1 := fun q => norm_clF hlam _ _ _
  rw [auxGenG_genW]
  refine norm_genW_le true h (fun k => norm_fz_leW (F := G'.tune w) hw true k) (fun p => ?_)
    (fun p => ?_) hκ hC
  · rw [norm_mul]
    exact (mul_le_mul (hp p.1) (norm_ampX_leW (F := G'.cpl a b) ha0 ha p.1 p.2) (norm_nonneg _)
      zero_le_one).trans (one_mul _).le
  · rw [norm_mul]
    exact (mul_le_mul (hp p.1) (norm_ampY_leW (F := G'.cpl a b) hb0 hb hg true p.1 p.2)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le

/-- Norm of the generator of the preparation. -/
lemma norm_auxGenF_le (G' : Fam J m) (β : ℝ) (re : Bool) (h : IOp m) {lam : Fin m → ℂ}
    (hlam : ∀ α, ‖lam α‖ ≤ 1) {rw ra rb : ℝ} (ha0 : 0 ≤ ra) (hb0 : 0 ≤ rb)
    (hw : ∀ i, ‖G'.w i‖ ≤ rw) (ha : ∀ α i, ‖G'.a α i‖ ≤ ra) (hb : ∀ α i, ‖G'.b α i‖ ≤ rb)
    (hg : ∀ i, ‖gu β 0 (G'.w i)‖ ≤ 2 ∧ ‖gu β β (G'.w i)‖ ≤ 2) {κ C : ℕ}
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) :
    ‖auxGenF G' P β re h lam‖ ≤ 2 * (P + 1) * ‖h‖ + (κ * rw + C * κ * (ra + 2 * rb)) := by
  have hp : ∀ q, ‖pre (P := P) lam re q‖ ≤ 1 := fun q => norm_clF hlam _ _ _
  rw [auxGenF_genW]
  refine norm_genW_le re h (fun k => norm_fz_leW hw re k) (fun p => ?_) (fun p => ?_) hκ hC
  · rw [norm_mul]
    exact (mul_le_mul (hp p.1) (norm_ampX_leW ha0 ha p.1 p.2) (norm_nonneg _)
      zero_le_one).trans (one_mul _).le
  · rw [norm_mul]
    exact (mul_le_mul (hp p.1) (norm_ampY_leW hb0 hb hg re p.1 p.2)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le

end norms

/-! ## Sizes of numerator and denominator -/

section sizes

variable {m L P : ℕ} {β : ℝ} {J : Type*} [Fintype J] [LinearOrder J] (D : DiscreteModel m L)
  (G' : Fam J m)

/-- For steps with their own baths, the denominator of the auxiliary correlator is at least
    `e^{-β‖h₀‖}/2` and the numerator at most twice the denominator. -/
theorem auxValG_bounds {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hβ : 0 < β) (l : List (GStep m L P J)) (hl : ∀ s ∈ l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1)
    {T η : ℝ} (hT : durG l ≤ T) (hη : 0 ≤ η) (hc : GClose D β G' η l)
    (hsmall : η * (4 * m * (P + 1) * (T + β)) ^ 2 ≤ 1 / 4) :
    Real.exp (-β * ‖h₀‖) / 2 ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ ∧
      ‖auxValG G' β h₀ l‖ ≤ 2 * ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hW
  set Z : ℝ := (Zb D β)⁻¹ * (heat (HW D h₀ fun _ => 1) β).trace.re with hZ
  have hb := Zb_pos D β
  obtain ⟨hPpos, him⟩ := partition_pos (herm_HW D hh _) hβ.le
  have hZpos : 0 < Z := mul_pos (inv_pos.mpr hb) hPpos
  have hexp : Real.exp (η * W ^ 2) - 1 ≤ 1 / 3 := by
    have := exp_sub_one_le_four_thirds (by positivity : 0 ≤ η * W ^ 2) hsmall
    linarith
  have main : ∀ l' : List (GStep m L P J), (∀ s ∈ l', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1) →
      durG l' ≤ T → GClose D β G' η l' →
      ‖auxValG G' β h₀ l' - sgnG l' * (CwG D l' * thermal D β h₀).trace‖ ≤ Z * (1 / 3) ∧
        ‖sgnG l' * (CwG D l' * thermal D β h₀).trace‖ ≤ Z := by
    intro l' hl' hT' hc'
    have h0 := durG_nonneg l'
    have h1 := exchange (contourG D G' l' h₀ H hβ.le) hZpos.le hη
      (sys_boundG D G' H hh hβ l' hl') (kb_contourG D G' hβ.le H hη l' hc')
    rw [contourG_value, small_eq_auxG] at h1
    constructor
    · refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hexp) hZpos.le)
      rw [Wt_contourG]
      have : (4 * m * (P + 1) * (durG l' + β)) ^ 2 ≤ W ^ 2 := by
        rw [hW]; gcongr
      gcongr
    · rw [← contourG_value D G' h₀ H hβ.le l']
      exact sys_boundG D G' H hh hβ l' hl' _ (bare_sysWord _)
  have hc0 : GClose D β G' η ([] : List (GStep m L P J)) := by
    intro s s' c c' h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := h3
    have := hc 0 0 _ _ le_rfl (covers_base l) (covers_base l)
    simpa only [sub_self] using this
  obtain ⟨a1, a2⟩ := main l hl hT hc
  obtain ⟨b1, -⟩ := main [] (by simp)
    (by simpa [durG, dur] using (durG_nonneg l).trans hT) hc0
  have e0 : sgnG ([] : List (GStep m L P J)) *
      (CwG D ([] : List (GStep m L P J)) * thermal D β h₀).trace = (Z : ℂ) := by
    have h2 : sgnG ([] : List (GStep m L P J)) = 1 := rfl
    rw [h2, one_mul, CwG_nil, Matrix.one_mul, thermal, trace_smul, smul_eq_mul, him, hZ]
    push_cast; rfl
  rw [e0, auxValG_nil] at b1
  have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZpos.le]
  have c1 : 2 / 3 * Z ≤ ‖auxValF G' β h₀ ([] : List (FStep m P))‖ := by
    have := norm_le_norm_add_norm_sub' (Z : ℂ) (auxValF G' β h₀ ([] : List (FStep m P)))
    rw [hZn, norm_sub_rev] at this
    linarith
  have c2 : ‖auxValG G' β h₀ l‖ ≤ 4 / 3 * Z := by
    have := norm_le_norm_add_norm_sub' (auxValG G' β h₀ l)
      (sgnG l * (CwG D l * thermal D β h₀).trace)
    linarith
  have c3 := partition_lower D hβ.le hh
  exact ⟨by linarith, by linarith⟩

end sizes

end ImpurityComplexity.Folds
