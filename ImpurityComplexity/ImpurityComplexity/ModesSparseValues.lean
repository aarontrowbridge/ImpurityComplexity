import ImpurityComplexity.ModesSparseModel

/-!
# Numerator and denominator of the auxiliary correlator, sparse evolution

`sparse_values`: one program computes numerator and denominator of `auxCorrF` up to `δ` for a family
of instances in which the auxiliary modes, `β`, the Hamiltonians and the steps all depend on the
instance. The number of steps `valK` is linear in the dimension `N` of the auxiliary model, the
number of levels `valD` does not contain `N`, and all values are at most `valR`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]
variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ q : ℝ} {G' : Ω → Fam J m} {β : Ω → ℝ}

/-! ## Coefficients of the generators -/

/-- The program knows the numbers of the auxiliary modes of every instance: frequencies, couplings
    and thermal factors, of modulus at most `q` (`1 + q` for the thermal factors). -/
structure NKnown (G' : Ω → Fam J m) (S : Set (Ω → ℂ)) (β : Ω → ℝ) (q R μ : ℝ) : Prop where
  w : ∀ i, (fun ω => (G' ω).w i) ∈ S
  a : ∀ α i, DComputes R μ S {fun ω => (G' ω).a α i} 1 0
  b : ∀ α i, (fun ω => (G' ω).b α i) ∈ S
  g0 : ∀ i, DComputes R μ S {fun ω => gu (β ω) 0 ((G' ω).w i)} 2 1
  g1 : ∀ i, DComputes R μ S {fun ω => gu (β ω) (β ω) ((G' ω).w i)} 2 1
  nw : ∀ ω i, ‖(G' ω).w i‖ ≤ q
  na : ∀ ω α i, ‖(G' ω).a α i‖ ≤ 1
  nb : ∀ ω α i, ‖(G' ω).b α i‖ ≤ q
  ng0 : ∀ ω i, ‖gu (β ω) 0 ((G' ω).w i)‖ ≤ 1 + q
  ng1 : ∀ ω i, ‖gu (β ω) (β ω) ((G' ω).w i)‖ ≤ 1 + q
  one_le : 1 ≤ q
  le : q * (1 + q) ≤ R

namespace NKnown

lemma mono (K : NKnown G' S β q R μ) {S' : Set (Ω → ℂ)} (h : S ⊆ S') : NKnown G' S' β q R μ :=
  { K with
    w := fun i => h (K.w i)
    a := fun α i => (K.a α i).sub h subset_rfl
    b := fun α i => h (K.b α i)
    g0 := fun i => (K.g0 i).sub h subset_rfl
    g1 := fun i => (K.g1 i).sub h subset_rfl }

variable (K : NKnown G' S β q R μ)
include K

lemma q_le : q ≤ q * (1 + q) := by nlinarith [K.one_le]
lemma one_le_r : 1 ≤ q * (1 + q) := K.one_le.trans K.q_le
lemma qR : q ≤ R := K.q_le.trans K.le
lemma one_le_R : 1 ≤ R := K.one_le_r.trans K.le

lemma norm_z (ω : Ω) (re : Bool) (k : Mode P J) : ‖fz (G' ω) P re k‖ ≤ q :=
  norm_fz_leW (K.nw ω) re k

lemma norm_x (ω : Ω) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) : ‖ampX (G' ω) c k‖ ≤ 1 :=
  norm_ampX_leW zero_le_one (K.na ω) c k

lemma norm_y (ω : Ω) (re : Bool) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    ‖ampY (G' ω) (β ω) re c k‖ ≤ q * (1 + q) := by
  have hq : 0 ≤ q := by linarith [K.one_le]
  have h0 : ∀ α i, ‖(G' ω).b α i * gu (β ω) 0 ((G' ω).w i)‖ ≤ q * (1 + q) := fun α i => by
    rw [norm_mul]; exact mul_le_mul (K.nb ω α i) (K.ng0 ω i) (norm_nonneg _) hq
  have h1 : ∀ α i, ‖(G' ω).b α i * gu (β ω) (β ω) ((G' ω).w i)‖ ≤ q * (1 + q) := fun α i => by
    rw [norm_mul]; exact mul_le_mul (K.nb ω α i) (K.ng1 ω i) (norm_nonneg _) hq
  have hz : ‖(0 : ℂ)‖ ≤ q * (1 + q) := by rw [norm_zero]; positivity
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = u
  generalize (dec (decF c).2).2 = α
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

lemma cost_z (re : Bool) (k : Mode P J) : DComputes R μ S {fun ω => fz (G' ω) P re k} 12 5 := by
  have h1R := K.one_le_R
  have hw : ∀ i ω, ‖(G' ω).w i‖ ≤ R := fun i ω => (K.nw ω i).trans K.qR
  have hm : ∀ i ω, ‖-Complex.I * (G' ω).w i‖ ≤ R := fun i ω => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hw i ω
  have h1 : ∀ i, DComputes R μ S {fun ω => -Complex.I * (G' ω).w i} 2 1 := fun i =>
    ((dcost_gauss (gauss.neg_mem I_mem_gauss) (by simpa using h1R)).mul (dmem (K.w i)) (hm i)).le
      (by omega) le_rfl
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · exact ((dmem (K.w i)).neg h1R (hw i)).le (by omega) (by omega)
  · exact (h1 i).le (by omega) (by omega)
  · exact ((dmem (K.w i)).star (hw i)).le (by omega) (by omega)
  · exact ((h1 i).star (hm i)).le (by omega) (by omega)

lemma cost_x (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    DComputes R μ S {fun ω => ampX (G' ω) c k} 2 1 := by
  have h1R := K.one_le_R
  have h0 : DComputes R μ S {fun _ : Ω => (0 : ℂ)} 2 1 :=
    (dcost_zero (by linarith)).le (by omega) (by omega)
  rcases em ((ofLex k).1 = (decF c).1) with hk | hk
  · simp only [ampX_eq, hk, ↓reduceIte]
    generalize Fam.ty (dec (decF c).2).1 = t
    generalize (dec (decF c).2).2 = α
    obtain ⟨j, i⟩ := k
    rcases i with i | i <;> cases t
    · exact h0
    · exact (K.a α i).le (by omega) (by omega)
    · exact (K.a α i).star fun ω => (K.na ω α i).trans h1R
    · exact h0
  · simp only [ampX_eq, hk, ↓reduceIte]
    exact h0

lemma cost_y (re : Bool) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    DComputes R μ S {fun ω => ampY (G' ω) (β ω) re c k} 6 4 := by
  have h1R := K.one_le_R
  have hq : 0 ≤ q := by linarith [K.one_le]
  have p0 : ∀ α i ω, ‖(G' ω).b α i * gu (β ω) 0 ((G' ω).w i)‖ ≤ R := fun α i ω => by
    rw [norm_mul]
    exact (mul_le_mul (K.nb ω α i) (K.ng0 ω i) (norm_nonneg _) hq).trans K.le
  have p1 : ∀ α i ω, ‖(G' ω).b α i * gu (β ω) (β ω) ((G' ω).w i)‖ ≤ R := fun α i ω => by
    rw [norm_mul]
    exact (mul_le_mul (K.nb ω α i) (K.ng1 ω i) (norm_nonneg _) hq).trans K.le
  have h0 := fun α i => ((dmem (K.b α i)).le le_rfl (Nat.zero_le 1)).mul (K.g0 i) (p0 α i)
  have h1 := fun α i => ((dmem (K.b α i)).le le_rfl (Nat.zero_le 1)).mul (K.g1 i) (p1 α i)
  have z : DComputes R μ S {fun _ : Ω => (0 : ℂ)} 6 4 :=
    (dcost_zero (by linarith)).le (by omega) (by omega)
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = u
  generalize (dec (decF c).2).2 = α
  rcases i with i | i <;> fin_cases u
  · exact z
  · exact (h1 α i).le (by omega) (by omega)
  · exact z
  · cases re
    · exact z
    · exact ((h0 α i).neg h1R (p0 α i)).le (by omega) (by omega)
  · exact ((h0 α i).star (p0 α i)).le (by omega) (by omega)
  · exact z
  · cases re
    · exact z
    · exact (((h1 α i).star (p1 α i)).neg h1R fun ω => by simpa using p1 α i ω).le (by omega)
        (by omega)
  · exact z

end NKnown

lemma dcost_pre {lam : Ω → Fin m → ℂ} (hlam : ∀ α, (fun ω => lam ω α) ∈ S)
    (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1) (h1R : 1 ≤ R) (re : Bool) (c : Fin ((P + 1) * (4 * m))) :
    DComputes R μ S {fun ω => pre (P := P) (lam ω) re c} 5 3 := by
  have key : ∀ x : ℂ, x ∈ gauss → ‖x‖ ≤ 1 → ∀ y : ℂ, y ∈ gauss → ‖y‖ ≤ 1 → ∀ {f : Ω → ℂ},
      DComputes R μ S {f} 1 1 → (∀ ω, ‖f ω‖ ≤ 1) →
        DComputes R μ S {fun ω => x * (y * f ω)} 5 3 := by
    intro x hx hx1 y hy hy1 f hf hf1
    have e1 : ∀ ω, ‖y * f ω‖ ≤ 1 := fun ω => by
      rw [norm_mul]; exact Quench.mul_le_one' hy1 (norm_nonneg _) (hf1 ω)
    exact (((dcost_gauss hx (hx1.trans h1R)).le le_rfl (Nat.zero_le _)).mul
      (((dcost_gauss hy (hy1.trans h1R)).le le_rfl (Nat.zero_le _)).mul hf
        fun ω => (e1 ω).trans h1R) fun ω => by
          rw [norm_mul]; exact (Quench.mul_le_one' hx1 (norm_nonneg _) (e1 ω)).trans h1R).le
            (by omega) le_rfl
  unfold pre clF cl
  refine key _ (g_ite gauss.one_mem gauss.zero_mem) (by split_ifs <;> simp) _ (g_co _ _)
    (norm_co _ _) ?_ fun ω => ?_
  · split_ifs
    · exact (dmem (hlam _)).le (by omega) (by omega)
    · exact (dmem (hlam _)).star fun ω => (hl1 ω _).trans h1R
  · split_ifs
    · exact hl1 ω _
    · rw [Complex.norm_conj]; exact hl1 ω _

/-- The coefficients of a generator. -/
noncomputable def coefs (P : ℕ) (G' : Ω → Fam J m) (β : Ω → ℝ) (re : Bool) (lam : Ω → Fin m → ℂ) :
    Set (Ω → ℂ) :=
  Set.range (fun (k : Mode P J) ω => fz (G' ω) P re k) ∪
    (Set.range (fun (p : Fin ((P + 1) * (4 * m)) × Mode P J) ω =>
        pre (lam ω) re p.1 * ampX (G' ω) p.1 p.2) ∪
      Set.range (fun (p : Fin ((P + 1) * (4 * m)) × Mode P J) ω =>
        pre (lam ω) re p.1 * ampY (G' ω) (β ω) re p.1 p.2))

section coefs
variable {N κ C D : ℕ} (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C)
include hκ hC

lemma dcost_coefs (K : NKnown G' S β q R μ) (re : Bool) {lam : Ω → Fin m → ℂ}
    (hlam : ∀ α, (fun ω => lam ω α) ∈ S) (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1) :
    DComputes R μ S (coefs P G' β re lam) ((κ + 2 * (C * κ)) * 12) 5 := by
  subst hC
  have h1R := K.one_le_R
  have npre : ∀ (c : Fin ((P + 1) * (4 * m))) ω, ‖pre (P := P) (lam ω) re c‖ ≤ 1 := fun c ω =>
    norm_clF (hl1 ω) _ _ _
  have hx := DComputes.range fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
    (((dcost_pre (P := P) hlam hl1 h1R re p.1).mul
      ((K.cost_x p.1 p.2).le le_rfl (by omega)) fun ω => by
        rw [norm_mul]
        exact (Quench.mul_le_one' (npre _ ω) (norm_nonneg _) (K.norm_x ω _ _)).trans h1R).le
          (by omega : _ ≤ 12) (by omega : _ ≤ 5))
  have hy := DComputes.range fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
    ((((dcost_pre (P := P) hlam hl1 h1R re p.1).le le_rfl (by omega : _ ≤ 4)).mul
      (K.cost_y re p.1 p.2) fun ω => by
        rw [norm_mul]
        exact ((mul_le_mul (npre _ ω) (K.norm_y ω re _ _) (norm_nonneg _) zero_le_one).trans
          (one_mul _).le).trans K.le).le (by omega : _ ≤ 12) (by omega : _ ≤ 5))
  have hz := DComputes.range fun k : Mode P J => K.cost_z re k
  rw [Fintype.card_prod, Fintype.card_fin, hκ] at hx hy
  rw [hκ] at hz
  refine (hz.union (hx.union hy)).le (le_of_eq ?_) le_rfl
  ring

/-- Application of the auxiliary generator when its coefficients are known. -/
lemma applies_gen (K : NKnown G' S β q R μ) (re : Bool) {h : Ω → IOp m} (hh : mEnt h ⊆ S)
    {lam : Ω → Fin m → ℂ} (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1) (hS : coefs P G' β re lam ⊆ S) {B : ℝ}
    (hB : 0 ≤ B) (hhB : ∀ ω, ‖h ω‖ ≤ B) (hN : Fintype.card (AuxIxF m P J) = N)
    (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D) (hD3 : C * κ ≤ 2 ^ D) :
    Applies R μ S (fun ω => auxGenF (G' ω) P (β ω) re (h ω) (lam ω)) (kgen N P m κ C) (D + 5)
      (cgen P m κ C B (q * (1 + q))) := by
  have npre : ∀ (c : Fin ((P + 1) * (4 * m))) ω, ‖pre (P := P) (lam ω) re c‖ ≤ 1 := fun c ω =>
    norm_clF (hl1 ω) _ _ _
  simp only [auxGenF_genW]
  refine applies_genW (z := fun k ω => fz (G' ω) P re k)
    (x := fun p ω => pre (lam ω) re p.1 * ampX (G' ω) p.1 p.2)
    (y := fun p ω => pre (lam ω) re p.1 * ampY (G' ω) (β ω) re p.1 p.2) re hh
    (fun k => hS (.inl ⟨k, rfl⟩)) (fun p => hS (.inr (.inl ⟨p, rfl⟩)))
    (fun p => hS (.inr (.inr ⟨p, rfl⟩))) hB (by linarith [K.one_le_r])
    (fun ω i j => Quench.entry_le (hhB ω) i j) (fun k ω => (K.norm_z ω re k).trans K.q_le)
    (fun p ω => ?_) (fun p ω => ?_) K.one_le_R hN hκ hC hD1 hD2 hD3
  · rw [norm_mul]
    exact (Quench.mul_le_one' (npre _ ω) (norm_nonneg _) (K.norm_x ω _ _)).trans K.one_le_r
  · rw [norm_mul]
    exact (mul_le_mul (npre _ ω) (K.norm_y ω re _ _) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le

/-- Bound on the norm of the generators. -/
noncomputable def gB (P κ C : ℕ) (B q : ℝ) : ℝ :=
  2 * (P + 1) * B + (κ * q + C * κ * (1 + q * (1 + q)))

lemma norm_gen_leB (K : NKnown G' S β q R μ) (re : Bool) (ω : Ω) {h : IOp m} {lam : Fin m → ℂ}
    (hl1 : ∀ α, ‖lam α‖ ≤ 1) {B : ℝ} (hhB : ‖h‖ ≤ B) :
    ‖auxGenF (G' ω) P (β ω) re h lam‖ ≤ gB P κ C B q := by
  rw [auxGenF_genW]
  refine (norm_genW_le re h (fun k => K.norm_z ω re k) (rx := 1) (ry := q * (1 + q))
    (fun p => ?_) (fun p => ?_) hκ hC).trans ?_
  · rw [norm_mul]
    exact Quench.mul_le_one' (norm_clF hl1 _ _ _) (norm_nonneg _) (K.norm_x ω _ _)
  · rw [norm_mul]
    exact (mul_le_mul (norm_clF hl1 _ _ _) (K.norm_y ω re _ _) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le
  · exact add_le_add (mul_le_mul_of_nonneg_left hhB (by positivity)) le_rfl

end coefs

/-! ## The stages -/

/-- A step in the auxiliary model of the instance. -/
noncomputable def stageV (G' : Ω → Fam J m) (β : Ω → ℝ) (s : Ω → FStep m P) :
    Stage Ω (AuxIxF m P J) where
  t ω := (s ω).t
  G ω := auxGenF (G' ω) P (β ω) true (s ω).h (s ω).lam
  X ω := ext _ (dr (sp (pp m)) (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o))

variable (P) in
/-- The preparation in the auxiliary model of the instance. -/
noncomputable def stageV₀ (G' : Ω → Fam J m) (β : Ω → ℝ) (h₀ : Ω → IOp m) :
    Stage Ω (AuxIxF m P J) where
  t ω := β ω
  G ω := auxGenF (G' ω) P (β ω) false (h₀ ω) fun _ => 1
  X _ := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false))

lemma auxValF_evoV (G' : Ω → Fam J m) (β : Ω → ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P))
    (ω : Ω) : auxValF (G' ω) (β ω) (h₀ ω) (l.map fun s => s ω) =
      vL m P J ⬝ᵥ (evo (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) ω *ᵥ vR m P J) := by
  have : auxProdF (G' ω) (β ω) (h₀ ω) (l.map fun s => s ω) =
      evo (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) ω := by
    rw [auxProdF, evo, List.foldr_append, List.foldr_map, List.foldr_map]
    rfl
  rw [auxValF, this]; rfl

lemma prep_op : (ext (Mode P J)
    (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo (1 : IOp m) true false)) :
    Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) = 1 := by
  have h1 : eo (1 : IOp m) true false = 1 := one_kronecker_one
  rw [h1, dr_one]
  exact ext_one

lemma _root_.ImpurityComplexity.Arith.Applies.weaken {ι : Type*} [Fintype ι]
    {A : Ω → Matrix ι ι ℂ} {k d : ℕ} {c c' : ℝ} (h : Applies R μ S A k d c) (hc : c ≤ c') :
    Applies R μ S A k d c' :=
  ⟨h.1.trans hc, fun S₁ h1 w V hw hV hwV hR => by
    have hcV : c * V ≤ c' * V := mul_le_mul_of_nonneg_right hc hV
    obtain ⟨a1, a2⟩ := h.2 S₁ h1 w V hw hV hwV (hcV.trans hR)
    exact ⟨a1, fun ω i => (a2 ω i).trans hcV⟩⟩

/-! ## The program -/

/-- Steps of one evolution with `J` stages. -/
noncomputable def evK (N P m κ C J : ℕ) (g T δ : ℝ) : ℕ :=
  J * (evn g T * (3 + evr N J g T δ * (kgen N P m κ C + 2 * N + 2)) + kop N m) + (2 * N + 1)
/-- Levels of one evolution with `J` stages, `N ≤ 2^E` and at most `2^D` terms of each kind. -/
noncomputable def evD (N m D E J : ℕ) (g T δ : ℝ) : ℕ :=
  J * (evn g T * (1 + evr N J g T δ * (D + 5 + 3)) + (2 + m)) + (1 + E)
/-- Bound on the values of the evolution. -/
noncomputable def evR (N P m κ C J : ℕ) (B r g T : ℝ) : ℝ :=
  N * evC N (evn g T) (cgen P m κ C B r) (1 + 2 ^ m) J + T + 1

/-- Steps for numerator and denominator with `J` steps of the contour. -/
noncomputable def valK (N P m κ C J : ℕ) (g T δ : ℝ) : ℕ :=
  1 + ((J + 1) * ((κ + 2 * (C * κ)) * 12) + (2 * N + 2 * evK N P m κ C (J + 1) g T δ))
/-- Levels for numerator and denominator. -/
noncomputable def valD (N m D E J : ℕ) (g T δ : ℝ) : ℕ := 5 + evD N m D E (J + 1) g T δ

lemma evr_mono {N J J' : ℕ} (h : J ≤ J') (g T δ : ℝ) : evr N J g T δ ≤ evr N J' g T δ := by
  unfold evr
  have := order_mono (N := N) h g T δ
  gcongr

lemma cgen_ge {κ C : ℕ} {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) : 1 ≤ cgen P m κ C B r := by
  have : 0 ≤ 2 * ((P : ℝ) + 1) * 2 ^ m * B + κ * r + 2 * (C * κ * r) := by positivity
  unfold cgen; linarith

/-- **Numerator and denominator by sparse evolution.** One program computes both up to `δ` for all
    instances, in `valK` steps on `valD` levels, with values at most `R`. The auxiliary modes `G'`,
    the inverse temperature `β`, the Hamiltonians `h₀` and the steps depend on the instance; `B`
    bounds the Hamiltonians and `T` the time `β` plus the times of the steps. -/
theorem sparse_values (K : NKnown G' S β q R μ) (hβ0 : ∀ ω, 0 ≤ β ω)
    (hβ : (fun ω => (β ω : ℂ)) ∈ S) {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ S)
    {l : List (Ω → FStep m P)} (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s) {N κ C D E : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) (hE : N ≤ 2 ^ E) {B T δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ‖h₀ ω‖ ≤ B) (h2 : ∀ ω, ∀ s ∈ l, ‖(s ω).h‖ ≤ B ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum + β ω ≤ T)
    (hR : evR N P m κ C (l.length + 1) B (q * (1 + q)) (gB P κ C B q) T ≤ R) :
    ∃ za zb : Ω → ℂ, DComputes R μ S ({za} ∪ {zb}) (valK N P m κ C l.length (gB P κ C B q) T δ)
        (valD N m D E l.length (gB P κ C B q) T δ) ∧
      ∀ ω, ‖za ω - auxValF (G' ω) (β ω) (h₀ ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF (G' ω) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · refine ⟨fun _ => 0, fun _ => 0, ?_, fun ω => hΩ.elim ω⟩
    exact ⟨[((fun _ => 0), 0)], by simp [valK], ⟨by
      have := LOp.const (Ω := Ω) (μ := μ) (S := in0 S) 0 0 0
      simpa using this, trivial⟩, fun t ht => .inr ⟨0, by
        rcases ht with ht | ht <;> simp [Set.mem_singleton_iff.mp ht]⟩, by
          intro z hz; exact ⟨by simp [List.mem_singleton.mp hz], fun ω => hΩ.elim ω⟩⟩
  set g := gB P κ C B q with hgdef
  have h1R := K.one_le_R
  have hq := K.one_le
  have hr0 : 0 ≤ q * (1 + q) := by linarith [K.one_le_r]
  have hg : 0 ≤ g := by rw [hgdef]; unfold gB; positivity
  have ht0 : ∀ ω, 0 ≤ (l.map fun s => (s ω).t).sum := fun ω => List.sum_nonneg (by
    intro x hx; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact (s ω).t_nonneg)
  have hT : 0 ≤ T := le_trans (add_nonneg (ht0 ω₀) (hβ0 ω₀)) (h3 ω₀)
  have hcg := cgen_ge (P := P) (m := m) (κ := κ) (C := C) hB hr0
  have hcX : (1 : ℝ) ≤ 1 + 2 ^ m := by
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    linarith
  have c1 : DComputes R μ S {fun _ : Ω => (1 : ℂ)} 1 0 := dcost_gauss gauss.one_mem (by simpa)
  have c2 : ∀ S₁, S ⊆ S₁ → {fun _ : Ω => (1 : ℂ)} ⊆ S₁ → DComputes R μ S₁
      ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ((l.length + 1) * ((κ + 2 * (C * κ)) * 12)) 5 := by
    intro S₁ s1 s2
    refine ((DComputes.list l fun s hs => dcost_coefs hκ hC (K.mono s1) true
      (fun α => s1 ((hl s hs).1 (.inr (.inr (.inr ⟨α, rfl⟩))))) fun ω => (s ω).lam_le).union
        (dcost_coefs hκ hC (K.mono s1) false (fun _ => sub_single.mp s2)
          fun _ _ => by simp)).le (le_of_eq ?_) le_rfl
    ring
  have cv : ∀ S' : Set (Ω → ℂ), DComputes R μ S'
      (vEnt (fun _ => vL m P J) ∪ vEnt fun _ => vR m P J) (2 * N) 0 := fun S' => by
    have e1 := DComputes.range (S := S') (R := R) (μ := μ) fun x =>
      dcost_gauss (vL_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vL m P J) x).trans (norm_vL.trans h1R))
    have e2 := DComputes.range (S := S') (R := R) (μ := μ) fun x =>
      dcost_gauss (vR_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vR m P J) x).trans (norm_vR.trans h1R))
    rw [hN, mul_one] at e1 e2
    exact (e1.union e2).le (by omega) le_rfl
  have hstage : ∀ s ∈ l.map (stageV G' β) ++ [stageV₀ P G' β h₀], ∀ ω,
      0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ 1 := by
    intro s hs ω
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(s' ω).t_nonneg, norm_gen_leB hκ hC K true ω (s' ω).lam_le (h2 ω s' hs').1,
        (norm_opPart_le (Mode P J) _ _ _ _).trans (h2 ω s' hs').2⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨hβ0 ω, norm_gen_leB hκ hC K false ω (fun _ => by simp) (h1 ω), by
        show ‖ext _ _‖ ≤ 1
        rw [prep_op]; exact norm_one_matrix_le⟩
  have happ : ∀ S₂, S ⊆ S₂ → ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ⊆ S₂ →
      ∀ s ∈ l.map (stageV G' β) ++ [stageV₀ P G' β h₀], (fun ω => (s.t ω : ℂ)) ∈ S₂ ∧
        Applies R μ S₂ s.G (kgen N P m κ C) (D + 5) (cgen P m κ C B (q * (1 + q))) ∧
          Applies R μ S₂ s.X (kop N m) (2 + m) (1 + 2 ^ m) := by
    intro S₂ s1 s2 s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      obtain ⟨k1, left, o, k, hk⟩ := hl s' hs'
      refine ⟨s1 (k1 (.inl rfl)), applies_gen hκ hC (K.mono s1) true
        ((show mEnt (fun ω => (s' ω).h) ⊆ S from fun x hx => k1 (.inr (.inl hx))).trans s1)
        (fun ω => (s' ω).lam_le) (fun x hx => s2 (.inl ⟨s', hs', hx⟩)) hB
        (fun ω => (h2 ω s' hs').1) hN hD1 hD2 hD3, ?_⟩
      have e : (stageV G' β s').X = fun ω => opPart P m (Mode P J) left o k (s' ω).A := by
        funext ω
        obtain ⟨e1, e2, e3⟩ := hk ω
        show ext _ (dr _ (s' ω).o (s' ω).fold (eo (s' ω).A (s' ω).left (s' ω).o)) = _
        rw [e1, e2, e3]; rfl
      rw [e]
      exact applies_op left o k
        ((show mEnt (fun ω => (s' ω).A) ⊆ S from fun x hx => k1 (.inr (.inr (.inl hx)))).trans s1)
        (fun ω i j => Quench.entry_le (h2 ω s' hs').2 i j) h1R hN
    · rw [List.mem_singleton.mp hs]
      refine ⟨s1 hβ, applies_gen hκ hC (K.mono s1) false (hh.trans s1) (fun _ _ => by simp)
        (fun x hx => s2 (.inr hx)) hB h1 hN hD1 hD2 hD3, ?_⟩
      have e : (stageV₀ P G' β h₀).X = fun _ => (1 : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) := by
        funext ω; exact prep_op
      rw [e]
      exact (Applies.one.mono subset_rfl (Nat.zero_le _) (Nat.zero_le _)).weaken hcX
  have hv1 : ∀ _ : Ω, ‖vL m P J‖ ≤ 1 := fun _ => norm_vL
  have hw1 : ∀ _ : Ω, ‖vR m P J‖ ≤ 1 := fun _ => norm_vR
  have hsum : ∀ ω, ((l.map (stageV G' β) ++ [stageV₀ P G' β h₀]).map fun s => s.t ω).sum =
      (l.map fun s => (s ω).t).sum + β ω := fun ω => by
    rw [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_singleton]
    rfl
  have hR' : evR N P m κ C 1 B (q * (1 + q)) g T ≤ R := by
    refine le_trans ?_ hR
    unfold evR evC
    have b1 : (1 : ℝ) ≤ N := by
      rw [← hN]; exact_mod_cast Fintype.card_pos (α := AuxIxF m P J)
    have b2 : 1 ≤ 3 * (N * cgen P m κ C B (q * (1 + q))) := by
      have := one_le_mul_of_one_le_of_one_le b1 hcg; linarith
    have b3 := one_le_mul_of_one_le_of_one_le hcX (one_le_pow₀ (n := evn g T) b2)
    have b4 := pow_le_pow_right₀ b3 (show 1 ≤ l.length + 1 by omega)
    gcongr
  unfold evR at hR hR'
  have hne : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆
      (Set.univ : Set (Ω → ℂ)) := Set.subset_univ _
  have ca := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) (J := l.length + 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      (by simp) hg hT hδ hδ1 (fun ω s hs => hstage s hs ω)
      (fun ω => by rw [hsum]; exact h3 ω) (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx))
      hv1 hw1 (happ S₂ s1 s2) (hN.le.trans hE) (by rw [hN]; exact hR) hcg hcX
  have cb := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      [stageV₀ P G' β h₀] (J := 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      rfl hg hT hδ hδ1 (fun ω s hs => hstage s (List.mem_append_right _ hs) ω)
      (fun ω => by
        rw [List.map_cons, List.map_nil, List.sum_singleton]
        exact le_trans (le_add_of_nonneg_left (ht0 ω)) (h3 ω))
      (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx)) hv1 hw1
      (fun s hs => happ S₂ s1 s2 s (List.mem_append_right _ hs)) (hN.le.trans hE)
      (by rw [hN]; exact hR') hcg hcX
  rw [hN] at ca cb
  have hm := evr_mono (N := N) (show 1 ≤ l.length + 1 by omega) g T δ
  set za := evz (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) (fun _ => vL m P J)
    (fun _ => vR m P J) (l.length + 1) g T δ
  set zb := evz [stageV₀ P G' β h₀] (fun _ => vL m P J) (fun _ => vR m P J) 1 g T δ
  have run : ∀ S₂, S ⊆ S₂ → ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ⊆ S₂ →
      vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂ →
        DComputes R μ S₂ ({za} ∪ {zb}) (2 * evK N P m κ C (l.length + 1) g T δ)
          (evD N m D E (l.length + 1) g T δ) := by
    intro S₂ s1 s2 s3
    have cb' : DComputes R μ S₂ {zb} (evK N P m κ C (l.length + 1) g T δ)
        (evD N m D E (l.length + 1) g T δ) := by
      refine (cb S₂ s1 s2 s3).1.le ?_ ?_
      · unfold evK
        gcongr
        omega
      · unfold evD
        gcongr
        omega
    exact (DComputes.union (ca S₂ s1 s2 s3).1 cb').le (by unfold evK; omega) le_rfl
  refine ⟨za, zb, ?_, fun ω => ⟨?_, ?_⟩⟩
  · refine (c1.bind fun S₁ s1 g1 => (c2 S₁ s1 g1).bind fun S₂ s2 g2 =>
      (cv S₂).bind fun S₃ s3 g3 => run S₃ (s1.trans (s2.trans s3)) (g2.trans s3) g3).le
        le_rfl (le_of_eq ?_)
    unfold valD; omega
  · rw [auxValF_evoV]
    exact (ca Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω
  · have := auxValF_evoV G' β h₀ ([] : List (Ω → FStep m P)) ω
    rw [List.map_nil, List.map_nil, List.nil_append] at this
    rw [this]
    exact (cb Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω

end ImpurityComplexity.Folds
