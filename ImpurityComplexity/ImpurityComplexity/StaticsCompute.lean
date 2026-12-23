import ImpurityComplexity.StaticsCost
import ImpurityComplexity.StaticsDiscrete
import ImpurityComplexity.OrbCompute

/-!
# Theorem 5 from the entries of the model

The rotation of Theorem 5 is computed exactly: Gram–Schmidt on pivot Krylov vectors `h^j V_α`
gives orthogonal `w_k` and `n_k = ‖w_k‖²` without square roots (`cost_rotation`). In the Majorana
operators of the unnormalized modes `a(w_k)` the coefficients of `H` are `s_R hTil R` with `hTil R`
rational in the entries (`coef_Ham_rot`), and the recursion for `ad_H` runs on scaled coefficients
(`cost_staticCoefS`). The estimate of Theorem 5 is then a straight-line program in the entries
of the model, the weights and the answers for the unnormalized monomials
(`cost_theorem_five_computed`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Arith Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace

namespace Majorana

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

lemma ord_singleton (i : κ) : ord ({i} : Finset κ) = [i] := by
  have hl : (ord ({i} : Finset κ)).length = 1 := by rw [length_ord, Finset.card_singleton]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  have : a ∈ ord ({i} : Finset κ) := by rw [ha]; exact List.mem_singleton_self a
  rw [mem_ord, Finset.mem_singleton] at this
  rw [ha, this]

lemma mono_singleton (γ : κ → Matrix n n ℂ) (i : κ) : mono γ {i} = γ i := by
  rw [mono, ord_singleton, lprod_cons, lprod_nil, Matrix.mul_one]

variable [Nonempty n] {γ : κ → Matrix n n ℂ} (hγ : IsMajorana γ) (hκ : Even (Fintype.card κ))
include hγ hκ

lemma coef_mono (R S : Finset κ) : coef γ R (mono γ S) = if R = S then 1 else 0 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coef, hγ.trace_mono_mul hκ]
  split_ifs <;> simp [hd]

lemma coef_mul_pair (i j : κ) (R : Finset κ) :
    coef γ R (γ i * γ j) = msgn {i} {j} * if R = symmDiff {j} {i} then 1 else 0 := by
  rw [← mono_singleton γ i, ← mono_singleton γ j, hγ.mono_mul_mono, coef_smul,
    coef_mono hγ hκ]

omit hκ in
lemma msgn_self (i : κ) : msgn ({i} : Finset κ) {i} = 1 := by
  have h := hγ.mono_mul_mono {i} {i}
  rw [mono_singleton, hγ.sq, symmDiff_self, Finset.bot_eq_empty, mono_empty] at h
  have h2 := congrArg (fun X : Matrix n n ℂ => X.trace) h
  simp only [trace_smul, trace_one, smul_eq_mul] at h2
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := mul_right_cancel₀ hd (h2.symm.trans (one_mul _).symm)
  exact this

end Majorana

/-! ## Quadratic terms -/

section Pair

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The factors of `f† = (γ₀ - i γ₁)/2` and `f = (γ₀ + i γ₁)/2`. -/
noncomputable def zl (b : Fin 2) : ℂ := if b = 0 then 1 else -Complex.I
noncomputable def zr (b : Fin 2) : ℂ := if b = 0 then 1 else Complex.I

/-- The coefficient of `γ_R` in `f_μ† f_ν`. -/
noncomputable def pairCoef (μ μ' : ν) (R : Finset (ν × Fin 2)) : ℂ :=
  (1 / 4 : ℂ) * ∑ b : Fin 2, ∑ b' : Fin 2,
    zl b * zr b' * msgn {(μ, b)} {(μ', b')} * if R = symmDiff {(μ', b')} {(μ, b)} then 1 else 0

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {f : ν → Matrix n n ℂ}

/-- **The coefficients of `f_μ† f_ν`.** -/
lemma coef_pair (hf : IsCAR f) (hκ : Even (Fintype.card (ν × Fin 2))) (μ μ' : ν)
    (R : Finset (ν × Fin 2)) : coef (majOf f) R ((f μ)ᴴ * f μ') = pairCoef μ μ' R := by
  have hγ := hf.majorana
  have e : (f μ)ᴴ * f μ' = (1 / 4 : ℂ) • ∑ b : Fin 2, ∑ b' : Fin 2,
      (zl b * zr b') • (majOf f (μ, b) * majOf f (μ', b')) := by
    rw [modeH_eq (f := f) μ, mode_eq (f := f) μ', smul_mul_smul_comm]
    simp only [Fin.sum_univ_two, zl, zr]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, one_mul, one_smul]
    rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
    congr 1
    rw [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← neg_smul,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp only [neg_mul, mul_neg, Complex.I_mul_I, neg_neg, neg_smul]
  rw [e, coef_smul, coef_sum, pairCoef]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coef_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [coef_smul, coef_mul_pair hγ hκ]
  ring

lemma zl_gauss (b : Fin 2) : zl b ∈ gauss := by
  unfold zl; split_ifs
  exacts [gauss.one_mem, gauss.neg_mem I_mem_gauss]

lemma zr_gauss (b : Fin 2) : zr b ∈ gauss := by
  unfold zr; split_ifs
  exacts [gauss.one_mem, I_mem_gauss]

lemma pairCoef_gauss (μ μ' : ν) (R : Finset (ν × Fin 2)) : pairCoef μ μ' R ∈ gauss := by
  refine gauss.mul_mem ⟨1 / 4, 0, by push_cast; ring⟩ (gauss.sum_mem fun b _ =>
    gauss.sum_mem fun b' _ => gauss.mul_mem (gauss.mul_mem (gauss.mul_mem (zl_gauss b)
      (zr_gauss b')) (IsSign.mem_gauss (msgn_sign _ _))) ?_)
  split_ifs
  exacts [gauss.one_mem, gauss.zero_mem]

lemma pairCoef_ne {μ μ' : ν} {R : Finset (ν × Fin 2)} (h : pairCoef μ μ' R ≠ 0) :
    ∃ b b' : Fin 2, R = symmDiff {(μ', b')} {(μ, b)} := by
  by_contra hc
  push Not at hc
  apply h
  rw [pairCoef]
  simp [hc]

lemma symmDiff_pair {x y : ν × Fin 2} (h : symmDiff ({y} : Finset _) {x} ≠ ∅) :
    x ≠ y ∧ symmDiff ({y} : Finset _) {x} = {x, y} := by
  have hxy : x ≠ y := by
    rintro rfl; exact h (by simp)
  refine ⟨hxy, ?_⟩
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> tauto
  · rintro (rfl | rfl)
    · exact Or.inr ⟨rfl, hxy⟩
    · exact Or.inl ⟨rfl, hxy.symm⟩

/-- **Support of `pairCoef`.** For `R ≠ ∅` with `pairCoef μ ν R ≠ 0`, `R` consists of one Majorana
    operator of `μ` and one of `ν`, so the product of scales over `R` is `c μ c ν`. -/
lemma pairCoef_prod {μ μ' : ν} {R : Finset (ν × Fin 2)} (h : pairCoef μ μ' R ≠ 0) (hR : R ≠ ∅)
    (c : ν → ℂ) : ∏ i ∈ R, c i.1 = c μ * c μ' ∧ ∃ b b', (μ, b) ∈ R ∧ (μ', b') ∈ R := by
  obtain ⟨b, b', rfl⟩ := pairCoef_ne h
  obtain ⟨hxy, e⟩ := symmDiff_pair hR
  rw [e, Finset.prod_pair hxy]
  exact ⟨rfl, b, b', by simp, by simp⟩

lemma empty_eq_symmDiff {x y : ν × Fin 2} : (∅ = symmDiff ({y} : Finset _) {x}) ↔ y = x := by
  rw [eq_comm, ← Finset.bot_eq_empty, symmDiff_eq_bot, Finset.singleton_inj]

lemma pairCoef_empty_ne {μ μ' : ν} (h : μ ≠ μ') : pairCoef μ μ' ∅ = 0 := by
  rw [pairCoef]
  simp only [empty_eq_symmDiff, Prod.mk.injEq, Ne.symm h, false_and, ite_false, mul_zero,
    Finset.sum_const_zero]

lemma pairCoef_empty_self {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {γ : ν × Fin 2 → Matrix n n ℂ} (hγ : IsMajorana γ) (μ : ν) : pairCoef μ μ ∅ = 1 / 2 := by
  rw [pairCoef]
  simp only [empty_eq_symmDiff, Prod.mk.injEq, true_and, Fin.sum_univ_two, zl, zr, msgn_self hγ]
  simp
  norm_num

/-- A term `a γ_R` of `f_μ† f_ν` with `R ≠ ∅`, written with the scales `c`. -/
lemma pairCoef_scale {μ μ' : ν} {R : Finset (ν × Fin 2)} (hR : R ≠ ∅) (c : ν → ℂ)
    (hc : c μ * c μ' ≠ 0) (a : ℂ) :
    a * pairCoef μ μ' R = (∏ i ∈ R, c i.1) * (a / (c μ * c μ')) * pairCoef μ μ' R := by
  by_cases h : pairCoef μ μ' R = 0
  · rw [h]; ring
  · rw [(pairCoef_prod h hR c).1, mul_div_cancel₀ _ hc]

end Pair

/-! ## Scaled coefficient vectors -/

section ScaledCost

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The product of the scales `c i` over `S`. -/
noncomputable def sprod (c : κ → ℂ) (S : Finset κ) : ℂ := ∏ i ∈ S, c i

lemma sprod_symmDiff (c : κ → ℂ) (S S' : Finset κ) :
    sprod c (symmDiff S S') * sprod c S = sprod c S' * ∏ i ∈ S \ S', c i ^ 2 := by
  have h1 : sprod c (symmDiff S S') = (∏ i ∈ S \ S', c i) * ∏ i ∈ S' \ S, c i := by
    rw [sprod, symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have h2 : sprod c S = (∏ i ∈ S \ S', c i) * ∏ i ∈ S ∩ S', c i := by
    rw [sprod, ← Finset.prod_sdiff (Finset.inter_subset_left : S ∩ S' ⊆ S),
      Finset.sdiff_inter_self_left]
  have h3 : sprod c S' = (∏ i ∈ S' \ S, c i) * ∏ i ∈ S ∩ S', c i := by
    rw [sprod, ← Finset.prod_sdiff (Finset.inter_subset_right : S ∩ S' ⊆ S'),
      Finset.sdiff_inter_self_right]
  rw [h1, h2, h3, Finset.prod_pow]
  ring

/-- The matrix of `ad_H` on scaled coefficient vectors, from the scaled coefficients `h` of `H`
    and the squares `q` of the scales. -/
noncomputable def adMatS (T : Finset κ) (h : Finset κ → ℂ) (q : κ → ℂ) :
    Matrix T.powerset T.powerset ℂ :=
  fun S' S => (rsgn S.1 S'.1 - lsgn' S.1 S'.1) * h (symmDiff S.1 S'.1) * ∏ i ∈ S.1 \ S'.1, q i

/-- The matrix of the right multiplication by `B` on scaled coefficient vectors. -/
noncomputable def mulMatS (T : Finset κ) (b : Finset κ → ℂ) (q : κ → ℂ) :
    Matrix T.powerset T.powerset ℂ :=
  fun S' S => lsgn' S.1 S'.1 * b (symmDiff S.1 S'.1) * ∏ i ∈ S.1 \ S'.1, q i

/-- The coefficients of `X` on the monomials of `T`, divided by the scales. -/
noncomputable def cvecS (γ : κ → Matrix n n ℂ) (T : Finset κ) (c : κ → ℂ) (X : Matrix n n ℂ) :
    T.powerset → ℂ :=
  fun S => coef γ S.1 X / sprod c S.1

variable [Nonempty n] {γ : κ → Matrix n n ℂ} (hγ : IsMajorana γ) (hκ : Even (Fintype.card κ))
  {c : κ → ℂ} (hc : ∀ i, c i ≠ 0)
include hγ hκ hc

lemma scaled_entry {T : Finset κ} (s₀ : ℂ) {S S' : T.powerset} {x y : ℂ} (h : Finset κ → ℂ)
    (hh : x = sprod c (symmDiff S.1 S'.1) * h (symmDiff S.1 S'.1)) :
    s₀ * x * y / sprod c S'.1 =
      s₀ * h (symmDiff S.1 S'.1) * (∏ i ∈ S.1 \ S'.1, c i ^ 2) * (y / sprod c S.1) := by
  have hs : ∀ S : Finset κ, sprod c S ≠ 0 := fun S => Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have key := sprod_symmDiff c S.1 S'.1
  rw [hh]
  field_simp [hs]
  linear_combination (s₀ * h (symmDiff S.1 S'.1) * y) * key

/-- **The commutator on scaled coefficient vectors.** -/
lemma cvecS_adj {T : Finset κ} {X : Matrix n n ℂ} (hX : X ∈ monoSpan γ T) (H : Matrix n n ℂ)
    (h : Finset κ → ℂ) (hh : ∀ R ∈ T.powerset, coef γ R H = sprod c R * h R) :
    cvecS γ T c (ImpurityModel.adj H X) = adMatS T h (fun i => c i ^ 2) *ᵥ cvecS γ T c X := by
  funext S'
  have e := congrFun (cvec_adj hγ hκ hX H) S'
  simp only [cvecS, cvec] at e ⊢
  rw [e, mulVec, dotProduct, mulVec, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact scaled_entry hγ hκ hc _ h (hh _ (symmDiff_mem_powerset T S.2 S'.2))

/-- **The right multiplication on scaled coefficient vectors.** -/
lemma cvecS_mul {T : Finset κ} {X : Matrix n n ℂ} (hX : X ∈ monoSpan γ T) (B : Matrix n n ℂ)
    (b : Finset κ → ℂ) (hb : ∀ R ∈ T.powerset, coef γ R B = sprod c R * b R) :
    cvecS γ T c (X * B) = mulMatS T b (fun i => c i ^ 2) *ᵥ cvecS γ T c X := by
  funext S'
  have e := congrFun (cvec_mul hγ hκ hX B) S'
  simp only [cvecS, cvec] at e ⊢
  rw [e, mulVec, dotProduct, mulVec, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact scaled_entry hγ hκ hc _ b (hb _ (symmDiff_mem_powerset T S.2 S'.2))

end ScaledCost

section Program

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {Ω : Type*} {S₀ : Set (Ω → ℂ)}

/-- A product of computed numbers. -/
lemma cost_prod {α : Type*} (s : Finset α) {f : α → Ω → ℂ} {k : ℕ}
    (h : ∀ a ∈ s, Computes S₀ {f a} k) :
    Computes S₀ {fun ω => ∏ a ∈ s, f a ω} (s.card * (k + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cost_rat (S := S₀) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self a s)).bind (k' := s.card * (k + 1) + 1 + 1)
      fun S' h1 h2 => ?_).le (by rw [Nat.succ_mul]; omega)
    exact ((ih fun b hb => h b (Finset.mem_insert_of_mem hb)).mono h1 subset_rfl le_rfl).bind
      fun S'' h3 h4 => cost_mul (h3 (sub_single.mp h2)) (sub_single.mp h4)

variable (H A B : Ω → Matrix n n ℂ) (γ : Ω → κ → Matrix n n ℂ) (T : Finset κ) (c : Ω → κ → ℂ)
  (h a b : Finset κ → Ω → ℂ) (q : κ → Ω → ℂ)

/-- The inputs: the scaled coefficients of `H`, `A`, `B` on `T` and the squares of the scales. -/
def statInS : Set (Ω → ℂ) :=
  {z | ∃ R ∈ T.powerset, z = h R ∨ z = a R ∨ z = b R} ∪ {z | ∃ i ∈ T, z = q i}

/-- **Operation count for the scaled static coefficients.** If `s_R h_R`, `s_R a_R`, `s_R b_R`
    are the coefficients of `H`, `A`, `B` on `T`, with `s_R = ∏_{i ∈ R} c_i`, and `q_i = c_i²`,
    then all `staticCoef k S / s_S`, `k ≤ N`, `S ⊆ T`, are computed from the `h`, `a`, `b`, `q` in
    at most `(8 N + 2 |T| + 13) 4^|T|` operations. -/
theorem cost_staticCoefS [Nonempty n] (hγ : ∀ ω, IsMajorana (γ ω)) (hκ : Even (Fintype.card κ))
    (hc : ∀ ω i, c ω i ≠ 0) (hq : ∀ i ∈ T, ∀ ω, q i ω = c ω i ^ 2)
    (hh : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (H ω) = sprod (c ω) R * h R ω)
    (ha : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (A ω) = sprod (c ω) R * a R ω)
    (hb : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (B ω) = sprod (c ω) R * b R ω)
    (N : ℕ) (hT : ∀ ω, ∀ j ≤ N, (ImpurityModel.adj (H ω) ^ j) (A ω) ∈ monoSpan (γ ω) T) :
    Computes (statInS T h a b q) {z | ∃ k ≤ N, ∃ S ∈ T.powerset,
      z = fun ω => staticCoef (H ω) (A ω) (B ω) (γ ω) k S / sprod (c ω) S}
      ((8 * N + 2 * T.card + 13) * 4 ^ T.card) := by
  set P := Fintype.card T.powerset with hP
  have hP2 : P = 2 ^ T.card := card_powerset_type T
  clear_value P
  let cc : ℕ → Ω → T.powerset → ℂ := fun j ω =>
    cvecS (γ ω) T (c ω) ((ImpurityModel.adj (H ω) ^ j) (A ω))
  let Dm : Ω → Matrix T.powerset T.powerset ℂ := fun ω =>
    adMatS T (fun R => h R ω) (fun i => c ω i ^ 2)
  let Bm : Ω → Matrix T.powerset T.powerset ℂ := fun ω =>
    mulMatS T (fun R => b R ω) (fun i => c ω i ^ 2)
  have hq' : ∀ (S S' : Finset κ), S ⊆ T → ∀ ω,
      ∏ i ∈ S \ S', c ω i ^ 2 = ∏ i ∈ S \ S', q i ω := fun S S' hS ω =>
    Finset.prod_congr rfl fun i hi => (hq i (hS (Finset.sdiff_subset hi)) ω).symm
  have hprod : ∀ (S S' : Finset κ), S ⊆ T →
      Computes (statInS T h a b q) {fun ω => ∏ i ∈ S \ S', q i ω} (T.card + 1) := by
    intro S S' hS
    have := cost_prod (S₀ := statInS T h a b q) (k := 0) (S \ S') (f := q) fun i hi =>
      .of_subset (sub_single.mpr (Or.inr ⟨i, hS (Finset.sdiff_subset hi), rfl⟩)) 0
    refine this.le ?_
    have : (S \ S').card ≤ T.card := (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_le_card hS)
    omega
  have m1 : Computes (statInS T h a b q) (mEnt Dm) (P * P * (T.card + 4)) := by
    have := Computes.range (S := statInS T h a b q) (k := T.card + 4)
      (f := fun (p : T.powerset × T.powerset) ω => Dm ω p.1 p.2) fun p => by
        have e : (fun ω => Dm ω p.1 p.2) = fun ω =>
            (fun _ => rsgn p.2.1 p.1.1 - lsgn' p.2.1 p.1.1) ω *
              h (symmDiff p.2.1 p.1.1) ω * ∏ i ∈ p.2.1 \ p.1.1, q i ω := by
          funext ω
          simp only [Dm, adMatS]
          rw [hq' _ _ (Finset.mem_powerset.mp p.2.2) ω]
        rw [e]
        have h1 := (cost_gauss (S := statInS T h a b q)
          (gauss.sub_mem (IsSign.mem_gauss (rsgn_sign p.2.1 p.1.1))
          (IsSign.mem_gauss (lsgn'_sign p.2.1 p.1.1)))).mul (Computes.of_subset (sub_single.mpr
          (Or.inl ⟨_, symmDiff_mem_powerset T p.2.2 p.1.2, Or.inl rfl⟩)) 0)
        exact (h1.mul (hprod _ _ (Finset.mem_powerset.mp p.2.2))).le (by omega)
    rwa [Fintype.card_prod, ← hP] at this
  have m2 : Computes (statInS T h a b q) (mEnt Bm) (P * P * (T.card + 4)) := by
    have := Computes.range (S := statInS T h a b q) (k := T.card + 4)
      (f := fun (p : T.powerset × T.powerset) ω => Bm ω p.1 p.2) fun p => by
        have e : (fun ω => Bm ω p.1 p.2) = fun ω => (fun _ => lsgn' p.2.1 p.1.1) ω *
            b (symmDiff p.2.1 p.1.1) ω * ∏ i ∈ p.2.1 \ p.1.1, q i ω := by
          funext ω
          simp only [Bm, mulMatS]
          rw [hq' _ _ (Finset.mem_powerset.mp p.2.2) ω]
        rw [e]
        have h1 := (cost_gauss (S := statInS T h a b q)
          (IsSign.mem_gauss (lsgn'_sign p.2.1 p.1.1))).mul (Computes.of_subset (sub_single.mpr
          (Or.inl ⟨_, symmDiff_mem_powerset T p.2.2 p.1.2, Or.inr (Or.inr rfl)⟩)) 0)
        exact (h1.mul (hprod _ _ (Finset.mem_powerset.mp p.2.2))).le (by omega)
    rwa [Fintype.card_prod, ← hP] at this
  have hrec : ∀ j < N, ∀ ω, cc (j + 1) ω = Dm ω *ᵥ cc j ω := by
    intro j hj ω
    have e := cvecS_adj (hγ ω) hκ (hc ω) (hT ω j hj.le) (H ω) (fun R => h R ω)
      (fun R hR => hh ω R hR)
    rw [← e]
    show cvecS _ _ _ _ = cvecS _ _ _ _
    rw [pow_succ', mul_apply_eq_comp]
  have hout : ∀ k ≤ N, ∀ (S : T.powerset) ω,
      staticCoef (H ω) (A ω) (B ω) (γ ω) k S.1 / sprod (c ω) S.1 =
        (((k.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (Bm ω *ᵥ cc k ω) S := by
    intro k hk S ω
    have e := congrFun (cvecS_mul (hγ ω) hκ (hc ω) (hT ω k hk) (B ω) (fun R => b R ω)
      (fun R hR => hb ω R hR)) S
    simp only [cvecS] at e
    rw [← e, staticCoef, smul_mul_assoc, coef_smul, mul_div_assoc]
    push_cast; rfl
  have hc0 : ∀ ω (S : T.powerset), cc 0 ω S = a S.1 ω := by
    intro ω S
    simp only [cc, cvecS, pow_zero, one_apply_eq_self]
    have hs : sprod (c ω) S.1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc ω i
    rw [ha ω S.1 S.2, mul_div_cancel_left₀ _ hs]
  clear_value cc Dm Bm
  let Acc : ℕ → Set (Ω → ℂ) := fun j => {z | ∃ i ≤ j, z ∈ vEnt (cc i)}
  refine ((m1.union m2).bind (k' := N * (P * (2 * P + 1)) + (N + 1) * P * (2 * P + 3))
    fun S₁ h1 h2 => ?_).le ?_
  · have hD : mEnt Dm ⊆ S₁ := fun z hz => h2 (Or.inl hz)
    have hBm : mEnt Bm ⊆ S₁ := fun z hz => h2 (Or.inr hz)
    have loop : Computes S₁ (Acc N) (N * (P * (2 * P + 1))) := by
      refine Computes.loop (T := Acc) N ?_ fun j hj S' hS' hAcc => ?_
      · rintro z ⟨i, hi, ⟨S, rfl⟩⟩
        obtain rfl : i = 0 := by omega
        exact h1 (Or.inl ⟨S.1, S.2, Or.inr (Or.inl (by funext ω; exact hc0 ω S))⟩)
      · have hw : vEnt (cc j) ⊆ S' := fun z hz => hAcc ⟨j, le_rfl, hz⟩
        have hmv := cost_mulVec (hD.trans hS') hw
        rw [← hP] at hmv
        refine ((Computes.of_subset hAcc 0).union hmv).mono subset_rfl ?_ (zero_add _).le
        rintro z ⟨i, hi, hz⟩
        rcases Nat.lt_or_ge i (j + 1) with h | h
        · exact Or.inl ⟨i, by omega, hz⟩
        · obtain rfl : i = j + 1 := by omega
          right
          obtain ⟨S, rfl⟩ := hz
          refine ⟨S, ?_⟩
          funext ω
          show (Dm ω *ᵥ cc j ω) S = cc (j + 1) ω S
          rw [hrec j hj ω]
    refine loop.bind fun S₂ h12 hAcc => ?_
    have := Computes.range (S := S₂) (k := 2 * P + 3)
      (f := fun (p : Fin (N + 1) × T.powerset) ω =>
        (((p.1.1.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (Bm ω *ᵥ cc p.1.1 ω) p.2) fun p => by
        have hv : vEnt (fun ω (S : T.powerset) => Bm ω p.2 S) ⊆ S₂ := by
          rintro _ ⟨S, rfl⟩; exact h12 (hBm ⟨(p.2, S), rfl⟩)
        have hw : vEnt (cc p.1.1) ⊆ S₂ := fun z hz => hAcc ⟨p.1.1, by omega, hz⟩
        have h3 : Computes S₂ {fun ω => (((p.1.1.factorial : ℚ)⁻¹ : ℚ) : ℂ) *
            ((fun S => Bm ω p.2 S) ⬝ᵥ cc p.1.1 ω)} (1 + ((2 * Fintype.card T.powerset + 1) + 1)) :=
          (cost_rat (S := S₂) ((p.1.1.factorial : ℚ)⁻¹)).mul (cost_dot hv hw)
        rw [← hP] at h3
        exact h3.le (show 1 + (2 * P + 1 + 1) ≤ 2 * P + 3 by omega)
    refine this.mono subset_rfl ?_ (by rw [Fintype.card_prod, Fintype.card_fin, ← hP])
    rintro z ⟨k, hk, S, hS, rfl⟩
    refine ⟨(⟨k, by omega⟩, ⟨S, hS⟩), ?_⟩
    funext ω
    exact (hout k hk ⟨S, hS⟩ ω).symm
  · have h4 : P * P = 4 ^ T.card := by rw [hP2, ← mul_pow]; norm_num
    have hP1 : 1 ≤ P := by rw [hP2]; exact Nat.one_le_two_pow
    rw [← h4]
    have hPP : P ≤ P * P := Nat.le_mul_self P
    have hNP : N * P ≤ N * (P * P) := Nat.mul_le_mul_left N hPP
    nlinarith [hPP, hNP]

end Program

namespace DiscreteModel

variable {m L : ℕ} (D : DiscreteModel m L)
  (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- The Majorana operators of the impurity. -/
def impSet (m L : ℕ) : Finset ((Fin m ⊕ Fin L) × Fin 2) :=
  Finset.univ.map Function.Embedding.inl ×ˢ Finset.univ

lemma even_card : Even (Fintype.card ((Fin m ⊕ Fin L) × Fin 2)) := by simp

/-- `imp` as a linear map. -/
noncomputable def impL (m L : ℕ) : IOp m →ₗ[ℂ] Op m L where
  toFun := imp
  map_add' X Y := by rw [imp, imp, imp, add_kronecker]
  map_smul' c X := by rw [imp, imp, smul_kronecker]; rfl

lemma imp_mem_adjoin (X : IOp m) :
    (imp X : Op m L) ∈ Algebra.adjoin ℂ (D.majU u '' (impSet m L : Set _)) := by
  set B := Algebra.adjoin ℂ (D.majU u '' (impSet m L : Set ((Fin m ⊕ Fin L) × Fin 2)))
  have hl : ∀ l : List (Fin m × Fin 2), (imp (lprod (majImp m) l) : Op m L) ∈ B := by
    intro l
    induction l with
    | nil => simp only [lprod_nil, imp, one_kronecker_one]; exact B.one_mem
    | cons a l ih =>
      rw [lprod_cons, imp_mul]
      refine B.mul_mem ?_ ih
      rw [D.imp_majImp u]
      exact Algebra.subset_adjoin ⟨_, by simp [impSet], rfl⟩
  have hX : X ∈ monoSpan (majImp m) Finset.univ := by rw [monoSpan_majImp]; trivial
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨S, -, rfl⟩ := hx; exact hl _
  | zero => simp only [imp, zero_kronecker]; exact B.zero_mem
  | add x y _ _ hx hy => rw [imp, add_kronecker]; exact B.add_mem hx hy
  | smul a x _ hx => rw [imp, smul_kronecker]; exact B.smul_mem hx a

lemma coef_mono_eq (R S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    coef (D.majU u) R (mono (D.majU u) S) = if R = S then 1 else 0 :=
  coef_mono (D.majU_majorana u) even_card R S

/-- **Impurity operators have no coefficients outside the impurity.** -/
lemma coef_imp_eq_zero (X : IOp m) {R : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hR : ¬ R ⊆ impSet m L) : coef (D.majU u) R (imp X) = 0 := by
  have h := (D.majU_majorana u).expansion even_card
    ((D.majU_majorana u).adjoin_le_monoSpan _ (D.imp_mem_adjoin u X))
  rw [h, coef_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hne : R ≠ S := fun h => hR (h ▸ Finset.mem_powerset.mp hS)
  rw [coef_smul, D.coef_mono_eq u, ite_eq_right hne, mul_zero]

lemma gauss_div_nat {z : ℂ} (h : z ∈ gauss) (k : ℕ) : z / k ∈ gauss := by
  rw [div_eq_mul_inv]
  exact gauss.mul_mem h ⟨(k : ℚ)⁻¹, 0, by push_cast; ring⟩

lemma gmat_mul {a b c : Type*} [Fintype b] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} (hX : GMat X)
    (hY : GMat Y) : GMat (X * Y) := fun i j =>
  gauss.sum_mem fun k _ => gauss.mul_mem (hX i k) (hY k j)

lemma gmat_conjTranspose {a b : Type*} {X : Matrix a b ℂ} (hX : GMat X) : GMat Xᴴ := fun i j =>
  star_mem_gauss (hX j i)

lemma gmat_imp {X : IOp m} (hX : GMat X) : GMat (imp X : Op m L) := by
  intro i j
  rw [DiscreteModel.imp, kronecker_apply]
  refine gauss.mul_mem (hX _ _) ?_
  rw [Matrix.one_apply]; split_ifs
  exacts [gauss.one_mem, gauss.zero_mem]

lemma gmat_jw (α : Fin m) : GMat (jw α) := by
  intro S T
  unfold jw sgn; split_ifs
  · exact gauss.pow_mem (gauss.neg_mem gauss.one_mem) _
  · exact gauss.zero_mem

lemma gmat_majImp (i : Fin m × Fin 2) : GMat (majImp m i) := by
  intro S T
  simp only [majImp, majOf]
  split_ifs
  · rw [Matrix.add_apply]
    exact gauss.add_mem (gmat_jw _ _ _) (gmat_conjTranspose (gmat_jw _) _ _)
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact gauss.mul_mem I_mem_gauss
      (gauss.sub_mem (gmat_conjTranspose (gmat_jw _) _ _) (gmat_jw _ _ _))

lemma lprod_imp : ∀ l : List ((Fin m ⊕ Fin L) × Fin 2), (∀ i ∈ l, i ∈ impSet m L) →
    ∃ Y : IOp m, GMat Y ∧ lprod (D.majU u) l = imp Y
  | [], _ => ⟨1, fun i j => by
      rw [Matrix.one_apply]; split_ifs
      exacts [gauss.one_mem, gauss.zero_mem], by rw [lprod_nil, imp, one_kronecker_one]⟩
  | i :: l, h => by
    obtain ⟨Y, hY, e⟩ := lprod_imp l fun j hj => h j (List.mem_cons_of_mem i hj)
    have hi := h i List.mem_cons_self
    simp only [impSet, Finset.mem_product, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, and_true] at hi
    obtain ⟨α, hα⟩ := hi
    obtain ⟨μ, b⟩ := i
    simp only at hα
    subst hα
    refine ⟨majImp m (α, b) * Y, gmat_mul (gmat_majImp _) hY, ?_⟩
    rw [lprod_cons, e, imp_mul, D.imp_majImp u]

/-- **The coefficients of an impurity operator** are combinations of its entries with
    coefficients in `ℚ + iℚ`. -/
lemma coef_imp_gauss (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (a b : Finset (Fin m)) :
    coef (D.majU u) R (imp (Matrix.single a b 1)) ∈ gauss := by
  by_cases hR : R ⊆ impSet m L
  · obtain ⟨Y, hY, e⟩ := D.lprod_imp u (ord R) fun i hi => hR (mem_ord.mp hi)
    rw [coef, mono, e]
    refine gauss_div_nat (gauss.sum_mem fun i _ => ?_) _
    refine gmat_mul (gmat_conjTranspose (gmat_imp hY)) (gmat_imp fun x y => ?_) i i
    rw [Matrix.single_apply]; split_ifs
    exacts [gauss.one_mem, gauss.zero_mem]
  · rw [D.coef_imp_eq_zero u _ hR]; exact gauss.zero_mem

lemma coef_imp_sum (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (X : IOp m) :
    coef (D.majU u) R (imp X) =
      ∑ a, ∑ b, X a b * coef (D.majU u) R (imp (Matrix.single a b 1)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  have e : (imp (∑ a, ∑ b, Matrix.single a b (X a b)) : Op m L) =
      ∑ a, ∑ b, X a b • imp (Matrix.single a b 1) := by
    change impL m L _ = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show Matrix.single a b (X a b) = X a b • Matrix.single a b 1 by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]; rfl
  rw [e, coef_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coef_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coef_smul]

/-! ## The Hamiltonian in the rotated modes -/

lemma B_expand (α : Fin m) : D.B α = ∑ j, ⟪u j, D.hybV α⟫_ℂ • D.ann (u j) := by
  rw [← D.ann_hybV]
  conv_lhs => rw [← u.sum_repr' (D.hybV α)]
  rw [map_sum]
  simp only [map_smul]

lemma c_expand (p : Fin L) : D.c p = ∑ j, conj (u j p) • D.ann (u j) := by
  have e : D.c p = D.ann (EuclideanSpace.single p 1) := by
    rw [ann_apply]; simp [PiLp.single_apply]
  rw [e]
  conv_lhs => rw [← u.sum_repr' (EuclideanSpace.single p 1)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, EuclideanSpace.inner_single_right, one_mul]

lemma Hhyb_expand : D.Hhyb = ∑ α, ∑ j,
    (⟪u j, D.hybV α⟫_ℂ • ((D.modes u (.inl α))ᴴ * D.modes u (.inr j)) +
      conj ⟪u j, D.hybV α⟫_ℂ • ((D.modes u (.inr j))ᴴ * D.modes u (.inl α))) := by
  rw [Hhyb]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_add_distrib, B_expand D u α, Matrix.mul_sum, conjTranspose_sum, Matrix.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]; rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, smul_mul_assoc]; rfl

lemma Hbath_expand : D.Hbath = ∑ j, ∑ l,
    ⟪u l, D.hOne (u j)⟫_ℂ • ((D.modes u (.inr j))ᴴ * D.modes u (.inr l)) := by
  have hc : ∀ p, (D.c p)ᴴ * D.c p = ∑ j, ∑ l, (u j p * conj (u l p)) •
      ((D.modes u (.inr j))ᴴ * D.modes u (.inr l)) := by
    intro p
    rw [c_expand D u p, conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_conj]; rfl
  rw [Hbath]
  simp_rw [hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hOne_apply, Pi.star_apply, Complex.star_def]
  ring

/-- **The coefficients of the Hamiltonian** in the Majorana operators of the rotated modes. -/
theorem coef_Ham (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    coef (D.majU u) R D.Ham = coef (D.majU u) R (imp D.Himp) +
      ∑ α, ∑ j, (⟪u j, D.hybV α⟫_ℂ * pairCoef (.inl α) (.inr j) R +
        conj ⟪u j, D.hybV α⟫_ℂ * pairCoef (.inr j) (.inl α) R) +
      ∑ j, ∑ l, ⟪u l, D.hOne (u j)⟫_ℂ * pairCoef (.inr j) (.inr l) R := by
  have hp : ∀ μ μ' R, coef (D.majU u) R ((D.modes u μ)ᴴ * D.modes u μ') = pairCoef μ μ' R :=
    fun μ μ' R => coef_pair (D.modes_car u) even_card μ μ' R
  rw [Ham, coef_add, coef_add, Hhyb_expand D u, Hbath_expand D u]
  congr 1
  · congr 1
    rw [coef_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [coef_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coef_add, coef_smul, coef_smul, hp, hp]
  · rw [coef_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coef_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coef_smul, hp]

/-! ## The impurity coefficients -/

/-- The impurity Majorana operators on the full space, and `0` for the bath. -/
noncomputable def gImp (m L : ℕ) : (Fin m ⊕ Fin L) × Fin 2 → Op m L
  | (.inl α, b) => imp (majImp m (α, b))
  | (.inr _, _) => 0

/-- The coefficient of `γ_R` in an impurity operator; it does not depend on the bath. -/
noncomputable def impCoef (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (X : IOp m) : ℂ :=
  if R ⊆ impSet m L then coef (gImp m L) R (imp X) else 0

lemma mono_gImp {R : Finset ((Fin m ⊕ Fin L) × Fin 2)} (hR : R ⊆ impSet m L) :
    mono (D.majU u) R = mono (gImp m L) R := by
  rw [mono, mono, lprod, lprod]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := hR (mem_ord.mp hi)
  simp only [impSet, Finset.mem_product, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.inl_apply, and_true] at hi'
  obtain ⟨α, hα⟩ := hi'
  obtain ⟨μ, b⟩ := i
  simp only at hα
  subst hα
  rw [← D.imp_majImp u (α, b)]; rfl

lemma coef_imp (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (X : IOp m) :
    coef (D.majU u) R (imp X) = impCoef R X := by
  rw [impCoef]
  split_ifs with hR
  · rw [coef, coef, D.mono_gImp u hR]
  · exact D.coef_imp_eq_zero u X hR

omit D u in
lemma impCoef_sum (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (X : IOp m) :
    impCoef R X = ∑ a, ∑ b, X a b * impCoef R (Matrix.single a b (1 : ℂ)) := by
  set D₀ : DiscreteModel m L := ⟨0, 0, 0⟩
  have h := D₀.coef_imp_sum (EuclideanSpace.basisFun (Fin L) ℂ) R X
  simp only [D₀.coef_imp] at h
  exact h

omit D u in
lemma impCoef_gauss (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (a b : Finset (Fin m)) :
    impCoef R (Matrix.single a b (1 : ℂ)) ∈ gauss := by
  set D₀ : DiscreteModel m L := ⟨0, 0, 0⟩
  rw [← D₀.coef_imp (EuclideanSpace.basisFun (Fin L) ℂ)]
  exact D₀.coef_imp_gauss _ R a b

/-! ## The rotation from pivots -/

section Rot

variable {N M : ℕ}

/-- The Krylov vectors `h^j V_α`, `j < N`. -/
noncomputable def kvec (q : Fin m × Fin N) : EuclideanSpace ℂ (Fin L) :=
  (D.hOne ^ (q.2 : ℕ)) (D.hybV q.1)

lemma hOne_pow_apply (j : ℕ) (x : EuclideanSpace ℂ (Fin L)) (p : Fin L) :
    (D.hOne ^ j) x p = (D.ε p : ℂ) ^ j * x p := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, hOne_apply, ih]; ring

lemma kvec_apply (q : Fin m × Fin N) (p : Fin L) :
    D.kvec q p = (D.ε p : ℂ) ^ (q.2 : ℕ) * D.V q.1 p := by
  rw [kvec, hOne_pow_apply]; rfl

lemma krylov_eq (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) :
    (D.toModel hev).krylov N = Submodule.span ℂ (Set.range (D.kvec (N := N))) := rfl

/-- **Pivots**: linearly independent Krylov vectors whose span contains all Krylov vectors. -/
structure Pivots (P : Fin M → Fin m × Fin N) : Prop where
  indep : LinearIndependent ℂ (D.kvec ∘ P)
  span : ∀ q : Fin m × Fin N, D.kvec q ∈ Submodule.span ℂ (Set.range (D.kvec ∘ P))

omit u in
/-- Pivots exist. -/
lemma exists_pivots (N : ℕ) : ∃ (M : ℕ) (P : Fin M → Fin m × Fin N), D.Pivots P := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ (D.kvec (N := N))
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, a ∘ e.symm, ⟨hli.comp _ e.symm.injective, fun q => ?_⟩⟩
  rw [show D.kvec ∘ (a ∘ e.symm) = (D.kvec ∘ a) ∘ e.symm from rfl,
    e.symm.surjective.range_comp, hsp]
  exact Submodule.subset_span ⟨q, rfl⟩

/-- The orthogonal vectors `w_k`: Gram–Schmidt of the pivots. -/
noncomputable def gsv (P : Fin M → Fin m × Fin N) : Fin M → EuclideanSpace ℂ (Fin L) :=
  InnerProductSpace.gramSchmidt ℂ (D.kvec ∘ P)

/-- **The rotation computed from the pivots**: an orthonormal basis whose vectors at the
    positions `ι` are the normalized Gram–Schmidt vectors `w_k / ‖w_k‖`. -/
noncomputable def rot (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
    (hP : LinearIndependent ℂ (D.kvec ∘ P)) :
    OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)) :=
  (exists_unitary_extension ι (InnerProductSpace.gramSchmidtNormed_orthonormal hP)).choose

variable {P : Fin M → Fin m × Fin N} {ι : Fin M ↪ Fin L}

lemma rot_apply (hP : LinearIndependent ℂ (D.kvec ∘ P)) (k : Fin M) :
    D.rot P ι hP (ι k) = ((‖D.gsv P k‖ : ℂ))⁻¹ • D.gsv P k :=
  (exists_unitary_extension ι (InnerProductSpace.gramSchmidtNormed_orthonormal hP)).choose_spec.1 k

lemma gsv_ne (hP : LinearIndependent ℂ (D.kvec ∘ P)) (k : Fin M) : D.gsv P k ≠ 0 :=
  InnerProductSpace.gramSchmidt_ne_zero k hP

lemma span_rot (hP : LinearIndependent ℂ (D.kvec ∘ P)) :
    Submodule.span ℂ (Set.range fun k => D.rot P ι hP (ι k)) =
      Submodule.span ℂ (Set.range (D.kvec ∘ P)) := by
  rw [← InnerProductSpace.span_gramSchmidt ℂ (D.kvec ∘ P),
    ← InnerProductSpace.span_gramSchmidtNormed_range]
  congr 2
  funext k
  rw [rot_apply]; rfl

/-- **A frame from a rotation** whose vectors at the positions `ι` span the Krylov space. -/
theorem frame_of_le (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
    (hu : (D.toModel hev).krylov N ≤ Submodule.span ℂ (Set.range fun k => u (ι k))) :
    Frame (D.toModel hev) N (D.majU u) (frameSet ι) := by
  refine ⟨D.majU_majorana u, by simp, ?_⟩
  set B := Algebra.adjoin ℂ (D.majU u '' (frameSet (m := m) ι : Set ((Fin m ⊕ Fin L) × Fin 2)))
  have hgen : ∀ i ∈ frameSet ι, D.majU u i ∈ B := fun i hi => Algebra.subset_adjoin ⟨i, hi, rfl⟩
  have hmode : ∀ μ, (∀ b : Fin 2, (μ, b) ∈ frameSet ι) →
      D.modes u μ ∈ B ∧ (D.modes u μ)ᴴ ∈ B := by
    intro μ hμ
    have h0 := hgen _ (hμ 0)
    have h1 := hgen _ (hμ 1)
    exact ⟨by rw [mode_eq (f := D.modes u) μ]; exact B.smul_mem (B.add_mem h0 (B.smul_mem h1 _)) _,
      by rw [modeH_eq (f := D.modes u) μ]; exact B.smul_mem (B.sub_mem h0 (B.smul_mem h1 _)) _⟩
  have himp : ∀ X : IOp m, (imp X : Op m L) ∈ B := fun X =>
    Algebra.adjoin_mono (Set.image_mono fun i hi => by
      simp only [impSet, frameSet, Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_map, Finset.mem_union] at hi ⊢
      exact ⟨Or.inl hi.1, hi.2⟩) (D.imp_mem_adjoin u X)
  have hbath : ∀ x ∈ Submodule.span ℂ (Set.range fun k => u (ι k)),
      D.ann x ∈ B ∧ star (D.ann x) ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have := hmode (.inr (ι k)) (fun b => by simp [frameSet])
      exact ⟨this.1, by rw [star_eq_conjTranspose]; exact this.2⟩
    | zero => simp only [map_zero, star_zero]; exact ⟨B.zero_mem, B.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add, star_add]; exact ⟨B.add_mem hx.1 hy.1, B.add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [map_smul, star_smul]; exact ⟨B.smul_mem hx.1 a, B.smul_mem hx.2 _⟩
  refine Algebra.adjoin_le ?_
  rintro y (⟨X, rfl⟩ | ⟨x, hx, rfl | rfl⟩)
  · exact himp X
  · exact (hbath x (hu hx)).1
  · exact (hbath x (hu hx)).2

/-- **The computed rotation gives a frame.** -/
theorem frame_rot (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) (hP : D.Pivots P) :
    Frame (D.toModel hev) N (D.majU (D.rot P ι hP.indep)) (frameSet ι) := by
  refine D.frame_of_le _ hev ?_
  rw [krylov_eq, span_rot]
  exact Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hP.span q)

end Rot

/-! ## Scaled coefficients of the Hamiltonian -/

section Scaled

variable {N M : ℕ} (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)

/-- The scales of the modes: `1` for the impurity, `‖w_k‖` for the mode at `ι k`. -/
noncomputable def msc : Fin m ⊕ Fin L → ℂ
  | .inl _ => 1
  | .inr j => Function.extend ι (fun k => ((‖D.gsv P k‖ : ℝ) : ℂ)) 1 j

/-- The scale `s_S` of the monomial `γ_S`: `γ_S` of the unnormalized modes `a(w_k)` is `s_S γ_S`. -/
noncomputable def scl (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) : ℂ := ∏ i ∈ S, D.msc P ι i.1

/-- `n_k = ‖w_k‖²`. -/
noncomputable def nrm (k : Fin M) : ℂ := ⟪D.gsv P k, D.gsv P k⟫_ℂ

/-- `⟪w_k, V_α⟫ / n_k`. -/
noncomputable def xt (α : Fin m) (k : Fin M) : ℂ := ⟪D.gsv P k, D.hybV α⟫_ℂ / D.nrm P k

/-- `⟪w_k', h w_k⟫ / (n_k n_k')`. -/
noncomputable def tt (k k' : Fin M) : ℂ :=
  ⟪D.gsv P k', D.hOne (D.gsv P k)⟫_ℂ / (D.nrm P k * D.nrm P k')

/-- **The scaled coefficients of the Hamiltonian**, rational in the entries of the model. -/
noncomputable def hTil (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) : ℂ :=
  if R = ∅ then impCoef R D.Himp + (1 / 2 : ℂ) * ∑ p, (D.ε p : ℂ)
  else impCoef R D.Himp +
    ∑ α, ∑ k, (D.xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
      conj (D.xt P α k) * pairCoef (.inr (ι k)) (.inl α) R) +
    ∑ k, ∑ k', D.tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R

variable {P ι}

@[simp] lemma msc_inl (α : Fin m) : D.msc P ι (.inl α) = 1 := rfl

lemma msc_emb (k : Fin M) : D.msc P ι (.inr (ι k)) = ((‖D.gsv P k‖ : ℝ) : ℂ) := by
  simp only [msc]
  exact ι.injective.extend_apply _ _ k

lemma msc_ne (hP : LinearIndependent ℂ (D.kvec ∘ P)) (μ : Fin m ⊕ Fin L) : D.msc P ι μ ≠ 0 := by
  rcases μ with α | j
  · simp [msc]
  · by_cases h : ∃ k, ι k = j
    · obtain ⟨k, rfl⟩ := h
      rw [msc_emb]
      exact_mod_cast (norm_ne_zero_iff.mpr (D.gsv_ne hP k))
    · simp only [msc]
      rw [Function.extend_apply' _ _ _ h]
      exact one_ne_zero

lemma scl_ne (hP : LinearIndependent ℂ (D.kvec ∘ P)) (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    D.scl P ι S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => D.msc_ne hP i.1

lemma nrm_eq (k : Fin M) : D.nrm P k = ((‖D.gsv P k‖ : ℝ) : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K _

lemma mem_frameSet_inr {j : Fin L} {b : Fin 2} (h : (Sum.inr j, b) ∈ frameSet (m := m) ι) :
    ∃ k, ι k = j := by
  simpa [frameSet] using h

lemma sum_emb (f : Fin L → ℂ) (h : ∀ j, (∀ k, ι k ≠ j) → f j = 0) :
    ∑ j, f j = ∑ k, f (ι k) := by
  rw [← Finset.sum_map Finset.univ ι f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h j fun k hk => hj ?_).symm
  simp [← hk]

omit D in
lemma trace_hOne (D : DiscreteModel m L) :
    ∑ j, ⟪u j, D.hOne (u j)⟫_ℂ = ∑ p, (D.ε p : ℂ) := by
  have h1 : ∀ p, ∑ j, u j p * conj (u j p) = 1 := by
    intro p
    have := u.sum_inner_mul_inner (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
      one_mul, PiLp.single_apply, ite_true] at this
    exact this
  have e : ∀ j, ⟪u j, D.hOne (u j)⟫_ℂ = ∑ p, (D.ε p : ℂ) * (u j p * conj (u j p)) := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hOne_apply, Pi.star_apply, Complex.star_def]
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, h1, mul_one]

lemma inner_rot_left (hP : LinearIndependent ℂ (D.kvec ∘ P)) (k : Fin M)
    (x : EuclideanSpace ℂ (Fin L)) :
    ⟪D.rot P ι hP (ι k), x⟫_ℂ = ((‖D.gsv P k‖ : ℝ) : ℂ)⁻¹ * ⟪D.gsv P k, x⟫_ℂ := by
  rw [rot_apply, inner_smul_left, map_inv₀, Complex.conj_ofReal]

lemma inner_rot_right (hP : LinearIndependent ℂ (D.kvec ∘ P)) (k : Fin M)
    (x : EuclideanSpace ℂ (Fin L)) :
    ⟪x, D.rot P ι hP (ι k)⟫_ℂ = ((‖D.gsv P k‖ : ℝ) : ℂ)⁻¹ * ⟪x, D.gsv P k⟫_ℂ := by
  rw [rot_apply, inner_smul_right]

/-- **The coefficients of the Hamiltonian in the computed frame** are `s_R` times the rational
    numbers `hTil R`. -/
theorem coef_Ham_rot (hP : LinearIndependent ℂ (D.kvec ∘ P)) {R : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hR : R ⊆ frameSet ι) :
    coef (D.majU (D.rot P ι hP)) R D.Ham = D.scl P ι R * D.hTil P ι R := by
  set u := D.rot P ι hP
  have hγ := D.majU_majorana u
  rw [D.coef_Ham u R, D.coef_imp u]
  by_cases h0 : R = ∅
  · subst h0
    rw [hTil, ite_eq_left rfl, scl, Finset.prod_empty, one_mul]
    have h1 : ∀ α j, pairCoef (Sum.inl α : Fin m ⊕ Fin L) (.inr j) ∅ = 0 ∧
        pairCoef (Sum.inr j : Fin m ⊕ Fin L) (.inl α) ∅ = 0 := fun α j =>
      ⟨pairCoef_empty_ne (by simp), pairCoef_empty_ne (by simp)⟩
    simp only [h1, mul_zero, add_zero, Finset.sum_const_zero]
    congr 1
    rw [← trace_hOne u D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [pairCoef_empty_self hγ]; ring
    · intro l _ hl
      rw [pairCoef_empty_ne (by simpa using Ne.symm hl), mul_zero]
    · simp
  rw [hTil, ite_eq_right h0, mul_add, mul_add]
  have hσ : ∀ k, ((‖D.gsv P k‖ : ℝ) : ℂ) ≠ 0 := fun k => by
    exact_mod_cast norm_ne_zero_iff.mpr (D.gsv_ne hP k)
  have hn : ∀ k, D.nrm P k ≠ 0 := fun k => by rw [nrm_eq]; exact pow_ne_zero 2 (hσ k)
  have hc : ∀ μ μ', D.msc P ι μ * D.msc P ι μ' ≠ 0 := fun μ μ' =>
    mul_ne_zero (D.msc_ne hP μ) (D.msc_ne hP μ')
  congr 1
  · congr 1
    · by_cases hi : R ⊆ impSet m L
      · rw [scl, Finset.prod_eq_one, one_mul]
        intro i hiR
        have := hi hiR
        simp only [impSet, Finset.mem_product, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply, and_true] at this
        obtain ⟨α, hα⟩ := this
        rw [← hα]; rfl
      · rw [impCoef, ite_eq_right hi, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine (sum_emb (ι := ι) _ fun j hj => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
      · have z : ∀ μ μ', (μ = (Sum.inr j : Fin m ⊕ Fin L) ∨ μ' = .inr j) →
            pairCoef μ μ' R = 0 := by
          intro μ μ' hμ
          by_contra hne
          obtain ⟨-, b, b', h1, h2⟩ := pairCoef_prod hne h0 (fun _ => (1 : ℂ))
          rcases hμ with rfl | rfl
          · obtain ⟨k, hk⟩ := mem_frameSet_inr (hR h1); exact hj k hk
          · obtain ⟨k, hk⟩ := mem_frameSet_inr (hR h2); exact hj k hk
        rw [z _ _ (Or.inr rfl), z _ _ (Or.inl rfl), mul_zero, mul_zero, add_zero]
      · have e1 : ⟪u (ι k), D.hybV α⟫_ℂ / (D.msc P ι (.inl α) * D.msc P ι (.inr (ι k))) =
            D.xt P α k := by
          rw [xt, msc_inl, msc_emb, one_mul, inner_rot_left, nrm_eq]
          field_simp
        have e2 : conj ⟪u (ι k), D.hybV α⟫_ℂ / (D.msc P ι (.inr (ι k)) * D.msc P ι (.inl α)) =
            conj (D.xt P α k) := by
          rw [xt, msc_inl, msc_emb, mul_one, inner_rot_left, map_mul, map_div₀, nrm_eq, map_pow,
            map_inv₀, Complex.conj_ofReal]
          field_simp
        rw [pairCoef_scale h0 (D.msc P ι) (hc _ _) ⟪u (ι k), D.hybV α⟫_ℂ,
          pairCoef_scale h0 (D.msc P ι) (hc _ _) (conj ⟪u (ι k), D.hybV α⟫_ℂ), e1, e2, ← scl]
        ring
  · rw [Finset.mul_sum]
    refine (sum_emb (ι := ι) _ fun j hj => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hne : pairCoef (Sum.inr j : Fin m ⊕ Fin L) (.inr l) R = 0
      · rw [hne, mul_zero]
      obtain ⟨-, b, b', h1, -⟩ := pairCoef_prod hne h0 (fun _ => (1 : ℂ))
      obtain ⟨k, hk⟩ := mem_frameSet_inr (hR h1); exact absurd hk (hj k)
    · rw [Finset.mul_sum]
      refine (sum_emb (ι := ι) _ fun l hl => ?_).trans (Finset.sum_congr rfl fun k' _ => ?_)
      · by_cases hne : pairCoef (Sum.inr (ι k) : Fin m ⊕ Fin L) (.inr l) R = 0
        · rw [hne, mul_zero]
        obtain ⟨-, b, b', -, h2⟩ := pairCoef_prod hne h0 (fun _ => (1 : ℂ))
        obtain ⟨k', hk'⟩ := mem_frameSet_inr (hR h2); exact absurd hk' (hl k')
      · have e : ⟪u (ι k'), D.hOne (u (ι k))⟫_ℂ /
            (D.msc P ι (.inr (ι k)) * D.msc P ι (.inr (ι k'))) = D.tt P k k' := by
          rw [tt, msc_emb, msc_emb, inner_rot_left, rot_apply, map_smul, inner_smul_right, nrm_eq,
            nrm_eq]
          field_simp
        rw [pairCoef_scale h0 (D.msc P ι) (hc _ _) ⟪u (ι k'), D.hOne (u (ι k))⟫_ℂ, e, ← scl]
        ring

/-- The impurity coefficients in the scaled frame: `s_R = 1` whenever `impCoef R X ≠ 0`. -/
lemma coef_imp_scl (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L))) (X : IOp m)
    (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    coef (D.majU u) R (imp X) = D.scl P ι R * impCoef R X := by
  rw [D.coef_imp u]
  by_cases hR : R ⊆ impSet m L
  · have : D.scl P ι R = 1 := Finset.prod_eq_one fun i hi => by
      have h := hR hi
      simp only [impSet, Finset.mem_product, Finset.mem_map, Finset.mem_univ, true_and,
        and_true, Function.Embedding.inl_apply] at h
      obtain ⟨α, hα⟩ := h
      rw [← hα, msc_inl]
    rw [this, one_mul]
  · simp [impCoef, hR]

/-- The nested commutators of an impurity operator lie in the span of the computed frame. -/
lemma adj_mem (hev : parity (Fin m) * D.Himp = D.Himp * parity (Fin m)) (hP : D.Pivots P)
    (X : IOp m) {j : ℕ} (hj : j ≤ N) :
    (ImpurityModel.adj D.Ham ^ j) (imp X) ∈
      monoSpan (D.majU (D.rot P ι hP.indep)) (frameSet ι) := by
  have hF := D.frame_rot (ι := ι) hev hP
  have h1 := (D.toModel hev).cluster_mono ((D.toModel hev).krylov_mono hj)
    ((D.toModel hev).nested_commutator_mem_cluster (O := imp X) ⟨X, rfl⟩ j)
  rw [toModel_H] at h1
  exact hF.majorana.adjoin_le_monoSpan _ (hF.cover h1)

end Scaled

end DiscreteModel

/-! ## The program -/

section Computed

open DiscreteModel Quench

variable {Ω : Type*} {S : Set (Ω → ℂ)} {m L N M : ℕ}

lemma inner_eq_sum (x y : EuclideanSpace ℂ (Fin L)) : ⟪x, y⟫_ℂ = ∑ p, conj (x p) * y p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]; rfl

/-- A power times a number. -/
lemma cost_pow_mul {x y : Ω → ℂ} (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    Computes S {fun ω => x ω ^ j * y ω} j := by
  induction j with
  | zero => exact .of_subset (by simpa using hy) 0
  | succ j ih =>
    refine (ih.bind (k' := 1) fun S' h1 h2 => cost_mul (h1 hx) (sub_single.mp h2)).mono
      subset_rfl ?_ le_rfl
    intro z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    rw [hz]; funext ω; ring

/-- A scalar product in `ℂ^L`. -/
lemma cost_inner {x y : Ω → EuclideanSpace ℂ (Fin L)} (hx : ∀ p, (fun ω => x ω p) ∈ S)
    (hy : ∀ p, (fun ω => y ω p) ∈ S) : Computes S {fun ω => ⟪x ω, y ω⟫_ℂ} (3 * L + 1) := by
  have e : (fun ω => ⟪x ω, y ω⟫_ℂ) = fun ω => ∑ p, star (x ω p) * y ω p := by
    funext ω; rw [inner_eq_sum]; rfl
  rw [e]
  have := cost_sum (S := S) (k := 2) Finset.univ
    (f := fun p ω => star (x ω p) * y ω p) fun p _ => (comp_mem (hx p)).star.mul (comp_mem (hy p))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.le (by omega)

variable (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (P : Fin M → Fin m × Fin N)
  (ι : Fin M ↪ Fin L)

/-- The entries of the model: the levels `ε_p`, the hybridizations `V_αp`, the entries of the
    impurity Hamiltonian, and of `A` and `B`. -/
def modelIn : Set (Ω → ℂ) :=
  {z | ∃ p, z = fun ω => ((D ω).ε p : ℂ)} ∪ {z | ∃ α p, z = fun ω => (D ω).V α p} ∪
    mEnt (fun ω => (D ω).Himp) ∪ mEnt A ∪ mEnt B

lemma eps_mem (p : Fin L) : (fun ω => ((D ω).ε p : ℂ)) ∈ modelIn D A B :=
  Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))

lemma V_mem (α : Fin m) (p : Fin L) : (fun ω => (D ω).V α p) ∈ modelIn D A B :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨α, p, rfl⟩)))

lemma Himp_mem : mEnt (fun ω => (D ω).Himp) ⊆ modelIn D A B :=
  fun _ h => Or.inl (Or.inl (Or.inr h))

lemma A_mem : mEnt A ⊆ modelIn D A B := fun _ h => Or.inl (Or.inr h)

lemma B_mem : mEnt B ⊆ modelIn D A B := fun _ h => Or.inr h

/-- The entries of the pivot Krylov vectors. -/
def kvIn : Set (Ω → ℂ) := {z | ∃ k p, z = fun ω => (D ω).kvec (P k) p}

lemma cost_kvec (hS : modelIn D A B ⊆ S) : Computes S (kvIn D P) (M * L * N) := by
  have := Computes.range (S := S) (k := N) (f := fun (x : Fin M × Fin L) ω =>
    (D ω).kvec (P x.1) x.2) fun x => by
      have e : (fun ω => (D ω).kvec (P x.1) x.2) =
          fun ω => ((D ω).ε x.2 : ℂ) ^ ((P x.1).2 : ℕ) * (D ω).V (P x.1).1 x.2 := by
        funext ω; rw [kvec_apply]
      rw [e]
      exact (cost_pow_mul (hS (eps_mem D A B _)) (hS (V_mem D A B _ _)) _).le (P x.1).2.2.le
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  refine this.mono subset_rfl ?_ le_rfl
  rintro _ ⟨k, p, rfl⟩
  exact ⟨(k, p), rfl⟩

/-- The Gram–Schmidt vectors and their norms squared, for `k < j`. -/
def gsIn (j : ℕ) : Set (Ω → ℂ) :=
  {z | ∃ k : Fin M, k.1 < j ∧ (z = (fun ω => (D ω).nrm P k) ∨ ∃ p, z = fun ω => (D ω).gsv P k p)}

lemma gsv_eq (k : Fin M) (d : DiscreteModel m L) (p : Fin L) :
    d.gsv P k p = d.kvec (P k) p - ∑ l ∈ Finset.Iio k,
      ⟪d.gsv P l, d.kvec (P k)⟫_ℂ / d.nrm P l * d.gsv P l p := by
  have h := InnerProductSpace.gramSchmidt_def'' ℂ (d.kvec ∘ P) k
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin L) => v p) h
  simp only [Function.comp_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul] at h2
  rw [h2]
  simp only [gsv, nrm, inner_self_eq_norm_sq_to_K]
  ring

/-- **Gram–Schmidt by arithmetic.** If the pivot Krylov vectors are linearly independent for every
    instance, their Gram–Schmidt vectors `w_k` and `n_k = ‖w_k‖²` take at most
    `M (M + 1) (5 L + 2)` operations from their entries. -/
theorem cost_gs (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (hS : kvIn D P ⊆ S) :
    Computes S (gsIn D P M) (M * ((M + 1) * (5 * L + 2))) := by
  have hn : ∀ ω k, (D ω).nrm P k ≠ 0 := fun ω k => by
    rw [nrm_eq]
    exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr ((D ω).gsv_ne (hP ω) k))
  refine Computes.loop (T := gsIn D P) M (by rintro _ ⟨k, hk, -⟩; omega) fun j hj S' hS' hT => ?_
  set kj : Fin M := ⟨j, hj⟩
  have hw : ∀ l : Fin M, l < kj → ∀ p, (fun ω => (D ω).gsv P l p) ∈ S' :=
    fun l hl p => hT ⟨l, hl, Or.inr ⟨p, rfl⟩⟩
  have hnm : ∀ l : Fin M, l < kj → (fun ω => (D ω).nrm P l) ∈ S' :=
    fun l hl => hT ⟨l, hl, Or.inl rfl⟩
  have hf : ∀ p, (fun ω => (D ω).kvec (P kj) p) ∈ S' := fun p => hS' (hS ⟨kj, p, rfl⟩)
  set qf : Fin M → Ω → ℂ := fun l ω => ⟪(D ω).gsv P l, (D ω).kvec (P kj)⟫_ℂ / (D ω).nrm P l
  have c1 : Computes S' (⋃ l ∈ Finset.Iio kj, {qf l}) (j * (3 * L + 2)) := by
    have := Computes.biUnion (S := S') (k := 3 * L + 2) (Finset.Iio kj) (T := fun l => {qf l})
      fun l hl => (cost_inner (fun p => hw l (Finset.mem_Iio.mp hl) p) hf).bind
        fun S'' h1 h2 => .op (.div (sub_single.mp h2) (h1 (hnm l (Finset.mem_Iio.mp hl)))
          fun ω => hn ω l)
    rwa [Fin.card_Iio] at this
  refine (c1.bind (k' := L * (2 * j + 2) + (3 * L + 1)) fun S₁ s1 g1 => ?_).le ?_
  · have hq : ∀ l ∈ Finset.Iio kj, qf l ∈ S₁ := fun l hl => g1 (Set.mem_biUnion hl rfl)
    have c2 : Computes S₁ (Set.range fun (p : Fin L) ω => (D ω).gsv P kj p) (L * (2 * j + 2)) := by
      have := Computes.range (S := S₁) (k := 2 * j + 2)
        (f := fun (p : Fin L) ω => (D ω).gsv P kj p) fun p => by
          have e : (fun ω => (D ω).gsv P kj p) = fun ω => (D ω).kvec (P kj) p -
              ∑ l ∈ Finset.Iio kj, qf l ω * (D ω).gsv P l p := by
            funext ω; rw [gsv_eq]
          rw [e]
          have := comp_sub (comp_mem (s1 (hf p))) (cost_sum (S := S₁) (k := 1) (Finset.Iio kj)
            (f := fun l ω => qf l ω * (D ω).gsv P l p) fun l hl =>
              cost_mul (hq l hl) (s1 (hw l (Finset.mem_Iio.mp hl) p)))
          rw [Fin.card_Iio] at this
          exact this.le (by simp only [kj]; omega)
      rwa [Fintype.card_fin] at this
    refine (c2.bind (k' := 3 * L + 1) fun S₂ s2 g2 =>
      ((cost_inner (x := fun ω => (D ω).gsv P kj) (y := fun ω => (D ω).gsv P kj)
        (fun p => g2 ⟨p, rfl⟩) (fun p => g2 ⟨p, rfl⟩)).mono subset_rfl subset_rfl le_rfl).union
        (Computes.of_subset (T := gsIn D P j ∪ Set.range fun (p : Fin L) ω => (D ω).gsv P kj p)
          (Set.union_subset ((hT.trans s1).trans s2) g2) 0)).mono subset_rfl ?_ (by omega)
    rintro z ⟨k, hk, hz⟩
    rcases Nat.lt_or_ge k.1 j with h | h
    · exact Or.inr (Or.inl ⟨k, h, hz⟩)
    · obtain rfl : k = kj := Fin.ext (by simp [kj]; omega)
      rcases hz with rfl | ⟨p, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨p, rfl⟩)
  · have : j * (3 * L + 2) + (L * (2 * j + 2) + (3 * L + 1)) ≤ (M + 1) * (5 * L + 2) := by
      have : j ≤ M := hj.le
      nlinarith
    exact this

/-- The numbers `⟪w_k, V_α⟫ / n_k` and `⟪w_k', h w_k⟫ / (n_k n_k')`. -/
def xtIn : Set (Ω → ℂ) :=
  {z | ∃ α k, z = fun ω => (D ω).xt P α k} ∪ {z | ∃ k k', z = fun ω => (D ω).tt P k k'}

lemma nrm_ne (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (ω : Ω) (k : Fin M) :
    (D ω).nrm P k ≠ 0 := by
  rw [nrm_eq]
  exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr ((D ω).gsv_ne (hP ω) k))

lemma cost_xt (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (hS : modelIn D A B ⊆ S)
    (hG : gsIn D P M ⊆ S) :
    Computes S (xtIn D P) (m * M * (3 * L + 2) + (M * L + M * M * (3 * L + 3))) := by
  have hw : ∀ k p, (fun ω => (D ω).gsv P k p) ∈ S := fun k p => hG ⟨k, k.2, Or.inr ⟨p, rfl⟩⟩
  have hn : ∀ k, (fun ω => (D ω).nrm P k) ∈ S := fun k => hG ⟨k, k.2, Or.inl rfl⟩
  have c1 : Computes S {z | ∃ α k, z = fun ω => (D ω).xt P α k} (m * M * (3 * L + 2)) := by
    have := Computes.range (S := S) (k := 3 * L + 2)
      (f := fun (x : Fin m × Fin M) ω => (D ω).xt P x.1 x.2) fun x =>
        (cost_inner (x := fun ω => (D ω).gsv P x.2) (y := fun ω => (D ω).hybV x.1)
          (fun p => hw x.2 p) (fun p => hS (V_mem D A B x.1 p))).bind fun S' h1 h2 =>
          .op (.div (sub_single.mp h2) (h1 (hn x.2)) fun ω => nrm_ne D P hP ω x.2)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    refine this.mono subset_rfl ?_ le_rfl
    rintro _ ⟨α, k, rfl⟩
    exact ⟨(α, k), rfl⟩
  refine c1.union ?_
  have c2 : Computes S (Set.range fun (x : Fin M × Fin L) ω => (D ω).hOne ((D ω).gsv P x.1) x.2)
      (M * L) := by
    have := Computes.range (S := S) (k := 1)
      (f := fun (x : Fin M × Fin L) ω => (D ω).hOne ((D ω).gsv P x.1) x.2) fun x => by
        have e : (fun ω => (D ω).hOne ((D ω).gsv P x.1) x.2) =
            fun ω => ((D ω).ε x.2 : ℂ) * (D ω).gsv P x.1 x.2 := by
          funext ω; rw [hOne_apply]
        rw [e]
        exact cost_mul (hS (eps_mem D A B _)) (hw _ _)
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one] at this
  refine c2.bind fun S₁ s1 g1 => ?_
  have := Computes.range (S := S₁) (k := 3 * L + 3)
    (f := fun (x : Fin M × Fin M) ω => (D ω).tt P x.1 x.2) fun x => by
      refine ((cost_inner (x := fun ω => (D ω).gsv P x.2)
        (y := fun ω => (D ω).hOne ((D ω).gsv P x.1)) (fun p => s1 (hw x.2 p))
        (fun p => g1 ⟨(x.1, p), rfl⟩)).bind (k' := 2) fun S₂ h1 h2 =>
          (cost_mul (h1 (s1 (hn x.1))) (h1 (s1 (hn x.2)))).bind fun S₃ h3 h4 =>
            .op (.div (h3 (sub_single.mp h2)) (sub_single.mp h4) fun ω =>
              mul_ne_zero (nrm_ne D P hP ω x.1) (nrm_ne D P hP ω x.2))).le (by omega)
  rw [Fintype.card_prod, Fintype.card_fin] at this
  refine this.mono subset_rfl ?_ le_rfl
  rintro _ ⟨k, k', rfl⟩
  exact ⟨(k, k'), rfl⟩

/-- The coefficient of `γ_R` in an impurity operator, from its entries. -/
lemma cost_impCoef (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) {X : Ω → IOp m} (hX : mEnt X ⊆ S) :
    Computes S {fun ω => impCoef R (X ω)} (6 * 4 ^ m) := by
  have e : (fun ω => impCoef R (X ω)) = fun ω => ∑ a, ∑ b,
      X ω a b * impCoef R (Matrix.single a b (1 : ℂ)) := by
    funext ω; rw [impCoef_sum]
  rw [e]
  have := cost_sum (S := S) (k := 3 * 2 ^ m + 1) Finset.univ
    (f := fun a ω => ∑ b, X ω a b * impCoef R (Matrix.single a b (1 : ℂ))) fun a _ => by
      have := cost_sum (S := S) (k := 2) Finset.univ
        (f := fun b ω => X ω a b * impCoef R (Matrix.single a b (1 : ℂ))) fun b _ =>
          (comp_mem (mEnt_sub.mp hX a b)).mul (cost_gauss (impCoef_gauss R a b))
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
      exact this.le (le_of_eq (by ring))
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
  refine this.le ?_
  have h1 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h3 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  nlinarith

/-- The scaled coefficients `hTil R`, `R ⊆ T`, of the Hamiltonian. -/
def hIn : Set (Ω → ℂ) :=
  {z | ∃ R ∈ (frameSet (m := m) ι).powerset, z = fun ω => (D ω).hTil P ι R}

lemma cost_hTil (hS : modelIn D A B ⊆ S) (hx : xtIn D P ⊆ S) :
    Computes S (hIn D P ι) (4 ^ (m + M) * (6 * 4 ^ m + L + 4 * (m + M + 2) ^ 2)) := by
  have hxt : ∀ α k, (fun ω => (D ω).xt P α k) ∈ S := fun α k => hx (Or.inl ⟨α, k, rfl⟩)
  have htt : ∀ k k', (fun ω => (D ω).tt P k k') ∈ S := fun k k' => hx (Or.inr ⟨k, k', rfl⟩)
  have hK : ∀ R, Computes S {fun ω => (D ω).hTil P ι R}
      (6 * 4 ^ m + L + 4 * (m + M + 2) ^ 2) := by
    intro R
    have hH := cost_impCoef (S := S) R (X := fun ω => (D ω).Himp) ((Himp_mem D A B).trans hS)
    by_cases h0 : R = ∅
    · have e : (fun ω => (D ω).hTil P ι R) = fun ω => impCoef R (D ω).Himp +
          (((1 / 2 : ℚ) : ℂ)) * ∑ p, ((D ω).ε p : ℂ) := by
        funext ω; rw [hTil, ite_eq_left h0]; push_cast; ring
      rw [e]
      have hs := cost_sum (S := S) (k := 0) Finset.univ (f := fun p ω => ((D ω).ε p : ℂ))
        fun p _ => comp_mem (hS (eps_mem D A B p))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have : 1 ≤ (m + M + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      exact (comp_add hH ((cost_rat _).mul hs)).le (by omega)
    · have e : (fun ω => (D ω).hTil P ι R) = fun ω => impCoef R (D ω).Himp +
          ∑ α, ∑ k, ((D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
            star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R) +
          ∑ k, ∑ k', (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R := by
        funext ω; rw [hTil, ite_eq_right h0]; rfl
      rw [e]
      have s1 := cost_sum (S := S) (k := 7 * M + 1) Finset.univ
        (f := fun α ω => ∑ k, ((D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
            star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R)) fun α _ => by
          have := cost_sum (S := S) (k := 6) Finset.univ
            (f := fun k ω => (D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
              star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R) fun k _ =>
              (comp_add ((comp_mem (hxt α k)).mul (cost_gauss (pairCoef_gauss _ _ _)))
                ((comp_mem (hxt α k)).star.mul (cost_gauss (pairCoef_gauss _ _ _)))).le
                (by omega)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact this.le (by omega)
      have s2 := cost_sum (S := S) (k := 3 * M + 1) Finset.univ
        (f := fun k ω => ∑ k', (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R)
        fun k _ => by
          have := cost_sum (S := S) (k := 2) Finset.univ
            (f := fun k' ω => (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R)
            fun k' _ => (comp_mem (htt k k')).mul (cost_gauss (pairCoef_gauss _ _ _))
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact this.le (by omega)
      rw [Finset.card_univ, Fintype.card_fin] at s1 s2
      exact (comp_add (comp_add hH s1) s2).le (by nlinarith)
  have := Computes.biUnion (S := S) (frameSet (m := m) ι).powerset (T := fun R =>
    {fun ω => (D ω).hTil P ι R}) fun R _ => hK R
  rw [Finset.card_powerset, card_frameSet, pow_mul] at this
  refine this.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨R, hR, rfl⟩
  exact Set.mem_biUnion hR rfl

/-- The impurity coefficients `impCoef R A` and `impCoef R B`, `R ⊆ T`. -/
def abIn : Set (Ω → ℂ) := {z | ∃ R ∈ (frameSet (m := m) ι).powerset,
  z = (fun ω => impCoef R (A ω)) ∨ z = fun ω => impCoef R (B ω)}

lemma cost_ab (hS : modelIn D A B ⊆ S) :
    Computes S (abIn A B ι) (4 ^ (m + M) * (12 * 4 ^ m)) := by
  have := Computes.biUnion (S := S) (k := 12 * 4 ^ m) (frameSet (m := m) ι).powerset
    (T := fun R => {fun ω => impCoef R (A ω)} ∪ {fun ω => impCoef R (B ω)}) fun R _ =>
      ((cost_impCoef R ((A_mem D A B).trans hS)).union
        (cost_impCoef R ((B_mem D A B).trans hS))).le (by omega)
  rw [Finset.card_powerset, card_frameSet, pow_mul] at this
  refine this.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨R, hR, h | h⟩
  · exact Set.mem_biUnion hR (Or.inl h)
  · exact Set.mem_biUnion hR (Or.inr h)

/-- The squares of the scales on `T`. -/
def qIn : Set (Ω → ℂ) :=
  {z | ∃ i ∈ frameSet (m := m) ι, z = fun ω => (D ω).msc P ι i.1 ^ 2}

lemma cost_q (hG : gsIn D P M ⊆ S) : Computes S (qIn D P ι) (2 * (m + M)) := by
  have := Computes.biUnion (S := S) (k := 1) (frameSet (m := m) ι)
    (T := fun i => {fun ω => (D ω).msc P ι i.1 ^ 2}) fun i hi => by
      simp only [frameSet, Finset.mem_product, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, true_and, and_true] at hi
      rcases hi with ⟨α, hα⟩ | ⟨k, hk⟩
      · have e : (fun ω => (D ω).msc P ι i.1 ^ 2) = fun _ => ((1 : ℚ) : ℂ) := by
          funext ω; rw [← hα]; simp
        rw [e]; exact cost_rat 1
      · have e : (fun ω => (D ω).msc P ι i.1 ^ 2) = fun ω => (D ω).nrm P k := by
          funext ω
          rw [← hk, Function.Embedding.trans_apply, Function.Embedding.inr_apply, msc_emb, nrm_eq]
        rw [e]; exact .of_subset (sub_single.mpr (hG ⟨k, k.2, Or.inl rfl⟩)) 1
  rw [card_frameSet, mul_one] at this
  refine this.mono subset_rfl ?_ le_rfl
  rintro _ ⟨i, hi, rfl⟩
  exact Set.mem_biUnion hi rfl

/-- **Computing the rotation.** The rotation `rot P ι` sends the bath mode at position `ι k` to
    `w_k / ‖w_k‖`, where `w_k` are the Gram–Schmidt vectors of the pivot Krylov vectors
    `h^j V_α`. The entries of all `w_k` and the numbers `n_k = ‖w_k‖²` take at most
    `M L N + M (M + 1) (5 L + 2)` operations from the levels and hybridizations; the square roots
    `‖w_k‖` are never formed. -/
theorem cost_rotation (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) :
    Computes (modelIn D A B) (gsIn D P M) (M * L * N + M * ((M + 1) * (5 * L + 2))) ∧
    ∀ ω k, (D ω).rot P ι (hP ω) (ι k) = ((‖(D ω).gsv P k‖ : ℂ))⁻¹ • (D ω).gsv P k ∧
      (D ω).nrm P k = ((‖(D ω).gsv P k‖ : ℝ) : ℂ) ^ 2 :=
  ⟨(cost_kvec D A B P subset_rfl).bind fun _ _ g1 => cost_gs D P hP g1,
    fun ω k => ⟨(D ω).rot_apply (ι := ι) (hP ω) k, (D ω).nrm_eq k⟩⟩

/-- The inputs of the program: the entries of the model, the weights, and the answers `õ_S`
    for the unnormalized monomials `s_S γ_S`, `S ⊆ T`. -/
def compIn (K : ℕ) (w : ℕ → Ω → ℂ) (õ : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) :
    Set (Ω → ℂ) :=
  modelIn D A B ∪ {z | ∃ k ≤ K, z = w k} ∪
    {z | ∃ S ∈ (frameSet (m := m) ι).powerset, z = õ S}

/-- The operation count of `cost_theorem_five_computed`. -/
def compCost (m M L N : ℕ) : ℕ :=
  M * L * N + (M * ((M + 1) * (5 * L + 2)) +
    ((m * M * (3 * L + 2) + (M * L + M * M * (3 * L + 3))) +
    (4 ^ (m + M) * (6 * 4 ^ m + L + 4 * (m + M + 2) ^ 2) + (4 ^ (m + M) * (12 * 4 ^ m) +
    (2 * (m + M) + ((8 * N + 2 * (2 * (m + M)) + 13) * 4 ^ (2 * (m + M)) +
    ((N + 1) * (2 * 2 ^ (2 * (m + M)) + 3) + 1)))))))

lemma compCost_le (m M L N : ℕ) :
    compCost m M L N ≤ (13 * N + 4 * (m + M) + 4 * L + 60) * 16 ^ (m + M) +
      9 * (M + 1) ^ 2 * (L + 1) * (N + 1) := by
  set K := m + M with hKdef
  have e16 : 4 ^ (2 * K) = 4 ^ K * 4 ^ K := by rw [two_mul, pow_add]
  have e4 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
  have e44 : (16 : ℕ) ^ K = 4 ^ K * 4 ^ K := by rw [← mul_pow]; norm_num
  have hm : 4 ^ m ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK : K + 2 ≤ 2 ^ (K + 1) := by
    have : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self; omega
  have hK2 : (K + 2) ^ 2 ≤ 4 * 4 ^ K := by
    calc (K + 2) ^ 2 ≤ (2 ^ (K + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 4 * 4 ^ K := by
        rw [← pow_mul, show (K + 1) * 2 = 2 * K + 2 by ring, pow_add, pow_mul]; norm_num; ring
  have hKF : K + 1 ≤ 4 ^ K := by
    have : K < 4 ^ K := Nat.lt_pow_self (by norm_num); omega
  unfold compCost
  rw [← hKdef, e16, e4, e44]
  set F := 4 ^ K
  have hF1 : 1 ≤ F := by omega
  have hFF : F ≤ F * F := Nat.le_mul_of_pos_left F hF1
  have hmF : m ≤ F := by omega
  have hMF : M ≤ F := by omega
  have b3 : m * M * (3 * L + 2) ≤ F * F * (3 * L + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hmF hMF) le_rfl
  have b5 : F * (6 * 4 ^ m + L + 4 * (K + 2) ^ 2) ≤ F * F * (L + 22) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left F ?_
    have : L ≤ F * L := Nat.le_mul_of_pos_left L hF1
    nlinarith
  have b6 : F * (12 * 4 ^ m) ≤ 12 * (F * F) := by nlinarith
  have b9 : (N + 1) * (2 * F + 3) + 1 ≤ (5 * N + 6) * (F * F) := by nlinarith
  have p1 : M * L * N ≤ (M + 1) ^ 2 * (L + 1) * (N + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) (by omega)) (by omega)
  have hY : (M + 1) ^ 2 * (L + 1) ≤ (M + 1) ^ 2 * (L + 1) * (N + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have p2 : M * ((M + 1) * (5 * L + 2)) ≤ 5 * ((M + 1) ^ 2 * (L + 1) * (N + 1)) := by
    have : M * ((M + 1) * (5 * L + 2)) ≤ (M + 1) ^ 2 * (5 * (L + 1)) := by
      rw [← mul_assoc, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
    linarith
  have p3 : M * L + M * M * (3 * L + 3) ≤ 3 * ((M + 1) ^ 2 * (L + 1) * (N + 1)) := by
    have : M * L + M * M * (3 * L + 3) ≤ 3 * ((M + 1) ^ 2 * (L + 1)) := by nlinarith
    linarith
  linarith

/-- **Theorem 5 from the entries of the model.** For pivots `P` (Krylov vectors `h^j V_α`
    linearly independent and spanning the Krylov space for every instance) at positions `ι`, the
    estimate of `theorem_five_oracle` in the computed frame `majU (rot P ι)` is computed from the
    levels `ε_p`, the hybridizations `V_αp`, the entries of `Himp`, `A`, `B`, the weights and the
    answers `s_S o_S` for the unnormalized monomials, in at most `compCost m M L N` operations:
    Gram–Schmidt without square roots, the scaled coefficients, the recursion, and the sum. -/
theorem cost_theorem_five_computed
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ) (o : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) :
    Computes (compIn D A B ι N w fun S ω => (D ω).scl P ι S * o S ω)
      {fun ω => ∑ k ∈ Finset.range (N + 1), w k ω * staticEst (D ω).Ham (imp (A ω)) (imp (B ω))
        ((D ω).majU ((D ω).rot P ι (hP ω).indep)) (frameSet ι) (fun S => o S ω) k}
      (compCost m M L N) := by
  have hI : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P) := fun ω => (hP ω).indep
  set T := frameSet (m := m) ι
  set õ : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ := fun S ω => (D ω).scl P ι S * o S ω
  have h0 : modelIn D A B ⊆ compIn D A B ι N w õ := fun z hz => Or.inl (Or.inl hz)
  unfold compCost
  refine (cost_kvec D A B P h0).bind fun S₁ s1 g1 => ?_
  refine (cost_gs D P hI g1).bind fun S₂ s2 g2 => ?_
  have h2 : modelIn D A B ⊆ S₂ := (h0.trans s1).trans s2
  refine (cost_xt D A B P hI h2 g2).bind fun S₃ s3 g3 => ?_
  refine (cost_hTil D A B P ι (h2.trans s3) g3).bind fun S₄ s4 g4 => ?_
  refine (cost_ab D A B ι ((h2.trans s3).trans s4)).bind fun S₅ s5 g5 => ?_
  refine (cost_q D P ι (g2.trans (s3.trans (s4.trans s5)))).bind fun S₆ s6 g6 => ?_
  have hS := cost_staticCoefS (fun ω => (D ω).Ham) (fun ω => imp (A ω)) (fun ω => imp (B ω))
    (fun ω => (D ω).majU ((D ω).rot P ι (hI ω))) T (fun ω i => (D ω).msc P ι i.1)
    (fun R ω => (D ω).hTil P ι R) (fun R ω => impCoef R (A ω)) (fun R ω => impCoef R (B ω))
    (fun i ω => (D ω).msc P ι i.1 ^ 2) (fun ω => (D ω).majU_majorana _) even_card
    (fun ω i => (D ω).msc_ne (hI ω) i.1) (fun _ _ _ => rfl)
    (fun ω R hR => (D ω).coef_Ham_rot (hI ω) (Finset.mem_powerset.mp hR))
    (fun ω R _ => (D ω).coef_imp_scl _ (A ω) R) (fun ω R _ => (D ω).coef_imp_scl _ (B ω) R) N
    (fun ω j hj => (D ω).adj_mem (hev ω) (hP ω) (A ω) hj)
  rw [card_frameSet] at hS
  have hin : statInS T (fun R ω => (D ω).hTil P ι R) (fun R ω => impCoef R (A ω))
      (fun R ω => impCoef R (B ω)) (fun i ω => (D ω).msc P ι i.1 ^ 2) ⊆ S₆ := by
    rintro z (⟨R, hR, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩)
    · exact s6 (s5 (g4 ⟨R, hR, rfl⟩))
    · exact s6 (g5 ⟨R, hR, Or.inl rfl⟩)
    · exact s6 (g5 ⟨R, hR, Or.inr rfl⟩)
    · exact g6 ⟨i, hi, rfl⟩
  refine (hS.mono hin subset_rfl le_rfl).bind fun S₇ s7 g7 => ?_
  have sub : compIn D A B ι N w õ ⊆ S₇ :=
    s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  have he := cost_estimate (S₀ := S₇) T N
    (fun k S ω => staticCoef (D ω).Ham (imp (A ω)) (imp (B ω))
      ((D ω).majU ((D ω).rot P ι (hI ω))) k S / (D ω).scl P ι S) w õ
    (fun k hk S hS => g7 ⟨k, hk, S, hS, rfl⟩) (fun k hk => sub (Or.inl (Or.inr ⟨k, hk, rfl⟩)))
    (fun S hS => sub (Or.inr ⟨S, hS, rfl⟩))
  rw [card_frameSet] at he
  refine he.mono subset_rfl ?_ le_rfl
  intro z hz
  rw [Set.mem_singleton_iff] at hz ⊢
  subst hz
  funext ω
  simp only [staticEst]
  refine Finset.sum_congr rfl fun k _ => congrArg (w k ω * ·) (Finset.sum_congr rfl fun S _ => ?_)
  have hs := (D ω).scl_ne (ι := ι) (hI ω) S
  simp only [õ]
  field_simp

end Computed

variable {m L M N : ℕ}

/-- Positions for the pivots exist: there are at most `L` of them. -/
lemma DiscreteModel.Pivots.exists_emb {D : DiscreteModel m L}
    {P : Fin M → Fin m × Fin N}
    (hP : D.Pivots P) : Nonempty (Fin M ↪ Fin L) := by
  have h := hP.indep.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at h
  exact ⟨Fin.castLEEmb h⟩

/-- **Theorem 5 in the computed frame.** As `theorem_five_discrete`, with the rotation
    `rot P ι` computed from pivots `P` by Gram–Schmidt and the frame `frameSet ι` of
    `2 (m + M) ≤ 2 m (N + 1)` Majorana operators. -/
theorem theorem_five_computed (D : DiscreteModel m L) (hev : parity (Fin m) * D.Himp =
    D.Himp * parity (Fin m)) (hh : D.Himp.IsHermitian) {Λi E Λ : ℝ}
    (hHi : ‖D.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : IOp m)‖ ≤ Λi / 2) (hE : ∀ p, |D.ε p| ≤ E)
    (hE0 : 0 ≤ E) (hΛdef : Λ = max (Λi + 4 * D.v) (E + D.v)) (hΛ : 0 < Λ) {β : ℝ} (hβ : 0 ≤ β)
    {A B : IOp m} (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {b ϑ : ℝ} (hb : b = β + 1 / Λ)
    (hϑ : ϑ = Real.pi / (2 * Λ * b)) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 2 * kappa b ϑ t * Real.log (16 * kappa b ϑ t / δ) ≤ N) (P : Fin M → Fin m × Fin N)
    (hP : D.Pivots P) (ι : Fin M ↪ Fin L) {δ' : ℝ}
    (O : StaticsOracle D.Ham β (D.majU (D.rot P ι hP.indep)) δ')
    (hδ' : 4 ^ (m * (N + 1)) * δ' * 6 ^ (N + 1) ≤ δ / 2) :
    ‖correlator D.Ham β (imp A) (imp B) t - ∑ k ∈ Finset.range (N + 1), weight b ϑ t N k *
      staticEst D.Ham (imp A) (imp B) (D.majU (D.rot P ι hP.indep)) (frameSet ι) O.query k‖ ≤
      δ := by
  have hF := D.frame_rot (ι := ι) hev hP
  have hM : M ≤ m * N := by
    have h := Fintype.card_le_of_injective P (hP.indep.injective.of_comp)
    simpa using h
  have hH : (D.toModel hev).H = D.Ham := toModel_H
  have hδ'0 : 0 ≤ δ' := (norm_nonneg _).trans (O.err ∅)
  have h2 : (2 : ℝ) ^ (frameSet (m := m) ι).card ≤ 4 ^ (m * (N + 1)) := by
    rw [card_frameSet, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have key := theorem_five_oracle (M := D.toModel hev) (hH ▸ D.Ham_herm hh) hF (toModel_hHi hHi)
    (toModel_hE hE) hE0 (by rw [toModel_v]; exact hΛdef) hΛ hβ (A := imp A) (B := imp B)
    ⟨A, rfl⟩ ((norm_imp_le A).trans hA1) ⟨B, rfl⟩ ((norm_imp_le B).trans hB1) hb hϑ t hδ hN
    (δ' := δ') ⟨O.query, by rw [hH]; exact O.err⟩ (le_trans (by gcongr) hδ')
  dsimp only at key
  rwa [hH] at key

end ImpurityComplexity
