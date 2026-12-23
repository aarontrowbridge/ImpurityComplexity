import ImpurityComplexity.JiangBitsArrays
import ImpurityComplexity.JiangCostFinalAssembly

/-!
# Size of the assembly of the correlator

The program of `cost_theorem_five_computed` in the calculus `SC`: the scaled coefficients of the
Hamiltonian, the recursion for the nested commutators (`sc_staticCoefS`), whose iterates are bounded
by powers of the largest entry, and the sum over orders and monomials. `sc_from_runs` computes
`corrEst` from the entries of the model, the weights of the continuation and one value for each
monomial.
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Arith Exchange DiscreteModel
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace

variable {Ω : Type*} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]

lemma norm_of_sign {s : ℂ} (h : IsSign s) : ‖s‖ = 1 := by rcases h with rfl | rfl <;> simp

section Program

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- Iterated products of a known matrix with a vector. -/
lemma mulVec_iter_le {α : Type*} [Fintype α] {A : Matrix α α ℂ} {v : ℕ → α → ℂ} {X : ℝ}
    (hX : 2 ≤ X) (hA : ∀ i j, ‖A i j‖ ≤ X) (h0 : ∀ i, ‖v 0 i‖ ≤ X) {N : ℕ}
    (hv : ∀ j < N, v (j + 1) = A *ᵥ v j) : ∀ j ≤ N, ∀ i,
      ‖v j i‖ ≤ X ^ ((Fintype.card α + 1) * j + 1) := by
  intro j
  induction j with
  | zero => intro _ i; simpa using h0 i
  | succ j ih =>
    intro hj i
    rw [hv j (by omega), mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖A i k * v j k‖ ≤ ∑ _k : α, X * X ^ ((Fintype.card α + 1) * j + 1) :=
          Finset.sum_le_sum fun k _ => by
            rw [norm_mul]
            exact mul_le_mul (hA i k) (ih (by omega) k) (norm_nonneg _) (by linarith)
      _ = Fintype.card α * X * X ^ ((Fintype.card α + 1) * j + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ X ^ (Fintype.card α + 1) * X ^ ((Fintype.card α + 1) * j + 1) := by
          gcongr; exact nat_mul_le hX _
      _ = _ := by rw [← pow_add]; congr 1; ring

variable (H A B : Ω → Matrix n n ℂ) (γ : Ω → κ → Matrix n n ℂ) (T : Finset κ) (c : Ω → κ → ℂ)
  (h a b : Finset κ → Ω → ℂ) (q : κ → Ω → ℂ)

/-- **Size of the scaled static coefficients**: the program of `cost_staticCoefS`. -/
theorem sc_staticCoefS [Nonempty n] (hγ : ∀ ω, IsMajorana (γ ω)) (hκ : Even (Fintype.card κ))
    (hc : ∀ ω i, c ω i ≠ 0) (hq : ∀ i ∈ T, ∀ ω, q i ω = c ω i ^ 2)
    (hh : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (H ω) = sprod (c ω) R * h R ω)
    (ha : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (A ω) = sprod (c ω) R * a R ω)
    (hb : ∀ ω, ∀ R ∈ T.powerset, coef (γ ω) R (B ω) = sprod (c ω) R * b R ω)
    (N : ℕ) (hT : ∀ ω, ∀ j ≤ N, (ImpurityModel.adj (H ω) ^ j) (A ω) ∈ monoSpan (γ ω) T)
    (hPZ : 2 ^ T.card ≤ Z) (hTZ : T.card ≤ Z) (hNZ : N + 1 ≤ Z) :
    SC Z μ (statInS T h a b q) {z | ∃ k ≤ N, ∃ S ∈ T.powerset,
      z = fun ω => staticCoef (H ω) (A ω) (B ω) (γ ω) k S / sprod (c ω) S} 70 := by
  have hPc : Fintype.card T.powerset ≤ Z ^ 1 := by rwa [card_powerset_type, pow_one]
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
      SC Z μ (statInS T h a b q) {fun ω => ∏ i ∈ S \ S', q i ω} 2 := fun S S' hS =>
    sc_prod' (e := 1) (S \ S') (f := q) (by
      rw [pow_one]
      exact ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hS)).trans hTZ)
      fun i hi => Or.inr ⟨i, hS (Finset.sdiff_subset hi), rfl⟩
  have m1 : SC Z μ (statInS T h a b q) (mEnt Dm) 10 := by
    refine sc_ent (e := 1) (c := 8) hPc hPc fun S' S => ?_
    have e : (fun ω => Dm ω S' S) = fun ω => (fun _ => rsgn S.1 S'.1 - lsgn' S.1 S'.1) ω *
        h (symmDiff S.1 S'.1) ω * ∏ i ∈ S.1 \ S'.1, q i ω := by
      funext ω
      simp only [Dm, adMatS]
      rw [hq' _ _ (Finset.mem_powerset.mp S.2) ω]
    rw [e]
    exact ((sc_gauss (gauss.sub_mem (IsSign.mem_gauss (rsgn_sign S.1 S'.1))
      (IsSign.mem_gauss (lsgn'_sign S.1 S'.1))) ((norm_sub_le _ _).trans (by
        rw [norm_of_sign (rsgn_sign _ _), norm_of_sign (lsgn'_sign _ _)]; norm_num))).mul
      (SC.mem (Or.inl ⟨_, symmDiff_mem_powerset T S.2 S'.2, Or.inl rfl⟩))).mul
        (hprod _ _ (Finset.mem_powerset.mp S.2))
  have m2 : SC Z μ (statInS T h a b q) (mEnt Bm) 10 := by
    refine sc_ent (e := 1) (c := 8) hPc hPc fun S' S => ?_
    have e : (fun ω => Bm ω S' S) = fun ω => (fun _ => lsgn' S.1 S'.1) ω *
        b (symmDiff S.1 S'.1) ω * ∏ i ∈ S.1 \ S'.1, q i ω := by
      funext ω
      simp only [Bm, mulMatS]
      rw [hq' _ _ (Finset.mem_powerset.mp S.2) ω]
    rw [e]
    exact ((sc_gauss (IsSign.mem_gauss (lsgn'_sign S.1 S'.1))
      ((norm_of_sign (lsgn'_sign _ _)).le.trans one_le_two)).mul
      (SC.mem (Or.inl ⟨_, symmDiff_mem_powerset T S.2 S'.2, Or.inr (Or.inr rfl)⟩))).mul
        (hprod _ _ (Finset.mem_powerset.mp S.2))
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
  refine ((m1.union m2).bind (c' := 40) fun S₁ h1 h2 => ?_).le (by norm_num)
  have hD : mEnt Dm ⊆ S₁ := fun z hz => h2 (Or.inl hz)
  have hBm : mEnt Bm ⊆ S₁ := fun z hz => h2 (Or.inr hz)
  have hcc0 : ∀ S : T.powerset, (fun ω => cc 0 ω S) ∈ S₁ := fun S =>
    h1 (Or.inl ⟨S.1, S.2, Or.inr (Or.inl (by funext ω; exact hc0 ω S))⟩)
  have loop : SC Z μ S₁ (Acc N) (1 + 4 + 7) := by
    refine SC.loop (T := Acc) (b := 4) (n := N) (by rw [pow_one]; omega) ?_
      (fun j hj X hX _ hS t ht ω => ?_) fun j hj S' hS' hAcc => ?_
    · rintro z ⟨i, hi, ⟨S, rfl⟩⟩
      obtain rfl : i = 0 := by omega
      exact hcc0 S
    · obtain ⟨i, hi, S, rfl⟩ := ht
      refine (mulVec_iter_le (A := Dm ω) (v := fun j => cc j ω) hX
        (fun S' S => hS _ (mEnt_sub.mp hD S' S) ω) (fun S => hS _ (hcc0 S) ω) (N := N)
        (fun j hj => hrec j hj ω) i (by omega) S).trans (pow_le_pow_right₀ (by linarith) ?_)
      exact add_size (mul_size (add_size hPc (one_le_pow_size Z 0) (d := 2) (by norm_num)
        (by norm_num)) (c' := 1) (by rw [pow_one]; omega) (d := 3) (by norm_num))
          (one_le_pow_size Z 0) (by norm_num) (by norm_num)
    · have hw : vEnt (cc j) ⊆ S' := fun z hz => hAcc ⟨j, le_rfl, hz⟩
      refine ((SC.of_subset hAcc 0).union (sc_mulVec (e := 1) hPc hPc (hD.trans hS') hw)).mono
        subset_rfl ?_ (by norm_num)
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
  refine (loop.bind (c' := 10) fun S₂ h12 hAcc => ?_).le (by norm_num)
  refine (SC.range (S := S₂) (e := 2) (c := 8)
    (f := fun (p : Fin (N + 1) × T.powerset) ω =>
      (((p.1.1.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (Bm ω *ᵥ cc p.1.1 ω) p.2)
    (by rw [Fintype.card_prod]
        exact mul_size (c := 1) (by rwa [pow_one, Fintype.card_fin]) hPc (by norm_num))
      fun p => ?_).sub subset_rfl ?_
  · have hv : vEnt (fun ω (S : T.powerset) => Bm ω p.2 S) ⊆ S₂ := by
      rintro _ ⟨S, rfl⟩; exact h12 (hBm ⟨(p.2, S), rfl⟩)
    have hw : vEnt (cc p.1.1) ⊆ S₂ := fun z hz => hAcc ⟨p.1.1, by omega, hz⟩
    have hf : ‖((((p.1.1.factorial : ℚ)⁻¹ : ℚ)) : ℂ)‖ ≤ 2 := by
      push_cast
      rw [norm_inv, Complex.norm_natCast]
      exact (inv_le_one_of_one_le₀ (by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.1.1.factorial_ne_zero)).trans one_le_two
    exact (sc_rat (S := S₂) ((p.1.1.factorial : ℚ)⁻¹) hf).mul (sc_dot (e := 1) hPc hv hw)
  · rintro z ⟨k, hk, S, hS, rfl⟩
    refine ⟨(⟨k, by omega⟩, ⟨S, hS⟩), ?_⟩
    funext ω
    exact (hout k hk ⟨S, hS⟩ ω).symm

end Program

section Computed

open DiscreteModel Quench

variable {S : Set (Ω → ℂ)} {m L N M : ℕ}

lemma norm_impCoef_le (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) (X : IOp m) :
    ‖impCoef R X‖ ≤ ‖X‖ := by
  set D₀ : DiscreteModel m L := ⟨0, 0, 0⟩
  rw [← D₀.coef_imp (EuclideanSpace.basisFun (Fin L) ℂ)]
  exact (norm_coef_le (D₀.majU_majorana _) R _).trans (norm_imp_le X)

lemma norm_pairCoef_le {ν : Type*} [Fintype ν] [DecidableEq ν] (μ₁ μ₂ : ν)
    (R : Finset (ν × Fin 2)) : ‖pairCoef μ₁ μ₂ R‖ ≤ 1 := by
  have h1 : ∀ b b' : Fin 2, ‖zl b * zr b' * msgn {(μ₁, b)} {(μ₂, b')} *
      (if R = symmDiff {(μ₂, b')} {(μ₁, b)} then 1 else 0)‖ ≤ 1 := fun b b' => by
    rw [norm_mul, norm_mul, norm_mul, norm_of_sign (msgn_sign _ _)]
    have hl : ‖zl b‖ = 1 := by unfold zl; split_ifs <;> simp
    have hr : ‖zr b'‖ = 1 := by unfold zr; split_ifs <;> simp
    rw [hl, hr]; split_ifs <;> simp
  rw [pairCoef, norm_mul]
  have h2 : ‖∑ b : Fin 2, ∑ b' : Fin 2, zl b * zr b' * msgn {(μ₁, b)} {(μ₂, b')} *
      (if R = symmDiff {(μ₂, b')} {(μ₁, b)} then 1 else 0)‖ ≤ 4 := by
    refine (norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le _ fun b' _ => h1 b b').trans ?_
    norm_num
  have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h3]; linarith

variable (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (P : Fin M → Fin m × Fin N)
  (ι : Fin M ↪ Fin L) (hLZ : L + 1 ≤ Z) (hmZ : m ≤ Z) (hMZ : M ≤ Z) (hμ2 : ∀ ω k k',
    μ ≤ ‖(D ω).nrm P k * (D ω).nrm P k'‖) (hμn : ∀ ω k, μ ≤ ‖(D ω).nrm P k‖)

include hLZ hmZ hMZ hμ2 hμn in
lemma sc_xt (hS : modelIn D A B ⊆ S) (hG : gsIn D P M ⊆ S) : SC Z μ S (xtIn D P) 40 := by
  have hL : L ≤ Z ^ 1 := by rw [pow_one]; omega
  have hMc : Fintype.card (Fin M) ≤ Z ^ 1 := by simpa using hMZ
  have hmc : Fintype.card (Fin m) ≤ Z ^ 1 := by simpa using hmZ
  have hLc : Fintype.card (Fin L) ≤ Z ^ 1 := by simpa using hL
  have hw : ∀ k p, (fun ω => (D ω).gsv P k p) ∈ S := fun k p => hG ⟨k, k.2, Or.inr ⟨p, rfl⟩⟩
  have hn : ∀ k, (fun ω => (D ω).nrm P k) ∈ S := fun k => hG ⟨k, k.2, Or.inl rfl⟩
  have c1 : SC Z μ S {z | ∃ α k, z = fun ω => (D ω).xt P α k} 12 := by
    refine (SC.range (S := S) (c := 10) (e := 2)
      (f := fun (x : Fin m × Fin M) ω => (D ω).xt P x.1 x.2)
      (by rw [Fintype.card_prod]; exact mul_size hmc hMc (by norm_num)) fun x =>
        (sc_inner hL (x := fun ω => (D ω).gsv P x.2) (y := fun ω => (D ω).hybV x.1)
          (fun p => hw x.2 p) (fun p => hS (V_mem D A B x.1 p))).bind fun S' h1 h2 =>
          sc_div (sub_single.mp h2) (h1 (hn x.2)) fun ω => hμn ω x.2).sub subset_rfl ?_
    rintro _ ⟨α, k, rfl⟩
    exact ⟨(α, k), rfl⟩
  refine (c1.union (c' := 20) ?_).le (by norm_num)
  have c2 : SC Z μ S (Set.range fun (x : Fin M × Fin L) ω => (D ω).hOne ((D ω).gsv P x.1) x.2)
      3 := by
    refine SC.range (S := S) (c := 1) (e := 2)
      (f := fun (x : Fin M × Fin L) ω => (D ω).hOne ((D ω).gsv P x.1) x.2)
      (by rw [Fintype.card_prod]; exact mul_size hMc hLc (by norm_num)) fun x => ?_
    have e : (fun ω => (D ω).hOne ((D ω).gsv P x.1) x.2) =
        fun ω => ((D ω).ε x.2 : ℂ) * (D ω).gsv P x.1 x.2 := by
      funext ω; rw [hOne_apply]
    rw [e]
    exact sc_mul (hS (eps_mem D A B _)) (hw _ _)
  refine (c2.bind (c' := 14) fun S₁ s1 g1 => ?_).le (by norm_num)
  refine (SC.range (S := S₁) (c := 12) (e := 2)
    (f := fun (x : Fin M × Fin M) ω => (D ω).tt P x.1 x.2)
    (by rw [Fintype.card_prod]; exact mul_size hMc hMc (by norm_num)) fun x =>
      ((sc_inner hL (x := fun ω => (D ω).gsv P x.2)
        (y := fun ω => (D ω).hOne ((D ω).gsv P x.1)) (fun p => s1 (hw x.2 p))
        (fun p => g1 ⟨(x.1, p), rfl⟩)).bind (c' := 3) fun S₂ h1 h2 =>
          (sc_mul (h1 (s1 (hn x.1))) (h1 (s1 (hn x.2)))).bind fun S₃ h3 h4 =>
            sc_div (h3 (sub_single.mp h2)) (sub_single.mp h4) fun ω => hμ2 ω x.1 x.2).le
              (by norm_num)).sub subset_rfl ?_
  rintro _ ⟨k, k', rfl⟩
  exact ⟨(k, k'), rfl⟩

/-- The coefficient of `γ_R` in an impurity operator, from its entries. -/
lemma sc_impCoef (h2Z : 2 ^ m ≤ Z) (R : Finset ((Fin m ⊕ Fin L) × Fin 2)) {X : Ω → IOp m}
    (hX : mEnt X ⊆ S) : SC Z μ S {fun ω => impCoef R (X ω)} 11 := by
  have hc : (Finset.univ : Finset (Finset (Fin m))).card ≤ Z ^ 1 := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_one]; exact h2Z
  have e : (fun ω => impCoef R (X ω)) = fun ω => ∑ a, ∑ b,
      X ω a b * impCoef R (Matrix.single a b (1 : ℂ)) := by
    funext ω; rw [impCoef_sum]
  rw [e]
  exact sc_sum (S := S) (c := 7) (e := 1) Finset.univ
    (f := fun a ω => ∑ b, X ω a b * impCoef R (Matrix.single a b (1 : ℂ))) hc fun a _ =>
      sc_sum (S := S) (c := 3) (e := 1) Finset.univ
        (f := fun b ω => X ω a b * impCoef R (Matrix.single a b (1 : ℂ))) hc fun b _ =>
          (SC.mem (mEnt_sub.mp hX a b)).mul (sc_gauss (impCoef_gauss R a b)
            (((norm_impCoef_le R _).trans (Jiang.gn_single a b).2).trans one_le_two))

include hLZ hmZ hMZ in
lemma sc_hTil (h2Z : 2 ^ m ≤ Z) (h4Z : 4 ^ (m + M) ≤ Z) (hS : modelIn D A B ⊆ S)
    (hx : xtIn D P ⊆ S) : SC Z μ S (hIn D P ι) 60 := by
  have hMc : (Finset.univ : Finset (Fin M)).card ≤ Z ^ 1 := by simpa using hMZ
  have hmc : (Finset.univ : Finset (Fin m)).card ≤ Z ^ 1 := by simpa using hmZ
  have hLc : (Finset.univ : Finset (Fin L)).card ≤ Z ^ 1 := by
    rw [Finset.card_univ, Fintype.card_fin, pow_one]; omega
  have hxt : ∀ α k, (fun ω => (D ω).xt P α k) ∈ S := fun α k => hx (Or.inl ⟨α, k, rfl⟩)
  have htt : ∀ k k', (fun ω => (D ω).tt P k k') ∈ S := fun k k' => hx (Or.inr ⟨k, k', rfl⟩)
  have hpc : ∀ μ₁ μ₂ (R : Finset ((Fin m ⊕ Fin L) × Fin 2)),
      SC Z μ S {fun _ => pairCoef μ₁ μ₂ R} 0 := fun μ₁ μ₂ R =>
    sc_gauss (pairCoef_gauss _ _ _) ((norm_pairCoef_le _ _ _).trans one_le_two)
  have hK : ∀ R, SC Z μ S {fun ω => (D ω).hTil P ι R} 50 := by
    intro R
    have hH := sc_impCoef (S := S) (μ := μ) h2Z R (X := fun ω => (D ω).Himp)
      ((Himp_mem D A B).trans hS)
    by_cases h0 : R = ∅
    · have e : (fun ω => (D ω).hTil P ι R) = fun ω => impCoef R (D ω).Himp +
          (((1 / 2 : ℚ) : ℂ)) * ∑ p, ((D ω).ε p : ℂ) := by
        funext ω; rw [hTil, ite_eq_left h0]; push_cast; ring
      rw [e]
      exact (hH.add ((sc_rat (1 / 2 : ℚ) (by norm_num)).mul
        (sc_sum' (S := S) (e := 1) Finset.univ (f := fun p ω => ((D ω).ε p : ℂ)) hLc
          fun p _ => hS (eps_mem D A B p)))).le (by norm_num)
    · have e : (fun ω => (D ω).hTil P ι R) = fun ω => impCoef R (D ω).Himp +
          ∑ α, ∑ k, ((D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
            star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R) +
          ∑ k, ∑ k', (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R := by
        funext ω; rw [hTil, ite_eq_right h0]; rfl
      rw [e]
      have s1 := sc_sum (S := S) (c := 14) (e := 1) Finset.univ
        (f := fun α ω => ∑ k, ((D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
            star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R)) hmc fun α _ =>
          sc_sum (S := S) (c := 10) (e := 1) Finset.univ
            (f := fun k ω => (D ω).xt P α k * pairCoef (.inl α) (.inr (ι k)) R +
              star ((D ω).xt P α k) * pairCoef (.inr (ι k)) (.inl α) R) hMc fun k _ =>
              ((SC.mem (hxt α k)).mul (hpc _ _ R)).add ((SC.mem (hxt α k)).star.mul (hpc _ _ R))
      have s2 := sc_sum (S := S) (c := 7) (e := 1) Finset.univ
        (f := fun k ω => ∑ k', (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R) hMc
        fun k _ => sc_sum (S := S) (c := 3) (e := 1) Finset.univ
            (f := fun k' ω => (D ω).tt P k k' * pairCoef (.inr (ι k)) (.inr (ι k')) R) hMc
            fun k' _ => (SC.mem (htt k k')).mul (hpc _ _ R)
      exact ((hH.add s1).add s2).le (by norm_num)
  have hcard : (frameSet (m := m) ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]; exact h4Z
  refine (SC.biUnion (S := S) (frameSet (m := m) ι).powerset (T := fun R =>
    {fun ω => (D ω).hTil P ι R}) hcard fun R _ => hK R).mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨R, hR, rfl⟩
  exact Set.mem_biUnion hR rfl

lemma sc_ab (h2Z : 2 ^ m ≤ Z) (h4Z : 4 ^ (m + M) ≤ Z) (hS : modelIn D A B ⊆ S) :
    SC Z μ S (abIn A B ι) 24 := by
  have hcard : (frameSet (m := m) ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]; exact h4Z
  refine (SC.biUnion (S := S) (c := 23) (frameSet (m := m) ι).powerset
    (T := fun R => {fun ω => impCoef R (A ω)} ∪ {fun ω => impCoef R (B ω)}) hcard fun R _ =>
      (sc_impCoef h2Z R ((A_mem D A B).trans hS)).union
        (sc_impCoef h2Z R ((B_mem D A B).trans hS))).sub subset_rfl ?_
  rintro _ ⟨R, hR, h | h⟩
  · exact Set.mem_biUnion hR (Or.inl h)
  · exact Set.mem_biUnion hR (Or.inr h)

lemma sc_q (hmM : 2 * (m + M) ≤ Z) (hG : gsIn D P M ⊆ S) : SC Z μ S (qIn D P ι) 1 := by
  refine (SC.biUnion (S := S) (e := 1) (c := 0) (frameSet (m := m) ι)
    (T := fun i => {fun ω => (D ω).msc P ι i.1 ^ 2}) (by rw [card_frameSet, pow_one]; exact hmM)
    fun i hi => ?_).sub subset_rfl ?_
  · simp only [frameSet, Finset.mem_product, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and, and_true] at hi
    rcases hi with ⟨α, hα⟩ | ⟨k, hk⟩
    · have e : (fun ω => (D ω).msc P ι i.1 ^ 2) = fun _ => (1 : ℂ) := by
        funext ω; rw [← hα]; simp
      rw [e]; exact sc_one
    · have e : (fun ω => (D ω).msc P ι i.1 ^ 2) = fun ω => (D ω).nrm P k := by
        funext ω
        rw [← hk, Function.Embedding.trans_apply, Function.Embedding.inr_apply, msc_emb, nrm_eq]
      rw [e]; exact SC.mem (hG ⟨k, k.2, Or.inl rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact Set.mem_biUnion hi rfl

include hLZ hmZ hMZ hμ2 hμn in
/-- **Size of the program of `cost_theorem_five_computed`.** -/
theorem sc_theorem_five_computed (hPG : ∀ ω k, μ ≤ ‖(D ω).gsv P k‖ ^ 2) (hNZ : N + 1 ≤ Z)
    (h2Z : 2 ^ m ≤ Z) (h4Z : 4 ^ (m + M) ≤ Z) (hmM : 2 * (m + M) ≤ Z)
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ) (o : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) :
    SC Z μ (compIn D A B ι N w fun S ω => (D ω).scl P ι S * o S ω)
      {fun ω => ∑ k ∈ Finset.range (N + 1), w k ω * staticEst (D ω).Ham (imp (A ω)) (imp (B ω))
        ((D ω).majU ((D ω).rot P ι (hP ω).indep)) (frameSet ι) (fun S => o S ω) k}
      400 := by
  have hI : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P) := fun ω => (hP ω).indep
  set T := frameSet (m := m) ι
  set õ : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ := fun S ω => (D ω).scl P ι S * o S ω
  have h0 : modelIn D A B ⊆ compIn D A B ι N w õ := fun z hz => Or.inl (Or.inl hz)
  refine ((Jiang.sc_rotation D A B hLZ P hMZ (by omega) hPG h0).bind (c' := 340)
    fun S₂ s2 g2 => ?_).le (by norm_num)
  have h2 : modelIn D A B ⊆ S₂ := h0.trans s2
  refine ((sc_xt D A B P hLZ hmZ hMZ hμ2 hμn h2 g2).bind (c' := 290) fun S₃ s3 g3 => ?_).le
    (by norm_num)
  refine ((sc_hTil D A B P ι hLZ hmZ hMZ h2Z h4Z (h2.trans s3) g3).bind (c' := 220)
    fun S₄ s4 g4 => ?_).le (by norm_num)
  refine ((sc_ab D A B ι h2Z h4Z ((h2.trans s3).trans s4)).bind (c' := 190)
    fun S₅ s5 g5 => ?_).le (by norm_num)
  refine ((sc_q D P ι hmM (g2.trans (s3.trans (s4.trans s5)))).bind (c' := 180)
    fun S₆ s6 g6 => ?_).le (by norm_num)
  have hS := sc_staticCoefS (Z := Z) (μ := μ) (fun ω => (D ω).Ham) (fun ω => imp (A ω))
      (fun ω => imp (B ω))
    (fun ω => (D ω).majU ((D ω).rot P ι (hI ω))) T (fun ω i => (D ω).msc P ι i.1)
    (fun R ω => (D ω).hTil P ι R) (fun R ω => impCoef R (A ω)) (fun R ω => impCoef R (B ω))
    (fun i ω => (D ω).msc P ι i.1 ^ 2) (fun ω => (D ω).majU_majorana _) even_card
    (fun ω i => (D ω).msc_ne (hI ω) i.1) (fun _ _ _ => rfl)
    (fun ω R hR => (D ω).coef_Ham_rot (hI ω) (Finset.mem_powerset.mp hR))
    (fun ω R _ => (D ω).coef_imp_scl _ (A ω) R) (fun ω R _ => (D ω).coef_imp_scl _ (B ω) R) N
    (fun ω j hj => (D ω).adj_mem (hev ω) (hP ω) (A ω) hj)
    (by rw [card_frameSet, pow_mul]; exact h4Z) (by rw [card_frameSet]; exact hmM) hNZ
  have hin : statInS T (fun R ω => (D ω).hTil P ι R) (fun R ω => impCoef R (A ω))
      (fun R ω => impCoef R (B ω)) (fun i ω => (D ω).msc P ι i.1 ^ 2) ⊆ S₆ := by
    rintro z (⟨R, hR, rfl | rfl | rfl⟩ | ⟨i, hi, rfl⟩)
    · exact s6 (s5 (g4 ⟨R, hR, rfl⟩))
    · exact s6 (g5 ⟨R, hR, Or.inl rfl⟩)
    · exact s6 (g5 ⟨R, hR, Or.inr rfl⟩)
    · exact g6 ⟨i, hi, rfl⟩
  refine ((hS.sub hin subset_rfl).bind (c' := 20) fun S₇ s7 g7 => ?_).le (by norm_num)
  have sub : compIn D A B ι N w õ ⊆ S₇ :=
    s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))
  have hcard : (frameSet (m := m) ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]; exact h4Z
  have he : SC Z μ S₇ {fun ω => ∑ k ∈ Finset.range (N + 1), w k ω * ∑ S ∈ T.powerset,
      (staticCoef (D ω).Ham (imp (A ω)) (imp (B ω)) ((D ω).majU ((D ω).rot P ι (hI ω))) k S /
        (D ω).scl P ι S) * õ S ω} 12 :=
    sc_sum (S := S₇) (c := 8) (e := 1) (Finset.range (N + 1))
      (f := fun k ω => w k ω * ∑ S ∈ T.powerset, (staticCoef (D ω).Ham (imp (A ω)) (imp (B ω))
        ((D ω).majU ((D ω).rot P ι (hI ω))) k S / (D ω).scl P ι S) * õ S ω)
      (by rw [Finset.card_range, pow_one]; exact hNZ) fun k hk => by
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (SC.mem (sub (Or.inl (Or.inr ⟨k, hk', rfl⟩)))).mul (sc_sum (S := S₇) (c := 1) (e := 1)
          T.powerset (f := fun S ω => (staticCoef (D ω).Ham (imp (A ω)) (imp (B ω))
            ((D ω).majU ((D ω).rot P ι (hI ω))) k S / (D ω).scl P ι S) * õ S ω) hcard
            fun S hS => sc_mul (g7 ⟨k, hk', S, hS, rfl⟩) (sub (Or.inr ⟨S, hS, rfl⟩)))
  refine he.mono subset_rfl ?_ (by norm_num)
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

end ImpurityComplexity

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Majorana Arith Exchange
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)] {m L N M : ℕ}
  (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)

/-- **From the runs to the correlator.** If the values `z S` of the monomials are computed by
    programs of size `c`, the estimate `corrEst` is computed by one of size `c + 500`. -/
theorem sc_from_runs (hLZ : L + 1 ≤ Z) (hmZ : m ≤ Z) (hMZ : M ≤ Z) (hNZ : N + 1 ≤ Z) (hμ1 : μ ≤ 1)
    (hPG : ∀ ω k, μ ≤ ‖(D ω).gsv P k‖ ^ 2)
    (hPG2 : ∀ ω k k', μ ≤ ‖(D ω).gsv P k‖ ^ 2 * ‖(D ω).gsv P k'‖ ^ 2) (h2Z : 2 ^ m ≤ Z)
    (h4Z : 4 ^ (m + M) ≤ Z) (hmM : 2 * (m + M) ≤ Z) {S₀ : Set (Ω → ℂ)}
    (hev : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
    (hP : ∀ ω, (D ω).Pivots P) (w : ℕ → Ω → ℂ)
    (z : Finset ((Fin m ⊕ Fin L) × Fin 2) → Ω → ℂ) (h1 : modelIn D A B ⊆ S₀)
    (h2 : weightIn N w ⊆ S₀) {c : ℕ}
    (h3 : ∀ S ∈ (frameSet (m := m) ι).powerset, SC Z μ S₀ {z S} c) :
    SC Z μ S₀ {fun ω => corrEst (D ω) (A ω) (B ω) P (hP ω) ι (fun k => w k ω) fun S => z S ω}
      (c + 500) := by
  have hnrm : ∀ ω k, ‖(D ω).nrm P k‖ = ‖(D ω).gsv P k‖ ^ 2 := fun ω k => by
    rw [nrm_eq, norm_pow, Complex.norm_real, norm_norm]
  have hcard : (frameSet (m := m) ι).powerset.card ≤ Z ^ 1 := by
    rw [Finset.card_powerset, card_frameSet, pow_mul, pow_one]; exact h4Z
  refine (((SC.biUnion (frameSet (m := m) ι).powerset (T := fun S => {z S}) hcard h3).union
    (sc_scales D A B hLZ hμ1 P ι (fun ω => (hP ω).indep) hMZ (by omega) hPG h4Z hmM h1)).bind
      (c' := 420) fun S₁ s1 g1 => ?_).le (by omega)
  refine ((SC.biUnion (S := S₁) (c := 1) (frameSet (m := m) ι).powerset
    (T := fun S => {fun ω => (D ω).scl P ι S * z S ω}) hcard fun S hS =>
      sc_mul (g1 (Or.inr ⟨S, hS, rfl⟩)) (g1 (Or.inl (Set.mem_biUnion hS rfl)))).bind (c' := 400)
        fun S₂ s2 g2 => ?_).le (by norm_num)
  refine (sc_theorem_five_computed D A B P ι hLZ hmZ hMZ (fun ω k k' => by
    rw [norm_mul, hnrm, hnrm]; exact hPG2 ω k k') (fun ω k => by rw [hnrm]; exact hPG ω k) hPG hNZ
      h2Z h4Z hmM hev hP w z).sub ?_ subset_rfl
  rintro f ((hf | ⟨k, hk, rfl⟩) | ⟨S, hS, rfl⟩)
  · exact s2 (s1 (h1 hf))
  · exact s2 (s1 (h2 ⟨k, hk, rfl⟩))
  · exact g2 (Set.mem_biUnion hS rfl)

end ImpurityComplexity.Jiang
