import ImpurityComplexity.StaticsTheorem
import ImpurityComplexity.ArithmeticCost

/-!
# Operation count for the statics reduction

On the span of the monomials `γ_S`, `S ⊆ T`, the commutator with `H` and the right multiplication
by `B` act on coefficient vectors by matrices whose entries are `±1`, `0` or `±2` times the
coefficients of `H` and `B` on `T` (`cvec_adj`, `cvec_mul`). Hence the coefficients
`staticCoef k S` of `ad_H^k(A) B / k!`, `k ≤ N`, `S ⊆ T`, follow from the `3 · 2^|T|` coefficients
of `H`, `A` and `B` on `T` in at most `9 (N + 1) 4^|T|` arithmetic operations (`cost_staticCoef`),
and the estimate of Theorem 5 from them, the oracle answers and the weights in at most
`(N + 1) (2 · 2^|T| + 4) + 1` more (`cost_estimate`).
-/

namespace ImpurityComplexity

set_option linter.unusedSectionVars false

open Matrix Majorana Arith
open scoped Matrix.Norms.L2Operator

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The sign in `coef_mul_mono`. -/
noncomputable def rsgn (S S' : Finset κ) : ℂ := csgn S' * msgn S S' * csgn (symmDiff S' S)

/-- The sign in `coef_mono_mul`. -/
noncomputable def lsgn' (S S' : Finset κ) : ℂ := csgn S' * msgn S' S * csgn (symmDiff S S')

lemma IsSign.mem_gauss {s : ℂ} (h : IsSign s) : s ∈ gauss := by
  rcases h with rfl | rfl
  · exact gauss.one_mem
  · exact gauss.neg_mem gauss.one_mem

lemma rsgn_sign (S S' : Finset κ) : IsSign (rsgn S S') :=
  ((csgn_sign _).mul (msgn_sign _ _)).mul (csgn_sign _)

lemma lsgn'_sign (S S' : Finset κ) : IsSign (lsgn' S S') :=
  ((csgn_sign _).mul (msgn_sign _ _)).mul (csgn_sign _)

section Coef

variable {γ : κ → Matrix n n ℂ}

lemma coef_add (S : Finset κ) (X Y : Matrix n n ℂ) :
    coef γ S (X + Y) = coef γ S X + coef γ S Y := by
  rw [coef, coef, coef, Matrix.mul_add, trace_add, add_div]

lemma coef_sub (S : Finset κ) (X Y : Matrix n n ℂ) :
    coef γ S (X - Y) = coef γ S X - coef γ S Y := by
  rw [coef, coef, coef, Matrix.mul_sub, trace_sub, sub_div]

lemma coef_smul (S : Finset κ) (c : ℂ) (X : Matrix n n ℂ) : coef γ S (c • X) = c * coef γ S X := by
  rw [coef, coef, mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

lemma coef_sum {ι : Type*} (s : Finset ι) (S : Finset κ) (X : ι → Matrix n n ℂ) :
    coef γ S (∑ i ∈ s, X i) = ∑ i ∈ s, coef γ S (X i) := by
  rw [coef, Matrix.mul_sum, trace_sum, Finset.sum_div]; rfl

variable (hγ : IsMajorana γ)
include hγ

lemma mono_eq_csgn (R : Finset κ) : mono γ R = csgn R • (mono γ R)ᴴ := by
  rw [hγ.conjTranspose_mono, smul_smul, (csgn_sign R).mul_self, one_smul]

/-- `Tr (γ_{S'}† X γ_S) / d = ± c_{S ∆ S'}(X)`. -/
lemma coef_mul_mono (X : Matrix n n ℂ) (S S' : Finset κ) :
    coef γ S' (X * mono γ S) = rsgn S S' * coef γ (symmDiff S S') X := by
  have e : mono γ S * (mono γ S')ᴴ = rsgn S S' • (mono γ (symmDiff S' S))ᴴ := by
    rw [hγ.conjTranspose_mono S', mul_smul_comm, hγ.mono_mul_mono, smul_smul]
    conv_lhs => rw [mono_eq_csgn hγ (symmDiff S' S)]
    rw [smul_smul, rsgn]
  have h1 : ((mono γ S')ᴴ * (X * mono γ S)).trace = ((mono γ S * (mono γ S')ᴴ) * X).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [coef, coef, h1, e, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc, symmDiff_comm]

/-- `Tr (γ_{S'}† γ_S X) / d = ± c_{S ∆ S'}(X)`. -/
lemma coef_mono_mul (X : Matrix n n ℂ) (S S' : Finset κ) :
    coef γ S' (mono γ S * X) = lsgn' S S' * coef γ (symmDiff S S') X := by
  have e : (mono γ S')ᴴ * mono γ S = lsgn' S S' • (mono γ (symmDiff S S'))ᴴ := by
    rw [hγ.conjTranspose_mono S', smul_mul_assoc, hγ.mono_mul_mono, smul_smul]
    conv_lhs => rw [mono_eq_csgn hγ (symmDiff S S')]
    rw [smul_smul, lsgn']
  rw [coef, coef, ← Matrix.mul_assoc, e, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]

end Coef

/-! ## Coefficient vectors -/

/-- The coefficients of `X` on the monomials of `T`. -/
noncomputable def cvec (γ : κ → Matrix n n ℂ) (T : Finset κ) (X : Matrix n n ℂ) : T.powerset → ℂ :=
  fun S => coef γ S.1 X

/-- The matrix of `ad_H` on the monomials of `T`, from the coefficients `h` of `H`. -/
noncomputable def adMat (T : Finset κ) (h : Finset κ → ℂ) : Matrix T.powerset T.powerset ℂ :=
  fun S' S => (rsgn S.1 S'.1 - lsgn' S.1 S'.1) * h (symmDiff S.1 S'.1)

/-- The matrix of the right multiplication by `B`, from the coefficients `b` of `B`. -/
noncomputable def mulMat (T : Finset κ) (b : Finset κ → ℂ) : Matrix T.powerset T.powerset ℂ :=
  fun S' S => lsgn' S.1 S'.1 * b (symmDiff S.1 S'.1)

variable [Nonempty n] {γ : κ → Matrix n n ℂ} (hγ : IsMajorana γ) (hκ : Even (Fintype.card κ))
include hγ hκ

/-- **The commutator on coefficient vectors.** -/
lemma cvec_adj {T : Finset κ} {X : Matrix n n ℂ} (hX : X ∈ monoSpan γ T) (H : Matrix n n ℂ) :
    cvec γ T (ImpurityModel.adj H X) = adMat T (fun R => coef γ R H) *ᵥ cvec γ T X := by
  funext S'
  have e := hγ.expansion hκ hX
  rw [cvec, ImpurityModel.adj_apply]
  conv_lhs => rw [e]
  rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, coef_sum, mulVec, dotProduct,
    ← Finset.sum_coe_sort T.powerset]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, coef_smul, coef_sub, coef_mul_mono hγ,
    coef_mono_mul hγ, adMat, cvec]
  ring

/-- **The right multiplication on coefficient vectors.** -/
lemma cvec_mul {T : Finset κ} {X : Matrix n n ℂ} (hX : X ∈ monoSpan γ T) (B : Matrix n n ℂ) :
    cvec γ T (X * B) = mulMat T (fun R => coef γ R B) *ᵥ cvec γ T X := by
  funext S'
  have e := hγ.expansion hκ hX
  rw [cvec]
  conv_lhs => rw [e]
  rw [Finset.sum_mul, coef_sum, mulVec, dotProduct]
  rw [← Finset.sum_coe_sort T.powerset]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_mul_assoc, coef_smul, coef_mono_mul hγ, mulMat, cvec]
  ring

omit hγ hκ

/-! ## The program -/

section Program

variable {Ω : Type*} (H A B : Ω → Matrix n n ℂ) (γ : Ω → κ → Matrix n n ℂ) (T : Finset κ)

/-- The inputs: the coefficients of `H`, `A` and `B` on the monomials of `T`. -/
noncomputable def statIn : Set (Ω → ℂ) :=
  vEnt (fun ω => cvec (γ ω) T (H ω)) ∪ vEnt (fun ω => cvec (γ ω) T (A ω)) ∪
    vEnt (fun ω => cvec (γ ω) T (B ω))

/-- The coefficients `staticCoef k S`, `k ≤ N`, `S ⊆ T`. -/
noncomputable def statOut (N : ℕ) : Set (Ω → ℂ) :=
  {z | ∃ k ≤ N, ∃ S ∈ T.powerset, z = fun ω => staticCoef (H ω) (A ω) (B ω) (γ ω) k S}

lemma symmDiff_mem_powerset {S S' : Finset κ} (hS : S ∈ T.powerset) (hS' : S' ∈ T.powerset) :
    symmDiff S S' ∈ T.powerset := by
  rw [Finset.mem_powerset] at *
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ⟨h, -⟩ | ⟨h, -⟩
  exacts [hS h, hS' h]

lemma card_powerset_type : Fintype.card T.powerset = 2 ^ T.card := by
  rw [Fintype.card_coe, Finset.card_powerset]

/-- **Operation count for the static coefficients.** If the frame contains `ad_H^j(A)`, `j ≤ N`,
    for every instance, all `staticCoef k S`, `k ≤ N`, `S ⊆ T`, are computed from the coefficients
    of `H`, `A` and `B` on `T` in at most `9 (N + 1) 4^|T|` operations. -/
theorem cost_staticCoef (hγ : ∀ ω, IsMajorana (γ ω)) (hκ : Even (Fintype.card κ))
    (N : ℕ) (hT : ∀ ω, ∀ j ≤ N, (ImpurityModel.adj (H ω) ^ j) (A ω) ∈ monoSpan (γ ω) T) :
    Computes (statIn H A B γ T) (statOut H A B γ T N) (9 * (N + 1) * 4 ^ T.card) := by
  set P := Fintype.card T.powerset with hP
  have hP2 : P = 2 ^ T.card := card_powerset_type T
  clear_value P
  let c : ℕ → Ω → T.powerset → ℂ := fun j ω => cvec (γ ω) T ((ImpurityModel.adj (H ω) ^ j) (A ω))
  let D : Ω → Matrix T.powerset T.powerset ℂ := fun ω => adMat T (fun R => coef (γ ω) R (H ω))
  let Bm : Ω → Matrix T.powerset T.powerset ℂ := fun ω => mulMat T (fun R => coef (γ ω) R (B ω))
  have hH : ∀ R : Finset κ, R ∈ T.powerset → (fun ω => coef (γ ω) R (H ω)) ∈ statIn H A B γ T :=
    fun R hR => Or.inl (Or.inl ⟨⟨R, hR⟩, rfl⟩)
  have hB : ∀ R : Finset κ, R ∈ T.powerset → (fun ω => coef (γ ω) R (B ω)) ∈ statIn H A B γ T :=
    fun R hR => Or.inr ⟨⟨R, hR⟩, rfl⟩
  -- the two matrices
  have m1 : Computes (statIn H A B γ T) (mEnt D) (P * P * 2) := by
    have := Computes.range (S := statIn H A B γ T) (k := 2)
      (f := fun (p : T.powerset × T.powerset) ω => D ω p.1 p.2) fun p => by
        have h := (cost_gauss (S := statIn H A B γ T)
          (gauss.sub_mem (IsSign.mem_gauss (rsgn_sign p.2.1 p.1.1))
          (IsSign.mem_gauss (lsgn'_sign p.2.1 p.1.1)))).mul (Computes.of_subset (sub_single.mpr
          (hH _ (symmDiff_mem_powerset T p.2.2 p.1.2))) 0)
        exact h
    rwa [Fintype.card_prod, ← hP] at this
  have m2 : Computes (statIn H A B γ T) (mEnt Bm) (P * P * 2) := by
    have := Computes.range (S := statIn H A B γ T) (k := 2)
      (f := fun (p : T.powerset × T.powerset) ω => Bm ω p.1 p.2) fun p => by
        have h := (cost_gauss (S := statIn H A B γ T)
          (IsSign.mem_gauss (lsgn'_sign p.2.1 p.1.1))).mul
          (Computes.of_subset (sub_single.mpr (hB _ (symmDiff_mem_powerset T p.2.2 p.1.2))) 0)
        exact h
    rwa [Fintype.card_prod, ← hP] at this
  -- the recursion
  have hrec : ∀ j < N, ∀ ω, c (j + 1) ω = D ω *ᵥ c j ω := by
    intro j hj ω
    have h := cvec_adj (hγ ω) hκ (hT ω j hj.le) (H ω)
    rw [← h]
    show cvec _ _ _ = cvec _ _ _
    rw [pow_succ', mul_apply_eq_comp]
  have hout : ∀ k ≤ N, ∀ (S : T.powerset) ω, staticCoef (H ω) (A ω) (B ω) (γ ω) k S.1 =
      (((k.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (Bm ω *ᵥ c k ω) S := by
    intro k hk S ω
    have h := cvec_mul (hγ ω) hκ (hT ω k hk) (B ω)
    rw [← h, staticCoef, smul_mul_assoc, coef_smul]
    push_cast; rfl
  have hc0 : ∀ ω, c 0 ω = cvec (γ ω) T (A ω) := fun ω => by simp [c]
  clear_value c D Bm
  let Acc : ℕ → Set (Ω → ℂ) := fun j => {z | ∃ i ≤ j, z ∈ vEnt (c i)}
  refine ((m1.union m2).bind (k' := N * (P * (2 * P + 1)) + (N + 1) * P * (2 * P + 3))
    fun S₁ h1 h2 => ?_).le ?_
  · have hD : mEnt D ⊆ S₁ := fun z hz => h2 (Or.inl hz)
    have hBm : mEnt Bm ⊆ S₁ := fun z hz => h2 (Or.inr hz)
    have loop : Computes S₁ (Acc N) (N * (P * (2 * P + 1))) := by
      refine Computes.loop (T := Acc) N ?_ fun j hj S' hS' hAcc => ?_
      · rintro z ⟨i, hi, ⟨S, rfl⟩⟩
        obtain rfl : i = 0 := by omega
        exact h1 (Or.inl (Or.inr ⟨S, by
          funext ω; show cvec (γ ω) T (A ω) S = c 0 ω S; rw [hc0]⟩))
      · have hw : vEnt (c j) ⊆ S' := fun z hz => hAcc ⟨j, le_rfl, hz⟩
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
          show (D ω *ᵥ c j ω) S = c (j + 1) ω S
          rw [hrec j hj ω]
    refine loop.bind fun S₂ h12 hAcc => ?_
    have := Computes.range (S := S₂) (k := 2 * P + 3)
      (f := fun (p : Fin (N + 1) × T.powerset) ω =>
        (((p.1.1.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (Bm ω *ᵥ c p.1.1 ω) p.2) fun p => by
        have hv : vEnt (fun ω (S : T.powerset) => Bm ω p.2 S) ⊆ S₂ := by
          rintro _ ⟨S, rfl⟩; exact h12 (hBm ⟨(p.2, S), rfl⟩)
        have hw : vEnt (c p.1.1) ⊆ S₂ := fun z hz => hAcc ⟨p.1.1, by omega, hz⟩
        have h3 : Computes S₂ {fun ω => (((p.1.1.factorial : ℚ)⁻¹ : ℚ) : ℂ) *
            ((fun S => Bm ω p.2 S) ⬝ᵥ c p.1.1 ω)} (1 + ((2 * Fintype.card T.powerset + 1) + 1)) :=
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

/-- **Operation count for the estimate of Theorem 5.** From the static coefficients, the weights
    and the oracle answers, `∑_k w_k ∑_{S ⊆ T} c_{k,S} o_S` takes at most
    `(N + 1) (2 · 2^|T| + 3) + 1` operations. -/
theorem cost_estimate {S₀ : Set (Ω → ℂ)} (N : ℕ) (e : ℕ → Finset κ → Ω → ℂ)
    (w : ℕ → Ω → ℂ) (o : Finset κ → Ω → ℂ) (he : ∀ k ≤ N, ∀ S ∈ T.powerset, e k S ∈ S₀)
    (hw : ∀ k ≤ N, w k ∈ S₀) (ho : ∀ S ∈ T.powerset, o S ∈ S₀) :
    Computes S₀ {fun ω => ∑ k ∈ Finset.range (N + 1), w k ω * ∑ S ∈ T.powerset, e k S ω * o S ω}
      ((N + 1) * (2 * 2 ^ T.card + 3) + 1) := by
  have h := cost_sum (S := S₀) (k := 2 * 2 ^ T.card + 2) (Finset.range (N + 1))
    (f := fun k ω => w k ω * ∑ S ∈ T.powerset, e k S ω * o S ω) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have inner := cost_sum (S := S₀) (k := 1) T.powerset
        (f := fun S ω => e k S ω * o S ω) fun S hS => cost_mul (he k hk' S hS) (ho S hS)
      have := (Computes.of_subset (S := S₀) (sub_single.mpr (hw k hk')) 0).mul inner
      rw [Finset.card_powerset] at this
      exact this.le (by omega)
  rw [Finset.card_range] at h
  exact h.le (by ring_nf; omega)

/-- **Operation count for Theorem 5 relative to the oracle.** From the coefficients of `H`, `A`, `B`
    on `T`, the weights and the `2^|T|` oracle answers, the estimate of `theorem_five_oracle` takes
    at most `9 (N + 1) 4^|T| + (N + 1) (2 · 2^|T| + 3) + 1` operations. -/
theorem cost_theorem_five (hγ : ∀ ω, IsMajorana (γ ω))
    (hκ : Even (Fintype.card κ)) (N : ℕ)
    (hT : ∀ ω, ∀ j ≤ N, (ImpurityModel.adj (H ω) ^ j) (A ω) ∈ monoSpan (γ ω) T)
    (w : ℕ → Ω → ℂ) (o : Finset κ → Ω → ℂ) :
    Computes (statIn H A B γ T ∪ {z | ∃ k ≤ N, z = w k} ∪ {z | ∃ S ∈ T.powerset, z = o S})
      {fun ω => ∑ k ∈ Finset.range (N + 1),
        w k ω * staticEst (H ω) (A ω) (B ω) (γ ω) T (fun S => o S ω) k}
      (9 * (N + 1) * 4 ^ T.card + ((N + 1) * (2 * 2 ^ T.card + 3) + 1)) := by
  refine ((cost_staticCoef H A B γ T hγ hκ N hT).mono Set.subset_union_left
    subset_rfl le_rfl |>.mono Set.subset_union_left subset_rfl le_rfl).bind fun S₁ h1 h2 => ?_
  exact cost_estimate T N (fun k S ω => staticCoef (H ω) (A ω) (B ω) (γ ω) k S) w o
    (fun k hk S hS => h2 ⟨k, hk, S, hS, rfl⟩)
    (fun k hk => h1 (Or.inl (Or.inr ⟨k, hk, rfl⟩))) (fun S hS => h1 (Or.inr ⟨S, hS, rfl⟩))

end Program

end ImpurityComplexity
