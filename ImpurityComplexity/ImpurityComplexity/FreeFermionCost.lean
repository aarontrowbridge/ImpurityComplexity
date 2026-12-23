import ImpurityComplexity.Wick
import ImpurityComplexity.TaylorEvolution
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-!
# Computing Gaussian traces

Determinants are computed by Bird's division-free algorithm (`cost_det`, `n⁴ + O(n³)` steps),
`e^{c h}` by `N` steps of a Taylor polynomial of order `R` (`cost_expT`). `norm_det_sub_le`
bounds the change of a determinant under a change of the entries. `cost_gaussTrace`: one program
computes `Tr e^{-β Q(h)} = det (1 + e^{-β h})` up to `ε` for all Hermitian `h` with `‖h‖ ≤ J` and
`0 ≤ β ≤ B`, in a number of steps polynomial in `L`, `B J` and `log (1/ε)`. `cost_wick` does the
same for normalized imaginary-time correlations, through one bordered determinant and one division.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-! ## Matrix products, Taylor polynomials, powers -/

lemma cost_ent' {α β : Type*} [Fintype α] [Fintype β] {X : Ω → Matrix α β ℂ} {c : ℕ}
    (h : ∀ i j, Computes S {fun ω => X ω i j} c) :
    Computes S (mEnt X) (Fintype.card α * Fintype.card β * c) := by
  have := Computes.range (S := S) fun p : α × β => h p.1 p.2
  rwa [Fintype.card_prod] at this

lemma cost_mmul' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {X : Ω → Matrix α β ℂ}
    {Y : Ω → Matrix β γ ℂ} (hX : mEnt X ⊆ S) (hY : mEnt Y ⊆ S) :
    Computes S (mEnt fun ω => X ω * Y ω)
      (Fintype.card α * Fintype.card γ * (2 * Fintype.card β + 1)) :=
  cost_ent' fun i j => cost_dot (v := fun ω => X ω i) (w := fun ω k => Y ω k j)
    (vEnt_sub.mpr fun k => mEnt_sub.mp hX i k) (vEnt_sub.mpr fun k => mEnt_sub.mp hY k j)

lemma one_mem_gauss' {n : Type*} [DecidableEq n] (i j : n) : (1 : Matrix n n ℂ) i j ∈ gauss := by
  rw [Matrix.one_apply]; split_ifs
  exacts [gauss.one_mem, gauss.zero_mem]

lemma cost_one {n : ℕ} : Computes S (mEnt fun _ : Ω => (1 : Matrix (Fin n) (Fin n) ℂ)) (n * n) := by
  simpa using cost_ent' (S := S) (X := fun _ : Ω => (1 : Matrix (Fin n) (Fin n) ℂ)) (c := 1)
    fun i j => cost_gauss (one_mem_gauss' i j)

lemma cost_zeroM {n : ℕ} :
    Computes S (mEnt fun _ : Ω => (0 : Matrix (Fin n) (Fin n) ℂ)) (n * n) := by
  simpa using cost_ent' (S := S) (X := fun _ : Ω => (0 : Matrix (Fin n) (Fin n) ℂ)) (c := 1)
    fun i j => by simpa using cost_zero (S := S)

lemma cost_smulM {n : ℕ} {c : Ω → ℂ} {X : Ω → Matrix (Fin n) (Fin n) ℂ} (hc : c ∈ S)
    (hX : mEnt X ⊆ S) : Computes S (mEnt fun ω => c ω • X ω) (n * n) := by
  simpa using cost_ent' (S := S) (X := fun ω => c ω • X ω) (c := 1)
    fun i j => by simpa using cost_mul hc (mEnt_sub.mp hX i j)

lemma cost_maddM {n : ℕ} {X Y : Ω → Matrix (Fin n) (Fin n) ℂ} (hX : mEnt X ⊆ S)
    (hY : mEnt Y ⊆ S) : Computes S (mEnt fun ω => X ω + Y ω) (n * n) := by
  simpa using cost_ent' (S := S) (X := fun ω => X ω + Y ω) (c := 1)
    fun i j => by simpa using cost_add (mEnt_sub.mp hX i j) (mEnt_sub.mp hY i j)

/-- A Taylor polynomial of a matrix. -/
lemma cost_tayM {n : ℕ} {Y : Ω → Matrix (Fin n) (Fin n) ℂ} (hY : mEnt Y ⊆ S) (R : ℕ) :
    Computes S (mEnt fun ω => tay R (Y ω)) (2 * (n * n) + R * (3 * (n + 1) ^ 3)) := by
  let P : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun r ω => ((r.factorial : ℂ))⁻¹ • Y ω ^ r
  let V : ℕ → Set (Ω → ℂ) := fun r => mEnt (P r) ∪ mEnt fun ω => tay r (Y ω)
  have hP : ∀ r ω, P (r + 1) ω = (((1 / (r + 1) : ℚ) : ℂ)) • (Y ω * P r ω) := by
    intro r ω
    simp only [P, mul_smul_comm, smul_smul, pow_succ', Nat.factorial_succ]
    congr 1; push_cast; rw [mul_inv]; ring
  have h0 : Computes S (V 0) (n * n + n * n) := by
    refine (cost_one.union cost_zeroM).mono subset_rfl ?_ le_rfl
    refine Set.union_subset_union (le_of_eq ?_) (le_of_eq ?_)
    · simp [P]
    · simp [tay]
  have hstep : ∀ r, ∀ S', S ⊆ S' → V r ⊆ S' → Computes S' (V (r + 1)) (3 * (n + 1) ^ 3) := by
    intro r S' hS hV
    have g1 : mEnt (P r) ⊆ S' := fun x hx => hV (.inl hx)
    have g2 : mEnt (fun ω => tay r (Y ω)) ⊆ S' := fun x hx => hV (.inr hx)
    refine Computes.le ((cost_mmul' (hY.trans hS) g1).bind fun S₁ s1 t1 =>
      (cost_rat (S := S₁) (1 / (r + 1) : ℚ)).bind fun S₂ s2 t2 =>
      (cost_smulM (sub_single.mp t2) (t1.trans s2)).bind fun S₃ s3 t3 =>
      ((cost_maddM (g2.trans (s1.trans (s2.trans s3))) (g1.trans (s1.trans (s2.trans s3)))).union
        (Computes.of_subset t3 0)).mono subset_rfl ?_ le_rfl) ?_
    · intro x hx
      rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inr ⟨p, by simp only [hP]⟩
      · exact Or.inl ⟨p, by simp only [tay, Finset.sum_range_succ]; rfl⟩
    · simp only [Fintype.card_fin]; nlinarith
  refine (h0.bind fun S' s1 g1 => Computes.loop (T := V) R g1 fun j _ S'' s2 g2 =>
    hstep j S'' (s1.trans s2) g2).mono subset_rfl (fun x hx => Or.inr hx) (by ring_nf; omega)

/-- A power of a matrix. -/
lemma cost_powM {n : ℕ} {P : Ω → Matrix (Fin n) (Fin n) ℂ} (hP : mEnt P ⊆ S) (m : ℕ) :
    Computes S (mEnt fun ω => P ω ^ m) (n * n + m * (n * n * (2 * n + 1))) := by
  refine cost_one.bind fun S' s1 g1 =>
    Computes.loop (T := fun j => mEnt fun ω => P ω ^ j) m (by simpa using g1)
      fun j _ S'' s2 g2 => ?_
  have := cost_mmul' (hP.trans (s1.trans s2)) g2
  simp only [Fintype.card_fin, ← pow_succ'] at this
  exact this

/-- The Taylor approximation `(tay R (c h / N))^N` of `e^{c h}`. -/
noncomputable def expT {n : ℕ} (N R : ℕ) (c : ℂ) (h : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  tay R ((N : ℂ)⁻¹ • (c • h)) ^ N

lemma cost_expT {n : ℕ} {c : Ω → ℂ} {h : Ω → Matrix (Fin n) (Fin n) ℂ} (hc : c ∈ S)
    (hh : mEnt h ⊆ S) (N R : ℕ) : Computes S (mEnt fun ω => expT N R (c ω) (h ω))
      (2 + n * n + (2 * (n * n) + R * (3 * (n + 1) ^ 3)) +
        (n * n + N * (n * n * (2 * n + 1)))) := by
  have e : (fun ω => tay R ((((1 / N : ℚ) : ℂ) * c ω) • h ω)) =
      fun ω => tay R ((N : ℂ)⁻¹ • (c ω • h ω)) := by
    funext ω; rw [smul_smul]; push_cast; rw [one_div]
  refine Computes.le ((cost_rat (S := S) (1 / N : ℚ)).bind fun S₁ s1 t1 =>
    (cost_mul (sub_single.mp t1) (s1 hc)).bind fun S₂ s2 t2 =>
    (cost_smulM (sub_single.mp t2) (hh.trans (s1.trans s2))).bind fun S₃ s3 t3 =>
    (cost_tayM t3 R).bind fun S₄ s4 t4 => cost_powM (e ▸ t4) N) (by omega)

/-! ## Determinants -/

open BirdDet in
lemma cost_birdStep {n : ℕ} {A F : Ω → Matrix (Fin n) (Fin n) ℂ} (hA : mEnt A ⊆ S)
    (hF : mEnt F ⊆ S) :
    Computes S (mEnt fun ω => Spec.stepEntry (A ω) (F ω)) (n * n * (3 * n + 4)) := by
  have := cost_ent' (S := S) (X := fun ω => Spec.stepEntry (A ω) (F ω)) (c := 3 * n + 4)
    fun i j => by
      have e : (fun ω => Spec.stepEntry (A ω) (F ω) i j) = fun ω =>
          (∑ k ∈ Finset.Ioi i, F ω i k * A ω k j) - (∑ k ∈ Finset.Ioi i, F ω k k) * A ω i j := by
        funext ω; simp [Spec.stepEntry_eq]; ring
      rw [e]
      have hc : (Finset.Ioi i).card ≤ n := (Finset.card_le_univ _).trans (by simp)
      have c1 := cost_sum (S := S) (Finset.Ioi i) (f := fun k ω => F ω i k * A ω k j)
        fun k _ => cost_mul (mEnt_sub.mp hF i k) (mEnt_sub.mp hA k j)
      have c2 := cost_sum (S := S) (Finset.Ioi i) (f := fun k ω => F ω k k)
        fun k _ => Computes.of_subset (sub_single.mpr (mEnt_sub.mp hF k k)) 0
      refine (c1.bind fun S₁ s1 g1 => (c2.mono s1 subset_rfl le_rfl).bind fun S₂ s2 g2 =>
        (cost_mul (sub_single.mp g2) (s2 (s1 (mEnt_sub.mp hA i j)))).bind fun S₃ s3 g3 =>
        Computes.op (.sub (s3 (s2 (sub_single.mp g1))) (sub_single.mp g3))).le ?_
      omega
  simpa using this

lemma sumFrom_eq (n lo : ℕ) (f : ℕ → ℂ) :
    BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih =>
    rw [BirdDet.sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo => rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

lemma sumFrom_fin {n : ℕ} (i : Fin n) (f : ℕ → ℂ) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  calc _ = ∑ k ∈ Finset.Ico (i.val + 1) n, f k := by rw [sumFrom_eq]
    _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by congr; ext; aesop
    _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ k ∈ Finset.Ioi i, f k.val := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

lemma bird_iter {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) (i j : Fin n) :
    (BirdDet.stepEntry n M.toArray)^[t] (BirdDet.get n M.toArray) i j =
      (BirdDet.Spec.stepEntry M)^[t] M i j := by
  have hg : ∀ i j : Fin n, BirdDet.get n M.toArray i j = M i j := fun i j => by
    have := congrFun (congrFun (ofArray_eq_of_getD M.toArray M.size_toArray) i) j
    rw [ofArray_toArray] at this
    rw [this, BirdDet.get_eq]; rfl
  induction t generalizing i j with
  | zero => exact hg i j
  | succ t ih =>
    simp only [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
      sumFrom_fin, ih, hg, of_apply]

/-- Bird's algorithm computes the determinant. -/
lemma det_eq_bird {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    M.det = (-1) ^ k * (BirdDet.Spec.stepEntry M)^[k] M 0 0 := by
  have h := BirdDet.det_eq_birdDet M.toArray M.size_toArray
  rw [ofArray_toArray, BirdDet.birdDet_succ] at h
  rw [h, ← bird_iter M k 0 0]; rfl

/-- The number of steps of Bird's algorithm. -/
def detCost (n : ℕ) : ℕ := n * (n * n * (3 * n + 4)) + 2

/-- **Cost of a determinant**, by Bird's division-free algorithm. -/
theorem cost_det {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℂ} (hA : mEnt A ⊆ S) :
    Computes S {fun ω => (A ω).det} (detCost n) := by
  cases n with
  | zero =>
    refine Computes.le ?_ (show 1 ≤ detCost 0 by simp [detCost])
    simpa using cost_rat (S := S) 1
  | succ k =>
    have e : (fun ω => (A ω).det) = fun ω =>
        (-1 : ℂ) ^ k * (BirdDet.Spec.stepEntry (A ω))^[k] (A ω) 0 0 := by
      funext ω; exact det_eq_bird (A ω)
    rw [e]
    have h1 : Computes S (mEnt fun ω => (BirdDet.Spec.stepEntry (A ω))^[k] (A ω))
        (k * ((k + 1) * (k + 1) * (3 * (k + 1) + 4))) := by
      refine Computes.loop (T := fun j => mEnt fun ω => (BirdDet.Spec.stepEntry (A ω))^[j] (A ω))
        k (by simpa using hA) fun j _ S' s1 g1 => ?_
      simp only [Function.iterate_succ_apply']
      exact cost_birdStep (hA.trans s1) g1
    have hg : (-1 : ℂ) ^ k ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) k
    refine (h1.bind fun S' s1 g1 => (cost_gauss (S := S') hg).bind fun S'' s2 g2 =>
      cost_mul (sub_single.mp g2) (s2 (mEnt_sub.mp g1 0 0))).le ?_
    simp only [detCost]; nlinarith

/-! ## Change of a determinant -/

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {x y : ι → ℂ} {a δ : ℝ} (ha : 1 ≤ a)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ a) (hy : ∀ i ∈ s, ‖y i‖ ≤ a) (hxy : ∀ i ∈ s, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ s.card * a ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
    have h1 := hx j (Finset.mem_insert_self j s)
    have h3 := hxy j (Finset.mem_insert_self j s)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans h3
    have hq : ‖∏ i ∈ s, y i‖ ≤ a ^ s.card := by
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        fun i hi => hy i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    have ha0 : 0 ≤ a := by linarith
    have hpow : a ^ s.card ≤ a ^ (s.card + 1) := pow_le_pow_right₀ ha (Nat.le_succ _)
    calc _ ≤ a * (s.card * a ^ s.card * δ) + δ * a ^ s.card := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul h1 ih' (norm_nonneg _) ha0
          · exact mul_le_mul h3 hq (norm_nonneg _) hδ
      _ ≤ a * (s.card * a ^ s.card * δ) + δ * a ^ (s.card + 1) := by gcongr
      _ = _ := by push_cast; ring

/-- **Change of a determinant.** If all entries of `A` and `B` are at most `a ≥ 1` and differ
    by at most `δ`, then `|det A - det B| ≤ n! n a^n δ`. -/
lemma norm_det_sub_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {a δ : ℝ}
    (ha : 1 ≤ a) (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ a)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖A.det - B.det‖ ≤ (Fintype.card n).factorial * (Fintype.card n * a ^ Fintype.card n * δ) := by
  rw [det_apply', det_apply', ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i -
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, B (σ i) i‖ ≤
      Fintype.card n * a ^ Fintype.card n * δ := by
    intro σ
    rw [← mul_sub, norm_mul]
    have hs : ‖((σ.sign : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul]
    simpa using norm_prod_sub_prod_le Finset.univ ha (fun i _ => hA (σ i) i)
      (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
  refine (Finset.sum_le_sum fun σ _ => h σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-! ## The Gaussian trace -/

/-- The order of the Taylor polynomials for the Gaussian trace. -/
noncomputable def gtOrder (L : ℕ) (a ε : ℝ) : ℝ :=
  (L + 1) ^ 2 + (L + 2) * (a + 1) + Real.log (1 / ε)

lemma exp_le_factorial {Λ : ℝ} (hΛ : 0 ≤ Λ) {R : ℕ} (hR : 2 * Λ + 1 ≤ R) :
    Real.exp Λ ≤ R.factorial := by
  have c1 := two_pow_le_factorial R
  have c2 : 2 * Real.exp Λ ≤ 2 ^ R := by
    have d1 : (2 : ℝ) ^ R = Real.exp (Real.log 2 * R) := by
      rw [Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    have d2 : 2 * Real.exp Λ = Real.exp (Real.log 2 + Λ) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [d1, d2]
    refine Real.exp_le_exp.mpr ?_
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
    nlinarith
  linarith

lemma gtOrder_spec {L N R : ℕ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (N : ℝ) ≤ a + 2) (hR : 2 * gtOrder L a ε + 1 ≤ R) :
    0 ≤ gtOrder L a ε ∧
      (L.factorial : ℝ) * (L * (1 + Real.exp a) ^ L * (N / R.factorial * Real.exp a)) ≤ ε := by
  set Λ := gtOrder L a ε with hΛ
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, gtOrder]; positivity
  refine ⟨hΛ0, ?_⟩
  have hL : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  have h1 : (L.factorial : ℝ) * L ≤ Real.exp (L * (L + 1)) := by
    have f1 : (L.factorial : ℝ) ≤ (L : ℝ) ^ L := by exact_mod_cast Nat.factorial_le_pow L
    calc (L.factorial : ℝ) * L ≤ (L : ℝ) ^ L * L := by gcongr
      _ = (L : ℝ) ^ (L + 1) := by ring
      _ ≤ Real.exp L ^ (L + 1) := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (1 + Real.exp a) ^ L ≤ Real.exp (L * (a + 1)) := by
    have : 1 + Real.exp a ≤ Real.exp (a + 1) := by
      rw [Real.exp_add]
      have := Real.one_le_exp ha
      nlinarith
    calc (1 + Real.exp a) ^ L ≤ Real.exp (a + 1) ^ L := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]
  have h3 : (N : ℝ) ≤ Real.exp (a + 1) := by linarith [Real.add_one_le_exp (a + 1)]
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have hR' := exp_le_factorial hΛ0 hR
  have e1 : Real.exp Λ = Real.exp ((L + 1) ^ 2 + (L + 2) * (a + 1)) * (1 / ε) := by
    rw [hΛ, gtOrder, Real.exp_add, Real.exp_log (by positivity)]
  have h4 : (L.factorial : ℝ) * (L * (1 + Real.exp a) ^ L * (N * Real.exp a)) ≤
      Real.exp ((L + 1) ^ 2 + (L + 2) * (a + 1)) := by
    calc (L.factorial : ℝ) * (L * (1 + Real.exp a) ^ L * (N * Real.exp a)) =
          ((L.factorial : ℝ) * L) * (1 + Real.exp a) ^ L * N * Real.exp a := by ring
      _ ≤ Real.exp (L * (L + 1)) * Real.exp (L * (a + 1)) * Real.exp (a + 1) * Real.exp a := by
          gcongr
      _ = Real.exp (L * (L + 1) + L * (a + 1) + (a + 1) + a) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  calc (L.factorial : ℝ) * (L * (1 + Real.exp a) ^ L * (N / R.factorial * Real.exp a)) =
        (L.factorial : ℝ) * (L * (1 + Real.exp a) ^ L * (N * Real.exp a)) / R.factorial := by
        ring
    _ ≤ Real.exp ((L + 1) ^ 2 + (L + 2) * (a + 1)) / Real.exp Λ := by
        gcongr
    _ = ε := by rw [e1]; field_simp

/-- **Cost of the Gaussian trace.** For Hermitian `h` with `‖h‖ ≤ J` and `0 ≤ β ≤ B`, one program
    computes `Tr e^{-β Q(h)} = det (1 + e^{-β h})` up to `ε` for all instances at once, from the
    entries of `h` and `β`, in at most `10 (L + 1)⁴ (B J + Λ + 4)` steps with
    `Λ = (L + 1)² + (L + 2) (B J + 1) + log (1/ε)`. -/
theorem cost_gaussTrace {L : ℕ} (hL : 0 < L) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : ∀ ω, (h ω).IsHermitian) (hhJ : ∀ ω, ‖h ω‖ ≤ J) (hβ : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (mEnt h ∪ {fun ω => (β ω : ℂ)}) {z} k ∧
      (k : ℝ) ≤ 10 * (L + 1) ^ 4 * (B * J + gtOrder L (B * J) ε + 4) ∧
      ∀ ω, ‖z ω - trace (exp (-((β ω : ℂ) • quad (h ω))))‖ ≤ ε := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set a := B * J with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hJ
  set Λ := gtOrder L a ε with hΛ
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ⌉₊ + 1 with hR
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := gtOrder_spec (L := L) ha0 hε hε1 hN2 hR1
  have hR2 : (R : ℝ) ≤ 2 * Λ + 2 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by positivity)]
  set S₀ := mEnt h ∪ {fun ω => (β ω : ℂ)}
  refine ⟨fun ω => (1 + expT N R (-(β ω : ℂ)) (h ω)).det,
    2 + (2 + L * L + (2 * (L * L) + R * (3 * (L + 1) ^ 3)) +
      (L * L + N * (L * L * (2 * L + 1)))) + (L * L + (L * L + detCost L)), ?_, ?_, fun ω => ?_⟩
  · refine Computes.le ((Computes.neg (Computes.of_subset (S := S₀) (T := {fun ω => (β ω : ℂ)})
      Set.subset_union_right 0)).bind fun S₁ s1 t1 =>
      (cost_expT (sub_single.mp t1) (Set.subset_union_left.trans s1) N R).bind fun S₂ s2 t2 =>
      (cost_one (S := S₂)).bind fun S₃ s3 t3 => (cost_maddM t3 (t2.trans s3)).bind
      fun S₄ s4 t4 => cost_det t4) (by omega)
  · have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
    have hc1 : (1 : ℝ) ≤ (L + 1) := by linarith
    have hc : (L : ℝ) + 1 ≤ (L + 1) ^ 4 := by
      nlinarith [pow_le_pow_right₀ hc1 (show 1 ≤ 4 by norm_num)]
    simp only [detCost]
    push_cast
    nlinarith [pow_le_pow_right₀ hc1 (show 2 ≤ 4 by norm_num),
      pow_le_pow_right₀ hc1 (show 3 ≤ 4 by norm_num), mul_nonneg hΛ0 hL0, mul_nonneg ha0 hL0,
      mul_nonneg (mul_nonneg hΛ0 hL0) hL0, mul_nonneg (mul_nonneg ha0 hL0) hL0,
      mul_nonneg (mul_nonneg (mul_nonneg hΛ0 hL0) hL0) hL0,
      mul_nonneg (mul_nonneg (mul_nonneg ha0 hL0) hL0) hL0]
  · obtain ⟨hb0, hb1⟩ := hβ ω
    have hy : ‖(-(β ω : ℂ)) • h ω‖ ≤ a := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]
      exact (mul_le_mul hb1 (hhJ ω) (norm_nonneg _) hB)
    obtain ⟨t1, t2⟩ := norm_exp_sub_tay_pow (Nat.succ_ne_zero _) R hy hN1
    have t0 : ‖exp ((-(β ω : ℂ)) • h ω)‖ ≤ Real.exp a :=
      (ModeWords.norm_exp_le' _).trans (Real.exp_le_exp.mpr hy)
    rw [Free.trace_exp_quad (hh ω), ← neg_smul]
    have hdet := norm_det_sub_le (A := 1 + expT N R (-(β ω : ℂ)) (h ω))
      (B := 1 + exp ((-(β ω : ℂ)) • h ω)) (a := 1 + Real.exp a)
      (δ := N / R.factorial * Real.exp a) (by linarith [Real.exp_pos a])
      (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    · rw [Fintype.card_fin] at hdet
      exact hdet.trans hmain
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_apply_le_l2_opNorm _ i j).trans t1))
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_apply_le_l2_opNorm _ i j).trans t0))
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    · rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub, ← Matrix.sub_apply]
      exact (norm_apply_le_l2_opNorm _ i j).trans (by rw [norm_sub_rev]; exact t2)

/-! ## Correlations -/

lemma factorial_mul_le_exp (n : ℕ) : (n.factorial : ℝ) * n ≤ Real.exp (n * (n + 1)) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have f1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc (n.factorial : ℝ) * n ≤ (n : ℝ) ^ n * n := by gcongr
    _ = (n : ℝ) ^ (n + 1) := by ring
    _ ≤ Real.exp n ^ (n + 1) := by gcongr
    _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf

lemma one_add_exp_le (a : ℝ) (ha : 0 ≤ a) : Real.exp a + 1 ≤ Real.exp (a + 1) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  have := Real.one_le_exp ha
  nlinarith

lemma cost_rows {r n : ℕ} {W : Ω → ℕ → Fin n → ℂ} {c : ℕ}
    (h : ∀ k : Fin r, Computes S (vEnt fun ω => W ω k) c) :
    Computes S (mEnt fun ω => of fun (k : Fin r) q => W ω k q) (r * c) := by
  refine (Computes.biUnion Finset.univ fun k _ => h k).mono subset_rfl ?_ (by simp)
  rintro _ ⟨⟨k, q⟩, rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨k, Finset.mem_univ _, q, rfl⟩

lemma norm_dot_le {n : Type*} [Fintype n] {x y : n → ℂ} {a c : ℝ} (hx : ∀ i, ‖x i‖ ≤ a)
    (hy : ∀ i, ‖y i‖ ≤ c) (ha : 0 ≤ a) : ‖x ⬝ᵥ y‖ ≤ Fintype.card n * (a * c) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : n, a * c := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul (hx i) (hy i) (norm_nonneg _) ha
    _ = _ := by simp

lemma norm_dot_sub_le {n : Type*} [Fintype n] {x x' y y' : n → ℂ} {b d : ℝ}
    (hx' : ∀ i, ‖x' i‖ ≤ b) (hy : ∀ i, ‖y i‖ ≤ b) (hxx : ∀ i, ‖x i - x' i‖ ≤ d)
    (hyy : ∀ i, ‖y i - y' i‖ ≤ d) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ‖x ⬝ᵥ y - x' ⬝ᵥ y'‖ ≤ Fintype.card n * (2 * b * d) := by
  rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i, ‖x i * y i - x' i * y' i‖ ≤ 2 * b * d := fun i => by
    have e : x i * y i - x' i * y' i = (x i - x' i) * y i + x' i * (y i - y' i) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul (hxx i) (hy i) (norm_nonneg _) hd,
      mul_le_mul (hx' i) (hyy i) (norm_nonneg _) hb]
  calc _ ≤ ∑ _i : n, 2 * b * d := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp

lemma norm_one_apply_le {n : Type*} [DecidableEq n] (i j : n) :
    ‖(1 : Matrix n n ℂ) i j‖ ≤ 1 := by
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

lemma bord_bounds {L r : ℕ} (p : List Bool) {M M' : Matrix (Fin L) (Fin L) ℂ}
    {U U' V V' : ℕ → Fin L → ℂ} {e δ b d A δ₂ : ℝ}
    (hM : ∀ i j, ‖M i j‖ ≤ e) (hM' : ∀ i j, ‖M' i j‖ ≤ e) (hMM : ∀ i j, ‖M i j - M' i j‖ ≤ δ)
    (hU : ∀ (k : Fin r) q, ‖U k q‖ ≤ b) (hU' : ∀ (k : Fin r) q, ‖U' k q‖ ≤ b)
    (hV : ∀ (l : Fin r) q, ‖V l q‖ ≤ b) (hV' : ∀ (l : Fin r) q, ‖V' l q‖ ≤ b)
    (hUU : ∀ (k : Fin r) q, ‖U k q - U' k q‖ ≤ d) (hVV : ∀ (l : Fin r) q, ‖V l q - V' l q‖ ≤ d)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h1 : 1 + e ≤ A) (h2 : b ≤ A) (h3 : L * (b * b) ≤ A)
    (h4 : δ ≤ δ₂) (h5 : d ≤ δ₂) (h6 : L * (2 * b * d) ≤ δ₂) (x y : Fin L ⊕ Fin r) :
    ‖Free.bord M p U V r x y‖ ≤ A ∧ ‖Free.bord M' p U' V' r x y‖ ≤ A ∧
      ‖Free.bord M p U V r x y - Free.bord M' p U' V' r x y‖ ≤ δ₂ := by
  rcases x with i | k <;> rcases y with j | l <;>
    simp only [Free.bord, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, transpose_apply, of_apply, Matrix.add_apply]
  · refine ⟨(norm_add_le _ _).trans ?_, (norm_add_le _ _).trans ?_, ?_⟩
    · linarith [norm_one_apply_le j i, hM j i]
    · linarith [norm_one_apply_le j i, hM' j i]
    · rw [add_sub_add_left_eq_sub]; exact (hMM j i).trans h4
  · exact ⟨(hV l i).trans h2, (hV' l i).trans h2, (hVV l i).trans h5⟩
  · exact ⟨(hU k j).trans h2, (hU' k j).trans h2, (hUU k j).trans h5⟩
  · have hA : 0 ≤ A := hb.trans h2
    have hδ : 0 ≤ δ₂ := hd.trans h5
    split_ifs
    · refine ⟨?_, ?_, ?_⟩
      · simpa using (norm_dot_le (hV l) (hU k) hb).trans (by simpa using h3)
      · simpa using (norm_dot_le (hV' l) (hU' k) hb).trans (by simpa using h3)
      · simpa using (norm_dot_sub_le (hV' l) (hU k) (hVV l) (hUU k) hb hd).trans
          (by simpa using h6)
    · simp [hA, hδ]

lemma norm_ratio_sub_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P P' : Matrix ι ι ℂ} {Q Q' : Matrix κ κ ℂ} {A δ : ℝ} (hA : 1 ≤ A)
    (hn : 1 ≤ Fintype.card ι) (hm : 1 ≤ Fintype.card κ)
    (hP : ∀ i j, ‖P i j‖ ≤ A) (hP' : ∀ i j, ‖P' i j‖ ≤ A) (hPP : ∀ i j, ‖P i j - P' i j‖ ≤ δ)
    (hQ : ∀ i j, ‖Q i j‖ ≤ A) (hQ' : ∀ i j, ‖Q' i j‖ ≤ A) (hQQ : ∀ i j, ‖Q i j - Q' i j‖ ≤ δ)
    (hQ1 : 1 ≤ ‖Q.det‖)
    (hK : 4 * ((Fintype.card ι).factorial * Fintype.card ι *
      ((Fintype.card κ).factorial * Fintype.card κ) *
        A ^ (Fintype.card ι + Fintype.card κ + 1)) * δ ≤ 1) :
    Q'.det ≠ 0 ∧ ‖P'.det / Q'.det - P.det / Q.det‖ ≤
      4 * ((Fintype.card ι).factorial * Fintype.card ι *
        ((Fintype.card κ).factorial * Fintype.card κ) *
          A ^ (Fintype.card ι + Fintype.card κ + 1)) * δ := by
  set n := Fintype.card ι
  set m := Fintype.card κ
  have hι : Nonempty ι := Fintype.card_pos_iff.mp hn
  have hκ : Nonempty κ := Fintype.card_pos_iff.mp hm
  obtain ⟨i₀⟩ := hι
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hPP i₀ i₀)
  have hA0 : 0 ≤ A := by linarith
  set X : ℝ := n.factorial * n * A ^ n
  set Y : ℝ := m.factorial * m * A ^ m
  have hX : 1 ≤ X := by
    have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ A ^ n := one_le_pow₀ hA
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ n.factorial * n * A ^ n := by gcongr
  have hY : 1 ≤ Y := by
    have : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ A ^ m := one_le_pow₀ hA
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ m.factorial * m * A ^ m := by gcongr
  have eK : (n.factorial * n * (m.factorial * m) * A ^ (n + m + 1) : ℝ) = X * Y * A := by
    simp only [X, Y]; ring
  rw [eK] at hK ⊢
  have eP : ‖P.det - P'.det‖ ≤ X * δ := by
    have := norm_det_sub_le hA hP hP' hPP; simp only [X]; linarith
  have eQ : ‖Q.det - Q'.det‖ ≤ Y * δ := by
    have := norm_det_sub_le hA hQ hQ' hQQ; simp only [Y]; linarith
  have mP : ‖P.det‖ ≤ X * A := by
    have : Nonempty ι := ⟨i₀⟩
    have := norm_det_sub_le (B := 0) hA hP (fun _ _ => by simpa using hA0)
      (fun i j => by simpa using hP i j)
    rw [det_zero, sub_zero] at this; simp only [X]; linarith
  have mQ : ‖Q.det‖ ≤ Y * A := by
    have := norm_det_sub_le (B := 0) hA hQ (fun _ _ => by simpa using hA0)
      (fun i j => by simpa using hQ i j)
    rw [det_zero, sub_zero] at this; simp only [Y]; linarith
  have hYδ : 4 * (Y * δ) ≤ 1 := by
    have : Y * δ ≤ X * Y * A * δ := by
      have : 1 ≤ X * A := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Y) hδ]
    linarith
  have hq' : (3 / 4 : ℝ) ≤ ‖Q'.det‖ := by
    have := norm_sub_norm_le Q.det Q'.det
    linarith
  have hq0 : Q'.det ≠ 0 := by
    intro h; rw [h, norm_zero] at hq'; norm_num at hq'
  have hq0' : Q.det ≠ 0 := by
    intro h; rw [h, norm_zero] at hQ1; norm_num at hQ1
  refine ⟨hq0, ?_⟩
  rw [div_sub_div _ _ hq0 hq0', norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have e : P'.det * Q.det - Q'.det * P.det =
      (P'.det - P.det) * Q.det + P.det * (Q.det - Q'.det) := by ring
  rw [e]
  have hprod : (3 / 4 : ℝ) ≤ ‖Q'.det‖ * ‖Q.det‖ := by nlinarith
  calc _ ≤ ‖P'.det - P.det‖ * ‖Q.det‖ + ‖P.det‖ * ‖Q.det - Q'.det‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ X * δ * (Y * A) + X * A * (Y * δ) := by
        rw [norm_sub_rev]
        gcongr
    _ = 2 * (X * Y * A * δ) := by ring
    _ ≤ 4 * (X * Y * A) * δ * (‖Q'.det‖ * ‖Q.det‖) := by
        have : 0 ≤ X * Y * A * δ := by positivity
        nlinarith

lemma norm_mulVec_le {L : ℕ} {m : Type*} {A : Matrix m (Fin L) ℂ} {w : Fin L → ℂ} {a c : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hw : ∀ j, ‖w j‖ ≤ c) (ha : 0 ≤ a) (i : m) :
    ‖(A *ᵥ w) i‖ ≤ L * (a * c) := by
  have := norm_dot_le (x := fun j => A i j) (fun j => hA i j) hw ha
  rw [Fintype.card_fin] at this
  exact this

lemma norm_mulVec_sub_le {L : ℕ} {m : Type*} {A A' : Matrix m (Fin L) ℂ} {w : Fin L → ℂ}
    {δ c : ℝ} (hA : ∀ i j, ‖A i j - A' i j‖ ≤ δ) (hw : ∀ j, ‖w j‖ ≤ c) (hδ : 0 ≤ δ) (i : m) :
    ‖(A *ᵥ w) i - (A' *ᵥ w) i‖ ≤ L * (δ * c) := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact norm_mulVec_le (fun i j => by rw [Matrix.sub_apply]; exact hA i j) hw hδ i

lemma expT_ent {n : ℕ} [Nonempty (Fin n)] {c : ℂ} {h : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (hy : ‖c • h‖ ≤ a)
    {N : ℕ} (hN0 : N ≠ 0) (hN : a ≤ N) (R : ℕ) (i j : Fin n) :
    ‖expT N R c h i j‖ ≤ Real.exp a ∧ ‖exp (c • h) i j‖ ≤ Real.exp a ∧
      ‖exp (c • h) i j - expT N R c h i j‖ ≤ N / R.factorial * Real.exp a := by
  obtain ⟨t1, t2⟩ := norm_exp_sub_tay_pow hN0 R hy hN
  refine ⟨(norm_apply_le_l2_opNorm _ i j).trans t1, (norm_apply_le_l2_opNorm _ i j).trans
    ((ModeWords.norm_exp_le' _).trans (Real.exp_le_exp.mpr hy)), ?_⟩
  rw [← Matrix.sub_apply]
  exact (norm_apply_le_l2_opNorm _ i j).trans t2

/-- The order of the Taylor polynomials for correlations. -/
noncomputable def wOrder (n : ℕ) (a ε : ℝ) : ℝ := 12 * (n + 1) ^ 2 * (a + 2) + Real.log (1 / ε)

lemma wOrder_spec {L n N R : ℕ} {a ε : ℝ} (hLn : L ≤ n) (ha : 0 ≤ a) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hN : (N : ℝ) ≤ a + 2) (hR : 2 * wOrder n a ε + 1 ≤ R) :
    0 ≤ wOrder n a ε ∧ 4 * (n.factorial * n * (L.factorial * L) *
      ((L + 1) ^ 3 * (Real.exp a + 1) ^ 2) ^ (n + L + 1)) *
        (2 * (L + 1) ^ 3 * (Real.exp a + 1) * (N / R.factorial * Real.exp a)) ≤ ε := by
  set Λ := wOrder n a ε with hΛ
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, wOrder]; positivity
  refine ⟨hΛ0, ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : (L : ℝ) ≤ n := by exact_mod_cast hLn
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have hea := one_add_exp_le a ha
  have hL1 : (L : ℝ) + 1 ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have g1 := factorial_mul_le_exp n
  have g2 : (L.factorial : ℝ) * L ≤ Real.exp (n * (n + 1)) :=
    (factorial_mul_le_exp L).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hb1 : (1 : ℝ) ≤ (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (L + 1) ^ 3 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ (Real.exp a + 1) ^ 2 := one_le_pow₀ (by linarith [Real.exp_pos a])
    nlinarith
  have g3 : ((L + 1) ^ 3 * (Real.exp a + 1) ^ 2 : ℝ) ^ (n + L + 1) ≤
      Real.exp ((3 * n + 2 * (a + 1)) * (2 * n + 1)) := by
    calc ((L + 1) ^ 3 * (Real.exp a + 1) ^ 2 : ℝ) ^ (n + L + 1)
        ≤ ((L + 1) ^ 3 * (Real.exp a + 1) ^ 2 : ℝ) ^ (2 * n + 1) :=
          pow_le_pow_right₀ hb1 (by omega)
      _ ≤ (Real.exp n ^ 3 * Real.exp (a + 1) ^ 2) ^ (2 * n + 1) := by gcongr
      _ = _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
            ← Real.exp_natCast_mul]
          push_cast; ring_nf
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) he 3
  have hNe : (N : ℝ) ≤ Real.exp (a + 1) := by linarith [Real.add_one_le_exp (a + 1)]
  have g4 : 8 * (L + 1) ^ 3 * (Real.exp a + 1) * N * Real.exp a ≤
      Real.exp (3 + 3 * n + (a + 1) + (a + 1) + a) := by
    calc 8 * (L + 1) ^ 3 * (Real.exp a + 1) * N * Real.exp a ≤
        Real.exp 3 * Real.exp n ^ 3 * Real.exp (a + 1) * Real.exp (a + 1) * Real.exp a := by
          gcongr
      _ = _ := by
          rw [← Real.exp_natCast_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast R.factorial_pos
  have hR' := exp_le_factorial hΛ0 hR
  have e1 : Real.exp Λ = Real.exp (12 * (n + 1) ^ 2 * (a + 2)) * (1 / ε) := by
    rw [hΛ, wOrder, Real.exp_add, Real.exp_log (by positivity)]
  have hE : n * (n + 1) + n * (n + 1) + (3 * n + 2 * (a + 1)) * (2 * n + 1) +
      (3 + 3 * n + (a + 1) + (a + 1) + a) ≤ 12 * (n + 1) ^ 2 * (a + 2) := by
    nlinarith [mul_nonneg hn0 ha, mul_nonneg (mul_nonneg hn0 hn0) ha]
  calc _ = (n.factorial * n) * (L.factorial * L) *
        ((L + 1) ^ 3 * (Real.exp a + 1) ^ 2 : ℝ) ^ (n + L + 1) *
          (8 * (L + 1) ^ 3 * (Real.exp a + 1) * N * Real.exp a) / R.factorial := by ring
    _ ≤ Real.exp (n * (n + 1)) * Real.exp (n * (n + 1)) *
          Real.exp ((3 * n + 2 * (a + 1)) * (2 * n + 1)) *
            Real.exp (3 + 3 * n + (a + 1) + (a + 1) + a) / Real.exp Λ := by
        gcongr
    _ = Real.exp (n * (n + 1) + n * (n + 1) + (3 * n + 2 * (a + 1)) * (2 * n + 1) +
          (3 + 3 * n + (a + 1) + (a + 1) + a)) / Real.exp Λ := by
        simp only [← Real.exp_add]
    _ ≤ Real.exp (12 * (n + 1) ^ 2 * (a + 2)) / Real.exp Λ := by gcongr
    _ = ε := by rw [e1]; field_simp

lemma wick_count {L r N R : ℕ} {a Λ : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hN : (N : ℝ) ≤ a + 2)
    (hR : (R : ℝ) ≤ 2 * Λ + 2) :
    2 + (2 + L * L + (2 * (L * L) + R * (3 * (L + 1) ^ 3)) + (L * L + N * (L * L * (2 * L + 1))) +
      (L * L + L * L)) + (r * (2 + L * L + (2 * (L * L) + R * (3 * (L + 1) ^ 3)) +
        (L * L + N * (L * L * (2 * L + 1))) + L * (2 * L + 1)) +
      (r * (2 + (2 + L * L + (2 * (L * L) + R * (3 * (L + 1) ^ 3)) +
        (L * L + N * (L * L * (2 * L + 1))) + L * (2 * L + 1))) +
      (r * r * (2 * L + 1) + ((L + r) * ((L + r) * (L + r) * (3 * (L + r) + 4)) + 2 +
        (L * (L * L * (3 * L + 4)) + 2 + 3))))) ≤
      (20 * (L + r + 1) ^ 4 * (a + Λ + 4) : ℝ) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L + r + 1 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = L := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r := ⟨_, rfl⟩
  rw [← hl, ← hρ] at hx ⊢
  rw [← hx]
  have hl0 : 0 ≤ l := hl ▸ L.cast_nonneg
  have hρ0 : 0 ≤ ρ := hρ ▸ r.cast_nonneg
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hR0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have hx1 : 1 ≤ x := by linarith
  have hlx : l + 1 ≤ x := by linarith
  have hρx : ρ ≤ x - 1 := by linarith
  have hmx : l + ρ ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have x12 : x ≤ x ^ 2 := le_self_pow₀ hx1 (by norm_num)
  have x23 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have x34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have f0 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have f1 : l * l ≤ x ^ 3 := by nlinarith
  have g : l * l * (2 * l + 1) ≤ 2 * x ^ 3 := by
    calc l * l * (2 * l + 1) ≤ x * x * (2 * x) := by gcongr <;> linarith
      _ = 2 * x ^ 3 := by ring
  have f2 : R * (3 * (l + 1) ^ 3) ≤ (2 * Λ + 2) * (3 * x ^ 3) :=
    mul_le_mul hR (by gcongr) (by positivity) (by positivity)
  have f3 : N * (l * l * (2 * l + 1)) ≤ (a + 2) * (2 * x ^ 3) :=
    mul_le_mul hN g (by positivity) (by positivity)
  set K := 6 * Λ + 2 * a + 16 with hK
  have hK0 : 0 ≤ K := by positivity
  generalize hC : 2 + l * l + (2 * (l * l) + R * (3 * (l + 1) ^ 3)) +
    (l * l + N * (l * l * (2 * l + 1))) = C
  have hCK : C ≤ x ^ 3 * K := by rw [← hC, hK]; nlinarith
  have hC0 : 0 ≤ C := by rw [← hC]; positivity
  have g1 : ρ * C ≤ ρ * (x ^ 3 * K) := mul_le_mul_of_nonneg_left hCK hρ0
  have g2 : ρ * (x ^ 3 * K) ≤ (x - 1) * (x ^ 3 * K) :=
    mul_le_mul_of_nonneg_right hρx (by positivity)
  have ha' : l * l ≤ x ^ 4 := by nlinarith
  have hb' : ρ * (l * (2 * l + 1)) ≤ 3 * x ^ 4 := by
    calc ρ * (l * (2 * l + 1)) ≤ x * (x * (2 * x + 1)) := by gcongr <;> linarith
      _ ≤ 3 * x ^ 4 := by nlinarith
  have hc' : ρ * 2 ≤ 2 * x ^ 4 := by nlinarith
  have hd' : ρ * ρ * (2 * l + 1) ≤ 3 * x ^ 4 := by
    calc ρ * ρ * (2 * l + 1) ≤ x * x * (2 * x + 1) := by gcongr <;> linarith
      _ ≤ 3 * x ^ 4 := by nlinarith
  have he' : (l + ρ) * ((l + ρ) * (l + ρ) * (3 * (l + ρ) + 4)) ≤ 7 * x ^ 4 := by
    calc (l + ρ) * ((l + ρ) * (l + ρ) * (3 * (l + ρ) + 4)) ≤ x * (x * x * (3 * x + 4)) := by
          gcongr
      _ ≤ 7 * x ^ 4 := by nlinarith
  have hf' : l * (l * l * (3 * l + 4)) ≤ 7 * x ^ 4 := by
    calc l * (l * l * (3 * l + 4)) ≤ x * (x * x * (3 * x + 4)) := by gcongr <;> linarith
      _ ≤ 7 * x ^ 4 := by nlinarith
  have h4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
  have hx4a : 0 ≤ x ^ 4 * a := by positivity
  have hx4Λ : 0 ≤ x ^ 4 * Λ := by positivity
  have hx3K : 0 ≤ x ^ 3 * K := by positivity
  rw [hK] at hCK g1 g2 hx3K
  nlinarith

/-- **Cost of correlations.** For Hermitian `h` with `‖h‖ ≤ J`, `0 ≤ β ≤ B`, times
    `|s_k|, |t_l| ≤ B` and orbitals with entries of modulus at most one, one program computes the
    normalized correlation of `r` creators `c†(u_k)` and `r` annihilators `c(v_l)` in the order
    `p` up to `ε` for all instances at once, with one division, in at most
    `20 (L + r + 1)⁴ (B J + Λ + 4)` steps, `Λ = 12 (L + r + 1)² (B J + 2) + log (1/ε)`. -/
theorem cost_wick {L r : ℕ} (hL : 0 < L) (p : List Bool) (hp1 : p.count true = r)
    (hp2 : p.count false = r) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    (s t : Ω → ℕ → ℝ) (u v : Ω → ℕ → Fin L → ℂ) {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ ω, (h ω).IsHermitian) (hhJ : ∀ ω, ‖h ω‖ ≤ J)
    (hβ : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B) (hs : ∀ ω k, |s ω k| ≤ B) (ht : ∀ ω l, |t ω l| ≤ B)
    (hu : ∀ ω k q, ‖u ω k q‖ ≤ 1) (hv : ∀ ω l q, ‖v ω l q‖ ≤ 1) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
        (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
        (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
          mEnt (fun ω => of fun (l : Fin r) q => v ω l q)))))) {z} k ∧
      (k : ℝ) ≤ 20 * (L + r + 1) ^ 4 * (B * J + wOrder (L + r) (B * J) ε + 4) ∧
      ∀ ω, ‖z ω - Free.corr (h ω) (β ω) p (fun k => (s ω k : ℂ)) (fun l => (t ω l : ℂ))
        (u ω) (v ω)‖ ≤ ε := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set a := B * J with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hJ
  set Λ := wOrder (L + r) a ε with hΛ
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ⌉₊ + 1 with hR
  have hN0 : N ≠ 0 := by omega
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := wOrder_spec (L := L) (n := L + r) (by omega) ha0 hε hε1 hN2 hR1
  have hR2 : (R : ℝ) ≤ 2 * Λ + 2 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by positivity)]
  set S₀ := mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
        (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
        (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
          mEnt (fun ω => of fun (l : Fin r) q => v ω l q))))) with hS₀
  have iH : mEnt h ⊆ S₀ := fun x hx => .inl hx
  have iβ : (fun ω => (β ω : ℂ)) ∈ S₀ := .inr (.inl rfl)
  have iS : ∀ k : Fin r, (fun ω => (s ω k : ℂ)) ∈ S₀ := fun k => .inr (.inr (.inl ⟨k, rfl⟩))
  have iT : ∀ l : Fin r, (fun ω => (t ω l : ℂ)) ∈ S₀ :=
    fun l => .inr (.inr (.inr (.inl ⟨l, rfl⟩)))
  have iU : ∀ k : Fin r, vEnt (fun ω => u ω k) ⊆ S₀ :=
    fun k => vEnt_sub.mpr fun q => .inr (.inr (.inr (.inr (.inl ⟨(k, q), rfl⟩))))
  have iV : ∀ l : Fin r, vEnt (fun ω => v ω l) ⊆ S₀ :=
    fun l => vEnt_sub.mpr fun q => .inr (.inr (.inr (.inr (.inr ⟨(l, q), rfl⟩))))
  set Ma : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω => expT N R (-(β ω : ℂ)) (h ω) with hMa
  set Ua : Ω → ℕ → Fin L → ℂ := fun ω k => expT N R (s ω k : ℂ) (h ω) *ᵥ u ω k with hUa
  set Va : Ω → ℕ → Fin L → ℂ :=
    fun ω l => (expT N R (-(t ω l : ℂ)) (h ω))ᵀ *ᵥ v ω l with hVa
  set Ea : Ω → Matrix (Fin r) (Fin r) ℂ :=
    fun ω => of fun k l => if Free.befP p k l then Va ω l ⬝ᵥ Ua ω k else 0 with hEa
  set e := (finSumFinEquiv : Fin L ⊕ Fin r ≃ Fin (L + r))
  set Bf : Ω → Matrix (Fin (L + r)) (Fin (L + r)) ℂ :=
    fun ω => reindex e e (Free.bord (Ma ω) p (Ua ω) (Va ω) r) with hBf
  have cA := (Computes.neg (Computes.of_subset (sub_single.mpr iβ) 0)).bind fun S₁ s1 t1 =>
      (cost_expT (sub_single.mp t1) (iH.trans s1) N R).bind fun S₂ s2 t2 =>
      (cost_one (S := S₂)).bind fun S₃ s3 t3 => cost_maddM t3 (t2.trans s3)
  have cU : Computes S₀ (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) _ :=
    cost_rows fun k => (cost_expT (iS k) iH N R).bind fun S₁ s1 t1 =>
      (cost_mulVec t1 ((iU k).trans s1)).le (k' := L * (2 * L + 1)) (by simp)
  have cV : Computes S₀ (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) _ :=
    cost_rows fun l => (Computes.neg (Computes.of_subset (sub_single.mpr (iT l)) 0)).bind
      fun S₁ s1 t1 => (cost_expT (sub_single.mp t1) (iH.trans s1) N R).bind fun S₂ s2 t2 =>
      (cost_mulVec (A := fun ω => (expT N R (-(t ω l : ℂ)) (h ω))ᵀ)
        (mEnt_sub.mpr fun i j => mEnt_sub.mp t2 j i) ((iV l).trans (s1.trans s2))).le
          (k' := L * (2 * L + 1)) (by simp)
  have cE : ∀ S', (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) ⊆ S' →
      (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) ⊆ S' →
        Computes S' (mEnt Ea) (r * r * (2 * L + 1)) := by
    intro S' hU hV
    have := cost_ent' (S := S') (X := Ea) (c := 2 * L + 1) fun k l => by
      by_cases hb : Free.befP p k l = true
      · have e : (fun ω => Ea ω k l) = fun ω => Va ω l ⬝ᵥ Ua ω k := by
          funext ω; simp [Ea, hb]
        rw [e]
        exact (cost_dot (vEnt_sub.mpr fun q => mEnt_sub.mp hV l q)
          (vEnt_sub.mpr fun q => mEnt_sub.mp hU k q)).le (by simp)
      · have e : (fun ω => Ea ω k l) = fun _ => (0 : ℂ) := by funext ω; simp [Ea, hb]
        rw [e]; exact cost_zero.le (by omega)
    simpa using this
  have cB : ∀ S', (mEnt fun ω => 1 + Ma ω) ⊆ S' →
      (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) ⊆ S' →
      (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) ⊆ S' → mEnt Ea ⊆ S' → mEnt Bf ⊆ S' := by
    intro S' h1 hU hV hE
    have key : ∀ x y, (fun ω => Free.bord (Ma ω) p (Ua ω) (Va ω) r x y) ∈ S' := by
      intro x y
      rcases x with i | k <;> rcases y with j | l
      · exact mEnt_sub.mp h1 j i
      · exact mEnt_sub.mp hV l i
      · exact mEnt_sub.mp hU k j
      · exact mEnt_sub.mp hE k l
    exact mEnt_sub.mpr fun i j => key (e.symm i) (e.symm j)
  have hsg : Free.sgnP p ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) _
  set A₀ : ℝ := (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 with hA₀
  set δ₁ : ℝ := N / R.factorial * Real.exp a with hδ₁
  set δ₂ : ℝ := 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ with hδ₂
  set b : ℝ := L * (Real.exp a * 1) with hb
  set d : ℝ := L * (δ₁ * 1) with hd
  have hyc : ∀ ω (c : ℂ), ‖c‖ ≤ B → ‖c • h ω‖ ≤ a := fun ω c hc => by
    rw [norm_smul]; exact mul_le_mul hc (hhJ ω) (norm_nonneg _) hB
  have hea := Real.exp_pos a
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have hx : (L : ℝ) ≤ L + 1 := by linarith
  have hx1 : (1 : ℝ) ≤ L + 1 := by linarith
  have hy : Real.exp a ≤ Real.exp a + 1 := by linarith
  have hy1 : (1 : ℝ) ≤ Real.exp a + 1 := by linarith
  have hb0 : 0 ≤ b := by positivity
  have hd0 : 0 ≤ d := by positivity
  have p3 : (1 : ℝ) ≤ (L + 1) ^ 3 := one_le_pow₀ hx1
  have hx3 : (L : ℝ) + 1 ≤ (L + 1) ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hxL3 : (L : ℝ) ^ 3 ≤ (L + 1) ^ 3 := by gcongr
  have hy2 : Real.exp a + 1 ≤ (Real.exp a + 1) ^ 2 := le_self_pow₀ hy1 (by norm_num)
  have hA1 : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le p3 (one_le_pow₀ hy1)
  have c1 : 1 + Real.exp a ≤ A₀ :=
    calc 1 + Real.exp a = Real.exp a + 1 := by ring
      _ ≤ (Real.exp a + 1) ^ 2 := hy2
      _ ≤ A₀ := le_mul_of_one_le_left (by positivity) p3
  have c2 : b ≤ A₀ := by
    calc b = L * Real.exp a := by rw [hb, mul_one]
      _ ≤ (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 := by
          gcongr
          · linarith
          · linarith
  have c3 : L * (b * b) ≤ A₀ := by
    calc L * (b * b) = (L : ℝ) ^ 3 * Real.exp a ^ 2 := by rw [hb]; ring
      _ ≤ (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 := by gcongr
  have q1 : (1 : ℝ) * 1 ≤ (L + 1) ^ 3 * (Real.exp a + 1) :=
    mul_le_mul p3 hy1 zero_le_one (by positivity)
  have c4 : δ₁ ≤ δ₂ := by
    rw [hδ₂]
    calc δ₁ = 1 * δ₁ := by ring
      _ ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ := by gcongr; linarith
  have c5 : d ≤ δ₂ := by
    rw [hd, hδ₂, mul_one]
    have : (L : ℝ) ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) := by
      have := mul_le_mul hx3 hy1 zero_le_one (by positivity)
      linarith
    gcongr
  have c6 : L * (2 * b * d) ≤ δ₂ := by
    calc L * (2 * b * d) = 2 * (L : ℝ) ^ 3 * Real.exp a * δ₁ := by rw [hb, hd]; ring
      _ ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ := by gcongr
  have hc1 : Fintype.card (Fin L ⊕ Fin r) = L + r := by simp
  have hc2 : Fintype.card (Fin L) = L := Fintype.card_fin L
  have err : ∀ ω, (1 + Ma ω).det ≠ 0 ∧ ‖(Bf ω).det / (1 + Ma ω).det -
      (Free.bord (exp (-((β ω : ℂ) • h ω))) p (fun k => exp ((s ω k : ℂ) • h ω) *ᵥ u ω k)
        (fun l => (exp (-((t ω l : ℂ) • h ω)))ᵀ *ᵥ v ω l) r).det /
          (1 + exp (-((β ω : ℂ) • h ω))).det‖ ≤ ε := by
    intro ω
    obtain ⟨hβ0, hβ1⟩ := hβ ω
    have nβ : ‖-(β ω : ℂ)‖ ≤ B := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβ1
    have nS : ∀ k, ‖(s ω k : ℂ)‖ ≤ B := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs ω k
    have nT : ∀ l, ‖-(t ω l : ℂ)‖ ≤ B := fun l => by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact ht ω l
    have FM := expT_ent (hyc ω _ nβ) hN0 hN1 R
    have FS := fun k => expT_ent (hyc ω _ (nS k)) hN0 hN1 R
    have FT := fun l => expT_ent (hyc ω _ (nT l)) hN0 hN1 R
    simp only [neg_smul] at FM FT
    have hP := bord_bounds (r := r) p (M := exp (-((β ω : ℂ) • h ω))) (M' := Ma ω)
      (U := fun k => exp ((s ω k : ℂ) • h ω) *ᵥ u ω k) (U' := Ua ω)
      (V := fun l => (exp (-((t ω l : ℂ) • h ω)))ᵀ *ᵥ v ω l) (V' := Va ω)
      (fun i j => (FM i j).2.1) (fun i j => (FM i j).1) (fun i j => (FM i j).2.2)
      (fun k q => norm_mulVec_le (fun i j => (FS k i j).2.1) (hu ω k) hea.le q)
      (fun k q => norm_mulVec_le (fun i j => (FS k i j).1) (hu ω k) hea.le q)
      (fun l q => norm_mulVec_le (fun i j => (FT l j i).2.1) (hv ω l) hea.le q)
      (fun l q => norm_mulVec_le (fun i j => (FT l j i).1) (hv ω l) hea.le q)
      (fun k q => norm_mulVec_sub_le (fun i j => (FS k i j).2.2) (hu ω k) hδ₁0 q)
      (fun l q => norm_mulVec_sub_le (fun i j => (FT l j i).2.2) (hv ω l) hδ₁0 q)
      hb0 hd0 c1 c2 c3 c4 c5 c6
    have hQ : ∀ i j, ‖(1 + exp (-((β ω : ℂ) • h ω))) i j‖ ≤ A₀ := fun i j =>
      (norm_add_le _ _).trans (by linarith [norm_one_apply_le i j, (FM i j).2.1])
    have hQ' : ∀ i j, ‖(1 + Ma ω) i j‖ ≤ A₀ := fun i j =>
      (norm_add_le _ _).trans (by linarith [norm_one_apply_le i j, (FM i j).1])
    have hQQ : ∀ i j, ‖(1 + exp (-((β ω : ℂ) • h ω))) i j - (1 + Ma ω) i j‖ ≤ δ₂ := by
      intro i j
      rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub]
      exact (FM i j).2.2.trans c4
    have hr := norm_ratio_sub_le hA1 (by rw [hc1]; omega) (by rw [hc2]; omega)
      (fun x y => (hP x y).1) (fun x y => (hP x y).2.1) (fun x y => (hP x y).2.2) hQ hQ' hQQ
      (Free.one_le_norm_det (hh ω) (β ω)) (by rw [hc1, hc2]; linarith [hmain])
    rw [hc1, hc2] at hr
    refine ⟨hr.1, ?_⟩
    rw [hBf, det_reindex_self]
    exact hr.2.trans (by linarith [hmain])
  have comp := cA.bind fun S₁ s1 t1 => (cU.mono s1 subset_rfl le_rfl).bind fun S₂ s2 t2 =>
    (cV.mono (s1.trans s2) subset_rfl le_rfl).bind fun S₃ s3 t3 =>
    (cE S₃ (t2.trans s3) t3).bind fun S₄ s4 t4 =>
    (cost_det (cB S₄ (t1.trans (s2.trans (s3.trans s4))) (t2.trans (s3.trans s4)) (t3.trans s4)
      t4)).bind fun S₅ s5 t5 =>
    (cost_det (t1.trans (s2.trans (s3.trans (s4.trans s5))))).bind fun S₆ s6 t6 =>
    (Computes.op (.div (s6 (sub_single.mp t5)) (sub_single.mp t6) fun ω => (err ω).1)).bind
      fun S₇ s7 t7 => (cost_gauss (S := S₇) hsg).bind fun S₈ s8 t8 =>
    cost_mul (sub_single.mp t8) (s8 (sub_single.mp t7))
  refine ⟨_, _, comp, ?_, fun ω => ?_⟩
  · clear_value S₀ Ma Ua Va Ea Bf A₀ δ₁ δ₂ b d
    simp only [detCost]
    push_cast
    exact wick_count ha0 hΛ0 hN2 hR2
  · rw [Free.corr_eq (hh ω) (β ω) p hp1 hp2, ← mul_sub, norm_mul]
    have : ‖Free.sgnP p‖ = 1 := by simp [Free.sgnP]
    rw [this, one_mul]
    exact (err ω).2

end ImpurityComplexity.Arith
