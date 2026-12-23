import ImpurityComplexity.BitQuenchThree

/-!
# Theorem 1 with rounding

The program of `theorem_one_cost` with bounds on all values. `bcost_gen`: the entries of the
generator. `bcost_values`: numerator and denominator. `theorem_one_bits`: the quotient, with the
divisor at least `e^{-βB}/4` by `rule_folds`, computed up to `3δ` with
`b ≤ N³ X^K (1 + log W)` bits after the point.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial MeasureTheory Arith ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

/-! ## The generator -/

section size
variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J] {G' : Fam J m}
variable {Ω : Type*} {S : Set (Ω → ℂ)} {β V Rb μ : ℝ}

/-- `Known` with bounds: numbers of the modes and couplings `b` at most `V`, the amplitudes `a` at
    most one, the thermal factors at most two, and `2V ≤ Rb`. -/
structure BKnown (G' : Fam J m) (S : Set (Ω → ℂ)) (β V Rb μ : ℝ) : Prop where
  w : ∀ i, (fun _ => G'.w i) ∈ S
  a : ∀ α i, G'.a α i ∈ gauss
  b : ∀ α i, BComputes Rb μ S {fun _ => G'.b α i} 1
  g0 : ∀ i, (fun _ => gu β 0 (G'.w i)) ∈ S
  g1 : ∀ i, (fun _ => gu β β (G'.w i)) ∈ S
  nw : ∀ i, ‖G'.w i‖ ≤ V
  na : ∀ α i, ‖G'.a α i‖ ≤ 1
  nb : ∀ α i, ‖G'.b α i‖ ≤ V
  ng0 : ∀ i, ‖gu β 0 (G'.w i)‖ ≤ 2
  ng1 : ∀ i, ‖gu β β (G'.w i)‖ ≤ 2
  one_le : 1 ≤ V
  le : 2 * V ≤ Rb

lemma BKnown.mono {S' : Set (Ω → ℂ)} (K : BKnown G' S β V Rb μ) (h : S ⊆ S') :
    BKnown G' S' β V Rb μ :=
  { K with
    w := fun i => h (K.w i)
    b := fun α i => (K.b α i).mono h subset_rfl le_rfl le_rfl
    g0 := fun i => h (K.g0 i)
    g1 := fun i => h (K.g1 i) }

lemma BKnown.one_le_R (K : BKnown G' S β V Rb μ) : 1 ≤ Rb := by linarith [K.le, K.one_le]
lemma BKnown.V_le (K : BKnown G' S β V Rb μ) : V ≤ Rb := by linarith [K.le, K.one_le]

lemma bmem0 {a : Ω → ℂ} (h : a ∈ S) : BComputes Rb μ S {a} 0 := .of_subset (sub_single.mpr h) 0

lemma BKnown.norm_fz (K : BKnown G' S β V Rb μ) (re : Bool) (k : Mode P J) :
    ‖fz G' P re k‖ ≤ V := by
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · show ‖-G'.w i‖ ≤ V
    rw [norm_neg]; exact K.nw i
  · show ‖-Complex.I * G'.w i‖ ≤ V
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact K.nw i
  · show ‖conj (G'.w i)‖ ≤ V
    rw [Complex.norm_conj]; exact K.nw i
  · show ‖conj (-Complex.I * G'.w i)‖ ≤ V
    rw [Complex.norm_conj, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact K.nw i

lemma BKnown.norm_ampX (K : BKnown G' S β V Rb μ) (c : Fin ((P + 1) * (4 * m))) (k : Mode P J) :
    ‖ampX G' c k‖ ≤ 1 := by
  obtain ⟨j, i⟩ := k
  unfold ampX fx
  split_ifs
  · rcases i with i | i
    · show ‖if _ then 1 * (G'.a _ i * Complex.exp _) else 0‖ ≤ 1
      split_ifs
      · simpa using K.na _ i
      · simp
    · show ‖if _ then 0 else 1 * conj (G'.a _ i * Complex.exp _)‖ ≤ 1
      split_ifs
      · simp
      · simpa using K.na _ i
  · simp

lemma BKnown.ampX_gauss (K : BKnown G' S β V Rb μ) (c : Fin ((P + 1) * (4 * m)))
    (k : Mode P J) : ampX G' c k ∈ gauss := by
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

lemma BKnown.norm_ampY (K : BKnown G' S β V Rb μ) (re : Bool) (c : Fin ((P + 1) * (4 * m)))
    (k : Mode P J) : ‖ampY G' β re c k‖ ≤ 2 * V := by
  have h0 : ∀ α i, ‖G'.b α i * gu β 0 (G'.w i)‖ ≤ 2 * V := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (K.ng0 i) (K.nb α i) (norm_nonneg _) zero_le_two
  have h1 : ∀ α i, ‖G'.b α i * gu β β (G'.w i)‖ ≤ 2 * V := fun α i => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (K.ng1 i) (K.nb α i) (norm_nonneg _) zero_le_two
  have hz : ‖(0 : ℂ)‖ ≤ 2 * V := by rw [norm_zero]; linarith [K.one_le]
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

lemma bcost_fz (K : BKnown G' S β V Rb μ) (re : Bool) (k : Mode P J) :
    BComputes Rb μ S {fun _ => fz G' P re k} 3 := by
  have hc := K.V_le
  have h1R := K.one_le_R
  have hm : ∀ i, ‖-Complex.I * G'.w i‖ ≤ Rb := fun i => by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact (K.nw i).trans hc
  have h1 : ∀ i, BComputes Rb μ S {fun _ => -Complex.I * G'.w i} 2 := fun i =>
    (bcost_gauss (gauss.neg_mem I_mem_gauss) (by simpa using h1R)).mul (bmem0 (K.w i))
      fun _ => hm i
  obtain ⟨j, i⟩ := k
  rcases i with i | i <;> cases re
  · exact ((bmem0 (K.w i)).neg h1R fun _ => (K.nw i).trans hc).le (by norm_num)
  · exact (h1 i).le (by norm_num)
  · exact ((bmem0 (K.w i)).star fun _ => (K.nw i).trans hc).le (by norm_num)
  · exact (h1 i).star fun _ => hm i

lemma bcost_ampY (K : BKnown G' S β V Rb μ) (re : Bool) (c : Fin ((P + 1) * (4 * m)))
    (k : Mode P J) : BComputes Rb μ S {fun _ => ampY G' β re c k} 6 := by
  have h1R := K.one_le_R
  have p0 : ∀ α i, ‖G'.b α i * gu β 0 (G'.w i)‖ ≤ Rb := fun α i => by
    rw [norm_mul]
    exact (mul_le_mul (K.nb α i) (K.ng0 i) (norm_nonneg _) ((norm_nonneg _).trans
      (K.nb α i))).trans (by linarith [K.le])
  have p1 : ∀ α i, ‖G'.b α i * gu β β (G'.w i)‖ ≤ Rb := fun α i => by
    rw [norm_mul]
    exact (mul_le_mul (K.nb α i) (K.ng1 i) (norm_nonneg _) ((norm_nonneg _).trans
      (K.nb α i))).trans (by linarith [K.le])
  have h0 := fun α i => (K.b α i).mul (bmem0 (K.g0 i)) fun _ => p0 α i
  have h1 := fun α i => (K.b α i).mul (bmem0 (K.g1 i)) fun _ => p1 α i
  have z : BComputes Rb μ S {fun _ : Ω => (0 : ℂ)} 6 := (bcost_zero (by linarith)).le (by norm_num)
  obtain ⟨j, i⟩ := k
  unfold ampY fy
  generalize kk _ (decF c).1 (dec (decF c).2).1 = r
  generalize (dec (decF c).2).2 = α
  rcases i with i | i <;> fin_cases r
  · exact z
  · exact (h1 α i).le (by norm_num)
  · exact z
  · cases re
    · exact z
    · exact ((h0 α i).neg h1R fun _ => p0 α i).le (by norm_num)
  · exact ((h0 α i).star fun _ => p0 α i).le (by norm_num)
  · exact z
  · cases re
    · exact z
    · exact (((h1 α i).star fun _ => p1 α i).neg h1R fun _ => by simpa using p1 α i).le
        (by norm_num)
  · exact z

lemma bcost_pre {lam : Ω → Fin m → ℂ} (hlam : ∀ α, (fun ω => lam ω α) ∈ S)
    (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1) (h1R : 1 ≤ Rb) (re : Bool) (c : Fin ((P + 1) * (4 * m))) :
    BComputes Rb μ S {fun ω => pre (P := P) (lam ω) re c} 5 := by
  have key : ∀ x : ℂ, x ∈ gauss → ‖x‖ ≤ 1 → ∀ y : ℂ, y ∈ gauss → ‖y‖ ≤ 1 → ∀ {f : Ω → ℂ},
      BComputes Rb μ S {f} 1 → (∀ ω, ‖f ω‖ ≤ 1) →
        BComputes Rb μ S {fun ω => x * (y * f ω)} 5 := by
    intro x hx hx1 y hy hy1 f hf hf1
    have e1 : ∀ ω, ‖y * f ω‖ ≤ 1 := fun ω => by
      rw [norm_mul]; exact Quench.mul_le_one' hy1 (norm_nonneg _) (hf1 ω)
    exact (bcost_gauss hx (hx1.trans h1R)).mul ((bcost_gauss hy (hy1.trans h1R)).mul hf
      fun ω => (e1 ω).trans h1R) fun ω => by
        rw [norm_mul]; exact (Quench.mul_le_one' hx1 (norm_nonneg _) (e1 ω)).trans h1R
  unfold pre clF cl
  refine key _ (g_ite gauss.one_mem gauss.zero_mem) (by split_ifs <;> simp) _ (g_co _ _)
    (norm_co _ _) ?_ fun ω => ?_
  · split_ifs
    · exact (bmem0 (hlam _)).le (by norm_num)
    · exact (bmem0 (hlam _)).star fun ω => (hl1 ω _).trans h1R
  · split_ifs
    · exact hl1 ω _
    · rw [Complex.norm_conj]; exact hl1 ω _

/-- The bound of `bcost_gen`. -/
noncomputable def genB (d κ C P : ℕ) (B V : ℝ) : ℝ :=
  d * d * (B * (2 * (P + 1))) + κ * (V * 1) + C * κ * (1 * 1) + C * κ * (2 * V * 1) + 2 * (P + 1) +
    d * d

lemma norm_ef_one (k : Mode P J) : ‖ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 :=
  Quench.norm_kron_le norm_Prsp (norm_jw_le k)

lemma norm_efd_one (k : Mode P J) : ‖efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k‖ ≤ 1 :=
  Quench.norm_kron_le norm_Prsp (by rw [l2_opNorm_conjTranspose]; exact norm_jw_le k)

/-- The entries of the generator, with bounds. -/
lemma bcost_gen (K : BKnown G' S β V Rb μ) (re : Bool) {h : Ω → IOp m} {lam : Ω → Fin m → ℂ}
    (hh : mEnt h ⊆ S) (hlam : ∀ α, (fun ω => lam ω α) ∈ S) {B : ℝ} (hB : 0 ≤ B)
    (hhB : ∀ ω p r, ‖h ω p r‖ ≤ B) (hl1 : ∀ ω α, ‖lam ω α‖ ≤ 1) {N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) (hR : genB d κ C P B V ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => auxGenF G' P β re (h ω) (lam ω))
      (N * N * (3 * (d * d) + 1) + (κ * 3 + N * N * (3 * κ + 1) +
        (C * κ * 5 + N * N * (3 * (C * κ) + 1) +
        (C * κ * 12 + N * N * (3 * (C * κ) + 1) + N * N) + N * N) + N * N)) := by
  subst hC
  have hV := K.one_le
  have h1R := K.one_le_R
  have t1 : (0 : ℝ) ≤ d * d * (B * (2 * (P + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ κ * (V * 1) := by positivity
  have t3 : (0 : ℝ) ≤ ((P + 1) * (4 * m) : ℕ) * κ * (1 * 1) := by positivity
  have t4 : (0 : ℝ) ≤ ((P + 1) * (4 * m) : ℕ) * κ * (2 * V * 1) := by positivity
  have t5 : (0 : ℝ) ≤ 2 * (P + 1) := by positivity
  have t6 : (0 : ℝ) ≤ d * d := by positivity
  unfold genB at hR
  have hQ : GMat (Pr fun _ : Fin (P + 1) => sp (pp m)) := .Pr fun _ => GMat.parity.sp
  have hD : ∀ c, GMat (cplOp P m (Mode P J) c) := fun c =>
    ((GMat.parity.sp).dr ((GMat.dd _ _).eo _ _) _ _).ext
  have hcard : Fintype.card (Fin ((P + 1) * (4 * m)) × Mode P J) = (P + 1) * (4 * m) * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, hκ]
  have hcardR : (Fintype.card (Fin ((P + 1) * (4 * m)) × Mode P J) : ℝ) =
      ((P + 1) * (4 * m) : ℕ) * κ := by rw [hcard]; push_cast; ring
  have q1 : ∀ p r a b, ‖impPart P m (Mode P J) re (Matrix.single p r 1) a b‖ ≤ 2 * (P + 1) :=
    fun p r a b => Quench.entry_le ((norm_impPart_le (Mode P J) re _).trans
      (mul_le_of_le_one_right (by positivity) (Quench.norm_single_le' p r))) a b
  have q2 : ∀ (k : Mode P J) a b, ‖(efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k *
      ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k) a b‖ ≤ 1 := fun k a b =>
    Quench.entry_le (norm_mul_one' (norm_efd_one k) (norm_ef_one k)) a b
  have q3 : ∀ (p : Fin ((P + 1) * (4 * m)) × Mode P J) a b, ‖(ampX G' p.1 p.2 •
      (cplOp P m (Mode P J) p.1 * ef (Pr fun _ : Fin (P + 1) => sp (pp m)) p.2)) a b‖ ≤ 1 :=
    fun p a b => Quench.entry_le (norm_smul_one' (K.norm_ampX p.1 p.2)
      (norm_mul_one' (norm_cplOp_le _ p.1) (norm_ef_one p.2))) a b
  have q4 : ∀ (p : Fin ((P + 1) * (4 * m)) × Mode P J) a b, ‖(cplOp P m (Mode P J) p.1 *
      efd (Pr fun _ : Fin (P + 1) => sp (pp m)) p.2) a b‖ ≤ 1 := fun p a b =>
    Quench.entry_le (norm_mul_one' (norm_cplOp_le _ p.1) (norm_efd_one p.2)) a b
  have npre : ∀ (p : Fin ((P + 1) * (4 * m)) × Mode P J) ω, ‖pre (P := P) (lam ω) re p.1‖ ≤ 1 :=
    fun p ω => norm_clF (hl1 ω) _ _ _
  have npy : ∀ (p : Fin ((P + 1) * (4 * m)) × Mode P J) ω,
      ‖pre (P := P) (lam ω) re p.1 * ampY G' β re p.1 p.2‖ ≤ 2 * V := fun p ω => by
    rw [norm_mul]
    exact (mul_le_mul (npre p ω) (K.norm_ampY re p.1 p.2) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le
  have h1 := bcost_linear (S := S) (R := Rb) (μ := μ) (impPart P m (Mode P J) re) (fun i j =>
    ((GMat.parity.sp).LF ((GMat.single i j).lgen re) re).ext) hh (c := B) (q := 2 * (P + 1))
    hhB q1 (by linarith) (by rw [hd]; linarith)
  have h2 := bcost_lincomb (S := S) (R := Rb) (μ := μ) (fun k => bcost_fz (P := P) K re k)
    (Q := fun k => efd (Pr fun _ => sp (pp m)) k * ef (Pr fun _ => sp (pp m)) k)
    (fun k => (hQ.efd k).mul (hQ.ef k)) (c := V) (q := 1) (fun k _ => K.norm_fz re k) q2
    h1R (by rw [hκ]; linarith)
  have h3 := bcost_lincomb (S := S) (R := Rb) (μ := μ)
    (fun p : Fin ((P + 1) * (4 * m)) × Mode P J => bcost_pre (P := P) hlam hl1 h1R re p.1)
    (Q := fun p => ampX G' p.1 p.2 • (cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2))
    (fun p => .smul (K.ampX_gauss p.1 p.2) ((hD p.1).mul (hQ.ef p.2)))
    (c := 1) (q := 1) npre q3 h1R (by rw [hcardR]; linarith)
  have h4 := bcost_lincomb (S := S) (R := Rb) (μ := μ)
    (fun p : Fin ((P + 1) * (4 * m)) × Mode P J =>
      (bcost_pre (P := P) hlam hl1 h1R re p.1).mul (bcost_ampY K re p.1 p.2)
        fun ω => (npy p ω).trans K.le)
    (Q := fun p => cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2)
    (fun p => (hD p.1).mul (hQ.efd p.2)) (c := 2 * V) (q := 1) npy q4 h1R
    (by rw [hcardR]; linarith)
  have e1 : ∀ ω a b, ‖impPart P m (Mode P J) re (h ω) a b‖ ≤ d * d * (B * (2 * (P + 1))) :=
    fun ω a b => by
      have := Arith.norm_linear_apply_le (impPart P m (Mode P J) re) (hhB ω) q1 a b
      rwa [hd] at this
  have e2 : ∀ a b, ‖(∑ k, fz G' P re k • (efd (Pr fun _ : Fin (P + 1) => sp (pp m)) k *
      ef (Pr fun _ : Fin (P + 1) => sp (pp m)) k)) a b‖ ≤ κ * (V * 1) := fun a b => by
    have := Arith.norm_lincomb_apply_le _ _ (fun k => K.norm_fz (P := P) re k) q2 a b
    rwa [hκ] at this
  have e3 : ∀ ω a b, ‖(∑ p : Fin ((P + 1) * (4 * m)) × Mode P J, pre (lam ω) re p.1 •
      (ampX G' p.1 p.2 • (cplOp P m (Mode P J) p.1 * ef (Pr fun _ => sp (pp m)) p.2)) :
        Matrix _ _ ℂ) a b‖ ≤
      ((P + 1) * (4 * m) : ℕ) * κ * (1 * 1) := fun ω a b => by
    have := Arith.norm_lincomb_apply_le _ _ (fun p => npre p ω) q3 a b
    rwa [hcardR] at this
  have e4 : ∀ ω a b, ‖(∑ p : Fin ((P + 1) * (4 * m)) × Mode P J,
      (pre (lam ω) re p.1 * ampY G' β re p.1 p.2) •
        (cplOp P m (Mode P J) p.1 * efd (Pr fun _ => sp (pp m)) p.2) : Matrix _ _ ℂ) a b‖ ≤
      ((P + 1) * (4 * m) : ℕ) * κ * (2 * V * 1) := fun ω a b => by
    have := Arith.norm_lincomb_apply_le _ _ (fun p => npy p ω) q4 a b
    rwa [hcardR] at this
  have h5 := bcost_madd h1 (bcost_madd h2 (bcost_madd h3 h4 fun ω a b =>
    (norm_add_le _ _).trans ((add_le_add (e3 ω a b) (e4 ω a b)).trans (by linarith)))
      fun ω a b => (norm_add_le _ _).trans ((add_le_add (e2 a b) ((norm_add_le _ _).trans
        (add_le_add (e3 ω a b) (e4 ω a b)))).trans (by linarith)))
    fun ω a b => (norm_add_le _ _).trans ((add_le_add (e1 ω a b) ((norm_add_le _ _).trans
      (add_le_add (e2 a b) ((norm_add_le _ _).trans (add_le_add (e3 ω a b)
        (e4 ω a b)))))).trans (by linarith))
  simp only [auxGenF_eq]
  rw [hN, hd, Fintype.card_prod, Fintype.card_fin, hκ] at h5
  refine h5.le (le_of_eq ?_)
  ring

end size

lemma genB_nonneg {d κ C P : ℕ} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) : 0 ≤ genB d κ C P B V := by
  unfold genB; positivity

lemma le_genB {d κ C P : ℕ} {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) :
    (d : ℝ) * d * (1 * 1) ≤ genB d κ C P B V := by
  unfold genB
  have : (0 : ℝ) ≤ d * d * (B * (2 * (P + 1))) + κ * (V * 1) + C * κ * (1 * 1) +
    C * κ * (2 * V * 1) + 2 * (P + 1) := by positivity
  linarith

/-! ## The program -/

section program
variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J] {G' : Fam J m}
variable {Ω : Type*} {S : Set (Ω → ℂ)} {β V Rb μ : ℝ}

section stages
variable {N d κ C : ℕ} (hN : Fintype.card (AuxIxF m P J) = N)
    (hd : Fintype.card (Finset (Fin m)) = d) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C)
include hN hd hκ hC

lemma bcost_stage (K : BKnown G' S β V Rb μ) {s : Ω → FStep m P} (hs : stepIn s ⊆ S)
    (hk : SameKind s) {B : ℝ} (hB : 0 ≤ B) (hsB : ∀ ω p r, ‖(s ω).h p r‖ ≤ B)
    (hsA : ∀ ω p r, ‖(s ω).A p r‖ ≤ 1) (hR : genB d κ C P B V ≤ Rb) :
    BComputes Rb μ S (stage G' β s).ent (stageCost N d κ C) := by
  obtain ⟨left, o, k, hk⟩ := hk
  have h1 : (fun ω => ((s ω).t : ℂ)) ∈ S := hs (.inl rfl)
  have h2 : mEnt (fun ω => (s ω).h) ⊆ S := fun x hx => hs (.inr (.inl hx))
  have h3 : mEnt (fun ω => (s ω).A) ⊆ S := fun x hx => hs (.inr (.inr (.inl hx)))
  have h4 : ∀ α, (fun ω => (s ω).lam α) ∈ S := fun α => hs (.inr (.inr (.inr ⟨α, rfl⟩)))
  have hdd := (le_genB (d := d) (κ := κ) (C := C) (P := P) (V := V) hB
    (by linarith [K.one_le])).trans hR
  have a1 := bcost_gen (P := P) K true h2 h4 hB hsB (fun ω => (s ω).lam_le) hN hd hκ hC hR
  have a2 := bcost_linear (S := S) (R := Rb) (μ := μ) (opPart P m (Mode P J) left o k)
    (fun i j => ((GMat.parity.sp).dr ((GMat.single i j).eo left o) o k).ext) h3 (c := 1) (q := 1)
    hsA (fun p r a b => Quench.entry_le ((norm_opPart_le _ left o k _).trans
      (Quench.norm_single_le' p r)) a b) K.one_le_R (by rw [hd]; exact hdd)
  have e : (stage G' β s).X = fun ω => opPart P m (Mode P J) left o k (s ω).A := by
    funext ω
    obtain ⟨e1, e2, e3⟩ := hk ω
    show ext _ (dr _ (s ω).o (s ω).fold (eo (s ω).A (s ω).left (s ω).o)) = _
    rw [e1, e2, e3]; rfl
  rw [hN, hd] at a2
  rw [Stage.ent, e]
  exact ((bmem0 h1).union (a1.union a2)).le (by unfold stageCost; omega)

omit hd hκ hC in
lemma bcost_constMat {M : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ} (hM : GMat M)
    (hM1 : ∀ i j, ‖M i j‖ ≤ Rb) : BComputes Rb μ S (mEnt fun _ => M) (N * N) := by
  have := BComputes.range (S := S) (R := Rb) (μ := μ)
    fun p : AuxIxF m P J × AuxIxF m P J => bcost_gauss (hM p.1 p.2) (hM1 p.1 p.2)
  rw [Fintype.card_prod, hN, mul_one] at this
  exact this

lemma bcost_stage₀ (K : BKnown G' S β V Rb μ) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S) {B : ℝ} (hB : 0 ≤ B) (h0B : ∀ ω p r, ‖h₀ ω p r‖ ≤ B)
    (hR : genB d κ C P B V ≤ Rb) :
    BComputes Rb μ S (stage₀ P G' β h₀).ent (stageCost N d κ C) := by
  have h1R := K.one_le_R
  refine ((bcost_gauss (S := S) (R := Rb) (μ := μ) gauss.one_mem (by simpa using h1R)).bind
    fun S' h1 h2 => ?_).le le_rfl
  have a1 := bcost_gen (P := P) (K.mono h1) false (hh.trans h1) (lam := fun _ _ => 1)
    (fun _ => sub_single.mp h2) hB h0B (fun _ _ => by simp) hN hd hκ hC hR
  have a2 := bcost_constMat (S := S') (Rb := Rb) (μ := μ) hN
    (M := ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false)))
    (((GMat.parity.sp).dr (GMat.one.eo _ _) _ _).ext) fun i j =>
      (Quench.entry_le ((norm_opPart_le (Mode P J) true false (0 : Fin (P + 1)) (1 : IOp m)).trans
        norm_one_matrix_le) i j).trans h1R
  refine ((bmem0 (h1 hβ)).union (a1.union a2)).le ?_
  have : N * N ≤ N * N * (3 * (d * d) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma bcost_stages (K : BKnown G' S β V Rb μ) (hβ : (fun _ => (β : ℂ)) ∈ S) {h₀ : Ω → IOp m}
    (hh : mEnt h₀ ⊆ S) {l : List (Ω → FStep m P)} (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s)
    {B : ℝ} (hB : 0 ≤ B) (h0B : ∀ ω p r, ‖h₀ ω p r‖ ≤ B)
    (hsB : ∀ s ∈ l, ∀ ω p r, ‖(s ω).h p r‖ ≤ B) (hsA : ∀ s ∈ l, ∀ ω p r, ‖(s ω).A p r‖ ≤ 1)
    (hR : genB d κ C P B V ≤ Rb) :
    BComputes Rb μ S {a | ∃ s ∈ l.map (stage G' β) ++ [stage₀ P G' β h₀], a ∈ s.ent}
      ((l.length + 1) * stageCost N d κ C) := by
  have := BComputes.list (S := S) (R := Rb) (μ := μ) (T := fun s => Stage.ent s)
    (k := stageCost N d κ C) (l.map (stage G' β) ++ [stage₀ P G' β h₀]) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact bcost_stage hN hd hκ hC K (hl s' hs').1 (hl s' hs').2 hB (hsB s' hs') (hsA s' hs')
          hR
      · rw [List.mem_singleton.mp hs]
        exact bcost_stage₀ hN hd hκ hC K hβ hh hB h0B hR)
  rwa [List.length_append, List.length_map, List.length_singleton] at this

end stages

/-- **Bounded cost of numerator and denominator.** `cost_values` with all values at most `Rb`. -/
theorem bcost_values (K : BKnown G' S β V Rb μ) (hβ0 : 0 ≤ β) (hβ : (fun _ => (β : ℂ)) ∈ S)
    {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ S) {l : List (Ω → FStep m P)}
    (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s) {N d κ C : ℕ}
    (hN : Fintype.card (AuxIxF m P J) = N) (hd : Fintype.card (Finset (Fin m)) = d)
    (hκ : Fintype.card (Mode P J) = κ) (hC : (P + 1) * (4 * m) = C) {g T δ : ℝ} (hg : 0 ≤ g)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ‖auxGenF G' P β false (h₀ ω) fun _ => 1‖ ≤ g)
    (h2 : ∀ ω, ∀ s ∈ l, ‖auxGenF G' P β true (s ω).h (s ω).lam‖ ≤ g ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (h0B : ∀ ω p r, ‖h₀ ω p r‖ ≤ B) (hsB : ∀ s ∈ l, ∀ ω p r, ‖(s ω).h p r‖ ≤ B)
    (hR : genB d κ C P B V + evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) ≤ Rb) :
    ∃ (za zb : Ω → ℂ) (k : ℕ), BComputes Rb μ S ({za} ∪ {zb}) k ∧
      (k : ℝ) ≤ (l.length + 1) * stageCost N d κ C + 2 * N +
        2 * (4 * (l.length + 2) * (g * (T + β) + 2) *
          (order N (l.length + 1) g (T + β) 1 1 δ + 3) * (N + 1) ^ 2) ∧
      ∀ ω, ‖za ω - auxValF G' β (h₀ ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF G' β (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  have n1 : ‖(1 : IOp m)‖ ≤ 1 := norm_one_matrix_le
  have h1R := K.one_le_R
  have hTβ : 0 ≤ T + β := by linarith
  have hG0 := genB_nonneg (d := d) (κ := κ) (C := C) (P := P) (V := V) hB (by linarith [K.one_le])
  have hE : evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) ≤ Rb := by linarith
  have hGR : genB d κ C P B V ≤ Rb := by
    have := (evoBound_spec (N := N) (J := l.length + 1) hg le_rfl hTβ zero_le_one).1
    linarith
  have b0 : ∀ ω, 0 ≤ (stage₀ P G' β h₀).t ω ∧ ‖(stage₀ P G' β h₀).G ω‖ ≤ g ∧
      ‖(stage₀ P G' β h₀).X ω‖ ≤ 1 := fun ω =>
    ⟨hβ0, h1 ω, (norm_opPart_le (Mode P J) true false (0 : Fin (P + 1)) (1 : IOp m)).trans n1⟩
  have hv : ∀ _ : Ω, ‖vL m P J‖ * ‖vR m P J‖ ≤ 1 := fun _ =>
    (mul_le_mul norm_vL norm_vR (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  obtain ⟨za, ka, ca, na, ea⟩ := bevolution_cost (R := Rb) (μ := μ)
    (l.map (stage G' β) ++ [stage₀ P G' β h₀])
    (fun _ => vL m P J) (fun _ => vR m P J) (V := 1) (U := 1) hg le_rfl hTβ le_rfl hδ hδ1 (by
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
      exact add_le_add this le_rfl) hv zero_le_one (fun _ => norm_vL) (fun _ => norm_vR) (by
      rw [hN, List.length_append, List.length_map, List.length_singleton]; exact hE)
  obtain ⟨zb, kb, cb, nb, eb⟩ := bevolution_cost (R := Rb) (μ := μ) [stage₀ P G' β h₀]
    (fun _ => vL m P J) (fun _ => vR m P J) (V := 1) (U := 1) hg le_rfl hTβ le_rfl hδ hδ1 (by
      intro ω s hs
      rw [List.mem_singleton.mp hs]; exact b0 ω) (by
      intro ω
      show ([β] : List ℝ).sum ≤ T + β
      rw [List.sum_singleton]; linarith) hv zero_le_one (fun _ => norm_vL) (fun _ => norm_vR) (by
      rw [hN, List.length_singleton]
      refine le_trans ?_ hE
      gcongr
      exact evoBound_mono (by omega) le_rfl hg hTβ zero_le_one)
  rw [hN] at na nb
  rw [List.length_append, List.length_map, List.length_singleton] at na
  rw [List.length_singleton] at nb
  have cv : ∀ S' : Set (Ω → ℂ), BComputes Rb μ S'
      (vEnt (fun _ => vL m P J) ∪ vEnt fun _ => vR m P J) (N + N) := fun S' => by
    have e1 := BComputes.range (S := S') (R := Rb) (μ := μ) fun x =>
      bcost_gauss (vL_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vL m P J) x).trans (norm_vL.trans h1R))
    have e2 := BComputes.range (S := S') (R := Rb) (μ := μ) fun x =>
      bcost_gauss (vR_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vR m P J) x).trans (norm_vR.trans h1R))
    rw [hN, mul_one] at e1 e2
    exact e1.union e2
  have hsA : ∀ s ∈ l, ∀ ω p r, ‖(s ω).A p r‖ ≤ 1 := fun s hs ω p r =>
    Quench.entry_le (h2 ω s hs).2 p r
  refine ⟨za, zb, (l.length + 1) * stageCost N d κ C + ((N + N) + (ka + kb)), ?_, ?_, fun ω => ?_⟩
  · refine (bcost_stages hN hd hκ hC K hβ hh hl hB h0B hsB hsA hGR).bind fun S₁ s1 g1 =>
      (cv S₁).bind fun S₂ s2 g2 => ?_
    refine (ca.mono (Set.union_subset g2 (g1.trans s2)) subset_rfl le_rfl le_rfl).union
      (cb.mono (Set.union_subset g2 ?_) subset_rfl le_rfl le_rfl)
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

/-! ## The size of the bits -/

lemma rb_le {N d κ C P J : ℕ} {B Yk W g Tβ : ℝ} (hd : d * d ≤ N) (hκ : κ ≤ N) (hC : C ≤ N)
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hYk : 0 ≤ Yk) (hW : 1 ≤ W) (hg : 0 ≤ g) (hT : 0 ≤ Tβ) :
    5 * (genB d κ C P B (Yk + W * W) + evoBound N (J + 1) g 1 Tβ 1 * (1 + 1) +
      (B + Tβ + 2 * (Yk + W * W) + 3)) ≤
      (N : ℝ) ^ 3 * (5 * (3 * B * (P + 1) + 5 * (Yk + 1) + 2 * (P + 1) + 5 + Tβ +
        96 * (1 + Tβ) * (1 + g))) * (W * W) * Real.exp (g * Tβ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hdR : (d : ℝ) * d ≤ N := by exact_mod_cast hd
  have hκR : (κ : ℝ) ≤ N := by exact_mod_cast hκ
  have hCR : (C : ℝ) ≤ N := by exact_mod_cast hC
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (g * Tβ) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE : 1 ≤ E := hEdef ▸ Real.one_le_exp (mul_nonneg hg hT)
  obtain ⟨W2, hW2def⟩ : ∃ W2, W2 = W * W := ⟨_, rfl⟩
  rw [← hW2def]
  have hW2 : 1 ≤ W2 := by rw [hW2def]; nlinarith
  have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
  have hN3 : (N : ℝ) ^ 2 ≤ N ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hN1
  have hNW : (N : ℝ) ≤ N ^ 2 * W2 := hN2.trans (le_mul_of_one_le_right (by positivity) hW2)
  have hNW1 : (1 : ℝ) ≤ N ^ 2 * W2 := hN1.trans hNW
  have hCκ : (C : ℝ) * κ ≤ N ^ 2 := by rw [sq]; exact mul_le_mul hCR hκR hκ0 (by linarith)
  have hV : Yk + W2 ≤ (Yk + 1) * W2 := by nlinarith
  have hV0 : 0 ≤ Yk + W2 := by linarith
  have g1 : genB d κ C P B (Yk + W2) ≤
      N ^ 2 * W2 * (2 * B * (P + 1) + 3 * (Yk + 1) + 2 * (P + 1) + 2) := by
    unfold genB
    have b0 : (0 : ℝ) ≤ B * (2 * (P + 1)) := by positivity
    have a1 : (d : ℝ) * d * (B * (2 * (P + 1))) ≤ N ^ 2 * W2 * (B * (2 * (P + 1))) :=
      mul_le_mul_of_nonneg_right (hdR.trans hNW) b0
    have a2 : (κ : ℝ) * ((Yk + W2) * 1) ≤ N ^ 2 * W2 * (Yk + 1) := by
      calc (κ : ℝ) * ((Yk + W2) * 1) ≤ N * ((Yk + 1) * W2) := by
            rw [mul_one]; exact mul_le_mul hκR hV hV0 (by linarith)
        _ = N * W2 * (Yk + 1) := by ring
        _ ≤ N ^ 2 * W2 * (Yk + 1) := by gcongr
    have a3 : (C : ℝ) * κ * (1 * 1) ≤ N ^ 2 * W2 * 1 := by
      simp only [mul_one]; exact hCκ.trans (le_mul_of_one_le_right (by positivity) hW2)
    have a4 : (C : ℝ) * κ * (2 * (Yk + W2) * 1) ≤ N ^ 2 * W2 * (2 * (Yk + 1)) := by
      calc (C : ℝ) * κ * (2 * (Yk + W2) * 1) ≤ N ^ 2 * (2 * ((Yk + 1) * W2)) := by
            rw [mul_one]; exact mul_le_mul hCκ (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    have a5 : 2 * ((P : ℝ) + 1) ≤ N ^ 2 * W2 * (2 * (P + 1)) :=
      le_mul_of_one_le_left (by positivity) hNW1
    have a6 : (d : ℝ) * d ≤ N ^ 2 * W2 * 1 := by rw [mul_one]; exact hdR.trans hNW
    nlinarith
  have g2 : evoBound N (J + 1) g 1 Tβ 1 * (1 + 1) ≤ N ^ 3 * W2 * (96 * (1 + Tβ) * (1 + g)) * E := by
    unfold evoBound
    rw [one_pow, mul_one, ← hEdef]
    have c1 : ((N : ℝ) + 1) ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by
      calc ((N : ℝ) + 1) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 := by gcongr; linarith
        _ = 8 * (N : ℝ) ^ 3 := by ring
    have c2 : (0 : ℝ) ≤ (1 + Tβ) * (1 + g) * E := by positivity
    calc 3 * ((N : ℝ) + 1) ^ 3 * (1 + Tβ) * (1 + g) * E * (1 + 1) * (1 + 1) =
          12 * ((N : ℝ) + 1) ^ 3 * ((1 + Tβ) * (1 + g) * E) := by ring
      _ ≤ 12 * (8 * (N : ℝ) ^ 3) * ((1 + Tβ) * (1 + g) * E) := by gcongr
      _ = (N : ℝ) ^ 3 * 1 * (96 * (1 + Tβ) * (1 + g)) * E := by ring
      _ ≤ _ := by gcongr
  have g3 : B + Tβ + 2 * (Yk + W2) + 3 ≤ N ^ 2 * W2 * (B + Tβ + 2 * (Yk + 1) + 3) := by
    have : (0 : ℝ) ≤ B + Tβ + 2 * (Yk + 1) + 3 := by positivity
    calc B + Tβ + 2 * (Yk + W2) + 3 ≤ (B + Tβ + 2 * (Yk + 1) + 3) * W2 := by nlinarith
      _ ≤ (B + Tβ + 2 * (Yk + 1) + 3) * W2 * N ^ 2 := le_mul_of_one_le_right
          (by positivity) (by nlinarith)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) ≤ 2 * B * (P + 1) + 3 * (Yk + 1) + 2 * (P + 1) + 2 := by positivity
  have hQ3 : (0 : ℝ) ≤ B + Tβ + 2 * (Yk + 1) + 3 := by positivity
  have k1 : N ^ 2 * W2 * (2 * B * (P + 1) + 3 * (Yk + 1) + 2 * (P + 1) + 2) ≤
      N ^ 3 * W2 * (2 * B * (P + 1) + 3 * (Yk + 1) + 2 * (P + 1) + 2) * E := by
    calc _ ≤ N ^ 3 * W2 * (2 * B * (P + 1) + 3 * (Yk + 1) + 2 * (P + 1) + 2) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  have k3 : N ^ 2 * W2 * (B + Tβ + 2 * (Yk + 1) + 3) ≤
      N ^ 3 * W2 * (B + Tβ + 2 * (Yk + 1) + 3) * E := by
    calc _ ≤ N ^ 3 * W2 * (B + Tβ + 2 * (Yk + 1) + 3) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  have k4 : (B : ℝ) ≤ B * (P + 1) := le_mul_of_one_le_right hB (by linarith)
  have k5 : 0 ≤ (N : ℝ) ^ 3 * W2 * E := by positivity
  have e : (N : ℝ) ^ 3 * (5 * (3 * B * (P + 1) + 5 * (Yk + 1) + 2 * (P + 1) + 5 + Tβ +
      96 * (1 + Tβ) * (1 + g))) * W2 * E = 5 * (N ^ 3 * W2 * (2 * B * (P + 1) + 3 * (Yk + 1) +
        2 * (P + 1) + 2) * E + N ^ 3 * W2 * (96 * (1 + Tβ) * (1 + g)) * E +
          N ^ 3 * W2 * (B + Tβ + 2 * (Yk + 1) + 3) * E) +
            5 * (N ^ 3 * W2 * E) * (B * (P + 1) - B) := by ring
  rw [e]
  have k6 : 0 ≤ 5 * (N ^ 3 * W2 * E) * (B * (P + 1) - B) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

lemma dims_le (m P M : ℕ) : 2 ^ m * 2 ^ m ≤ 4 ^ ((P + 1) * m * (M + 1)) ∧
    (P + 1) * (2 * (M * m)) ≤ 4 ^ ((P + 1) * m * (M + 1)) ∧
    (P + 1) * (4 * m) ≤ 4 ^ ((P + 1) * m * (M + 1)) ∧ 1 ≤ 4 ^ ((P + 1) * m * (M + 1)) := by
  have e : ∀ n : ℕ, 4 ^ n = 2 ^ n * 2 ^ n := fun n => by rw [← mul_pow]; norm_num
  set E := (P + 1) * m * (M + 1) with hE
  have h1 : E < 2 ^ E := Nat.lt_two_pow_self
  have h2 : m ≤ E := by
    calc m = 1 * m * 1 := by ring
      _ ≤ _ := by rw [hE]; gcongr <;> omega
  have h4 : 4 * E ≤ 4 ^ E := by
    have h1' : E + 1 ≤ 2 ^ E := h1
    rw [e]
    calc 4 * E ≤ (E + 1) * (E + 1) := by nlinarith [sq_nonneg ((E : ℤ) - 1)]
      _ ≤ _ := Nat.mul_le_mul h1' h1'
  refine ⟨?_, ?_, ?_, Nat.one_le_pow _ _ (by norm_num)⟩
  · rw [← e]; exact Nat.pow_le_pow_right (by norm_num) h2
  · refine le_trans ?_ h4
    rw [hE]; nlinarith [Nat.zero_le ((P + 1) * m * M), Nat.zero_le ((P + 1) * m)]
  · refine le_trans ?_ h4
    rw [hE]; nlinarith [Nat.zero_le ((P + 1) * m * M), Nat.zero_le ((P + 1) * m)]

namespace Par
variable {m : ℕ} {K : ℝ} (θ : Par m K)

/-- The factor of the bound on all values, besides `N³ W² e^{g(T + β)}`. -/
noncomputable def Q : ℝ := 5 * (3 * θ.B * (θ.P + 1) + 5 * (Real.exp (K * Real.log θ.Y) + 1) +
  2 * (θ.P + 1) + 5 + (θ.T + θ.β) + 96 * (1 + (θ.T + θ.β)) * (1 + θ.g))

/-- The bound for the bits, besides `N³ (1 + log W)`. -/
noncomputable def Bb (k : ℕ) : ℝ := 2 * θ.X ^ k * (9 * ((θ.P + 1) * m * (θ.M + 1)) + θ.Q +
  θ.g * (θ.T + θ.β) + 6 + 2 * (θ.β * θ.B)) + 2 * (4 + θ.β * θ.B + Real.log (1 / θ.δ)) + 1 +
    4 * θ.X ^ k

lemma Bb_poly (hK : 0 < K) (k : ℕ) : ∃ k' : ℕ, ∀ θ : Par m K, θ.Bb k ≤ θ.X ^ k' := by
  have hX : ∀ θ : Par m K, 2 ≤ θ.X := X_ge
  have c : ∀ {c : ℝ}, 0 ≤ c → PolyLe (X (m := m) (K := K)) fun _ => c := .const hX
  have pk : PolyLe (X (m := m) (K := K)) fun θ => θ.X ^ k :=
    ⟨k, fun θ => ⟨pow_nonneg (by linarith [θ.X_ge]) _, le_rfl⟩⟩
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
  have pM' : PolyLe (X (m := m) (K := K)) fun θ => (θ.M : ℝ) :=
    ((c hK.le).mul hX (pL.mul hX pL)).mono fun θ => ⟨Nat.cast_nonneg _, by
      have := θ.M_le
      rw [← Y] at this
      linarith [sq (Real.log θ.Y)]⟩
  have pM : PolyLe (X (m := m) (K := K)) fun θ => (θ.M : ℝ) + 1 := pM'.add hX (c zero_le_one)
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
    have := pP.mul hX ((c zero_le_two).mul hX (pM'.mul hX (c (Nat.cast_nonneg (α := ℝ) m))))
    refine this.mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    push_cast; ring
  have pC : PolyLe (X (m := m) (K := K)) fun θ => (((θ.P + 1) * (4 * m) : ℕ) : ℝ) := by
    have := pP.mul hX (c (by positivity : (0 : ℝ) ≤ 4 * m))
    refine this.mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    push_cast; ring
  have pg : PolyLe (X (m := m) (K := K)) fun θ => θ.g :=
    (((c zero_le_two).mul hX pP).mul hX pB).add hX ((pκ.mul hX pR).add hX
      ((pC.mul hX pκ).mul hX ((c zero_le_one).add hX ((c zero_le_two).mul hX pμ))))
  have c3 := c (by norm_num : (0 : ℝ) ≤ 3)
  have c4 := c (by norm_num : (0 : ℝ) ≤ 4)
  have c5 := c (by norm_num : (0 : ℝ) ≤ 5)
  have c6 := c (by norm_num : (0 : ℝ) ≤ 6)
  have c9 := c (by norm_num : (0 : ℝ) ≤ 9)
  have c96 := c (by norm_num : (0 : ℝ) ≤ 96)
  have c1 := c zero_le_one
  have c2 := c zero_le_two
  have u1 := (c3.mul hX pB).mul hX pP
  have u2 := c5.mul hX (pR.add hX c1)
  have u3 := c2.mul hX pP
  have u6 := (c96.mul hX (c1.add hX pT)).mul hX (c1.add hX pg)
  have pQ : PolyLe (X (m := m) (K := K)) fun θ => θ.Q :=
    c5.mul hX (((((u1.add hX u2).add hX u3).add hX c5).add hX pT).add hX u6)
  have pE := (pP.mul hX (c (Nat.cast_nonneg (α := ℝ) m))).mul hX pM
  have pA := ((((c9.mul hX pE).add hX pQ).add hX (pg.mul hX pT)).add hX c6).add hX
    (c2.mul hX (pβ.mul hX pB))
  have pC' := c2.mul hX ((c4.add hX (pβ.mul hX pB)).add hX pδ)
  have p1 := (((c2.mul hX pk).mul hX pA).add hX pC').add hX c1
  obtain ⟨k', hk'⟩ := p1.add hX (c4.mul hX pk)
  exact ⟨k', fun θ => (hk' θ).2⟩

/-- The bits for the bound `N³ Q W² e^{g(T + β)}` on the values and the divisors from
    `e^{-βB}/4`. -/
lemma bits_bound (hK : 0 < K) {n k : ℕ} {R W : ℝ} (hW : 1 ≤ W)
    (hn : (n : ℝ) ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.X ^ k)
    (hR : 5 * R ≤ ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.Q * (W * W) *
      Real.exp (θ.g * (θ.T + θ.β))) (hR1 : 1 ≤ R) :
    (bits n R (Real.exp (-θ.β * θ.B) / 4) θ.δ : ℝ) ≤
      ((4 ^ ((θ.P + 1) * m * (θ.M + 1)) : ℕ) : ℝ) ^ 3 * θ.Bb k * (1 + Real.log W) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 ^ ((θ.P + 1) * m * (θ.M + 1)) := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := hN ▸ Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  rw [← hN] at hn hR ⊢
  have hβB : 0 ≤ θ.β * θ.B := mul_nonneg θ.β_pos.le θ.B_nonneg
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = Real.exp (-θ.β * θ.B) / 4 := ⟨_, rfl⟩
  rw [← hμdef]
  have hμ : 0 < μ := by rw [hμdef]; positivity
  have hμ1 : μ ≤ 1 := by
    have : Real.exp (-θ.β * θ.B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hμdef]; linarith
  have hδ := θ.δ_pos
  have hδ1 : θ.δ ≤ 1 := by linarith [θ.δ_lt]
  have hb := bits_le n hR1 hμ hμ1 hδ hδ1
  have hl4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlμ : Real.log μ = -(θ.β * θ.B) - Real.log 4 := by
    rw [hμdef, Real.log_div (by positivity) (by norm_num), Real.log_exp]; ring
  have hE0 : (0 : ℝ) ≤ ((θ.P : ℝ) + 1) * m * (θ.M + 1) := by positivity
  have hlN : Real.log N ≤ 3 * (((θ.P : ℝ) + 1) * m * (θ.M + 1)) := by
    rw [hN]; push_cast; rw [Real.log_pow]; push_cast
    nlinarith
  have hg := θ.g_nonneg hK
  have hT := θ.T_nonneg
  have hβ := θ.β_pos
  have hQ : 0 < θ.Q := by
    have q1 : 0 ≤ 3 * θ.B * (θ.P + 1) := by have := θ.B_nonneg; positivity
    have q2 : 0 ≤ 96 * (1 + (θ.T + θ.β)) * (1 + θ.g) :=
      mul_nonneg (by positivity) (by linarith)
    have q3 := Real.exp_pos (K * Real.log θ.Y)
    have q4 : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
    unfold Par.Q; linarith
  have hlQ : Real.log θ.Q ≤ θ.Q := by linarith [Real.log_le_sub_one_of_pos hQ]
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  have hR0 : 0 < R := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = 9 * (((θ.P : ℝ) + 1) * m * (θ.M + 1)) + θ.Q + θ.g * (θ.T + θ.β) + 6 +
      2 * (θ.β * θ.B) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 4 + θ.β * θ.B + Real.log (1 / θ.δ) := ⟨_, rfl⟩
  have L1 : Real.log (5 * R / μ ^ 2) ≤ A + 2 * Real.log W := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, hlμ]
    have h1 : Real.log (5 * R) ≤ Real.log ((N : ℝ) ^ 3 * θ.Q * (W * W) *
        Real.exp (θ.g * (θ.T + θ.β))) := Real.log_le_log (by positivity) hR
    have e1 : Real.log ((N : ℝ) ^ 3 * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β))) =
        3 * Real.log N + Real.log θ.Q + 2 * Real.log W + θ.g * (θ.T + θ.β) := by
      have w0 : W ≠ 0 := by positivity
      rw [Real.log_mul (x := (N : ℝ) ^ 3 * θ.Q * (W * W)) (by positivity) (by positivity),
        Real.log_exp, Real.log_mul (x := (N : ℝ) ^ 3 * θ.Q) (by positivity) (mul_ne_zero w0 w0),
        Real.log_mul (x := (N : ℝ) ^ 3) (by positivity) hQ.ne', Real.log_pow,
        Real.log_mul (x := W) w0 w0]
      push_cast; ring
    rw [e1] at h1
    rw [hA]; push_cast
    linarith
  have L2 : Real.log (2 / (μ * θ.δ)) ≤ C := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul hμ.ne' hδ.ne', hlμ, hC, one_div,
      Real.log_inv]
    linarith
  have hL1 : 0 ≤ Real.log (5 * R / μ ^ 2) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hX0 : 0 ≤ θ.X ^ k := pow_nonneg (by linarith [θ.X_ge]) _
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hC0 : 0 ≤ C := by rw [hC]; have := θ.log_δ.1; positivity
  have s1 : (n : ℝ) * Real.log (5 * R / μ ^ 2) ≤ (N : ℝ) ^ 3 * θ.X ^ k * (A + 2 * Real.log W) :=
    mul_le_mul hn L1 hL1 (by positivity)
  have e : θ.Bb k = 2 * θ.X ^ k * A + 2 * C + 1 + 4 * θ.X ^ k := by rw [hA, hC]; rfl
  rw [e]
  have t1 : 2 * C + 1 ≤ (N : ℝ) ^ 3 * (2 * C + 1) := le_mul_of_one_le_left (by positivity) hN3
  have t3 : 0 ≤ (N : ℝ) ^ 3 * (2 * θ.X ^ k * A + 2 * C + 1) * Real.log W := by positivity
  have t4 : 0 ≤ (N : ℝ) ^ 3 * (4 * θ.X ^ k) := by positivity
  have t5 : 2 * (n * Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * θ.δ))) + 1 ≤
      2 * ((N : ℝ) ^ 3 * θ.X ^ k * (A + 2 * Real.log W) + C) + 1 := by linarith
  refine hb.trans (t5.trans ?_)
  nlinarith

end Par

/-! ## Theorem 1 with rounding -/

section main
variable {m P : ℕ} {Ω : Type u}

set_option maxHeartbeats 400000 in
/-- **Theorem 1 with rounding.** In the setting of `theorem_one_cost`, let the weights and the
    entries of `Γ` at the nodes have modulus at most `W ≥ 1`. The same program, run with every
    input and every step rounded to `2^{-b}`, computes the correlators of the continuous bath up to
    `3δ`, with `b ≤ N³ X^K (1 + log W)`, `X = (J + 1)(P + 1)(1 + B) W'/δ`, `W' = 4m(P + 1)(T + β)`
    and `N = 4^((P + 1) m (M + 1))`. All its values, and the inputs, have modulus at most `2^b`. -/
theorem theorem_one_bits {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ W : ℝ, 1 ≤ W → (∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) →
        ∀ (Ω : Type u) (B : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P)), 0 ≤ B →
          Admissible T B h₀ l → ∃ (z : Ω → ℂ) (k b : ℕ),
            BitComputes (inputs Γ q β h₀ l) {z} k b δ ∧
            (k : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K ∧
            (b : ℝ) ≤ (4 ^ ((P + 1) * m * (q.length + 1))) ^ 3 *
              ((l.length + 1) * (P + 1) * (1 + B) * (4 * m * (P + 1) * (T + β) / δ)) ^ K *
                (1 + Real.log W) ∧
            (∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ∃ c, IsCorrF Γ β T (h₀ ω) (l.map fun s => s ω) c ∧ ‖z ω - c‖ ≤ 2 * δ := by
  obtain ⟨K₀, hK₀, hmain⟩ := rule_folds G hp
  obtain ⟨k₀, hk₀⟩ := Par.F_poly (m := m) hK₀
  obtain ⟨k₁, hk₁⟩ := Par.Bb_poly (m := m) hK₀ k₀
  refine ⟨max ⌈K₀⌉₊ (max k₀ k₁), fun P β T δ hβ hT hδ hδ1 hWY => ?_⟩
  obtain ⟨q, q1, q2, q3, q4⟩ := hmain P β T δ hβ hT hδ hδ1 hWY
  refine ⟨q, q1.trans ?_, fun W hW hWq Ω B h₀ l hB ⟨hk, H0, H1, H2⟩ => ?_⟩
  · have : K₀ ≤ (max ⌈K₀⌉₊ (max k₀ k₁) : ℕ) :=
      (Nat.le_ceil K₀).trans (by exact_mod_cast le_max_left _ _)
    gcongr
  let θ : Par m K₀ := ⟨l.length, P, q.length, β, T, δ, B, hβ, hT, hδ, hδ1, hWY, hB, q1⟩
  have hin : ruleIn Ω Γ q β ⊆ inputs Γ q β h₀ l := fun x hx => .inr (.inl hx)
  have gen : ∀ (re : Bool) (h : IOp m) (lam : Fin m → ℂ), ‖h‖ ≤ B → (∀ α, ‖lam α‖ ≤ 1) →
      ‖auxGenF (ruleFam Γ q) P β re h lam‖ ≤ θ.g := fun re h lam hh hlam => by
    refine (norm_gen_le _ β re h hlam (norm_fz_le (fun p hp => (q2 p hp).2) re) norm_ampX_le
      (norm_ampY_le q3 hβ.le (fun p hp => (q2 p hp).1) re) (card_mode m P _) rfl).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl
  have hg0 : 0 ≤ θ.g := θ.g_nonneg hK₀
  obtain ⟨g, hgdef⟩ : ∃ g, g = θ.g := ⟨_, rfl⟩
  rw [← hgdef] at gen hg0
  obtain ⟨Yk, hYk⟩ : ∃ Yk, Yk = Real.exp (K₀ * Real.log (4 * m * (P + 1) * (T + β) / δ)) :=
    ⟨_, rfl⟩
  have hYk0 : 0 ≤ Yk := hYk ▸ (Real.exp_pos _).le
  have hnode : ∀ p ∈ q, ‖p.1‖ ≤ Yk := fun p hp => hYk ▸ (q2 p hp).2
  have hW2 : 1 ≤ W * W := by nlinarith
  have hWW : W ≤ W * W := le_mul_of_one_le_right (by linarith) hW
  obtain ⟨V, hV⟩ : ∃ V, V = Yk + W * W := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by rw [hV]; linarith
  have hTβ : 0 ≤ T + β := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 4 ^ ((P + 1) * m * (q.length + 1)) := ⟨_, rfl⟩
  obtain ⟨d1, d2, d3, d4⟩ := dims_le m P q.length
  rw [← hN] at d1 d2 d3 d4
  obtain ⟨R, hR⟩ : ∃ R, R = genB (2 ^ m) ((P + 1) * (2 * (q.length * m))) ((P + 1) * (4 * m)) P
      B V + evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) + (B + (T + β) + 2 * V + 3) :=
    ⟨_, rfl⟩
  have hG0 := genB_nonneg (d := 2 ^ m) (κ := (P + 1) * (2 * (q.length * m)))
    (C := (P + 1) * (4 * m)) (P := P) hB (by linarith : 0 ≤ V)
  have hE1 := (evoBound_spec (N := N) (J := l.length + 1) hg0 le_rfl hTβ zero_le_one).1
  have hextra : B + (T + β) + 2 * V + 3 ≤ R := by rw [hR]; linarith
  have h1R : 1 ≤ R := by linarith
  have hvR : genB (2 ^ m) ((P + 1) * (2 * (q.length * m))) ((P + 1) * (4 * m)) P B V +
      evoBound N (l.length + 1) g 1 (T + β) 1 * (1 + 1) ≤ R := by rw [hR]; linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Real.exp (-β * B) / 4 := ⟨_, rfl⟩
  have hgu0 : ∀ p ∈ q, ‖gu β 0 p.1‖ ≤ 2 := fun p hp => norm_gu_le le_rfl hβ.le (q2 p hp).1
  have hgu1 : ∀ p ∈ q, ‖gu β β p.1‖ ≤ 2 := fun p hp => norm_gu_le hβ.le le_rfl (q2 p hp).1
  have hbW : ∀ α (i : Lex (Fin q.length × Fin m)), ‖(ruleFam Γ q).b α i‖ ≤ W * W := by
    intro α i
    show ‖(q.get (ofLex i).1).2 * Γ (q.get (ofLex i).1).1 (ofLex i).2 α‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hWq _ (node_mem _)).1 ((hWq _ (node_mem _)).2 _ _) (norm_nonneg _)
      (by linarith)
  have Kn : BKnown (ruleFam Γ q) (inputs Γ q β h₀ l) β V R μ :=
    { w := fun i => hin ⟨_, node_mem (ofLex i).1, .inl rfl⟩
      a := fun _ _ => g_ite gauss.one_mem gauss.zero_mem
      b := fun α i => bcost_mul (hin ⟨_, node_mem (ofLex i).1, .inr (.inl rfl)⟩)
        (hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inr ⟨(ofLex i).2, α, rfl⟩)))⟩)
        fun _ => (hbW α i).trans (by linarith)
      g0 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inl rfl))⟩
      g1 := fun i => hin ⟨_, node_mem (ofLex i).1, .inr (.inr (.inr (.inl rfl)))⟩
      nw := fun i => (hnode _ (node_mem _)).trans (by linarith)
      na := fun _ _ => by
        show ‖if _ then (1 : ℂ) else 0‖ ≤ 1
        split_ifs <;> simp
      nb := fun α i => (hbW α i).trans (by linarith)
      ng0 := fun i => hgu0 _ (node_mem _)
      ng1 := fun i => hgu1 _ (node_mem _)
      one_le := hV1
      le := by linarith }
  set z₀ := Real.exp (-β * B) / 2 with hz₀
  have hz : 0 < z₀ := by positivity
  have hz1 : z₀ ≤ 1 := by
    have : Real.exp (-β * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hμz : μ = z₀ / 2 := by rw [hμ, hz₀]; ring
  obtain ⟨za, zb, k, hc, hkle, hval⟩ := bcost_values Kn hβ.le (.inl rfl) (h₀ := h₀)
    (fun x hx => .inr (.inr (.inl hx))) (l := l)
    (fun s hs => ⟨fun x hx => .inr (.inr (.inr ⟨s, hs, hx⟩)), hk s hs⟩)
    ((card_auxF m P q.length).trans hN.symm)
    (by rw [Fintype.card_finset, Fintype.card_fin]) (card_mode m P _) rfl hg0 hT
    (δ := z₀ * δ / 8) (by positivity) (by nlinarith)
    (fun ω => gen _ _ _ (H0 ω).2.2 fun _ => by simp)
    (fun ω s hs => ⟨gen _ _ _ (H1 ω s hs).2.1 (s ω).lam_le, (H1 ω s hs).2.2⟩) H2 hB
    (fun ω i j => Quench.entry_le (H0 ω).2.2 i j)
    (fun s hs ω i j => Quench.entry_le (H1 ω s hs).2.1 i j) hvR
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const l hk
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF (l.map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧ ∃ c, IsCorrF Γ β T (h₀ ω)
      (l.map fun s => s ω) c ∧ ‖c₀ * (za ω / zb ω) - c‖ ≤ 2 * δ := fun ω => by
    obtain ⟨c, c1, c2, c3, c4⟩ := q4 (h₀ ω) (l.map fun s => s ω) (H0 ω).1 (H0 ω).2.1
      (fun s hs => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        exact ⟨(H1 ω s' hs').1, (H1 ω s' hs').2.2⟩) (by rw [List.map_map]; exact H2 ω)
    have hz2 : z₀ ≤ ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := by
      refine le_trans ?_ c3
      rw [hz₀]
      have := (H0 ω).2.2
      gcongr ?_ / 2
      exact Real.exp_le_exp.mpr (by nlinarith)
    obtain ⟨d1, d2⟩ := norm_div_sub_div_le hz hδ hδ1 hz2 c4 (hval ω).1 (hval ω).2
    have hb0 : 0 < ‖auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ := hz.trans_le hz2
    have hab : ‖auxValF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) /
        auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))‖ ≤ 2 := by
      rw [norm_div, div_le_iff₀ hb0]; exact c4
    have hzb : μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le (auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) (zb ω)
      rw [norm_sub_rev] at h1
      have h2 := (hval ω).2
      have h3 : z₀ * δ / 8 ≤ z₀ / 2 := by nlinarith
      rw [hμz]; linarith
    refine ⟨hzb, ?_, c, c1, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (auxValF (ruleFam Γ q) β (h₀ ω)
        (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P)))
      linarith
    · have e : c₀ * (za ω / zb ω) - c = c₀ * (za ω / zb ω - auxValF (ruleFam Γ q) β (h₀ ω)
          (l.map fun s => s ω) / auxValF (ruleFam Γ q) β (h₀ ω) ([] : List (FStep m P))) +
          (auxCorrF (ruleFam Γ q) β (h₀ ω) (l.map fun s => s ω) - c) := by
        rw [auxCorrF, hsgn ω]; ring
      rw [e, two_mul]
      refine norm_add_le_of_le ?_ c2
      rw [norm_mul]
      exact (mul_le_mul hs1 d2 (norm_nonneg _) zero_le_one).trans (one_mul δ).le
  have h3R : (3 : ℝ) ≤ R := by linarith
  have hprog : BComputes R μ (inputs Γ q β h₀ l) {fun ω => c₀ * (za ω / zb ω)} (k + 3) :=
    hc.bind fun S₁ _ g1 => (bcost_gauss hc₀ (hs1.trans h1R)).mul
      (k' := 1) (BComputes.op (.div (g1 (.inl rfl)) (g1 (.inr rfl)) fun ω => (key ω).1)
        fun ω => (key ω).2.1.trans h3R) fun ω => by
          rw [norm_mul]
          exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
            (by linarith)
  have ht : ∀ ω, ∀ s ∈ l, (s ω).t ≤ T := fun ω s hs => by
    refine le_trans ?_ (H2 ω)
    exact List.single_le_sum (fun x hx => by
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; exact (s' ω).t_nonneg) _
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hinR : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ R := by
    have hb : ∀ x ∈ inputs Γ q β h₀ l, ∀ ω, ‖x ω‖ ≤ B + (T + β) + 2 * V + 3 := by
      rintro x (hx | ⟨p, hp, hx | hx | hx | hx | ⟨α, α', hx⟩⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨s, hs, hx⟩) ω
      · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
        linarith
      · subst hx; exact (hnode p hp).trans (by linarith)
      · subst hx; exact (hWq p hp).1.trans (by linarith)
      · subst hx; exact (hgu0 p hp).trans (by linarith)
      · subst hx; exact (hgu1 p hp).trans (by linarith)
      · subst hx; exact ((hWq p hp).2 α α').trans (by linarith)
      · exact (Quench.entry_le (H0 ω).2.2 i j).trans (by linarith)
      · rcases hx with hx | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨α, rfl⟩
        · rw [Set.mem_singleton_iff.mp hx]
          show ‖((s ω).t : ℂ)‖ ≤ _
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (s ω).t_nonneg]
          linarith [ht ω s hs]
        · exact (Quench.entry_le (H1 ω s hs).2.1 i j).trans (by linarith)
        · exact (Quench.entry_le (H1 ω s hs).2.2 i j).trans (by linarith)
        · exact ((s ω).lam_le α).trans (by linarith)
    exact fun x hx ω => (hb x hx ω).trans hextra
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by rw [hμz]; linarith
  have hBit := hprog.bitComputes (ε := δ) hinR h1R hμ0 hμ1 hδ (by linarith)
  obtain ⟨-, hpow⟩ := bits_spec (k + 3) h1R hμ0 hμ1 hδ (by linarith)
  rw [hgdef] at hkle
  have hst := steps_le hK₀ θ d4 (by rw [hN]; exact stageCost_dim m P q.length) hkle
  have hX1 : 1 ≤ θ.X := by linarith [θ.X_ge]
  have hXK : ∀ j : ℕ, j ≤ max ⌈K₀⌉₊ (max k₀ k₁) →
      θ.X ^ j ≤ θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) := fun j hj => pow_le_pow_right₀ hX1 hj
  have hn : ((k + 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 * θ.X ^ k₀ := by
    push_cast
    exact hst.trans (mul_le_mul_of_nonneg_left (hk₀ θ) (by positivity))
  have hRb : 5 * R ≤ (N : ℝ) ^ 3 * θ.Q * (W * W) * Real.exp (θ.g * (θ.T + θ.β)) := by
    have := rb_le (N := N) (d := 2 ^ m) (κ := (P + 1) * (2 * (q.length * m)))
      (C := (P + 1) * (4 * m)) (P := P) (J := l.length) (B := B) (Yk := Yk) (W := W) (g := g)
      (Tβ := T + β) d1 d2 d3 d4 hB hYk0 hW hg0 hTβ
    rw [← hV, ← hR, hYk, hgdef] at this
    exact this
  have eN : (N : ℝ) = (4 : ℝ) ^ ((P + 1) * m * (q.length + 1)) := by rw [hN]; push_cast; ring
  refine ⟨fun ω => c₀ * (za ω / zb ω), k + 3, bits (k + 3) R μ δ, hBit, ?_, ?_,
    fun x hx ω => (hinR x hx ω).trans (hpow (by omega)), fun ω => (key ω).2.2⟩
  · calc ((k + 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 * θ.X ^ k₀ := hn
      _ ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) :=
        mul_le_mul_of_nonneg_left (hXK k₀ (by omega)) (by positivity)
      _ = _ := by rw [eN]; rfl
  · rw [hN] at hn hRb
    have hb := Par.bits_bound θ hK₀ (n := k + 3) (k := k₀) hW hn hRb h1R
    rw [← hN] at hb
    have hBX : θ.Bb k₀ ≤ θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) := (hk₁ θ).trans (hXK k₁ (by omega))
    have hl : 0 ≤ 1 + Real.log W := by linarith [Real.log_nonneg hW]
    calc (bits (k + 3) R μ δ : ℝ) ≤ (N : ℝ) ^ 3 * θ.Bb k₀ * (1 + Real.log W) := by
          rw [hμ]; exact hb
      _ ≤ (N : ℝ) ^ 3 * θ.X ^ (max ⌈K₀⌉₊ (max k₀ k₁)) * (1 + Real.log W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBX (by positivity)) hl
      _ = _ := by rw [eN]; rfl

end main

end ImpurityComplexity.Folds
