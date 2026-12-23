import ImpurityComplexity.JiangSplit
import ImpurityComplexity.JiangDark
import ImpurityComplexity.CTQMC

/-! # Thermal expectation values by compression and CT-QMC

Theorem 6.8 of Jiang et al. for the split Hamiltonian `H = H_bright ⊗ 1 + 1 ⊗ H_dark + V_res`:
CT-QMC (`ctqmc`) on the compressed Hamiltonian `P_𝕊 H P_𝕊 = H_ref + V_𝕊`, with
`H_ref = H_𝕊 ⊗ 1 + 1 ⊗ H_dark`, estimates `Tr (O ρ)` to `ε` with probability `1 - δ`
(`split_ctqmc`). For `H_ref` of this form and insertions `X_b ⊗ Y_b` the configuration values
factor into a trace on `𝕊` times a dark trace (`cfgValue_kron`). For the discrete model the split
comes from the dark form of the Krylov form (`DarkForm.split`), with `V_res` written as a sum of
`4 m (nlev + 2)`-many product terms of norm at most one (`DarkForm.vres_split`), and
`jiang_statics` estimates the thermal expectation value of any Hermitian `O` with `‖O‖ ≤ 1`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix MeasureTheory ProbabilityTheory DepthModel CTQMC
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

section Norms

variable {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

lemma norm_one_le : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  rw [← diagonal_one]; exact norm_diag_le _ zero_le_one fun _ => by simp

/-- An isometry has norm at most one. -/
lemma norm_isometry_le {E : Matrix k m ℂ} (h : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self E
  rw [h] at h1
  nlinarith [norm_nonneg E, norm_one_le (m := m)]

/-- **Compressions are contractions.** -/
lemma norm_submatrix_le (X : Matrix k k ℂ) {f : m → k} (hf : Function.Injective f) :
    ‖X.submatrix f f‖ ≤ ‖X‖ := by
  set E : Matrix k m ℂ := of fun x z => if x = f z then 1 else 0
  have hE : Eᴴ * E = 1 := by
    ext z w
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : z = w
    · simp [h]
    · simp [h, hf.ne h]
  have hX : X.submatrix f f = Eᴴ * X * E := by
    ext z w
    rw [submatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, E, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp [apply_ite star, ite_mul, mul_ite, Finset.sum_ite_eq']
  have h1 := norm_isometry_le hE
  rw [hX]
  calc ‖Eᴴ * X * E‖ ≤ ‖Eᴴ‖ * ‖X‖ * ‖E‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = ‖X‖ := by ring

/-- **A fermionic mode is a contraction**: `f² = 0` and `f†f + ff† = 1` give `‖f‖ ≤ 1`. -/
lemma norm_le_one_of_car {f : Matrix m m ℂ} (h0 : f * f = 0) (h1 : fᴴ * f + f * fᴴ = 1) :
    ‖f‖ ≤ 1 := by
  set P := fᴴ * f
  have hP : Pᴴ * P = P := by
    have e : f * fᴴ = 1 - fᴴ * f := eq_sub_of_add_eq' h1
    simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc f, e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc fᴴ f f, h0,
      Matrix.mul_zero, sub_zero]
  have h2 := l2_opNorm_conjTranspose_mul_self P
  rw [hP] at h2
  have h3 : ‖P‖ ≤ 1 := by nlinarith [norm_nonneg P]
  have h4 := l2_opNorm_conjTranspose_mul_self f
  nlinarith [norm_nonneg f]

end Norms

/-! ## Unitary changes of basis -/

section Conj

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

lemma thermalAvg_conj {W : Matrix q n ℂ} (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1)
    (H : Matrix n n ℂ) (O : Matrix q q ℂ) (β : ℝ) :
    thermalAvg (W * H * Wᴴ) β O = thermalAvg H β (Wᴴ * O * W) := by
  set A := heat H (β : ℂ)
  have hn : (W * A * Wᴴ * O).trace = (A * (Wᴴ * O * W)).trace := by
    rw [Matrix.mul_assoc (W * A), trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc (Wᴴ * O),
      ← Matrix.mul_assoc, trace_mul_comm]
  have hd : (W * A * Wᴴ).trace = A.trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [thermalAvg, thermalAvg, heat_conj_unitary h1 h2, hn, hd]

lemma norm_conj_le {W : Matrix q n ℂ} (h1 : Wᴴ * W = 1) (O : Matrix q q ℂ) :
    ‖Wᴴ * O * W‖ ≤ ‖O‖ := by
  have hW := norm_isometry_le h1
  calc ‖Wᴴ * O * W‖ ≤ ‖Wᴴ‖ * ‖O‖ * ‖W‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖O‖ * 1 := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = ‖O‖ := by ring

end Conj

/-! ## Configuration values of product form -/

section Kron

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- **Imaginary-time chains factor** for `A = A₁ ⊗ 1 + 1 ⊗ A₂` and insertions `X_j ⊗ Y_j`. -/
lemma chain_kron (A₁ : Matrix n n ℂ) (A₂ : Matrix p p ℂ) : ∀ (r : ℕ) (X : Fin r → Matrix n n ℂ)
    (Y : Fin r → Matrix p p ℂ) (t : ℝ) (τ : Fin r → ℝ),
    chain (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) r (fun j => X j ⊗ₖ Y j) t τ = chain A₁ r X t τ ⊗ₖ chain A₂ r Y t τ
  | 0, X, Y, t, τ => by rw [chain_zero, chain_zero, chain_zero, heat_kron]
  | r + 1, X, Y, t, τ => by
    rw [chain_succ, chain_succ, chain_succ, heat_kron]
    have := chain_kron A₁ A₂ r (Fin.tail X) (Fin.tail Y) (τ 0) (Fin.tail τ)
    rw [show (Fin.tail fun j => X j ⊗ₖ Y j) = fun j => Fin.tail X j ⊗ₖ Fin.tail Y j from rfl,
      this, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- **Configuration values factor** (proof of Theorem 6.8 of Jiang et al.): for
    `A = A₁ ⊗ 1 + 1 ⊗ A₂`, insertions `X_b ⊗ Y_b` and an observable `O₁ ⊗ O₂`, the configuration
    value is the product of a configuration value on the bright space and one on the dark
    space. -/
theorem cfgValue_kron {R : ℕ} (A₁ : Matrix n n ℂ) (A₂ : Matrix p p ℂ) (X : Fin R → Matrix n n ℂ)
    (Y : Fin R → Matrix p p ℂ) (β : ℝ) (O₁ : Matrix n n ℂ) (O₂ : Matrix p p ℂ) (c : Cfg R) :
    cfgValue (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) (fun b => X b ⊗ₖ Y b) β (O₁ ⊗ₖ O₂) c =
      cfgValue A₁ X β O₁ c * cfgValue A₂ Y β O₂ c := by
  rw [cfgValue, cfgValue, cfgValue, chain_kron A₁ A₂ c.1 (fun j => X (c.2.1 j))
    (fun j => Y (c.2.1 j)), ← mul_kronecker_mul, trace_kronecker]

/-- Configuration values are linear in the observable. -/
lemma cfgValue_sum {R : ℕ} {ν : Type*} (A : Matrix n n ℂ) (U : Fin R → Matrix n n ℂ) (β : ℝ)
    (s : Finset ν) (O : ν → Matrix n n ℂ) (c : Cfg R) :
    cfgValue A U β (∑ t ∈ s, O t) c = ∑ t ∈ s, cfgValue A U β (O t) c := by
  simp only [cfgValue, Finset.sum_mul, trace_sum]

end Kron

/-! ## CT-QMC on the compressed Hamiltonian -/

namespace Split

variable {n p ι : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype ι]
  [DecidableEq ι] [LinearOrder ι] (S : Split n p ι)

/-- The reference Hamiltonian `H_ref = H_𝕊 ⊗ 1 + 1 ⊗ H_dark` of the compressed problem. -/
noncomputable def Aref (τ T : ℝ) : Matrix (S.Cut τ T × p) (S.Cut τ T × p) ℂ :=
  S.M.H.submatrix Subtype.val Subtype.val ⊗ₖ 1 + 1 ⊗ₖ S.Hd

lemma Aref_herm (τ T : ℝ) : (S.Aref τ T).IsHermitian :=
  (isHermitian_kron_one (S.M.H_herm.submatrix _)).add (isHermitian_one_kron S.Hd_herm)

lemma inc_injective (τ T : ℝ) : Function.Injective (S.inc τ T) := by
  intro z w h
  simp only [inc, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

/-- Insertions of product form stay of product form after compression. -/
lemma kron_submatrix_inc (τ T : ℝ) (X : Matrix n n ℂ) (Y : Matrix p p ℂ) :
    (X ⊗ₖ Y).submatrix (S.inc τ T) (S.inc τ T) = X.submatrix Subtype.val Subtype.val ⊗ₖ Y := by
  ext z w; rfl

/-- **Theorem 6.8 of Jiang et al. for a split Hamiltonian.** Let `V_res = Σ_b v_b U_b` with
    `‖U_b‖ ≤ 1`, let the hypotheses of `split_compression` hold with accuracy `δc ≤ ε/2`, and let
    `O` be Hermitian with `‖O‖ ≤ 1`. CT-QMC (`ctqmc`, accuracy `ε/2`) on the compressed
    Hamiltonian `H_ref + Σ_b v_b U_b|_𝕊` on `𝕊 × (dark basis)` with the observable `O|_𝕊` gives `μ̂`
    with `|μ̂ - Tr (O ρ)| ≤ ε` with probability at least `1 - δ`. -/
theorem split_ctqmc [Nonempty n] [Nonempty p] {R : ℕ} {U : Fin R → Matrix (n × p) (n × p) ℂ}
    {v : Fin R → ℝ} (hU : ∀ b, ‖U b‖ ≤ 1) (hV : S.Vr = ∑ b, (v b : ℂ) • U b)
    {β τ δc Θ T : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hδc0 : 0 < δc) (hδc1 : δc < 1)
    (hΘ : (Fintype.card ι : ℝ) ^ 2 * S.M.J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) + 2 * Real.log (Real.exp (8 * S.M.κ) *
      (1 + 4 * S.M.η (hcap τ) β * Real.exp (S.M.η (hcap τ) β) / (Real.exp 1 * β * S.M.ω))) ≤ T)
    (hn : (Fintype.card ι : ℝ) * Real.exp (-(8 * τ)) ≤ 1)
    {O : Matrix (n × p) (n × p) ℂ} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδc : δc ≤ ε / 2) (hδ : 0 < δ) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight v) + Real.logb 2 (16 / (ε / 2)) ≤ K) {M : ℕ}
    (hM : 128 / (ε / 2 * gap β v) ^ 2 * Real.log (4 / δ) ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ → Ω → Cfg R} (hc : ∀ i, Measurable (c i))
    (hind : iIndepFun c P) (hlaw : ∀ i, P.map (c i) = law β v K) :
    1 - δ ≤ P.real {ω | ‖(muHat (S.Aref τ T) (fun b => (U b).submatrix (S.inc τ T) (S.inc τ T))
      v β (O.submatrix (S.inc τ T) (S.inc τ T)) c M ω : ℂ) - thermalAvg S.H β O‖ ≤ ε} := by
  obtain ⟨-, hne, -, hcomp⟩ := S.split_compression (χ := (Fintype.card ι : ℝ) + S.Φ.c + 1) hβ hτ
    hδc0 hδc1 hΘ hT hn (by have := (Nat.cast_nonneg (α := ℝ) S.Φ.c); linarith)
    (by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = 1))
      have h : ((Finset.univ.filter (S.M.depth · = 1)).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast this
      linarith)
    (fun d => by
      have := Finset.card_le_univ (Finset.univ.filter (S.M.depth · = d))
      have h : ((Finset.univ.filter (S.M.depth · = d)).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast this
      have := (Nat.cast_nonneg (α := ℝ) S.Φ.c)
      linarith)
  have := hne
  have hsum : S.Aref τ T + ∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T) = S.Hc τ T := by
    rw [Hc_eq, Aref, hV]
    congr 1
    ext z w
    simp [Matrix.sum_apply]
  have hVh : (∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T)).IsHermitian := by
    have : ∑ b, (v b : ℂ) • (U b).submatrix (S.inc τ T) (S.inc τ T) =
        S.Vr.submatrix (S.inc τ T) (S.inc τ T) := by
      rw [hV]; ext z w; simp [Matrix.sum_apply]
    rw [this]; exact S.Vr_herm.submatrix (S.inc τ T)
  have hq := ctqmc (S.Aref_herm τ T)
    (fun b => (norm_submatrix_le (U b) (S.inc_injective τ T)).trans (hU b)) hVh hβ
    (hO.submatrix (S.inc τ T)) ((norm_submatrix_le O (S.inc_injective τ T)).trans hO1)
    (half_pos hε) (by linarith) hδ hK hM hc hind hlaw
  refine hq.trans (measureReal_mono fun ω hω => ?_)
  obtain ⟨-, h2, -⟩ := hω
  rw [hsum] at h2
  simp only [Set.mem_ofPred_eq]
  have h3 := hcomp O
  calc _ ≤ ‖(muHat (S.Aref τ T) (fun b => (U b).submatrix (S.inc τ T) (S.inc τ T)) v β
        (O.submatrix (S.inc τ T) (S.inc τ T)) c M ω : ℂ) -
        thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T))‖ +
        ‖thermalAvg S.H β O - thermalAvg (S.Hc τ T) β (O.submatrix (S.inc τ T) (S.inc τ T))‖ := by
          rw [norm_sub_rev (thermalAvg S.H β O)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + δc * 1 := add_le_add h2 (h3.trans (mul_le_mul_of_nonneg_left hO1 hδc0.le))
    _ ≤ ε := by linarith

end Split

/-! ## The discrete model -/

namespace DarkForm

open DiscreteModel BD

variable {m L : ℕ} {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω)

lemma anti_pb_qa (k : Fin T.a) : Anti (pb m T.a) (qa k) := by
  have h := cs_pb (m := m) (fun _ => true) k
  unfold Anti; rw [qa, h, neg_neg]

lemma comm_qa {j : Fin T.a} {k : Fin T.a} (h : j ≠ k) :
    Commute ((T.cb j)ᴴ * pb m T.a) (qa k) ∧ Commute (pb m T.a * T.cb j) (qa k) := by
  have h1 : Anti (T.cb j)ᴴ (qa (m := m) k) := by
    have := (cs_qaH (m := m) T.sb h).conj'
    rwa [conjTranspose_conjTranspose] at this
  exact ⟨h1.mul_comm (T.anti_pb_qa k), (T.anti_pb_qa k).mul_comm (cs_qa T.sb h)⟩

/-- `V_res` commutes with the residual-bath modes. -/
lemma Vres_comm (i : T.K.Res) :
    T.Vres * (qa (m := m) (T.bix i) ⊗ₖ 1) = (qa (T.bix i) ⊗ₖ 1) * T.Vres := by
  rw [Vres, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨c1, c2⟩ := T.comm_qa (T.shell_ne i hj)
  rw [Cb, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, c1.eq, c2.eq]

variable (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))

/-- **The split of the discrete model** (Lemma 6.5 of Jiang et al.): the bright depth model of the
    dark form, the dark Hamiltonian and the residual coupling. -/
noncomputable def split : Split (Occ m T.a) (Finset (Fin (L - T.a))) T.K.Res where
  M := T.depthModel hω hJ0 hJ hH hpar
  Φ := T.depthFrame hω hJ0 hJ hH hpar
  Hd := T.Hdark
  Hd_herm := T.Hdark_herm
  Vr := T.Vres
  Vr_herm := T.Vres_herm
  Vr_comm i := T.Vres_comm i

lemma split_H : D.Ham = T.Uf * (T.split hω hJ0 hJ hH hpar).H * T.Ufᴴ :=
  T.ham_eq hω hJ0 hJ hH hpar

/-- The product terms of `V_res` are indexed by `(j, s)`, `j` a bright mode and `s : Fin 2`. -/
noncomputable def ix (b : Fin (T.a * 2)) : Fin T.a × Fin 2 := finProdFinEquiv.symm b

/-- The bright factors of the product terms of `V_res`: `c_j† P` and `P c_j`. -/
noncomputable def vB (b : Fin (T.a * 2)) : Op m T.a :=
  if (T.ix b).2 = 0 then (T.cb (T.ix b).1)ᴴ * pb m T.a else pb m T.a * T.cb (T.ix b).1

/-- The dark factors of the product terms of `V_res`: `B_j / r_j` and `B_j† / r_j`. -/
noncomputable def vD (b : Fin (T.a * 2)) :
    Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ :=
  if (T.ix b).2 = 0 then ((T.rb (T.ix b).1 : ℂ))⁻¹ • T.Bd (T.ix b).1
  else ((T.rb (T.ix b).1 : ℂ))⁻¹ • (T.Bd (T.ix b).1)ᴴ

/-- The weights of the product terms: `r_j` on the enlarged impurity. -/
noncomputable def vw (b : Fin (T.a * 2)) : ℝ :=
  if (T.ix b).1 ∈ T.shell then T.rb (T.ix b).1 else 0

lemma sum_fin2 {M : Type*} [AddCommMonoid M] (G : Fin (T.a * 2) → M) :
    ∑ b, G b = ∑ j, (G (finProdFinEquiv (j, 0)) + G (finProdFinEquiv (j, 1))) := by
  rw [← Equiv.sum_comp finProdFinEquiv G, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

lemma vw_pair (j : Fin T.a) (s : Fin 2) :
    T.vw (finProdFinEquiv (j, s)) = if j ∈ T.shell then T.rb j else 0 := by
  simp [vw, ix]

lemma Bd_zero {j : Fin T.a} (h : T.rb j = 0) : T.Bd j = 0 := by
  have h0 : ∑ k, ‖bathMat D T.K.u (T.br j) (T.dk k)‖ ^ 2 = 0 := by
    rw [rb, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h; exact h
  refine Finset.sum_eq_zero fun k _ => ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 k (Finset.mem_univ _)
  have hk : bathMat D T.K.u (T.br j) (T.dk k) = 0 := by simpa using this
  rw [hk, zero_smul]

/-- The bright mode on bright ⊗ dark is a fermionic mode. -/
lemma car_cb (j : Fin T.a) :
    (T.cb (m := m) j ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ)) *
      (T.cb j ⊗ₖ 1) = 0 ∧
    (T.cb (m := m) j ⊗ₖ (1 : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ))ᴴ *
      (T.cb j ⊗ₖ 1) + (T.cb j ⊗ₖ 1) * (T.cb j ⊗ₖ 1)ᴴ = 1 := by
  refine ⟨by rw [← mul_kronecker_mul, cs_sq, zero_kronecker], ?_⟩
  rw [kron_one_conj, ← mul_kronecker_mul, ← mul_kronecker_mul, ← add_kronecker, cs_car]
  simp

/-- `P ⊗ B_j / r_j` is a fermionic mode on bright ⊗ dark. -/
lemma car_Bd {j : Fin T.a} (h : T.rb j ≠ 0) :
    ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j)) * ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j)) = 0 ∧
      ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j))ᴴ * ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j)) +
        ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j)) *
          ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j))ᴴ = 1 := by
  set E := dmod T.sd fun k => bathMat D T.K.u (T.br j) (T.dk k)
  have hB : T.Bd j = E.B₀ 0 := T.Bd_eq j
  have hv0 : 0 ≤ E.vsq 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrb : T.rb j = √(E.vsq 0) := rfl
  have hrr : (T.rb j : ℂ) * T.rb j = E.vsq 0 := by
    rw [hrb, ← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
  have hr' : (T.rb j : ℂ) ≠ 0 := by exact_mod_cast h
  have hst : star ((T.rb j : ℂ))⁻¹ = ((T.rb j : ℂ))⁻¹ := by simp
  refine ⟨?_, ?_⟩
  · rw [smul_mul_smul_comm, ← mul_kronecker_mul, hB, E.B₀_sq, kronecker_zero, smul_zero]
  · rw [conjTranspose_smul, hst, conjTranspose_kronecker, pb_conj, smul_mul_smul_comm,
      smul_mul_smul_comm, ← mul_kronecker_mul, ← mul_kronecker_mul, pb_sq, ← smul_add,
      ← kronecker_add, hB, add_comm ((E.B₀ 0)ᴴ * E.B₀ 0), E.B₀_car, kronecker_smul,
      one_kronecker_one, smul_smul, ← hrr]
    have : (T.rb j : ℂ)⁻¹ * (T.rb j : ℂ)⁻¹ * ((T.rb j : ℂ) * T.rb j) = 1 := by field_simp
    rw [this, one_smul]

lemma vB_vD (j : Fin T.a) :
    T.vB (m := m) (finProdFinEquiv (j, 0)) ⊗ₖ T.vD (finProdFinEquiv (j, 0)) =
      (T.cb j ⊗ₖ 1)ᴴ * ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j)) ∧
    T.vB (m := m) (finProdFinEquiv (j, 1)) ⊗ₖ T.vD (finProdFinEquiv (j, 1)) =
      ((T.rb j : ℂ)⁻¹ • (pb m T.a ⊗ₖ T.Bd j))ᴴ * (T.cb j ⊗ₖ 1) := by
  have hst : star ((T.rb j : ℂ))⁻¹ = ((T.rb j : ℂ))⁻¹ := by simp
  simp only [vB, vD, ix, Equiv.symm_apply_apply, ite_true, one_ne_zero, ite_false]
  refine ⟨?_, ?_⟩
  · rw [kron_one_conj, mul_smul_comm, ← mul_kronecker_mul, Matrix.one_mul, kronecker_smul]
  · rw [conjTranspose_smul, hst, conjTranspose_kronecker, pb_conj, smul_mul_assoc,
      ← mul_kronecker_mul, Matrix.mul_one, kronecker_smul]

include hω in
/-- **Lemma 6.5, product form.** `V_res = Σ_b v_b (X_b ⊗ Y_b)` over `b = (j, s)`, with
    `X_b ⊗ Y_b = c_j† P ⊗ B_j / r_j` and `P c_j ⊗ B_j† / r_j`, `‖X_b ⊗ Y_b‖ ≤ 1`,
    `v_b = r_j ≥ 0` on the enlarged impurity and `W = Σ_b v_b ≤ 4 m ω`. -/
theorem vres_split :
    T.Vres = ∑ b, (T.vw b : ℂ) • (T.vB b ⊗ₖ T.vD b) ∧ (∀ b, ‖T.vB (m := m) b ⊗ₖ T.vD b‖ ≤ 1) ∧
      (∀ b, 0 ≤ T.vw b) ∧ totalWeight T.vw ≤ 4 * m * ω := by
  have hpair := T.vB_vD (m := m)
  refine ⟨?_, fun b => ?_, fun b => ?_, ?_⟩
  · rw [sum_fin2, Vres, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T.shell),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ x ∈ Finset.univ.filter (· ∉ T.shell), ((T.vw (finProdFinEquiv (x, 0)) : ℂ) •
        (T.vB (m := m) (finProdFinEquiv (x, 0)) ⊗ₖ T.vD (finProdFinEquiv (x, 0))) +
        (T.vw (finProdFinEquiv (x, 1)) : ℂ) •
          (T.vB (finProdFinEquiv (x, 1)) ⊗ₖ T.vD (finProdFinEquiv (x, 1)))) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [vw_pair, (Finset.mem_filter.mp hx).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [vw_pair, vw_pair, ite_eq_left hj, (hpair j).1, (hpair j).2, Cb]
    by_cases hr : T.rb j = 0
    · simp [hr, T.Bd_zero hr]
    · have hr' : (T.rb j : ℂ) ≠ 0 := by exact_mod_cast hr
      have hst : star ((T.rb j : ℂ))⁻¹ = ((T.rb j : ℂ))⁻¹ := by simp
      rw [kron_one_conj, conjTranspose_smul, hst, conjTranspose_kronecker, pb_conj,
        mul_smul_comm, smul_mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, smul_smul, mul_inv_cancel₀ hr', one_smul, one_smul]
  · obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨d0, d1⟩ := T.car_cb (m := m) j
    have hd := norm_le_one_of_car d0 d1
    by_cases hr : T.rb j = 0
    · have : T.vD (finProdFinEquiv (j, s)) = 0 := by
        simp [vD, ix, hr, T.Bd_zero hr]
      rw [this, kronecker_zero, norm_zero]; exact zero_le_one
    · obtain ⟨b0, b1⟩ := T.car_Bd (m := m) hr
      have hb' := norm_le_one_of_car b0 b1
      have hn := mul_le_mul hd hb' (norm_nonneg _) zero_le_one
      rw [one_mul] at hn
      obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      · rw [(hpair j).1]
        refine (l2_opNorm_mul _ _).trans ?_
        rwa [l2_opNorm_conjTranspose]
      · rw [(hpair j).2]
        refine (l2_opNorm_mul _ _).trans ?_
        rw [l2_opNorm_conjTranspose, mul_comm]; exact hn
  · unfold vw
    by_cases h : (T.ix b).1 ∈ T.shell
    · rw [ite_eq_left h]; exact T.rb_nonneg _
    · rw [ite_eq_right h]
  · rw [totalWeight, sum_fin2]
    simp only [vw_pair]
    have h1 : ∀ x : Fin T.a, |(if x ∈ T.shell then T.rb x else 0)| +
        |(if x ∈ T.shell then T.rb x else 0)| = 2 * (if x ∈ T.shell then T.rb x else 0) := by
      intro x
      by_cases hx : x ∈ T.shell
      · rw [ite_eq_left hx, abs_of_nonneg (T.rb_nonneg x)]; ring
      · rw [ite_eq_right hx]; simp
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    have := T.sum_rb_le hω
    linarith

/-- **Configuration values for the discrete model** (Theorem 6.8 of Jiang et al.): for an
    observable `O₁ ⊗ O₂` in the split basis, each configuration value is a trace over the cut
    bright space `𝕊` times a trace of `e^{-τ H_dark}` and the dark factors `B_j / r_j`,
    `B_j† / r_j` (a Gaussian correlator of the dark modes). -/
theorem cfgValue_dark (τ Tc β : ℝ) (O₁ : Op m T.a)
    (O₂ : Matrix (Finset (Fin (L - T.a))) (Finset (Fin (L - T.a))) ℂ) (c : Cfg (T.a * 2)) :
    cfgValue ((T.split hω hJ0 hJ hH hpar).Aref τ Tc) (fun b =>
      (T.vB b ⊗ₖ T.vD b).submatrix ((T.split hω hJ0 hJ hH hpar).inc τ Tc)
        ((T.split hω hJ0 hJ hH hpar).inc τ Tc)) β ((O₁ ⊗ₖ O₂).submatrix
          ((T.split hω hJ0 hJ hH hpar).inc τ Tc) ((T.split hω hJ0 hJ hH hpar).inc τ Tc)) c =
      cfgValue ((T.depthModel hω hJ0 hJ hH hpar).H.submatrix
        (Subtype.val : (T.split hω hJ0 hJ hH hpar).Cut τ Tc → _) Subtype.val)
        (fun b => (T.vB b).submatrix Subtype.val Subtype.val) β
        (O₁.submatrix Subtype.val Subtype.val) c * cfgValue T.Hdark T.vD β O₂ c := by
  simp only [Split.kron_submatrix_inc]
  exact cfgValue_kron _ _ _ _ β _ _ c

/-- The CT-QMC estimate of `Tr (O ρ)` for the discrete model: `μ̂` for the compressed split
    Hamiltonian, with `V_res` in product form and `O` in the split basis. -/
noncomputable def est (τ Tc β : ℝ) (O : Op m L) {Ω : Type*} (c : ℕ → Ω → Cfg (T.a * 2)) (M : ℕ)
    (x : Ω) : ℝ :=
  muHat ((T.split hω hJ0 hJ hH hpar).Aref τ Tc) (fun b => (T.vB b ⊗ₖ T.vD b).submatrix
    ((T.split hω hJ0 hJ hH hpar).inc τ Tc) ((T.split hω hJ0 hJ hH hpar).inc τ Tc)) T.vw β
    ((T.Ufᴴ * O * T.Uf).submatrix ((T.split hω hJ0 hJ hH hpar).inc τ Tc)
      ((T.split hω hJ0 hJ hH hpar).inc τ Tc)) c M x

/-- **Statics of the discrete model without an oracle** (Theorems 6.6 and 6.8 and Lemma 6.5 of
    Jiang et al.). Let `O` be Hermitian with `‖O‖ ≤ 1`, let the cutoffs `τ, T_c` satisfy the
    hypotheses of `split_compression` with accuracy `δc ≤ ε/2`, and let the configurations be
    independent with law `law β v K`, with `K` and `M` as in `ctqmc` (accuracy `ε/2`) for the
    weights `v` of `vres_split` (`Σ_b |v_b| ≤ 4 m ω`). Then `|est - Tr (O ρ_β)| ≤ ε` with
    probability at least `1 - δ`. -/
theorem jiang_statics {β τ δc Θ Tc : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hδc0 : 0 < δc)
    (hδc1 : δc < 1) (hΘ : (Fintype.card T.K.Res : ℝ) ^ 2 * J ≤ Θ)
    (hT : 4 * Real.log (2 / (δc / (4 * (1 + β * Θ))) ^ 4) +
      2 * Real.log (Real.exp (8 * (T.depthModel hω hJ0 hJ hH hpar).κ) *
        (1 + 4 * (T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β *
          Real.exp ((T.depthModel hω hJ0 hJ hH hpar).η (hcap τ) β) /
            (Real.exp 1 * β * ω))) ≤ Tc)
    (hn : (Fintype.card T.K.Res : ℝ) * Real.exp (-(8 * τ)) ≤ 1)
    {O : Op m L} (hO : O.IsHermitian) (hO1 : ‖O‖ ≤ 1) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδc : δc ≤ ε / 2) (hδ : 0 < δ) {K : ℕ}
    (hK : 4 * Real.exp 1 * (β * totalWeight T.vw) + Real.logb 2 (16 / (ε / 2)) ≤ K) {M : ℕ}
    (hM : 128 / (ε / 2 * gap β T.vw) ^ 2 * Real.log (4 / δ) ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℕ → Ω → Cfg (T.a * 2)}
    (hc : ∀ i, Measurable (c i)) (hind : iIndepFun c P) (hlaw : ∀ i, P.map (c i) = law β T.vw K) :
    1 - δ ≤ P.real {x | ‖(T.est hω hJ0 hJ hH hpar τ Tc β O c M x : ℂ) -
      thermalAvg D.Ham β O‖ ≤ ε} := by
  obtain ⟨hV, hU, -, -⟩ := T.vres_split hω
  have h := (T.split hω hJ0 hJ hH hpar).split_ctqmc hU hV hβ hτ hδc0 hδc1 hΘ hT hn
    (isHermitian_conjTranspose_mul_mul T.Uf hO) ((norm_conj_le T.Uf_left O).trans hO1) hε hε1 hδc
    hδ hK hM hc hind hlaw
  rw [T.split_H hω hJ0 hJ hH hpar, thermalAvg_conj T.Uf_left T.Uf_right]
  exact h

end DarkForm

end ImpurityComplexity.Jiang
