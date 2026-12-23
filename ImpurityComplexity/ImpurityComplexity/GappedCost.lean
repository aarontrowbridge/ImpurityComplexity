import ImpurityComplexity.PowerState
import ImpurityComplexity.TaylorEvolution
import ImpurityComplexity.QuenchValue
import ImpurityComplexity.OrbData
import ImpurityComplexity.TheoremOneCost

/-! # Theorem 4 with a count of operations

One straight-line program computes the ground-state correlator of a family of gapped discrete
baths. It forms the truncated Hamiltonian from the data, the state of the power method for it,
and the correlator of that state by Taylor steps. The count is polynomial in the dimension of the
kept space, in `1 + T`, in the norm of the truncated Hamiltonian and in `log (1/δ)`.
-/

namespace ImpurityComplexity.Quench

open Matrix NormedSpace Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

variable {m L : ℕ}

/-! ## The Hamiltonian as a combination of the data -/

section lin

variable (s : Fin L → Prop) [DecidablePred s]

/-- The bath annihilator for the sign pattern `s`. -/
noncomputable def cs (p : Fin L) : Matrix (Occ m L) (Occ m L) ℂ :=
  parity (Fin m) ⊗ₖ (if s p then jw p else (jw p)ᴴ)

/-- Index of the data: impurity entries, hybridizations, their conjugates and levels. -/
abbrev Ix (m L : ℕ) :=
  (Finset (Fin m) × Finset (Fin m)) ⊕ ((Fin m × Fin L) ⊕ ((Fin m × Fin L) ⊕ Fin L))

/-- The data as numbers. -/
noncomputable def dat (D : DiscreteModel m L) : Ix m L → ℂ :=
  Sum.elim (fun p => D.Himp p.1 p.2)
    (Sum.elim (fun p => D.V p.1 p.2) (Sum.elim (fun p => star (D.V p.1 p.2)) fun p => (D.ε p : ℂ)))

/-- The matrix multiplying each number. -/
noncomputable def coef : Ix m L → Matrix (Occ m L) (Occ m L) ℂ :=
  Sum.elim (fun p => imp (Matrix.single p.1 p.2 1))
    (Sum.elim (fun p => (d p.1)ᴴ * cs s p.2) (Sum.elim (fun p => (cs s p.2)ᴴ * d p.1)
      fun p => (cs s p)ᴴ * cs s p - if s p then 0 else 1))

lemma gmat_coef (a : Ix m L) : GMat (coef s a) := by
  have hc : ∀ p, GMat (cs (m := m) s p) := fun p => GMat.parity.kron (by
    unfold GMat; split_ifs
    · exact GMat.jw p
    · exact (GMat.jw p).H)
  have hd : ∀ α : Fin m, GMat (d (L := L) α) := fun α => (GMat.jw α).kron GMat.one
  rcases a with p | p | p | p
  · exact (GMat.single p.1 p.2).kron GMat.one
  · exact (hd p.1).H.mul (hc p.2)
  · exact (hc p.2).H.mul (hd p.1)
  · refine ((hc p).H.mul (hc p)).sub ?_
    unfold GMat; split_ifs
    · exact fun i j => by simp [gauss.zero_mem]
    · exact GMat.one

/-- Impurity operators as a linear map. -/
noncomputable def impL : IOp m →ₗ[ℂ] Matrix (Occ m L) (Occ m L) ℂ where
  toFun X := imp X
  map_add' X Y := Matrix.add_kronecker X Y 1
  map_smul' c X := Matrix.smul_kronecker c X 1

lemma imp_lin (X : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) :
    (imp X : Matrix (Occ m L) (Occ m L) ℂ) =
      ∑ p : Finset (Fin m) × Finset (Fin m), X p.1 p.2 • imp (Matrix.single p.1 p.2 1) := by
  have e : (imp X : Matrix (Occ m L) (Occ m L) ℂ) = impL X := rfl
  conv_lhs => rw [e, Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e2 : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e2, map_smul]; rfl

/-- With the sign pattern `s`, the Hamiltonian is a combination of the data. -/
theorem HQ_lin {D : DiscreteModel m L} (hs : ∀ p, 0 < D.ε p ↔ s p) :
    HQ D = ∑ a, dat D a • coef s a := by
  have hc : ∀ p, D.c p = cs s p := by
    intro p; unfold DiscreteModel.c c₀ cs; rw [if_congr (hs p) rfl rfl]
  simp only [Fintype.sum_sum_type, dat, coef, Sum.elim_inl, Sum.elim_inr]
  rw [HQ, Ham, Hhyb, Hbath, eb, imp_lin]
  simp only [hc, DiscreteModel.B, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.sum_mul,
    Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib]
  have e : ∀ p, (D.ε p : ℂ) • ((cs s p)ᴴ * cs s p - if s p then 0 else 1) =
      (D.ε p : ℂ) • ((cs s p)ᴴ * cs s p) -
      ((if 0 < D.ε p then 0 else D.ε p : ℝ) : ℂ) • (1 : Matrix (Occ m L) (Occ m L) ℂ) := by
    intro p
    rw [smul_sub, if_congr (hs p) rfl rfl]
    split_ifs <;> simp
  simp only [e, Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_smul, Complex.star_def]
  abel

end lin

/-! ## Entries of the truncated matrices -/

section cost

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The input numbers: data of the model, impurity operators and time. -/
def gapIn (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ) : Set (Ω → ℂ) :=
  mEnt (fun ω => (D ω).Himp) ∪ mEnt (fun ω => Matrix.of (D ω).V) ∪
    vEnt (fun ω p => ((D ω).ε p : ℂ)) ∪ mEnt A ∪ mEnt B ∪ {fun ω => (t ω : ℂ)}

lemma keep_sum {α : Type*} [Fintype α] (K : ℕ) (x : α → ℂ) (R : α → Matrix (Occ m L) (Occ m L) ℂ) :
    keep K (∑ a, x a • R a) = ∑ a, x a • keep K (R a) := by
  ext i j; simp [keep, Matrix.sum_apply]

lemma cost_keepHQ (s : Fin L → Prop) [DecidablePred s] {D : Ω → DiscreteModel m L}
    (hs : ∀ ω p, 0 < (D ω).ε p ↔ s p) (K : ℕ) (hH : mEnt (fun ω => (D ω).Himp) ⊆ S)
    (hV : mEnt (fun ω => Matrix.of (D ω).V) ⊆ S) (hε : vEnt (fun ω p => ((D ω).ε p : ℂ)) ⊆ S) :
    Computes S (mEnt fun ω => keep K (HQ (D ω))) (Fintype.card (Ix m L) * 1 +
      Fintype.card (Kept m L K) * Fintype.card (Kept m L K) * (3 * Fintype.card (Ix m L) + 1)) := by
  have e : (fun ω => keep K (HQ (D ω))) = fun ω => ∑ a, dat (D ω) a • keep K (coef s a) := by
    funext ω; rw [HQ_lin s (hs ω), keep_sum]
  rw [e]
  refine cost_lincomb (x := fun a ω => dat (D ω) a) (fun a => ?_) fun a i j => gmat_coef s a i.1 j.1
  rcases a with p | p | p | p
  · exact .of_subset (sub_single.mpr (mEnt_sub.mp hH p.1 p.2)) 1
  · exact .of_subset (sub_single.mpr (mEnt_sub.mp hV p.1 p.2)) 1
  · exact .op (.conj (mEnt_sub.mp hV p.1 p.2))
  · exact .of_subset (sub_single.mpr (vEnt_sub.mp hε p)) 1

/-- `keep K ∘ imp` as a linear map. -/
noncomputable def keepImp (K : ℕ) : IOp m →ₗ[ℂ] Matrix (Kept m L K) (Kept m L K) ℂ where
  toFun X := keep K (imp X)
  map_add' X Y := by ext i j; simp [keep, imp, Matrix.add_kronecker]
  map_smul' c X := by ext i j; simp [keep, imp, Matrix.smul_kronecker]

lemma cost_keepImp (K : ℕ) {A : Ω → IOp m} (hA : mEnt A ⊆ S) :
    Computes S (mEnt fun ω => keep K (imp (A ω) : Matrix (Occ m L) (Occ m L) ℂ))
      (Fintype.card (Kept m L K) * Fintype.card (Kept m L K) *
        (3 * (Fintype.card (Finset (Fin m)) * Fintype.card (Finset (Fin m))) + 1)) :=
  cost_linear (keepImp K) (fun i j a b => ((GMat.single i j).kron GMat.one) a.1 b.1) hA

lemma cost_msmul {ι : Type*} [Fintype ι] {c : Ω → ℂ} {X : Ω → Matrix ι ι ℂ} (hc : c ∈ S)
    (hX : mEnt X ⊆ S) :
    Computes S (mEnt fun ω => c ω • X ω) (Fintype.card ι * Fintype.card ι * 1) := by
  have h := Computes.range (S := S) (k := 1) (f := fun p : ι × ι => fun ω => (c ω • X ω) p.1 p.2)
    fun p => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact cost_mul hc (mEnt_sub.mp hX p.1 p.2)
  rwa [Fintype.card_prod] at h

end cost

/-! ## The error for one model -/

section error

variable {D : DiscreteModel m L} {Δ W Λ v : ℝ}

lemma abs_lowest_le {a : Type*} [Fintype a] [DecidableEq a] {T : Matrix a a ℂ} {l : ℝ}
    (hl : IsLowest (op T) l) : |l| ≤ ‖T‖ := by
  obtain ⟨ψ, h1, h2⟩ := hl.attained
  rw [← h2]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [h1, one_mul]
  have := (op T).le_opNorm ψ
  rwa [h1, mul_one] at this

lemma trace_cyc {a : Type*} [Fintype a] (A E₁ B Y E₂ : Matrix a a ℂ) :
    (A * (E₁ * (B * Y) * E₂)).trace = (Y * (E₂ * A * E₁ * B)).trace := by
  calc (A * (E₁ * (B * Y) * E₂)).trace = ((A * E₁ * B * Y) * E₂).trace := by
        simp only [Matrix.mul_assoc]
    _ = (E₂ * (A * E₁ * B * Y)).trace := Matrix.trace_mul_comm _ _
    _ = ((E₂ * A * E₁ * B) * Y).trace := by simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

/-- **Error of the power method for one model.** -/
theorem power_error (h : D.Bounds Δ W Λ v) {χ : EuclideanSpace ℂ (Finset (Fin m))} (hχ : ‖χ‖ = 1)
    (hχ0 : op D.Himp χ = 0) {P₀ : EuclideanSpace ℂ (Occ m L) →L[ℂ] EuclideanSpace ℂ (Occ m L)}
    {e₀ g : ℝ} (hG : IsGround (op D.Ham) P₀ e₀ g) (hg : 0 < g) (h0 : P₀ ≠ 0) {A B : IOp m}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (t : ℝ) {ℓ : ℝ} (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    (hsmall : 12 * ((Λ + W * K + v) * Real.exp (-ℓ)) ≤ g) {c : ℝ}
    (hc1 : Λ + W * K + v + g ≤ c) (hc2 : c ≤ Λ + W * K + v + g + 1) (r : ℕ) :
    ‖corr D.Ham (imp A) (imp B) P₀ t - (keep K (imp A) *
      (exp ((-(Complex.I * t)) • keep K (HQ D)) * (keep K (imp B) * powState c (keep K (HQ D)) r) *
        exp ((Complex.I * t) • keep K (HQ D)))).trace‖
      ≤ 16 * ((1 + v * |t|) * Real.exp (-ℓ) + (Λ + W * K + v) * Real.exp (-ℓ) / g) +
        14 * r * v * Real.exp (-ℓ) / g + 3 * Fintype.card (Kept m L K) *
          Real.exp (-(r * g / (2 * (2 * (Λ + W * K + v) + g + 1)))) := by
  set τ := Real.exp (-ℓ) with hτ
  set ΛK := Λ + W * K + v with hΛK
  set T := keep K (HQ D) with hTdef
  have hW : 0 ≤ W := h.Δ_pos.le.trans h.Δ_le
  have hΛ := Λ_nonneg h
  have hv := h.v_pos
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ4 : τ ≤ 1 / 2 := by
    rw [hτ]
    have : Real.exp (-ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hT : T.IsHermitian := (HQ_herm h).submatrix _
  have hTn : ‖T‖ ≤ ΛK := norm_keep_HQ_le h K
  have hK1 : 0 < K := by
    have hC : 0 < cutoffConst Δ W Λ v := by
      unfold cutoffConst
      have h1 : 0 < W / Δ := div_pos (h.Δ_pos.trans_le h.Δ_le) h.Δ_pos
      have h2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by
        have := h.Δ_pos; positivity
      have h3 : 0 ≤ 2 * (|Λ| / Δ) := by have := h.Δ_pos; positivity
      linarith
    have hl : 0 < ℓ / Real.log ℓ :=
      div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos hC hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  obtain ⟨l, Ph, hl, hP⟩ := exists_spectral_matrix hT g
  -- Ritz step
  have hJ : (1 : Matrix (Kept m L K) (Kept m L K) ℂ)ᴴ * 1 = 1 := by simp
  have hθ : ∀ ψ, op D.Ham ψ = (e₀ : ℂ) • ψ → ‖adjoint (embed m L K) ψ -
      op (1 * (1 : Matrix (Kept m L K) (Kept m L K) ℂ)ᴴ) (adjoint (embed m L K) ψ)‖ ≤ 0 * ‖ψ‖ := by
    intro ψ _; simp [op]
  have hTζ : ‖T - (1 : Matrix (Kept m L K) (Kept m L K) ℂ)ᴴ * keep K (HQ D) * 1‖ ≤ 0 := by
    simp [hTdef]
  obtain ⟨-, hR⟩ := ritz_discrete h hχ hχ0 hG hg h0 hA hB t hℓ hK hJ hθ hTζ hl hP
    (by rw [← hτ]; linarith) (by rw [← hτ]; linarith)
  simp only [add_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at hR
  rw [← hTdef, ← hτ, ← hΛK] at hR
  -- spread of the low eigenvalues
  have hG' : IsGround (gapped h).H P₀ (e₀ - D.eb) g := by
    rw [gapped_H h] at hG; exact hG.shift
  have eHK : op T = (trunc h K).HK := op_few_HQ h K
  have tl1 : ∀ ψ, ‖(cutoff h K).P (P₀ ψ)‖ ≤ τ * ‖P₀ ψ‖ := by
    intro ψ
    have h1 := ground_tail_le h hχ hχ0 hG hg.le hℓ hK (X := 1) norm_one_matrix_le 0 ψ
    have e : op (imp (1 : IOp m) : Matrix (Occ m L) (Occ m L) ℂ) = 1 := by
      rw [imp, one_kronecker_one, op, map_one]
    rwa [e, GappedHam.U, evol_zero] at h1
  have hTr : Trial (trunc h K) P₀ (ropL (1 : Matrix (Kept m L K) (Kept m L K) ℂ)) (op T) τ 0 0
      (v * τ) := by
    have e1 : ropL (1 : Matrix (Kept m L K) (Kept m L K) ℂ) = 1 := by
      ext ψ y; simp [ropL_apply]
    refine ⟨ropL_iso hJ, tl1, fun ψ => ?_, ?_, ?_⟩
    · rw [e1]; simp
    · rw [← eHK, ← op_compress, ← map_sub]; exact hTζ
    · show v * τ + _ * 0 + 0 ≤ v * τ; simp
  have hvΛ : v ≤ ΛK := by
    rw [hΛK]; have := mul_nonneg hW (Nat.cast_nonneg (α := ℝ) K); linarith
  have hvτ : 12 * (v * τ) ≤ g := by
    have := mul_le_mul_of_nonneg_right hvΛ hτ0.le; linarith
  have hw : ∀ ψ, op Ph ψ = ψ → (⟪ψ, op T ψ⟫_ℂ).re ≤ (l + 7 * (v * τ)) * ‖ψ‖ ^ 2 :=
    fun ψ hψ => hTr.spread hG' hg h0 hτ0.le le_rfl (by linarith) hvτ hl hP hψ
  -- power method
  have hl1 := abs_lowest_le hl
  have hlo : -ΛK ≤ l := by linarith [neg_abs_le l]
  have hhi : l ≤ ΛK := by linarith [le_abs_self l]
  have hcl : g ≤ c - l := by linarith
  have hcl2 : c - l ≤ 2 * ΛK + g + 1 := by linarith
  set X := exp ((Complex.I * t) • T) * keep K (imp A) * exp ((-(Complex.I * t)) • T) *
    keep K (imp B) with hX
  have hPw := power_close' hT hl hP (hTn.trans (show ΛK ≤ c by linarith)) hw
    (show l < l + g / 2 by linarith) (show l + g / 2 ≤ c by linarith)
    (show l + 7 * (v * τ) ≤ c by linarith) r X
  have hXn : ‖X‖ ≤ 1 := by
    have u1 := norm_unitary hT t
    have u2 := norm_unitary hT (-t)
    have e : -(Complex.I * t) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [← e] at u2
    have a1 := (norm_keep_le K (imp A)).trans ((norm_imp_le (L := L) A).trans hA)
    have a2 := (norm_keep_le K (imp B)).trans ((norm_imp_le (L := L) B).trans hB)
    calc ‖X‖ ≤ ‖exp ((Complex.I * t) • T)‖ * ‖keep K (imp A)‖ * ‖exp ((-(Complex.I * t)) • T)‖ *
          ‖keep K (imp B)‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have e1 : (keep K (imp A) * (exp ((-(Complex.I * t)) • T) * (keep K (imp B) * powState c T r) *
      exp ((Complex.I * t) • T))).trace -
      (keep K (imp A) * (exp ((-(Complex.I * t)) • T) * (keep K (imp B) * (Ph.trace⁻¹ • Ph)) *
      exp ((Complex.I * t) • T))).trace = ((powState c T r - Ph.trace⁻¹ • Ph) * X).trace := by
    rw [trace_cyc, trace_cyc, hX, Matrix.sub_mul, trace_sub]
  have b1 : 2 * r * (7 * (v * τ)) / (c - l) ≤ 14 * r * v * τ / g := by
    rw [div_le_div_iff₀ (by linarith) hg]
    have : 0 ≤ (r : ℝ) * v * τ := by positivity
    nlinarith
  have b2 : Real.exp (-(r * (l + g / 2 - l) / (c - l))) ≤
      Real.exp (-(r * g / (2 * (2 * ΛK + g + 1)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [show l + g / 2 - l = g / 2 by ring, div_le_div_iff₀ (by positivity) (by linarith)]
    have : 0 ≤ (r : ℝ) * g := by positivity
    nlinarith
  have hd : (0 : ℝ) ≤ 3 * Fintype.card (Kept m L K) := by positivity
  have key : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := fun a b c =>
    (norm_sub_le_norm_sub_add_norm_sub a c b).trans_eq (by rw [norm_sub_rev c b])
  refine (key _ _ ((keep K (imp A) * (exp ((-(Complex.I * t)) • T) *
      (keep K (imp B) * (Ph.trace⁻¹ • Ph)) * exp ((Complex.I * t) • T))).trace)).trans ?_
  rw [e1]
  calc _ ≤ 16 * ((1 + v * |t|) * τ + ΛK * τ / g) + (14 * r * v * τ / g + 3 * Fintype.card
          (Kept m L K) * Real.exp (-(r * g / (2 * (2 * ΛK + g + 1))))) * 1 :=
        add_le_add hR (hPw.trans (mul_le_mul (add_le_add b1
          (mul_le_mul_of_nonneg_left b2 hd)) hXn (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end error

/-! ## The trace by Taylor steps -/

section trace

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- Operations for one column of the trace. -/
noncomputable def colCost (N : ℕ) (g δ : ℝ) : ℝ :=
  4 * (3 + 1) * (g * 2 + 2) * (order N 3 g 2 1 1 (δ / N) + 3) * (N + 1) ^ 2

/-- **The trace by Taylor steps.** The trace of `X₁ e^{G₁} X₂ X₃ e^{G₃}` within `δ`, one column at
    a time, for `‖G‖ ≤ g` and `‖X‖ ≤ 1`. -/
theorem cost_trace3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G₁ G₃ X₁ X₂ X₃ : Ω → Matrix ι ι ℂ} (h0 : (fun _ => (0 : ℂ)) ∈ S)
    (h1 : (fun _ => (1 : ℂ)) ∈ S) (hG₁ : mEnt G₁ ⊆ S) (hG₃ : mEnt G₃ ⊆ S) (hX₁ : mEnt X₁ ⊆ S)
    (hX₂ : mEnt X₂ ⊆ S) (hX₃ : mEnt X₃ ⊆ S) {g δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hG : ∀ ω, ‖G₁ ω‖ ≤ g ∧ ‖G₃ ω‖ ≤ g) (hX : ∀ ω, ‖X₁ ω‖ ≤ 1 ∧ ‖X₂ ω‖ ≤ 1 ∧ ‖X₃ ω‖ ≤ 1) :
    ∃ (z : Ω → ℂ) (n : ℕ), Computes S {z} n ∧
      (n : ℝ) ≤ Fintype.card ι * (colCost (Fintype.card ι) g δ + 2) + 1 ∧
      ∀ ω, ‖z ω - (X₁ ω * (exp (G₁ ω) * (X₂ ω * X₃ ω) * exp (G₃ ω))).trace‖ ≤ δ := by
  set N := Fintype.card ι with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hδ' : 0 < δ / N := div_pos hδ hN0
  have hδ'1 : δ / N < 1 :=
    (div_le_self hδ.le (by rw [hN]; exact_mod_cast Fintype.card_pos)).trans_lt hδ1
  let l : List (Stage Ω ι) :=
    [⟨fun _ => 1, G₁, X₁⟩, ⟨fun _ => 0, fun _ => 0, X₂⟩, ⟨fun _ => 1, G₃, X₃⟩]
  have hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ 1 := by
    intro ω s hs
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨zero_le_one, (hG ω).1, (hX ω).1⟩
    · exact ⟨le_rfl, by simpa using hg, (hX ω).2.1⟩
    · exact ⟨zero_le_one, (hG ω).2, (hX ω).2.2⟩
  have ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ 2 := by intro ω; simp only [l]; norm_num
  have hent : {a | ∃ s ∈ l, a ∈ s.ent} ⊆ S := by
    rintro a ⟨s, hs, ha⟩
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hs
    have e1 : (fun ω => (((fun _ : Ω => (1 : ℝ)) ω : ℝ) : ℂ)) = fun _ => 1 := by
      funext ω; simp
    have e0 : (fun ω => (((fun _ : Ω => (0 : ℝ)) ω : ℝ) : ℂ)) = fun _ => 0 := by
      funext ω; simp
    have hz : mEnt (fun _ : Ω => (0 : Matrix ι ι ℂ)) ⊆ S :=
      mEnt_sub.mpr fun i j => by simpa using h0
    rcases hs with rfl | rfl | rfl <;>
      rcases ha with ha | ha | ha <;> simp only [Set.mem_singleton_iff] at ha
    · rw [ha, e1]; exact h1
    · exact hG₁ ha
    · exact hX₁ ha
    · rw [ha, e0]; exact h0
    · exact hz ha
    · exact hX₂ ha
    · rw [ha, e1]; exact h1
    · exact hG₃ ha
    · exact hX₃ ha
  have he : ∀ i : ι, vEnt (fun _ : Ω => (Pi.single i 1 : ι → ℂ)) ⊆ S := by
    intro i
    refine vEnt_sub.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using h1
    · simpa [Pi.single_apply, hj] using h0
  have parts := fun i : ι => evolution_cost l (fun _ => Pi.single i 1) (fun _ => Pi.single i 1)
    (V := 1) hg le_rfl (by norm_num : (0 : ℝ) ≤ 2) le_rfl hδ' hδ'1 hl ht
    (fun ω => by simp [Pi.norm_single])
  choose zz nn c1 c2 c3 using parts
  have hlen : l.length = 3 := rfl
  have hc : ∀ i, (nn i : ℝ) ≤ colCost N g δ := by
    intro i; have := c2 i; rw [hlen] at this; unfold colCost; push_cast at this ⊢; linarith
  have hc0 : 0 ≤ colCost N g δ := (Nat.cast_nonneg _).trans (hc (Classical.arbitrary ι))
  have c4 := cost_sum (S := S) (k := ⌈colCost N g δ⌉₊) Finset.univ fun i _ =>
    ((c1 i).mono (Set.union_subset (Set.union_subset (he i) (he i)) hent) subset_rfl le_rfl).le
      (Nat.cast_le.mp ((hc i).trans (Nat.le_ceil _)))
  refine ⟨fun ω => ∑ i, zz i ω, _, c4, ?_, fun ω => ?_⟩
  · rw [Finset.card_univ, ← hN]
    have := Nat.ceil_lt_add_one hc0
    push_cast
    nlinarith
  · have hev : evo l ω = X₁ ω * (exp (G₁ ω) * (X₂ ω * X₃ ω) * exp (G₃ ω)) := by
      simp only [evo, l, List.foldr_cons, List.foldr_nil, Complex.ofReal_one, Complex.ofReal_zero,
        one_smul, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have e : ∀ i, Pi.single i 1 ⬝ᵥ (evo l ω *ᵥ Pi.single i 1) = evo l ω i i := by
      intro i; simp
    rw [← hev, Matrix.trace, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖zz i ω - (evo l ω).diag i‖ ≤ ∑ _i : ι, δ / N :=
          Finset.sum_le_sum fun i _ => by rw [Matrix.diag_apply, ← e]; exact c3 i ω
      _ = δ := by rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul]; field_simp

end trace

/-! ## The theorem -/

section main

lemma norm_powState_le {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}
    (hT : T.IsHermitian) {c l : ℝ} (hc : ‖T‖ ≤ c) (hl : IsLowest (op T) l) (hlc : l < c) (r : ℕ) :
    ‖powState c T r‖ ≤ 1 := by
  obtain ⟨k, b, lam, -, hb, hle, hM, htr⟩ := eig_data hT hc
  obtain ⟨-, i₀, hi₀⟩ := lowest_eig b hT hb hl
  set Z : ℝ := ∑ i, (c - lam i) ^ r with hZ
  have hnn : ∀ i, 0 ≤ (c - lam i) ^ r := fun i => pow_nonneg (sub_nonneg.mpr (hle i)) r
  have hle1 : ∀ i, (c - lam i) ^ r ≤ Z := fun i =>
    Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hZ0 : 0 < Z := by
    have := hle1 i₀; rw [hi₀] at this; exact (pow_pos (by linarith) r).trans_le this
  have e : powState c T r = ((Z⁻¹ : ℝ) : ℂ) • ((c : ℂ) • 1 - T) ^ r := by
    rw [powState, htr, Complex.ofReal_inv]
  have hσ : (powState c T r).IsHermitian := by
    rw [e, IsHermitian, conjTranspose_smul, conjTranspose_pow, (shift_herm hT c).eq,
      Complex.star_def, Complex.conj_ofReal]
  have hs : ∀ i, op (powState c T r) (b i) = ((Z⁻¹ * (c - lam i) ^ r : ℝ) : ℂ) • b i := by
    intro i
    rw [e, op, map_smul, smul_apply, ← op, hM r i, smul_smul]
    push_cast; rfl
  refine norm_le_of_eig b (op_sa hσ) hs zero_le_one fun i => ?_
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ0.le) (hnn i)), inv_mul_le_iff₀ hZ0, mul_one]
  exact hle1 i

lemma cutoffConst_pos {Δ W Λ v : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hv : 0 ≤ v) :
    0 < cutoffConst Δ W Λ v := by
  unfold cutoffConst
  have h1 : 0 < W / Δ := div_pos (hΔ.trans_le hΔW) hΔ
  have h2 : 0 ≤ 2 * Real.exp 1 ^ 2 * (v / Δ) * (W / Δ) := by positivity
  have h3 : 0 ≤ 2 * (|Λ| / Δ) := by positivity
  linarith

/-- Operations of the program for Theorem 4. -/
noncomputable def gapCost (I F d k : ℕ) (gT δ : ℝ) : ℝ :=
  (I * 1 + d * d * (3 * I + 1) + (2 + d * d * (3 * (F * F) + 1) + d * d * (3 * (F * F) + 1) +
    powCost d k + (4 + d * d * 1 + d * d * 1)) : ℕ) + (d * (colCost d gT (δ / 4) + 2) + 1)

variable {Ω : Type*}

/-- **Theorem 4 with a count of operations.** For a family of gapped discrete baths with fixed
    bounds, sign pattern of the levels and zero mode of the impurity, one program computes the
    ground-state correlator within `δ` from the data, the impurity operators and the time. It
    forms the truncated Hamiltonian, the state of the power method with `2^k` steps and the
    correlator of that state by Taylor steps. -/
theorem gapped_discrete_cost {Δ W Λ v g T δ ℓ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ)
    (hv : 0 < v) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K) (k : ℕ)
    (hτ : (16 * (1 + v * T + (Λ + W * K + v) / g) + 14 * 2 ^ k * v / g) * Real.exp (-ℓ) ≤ δ / 2)
    (hr : 3 * Fintype.card (Kept m L K) *
      Real.exp (-(2 ^ k * g / (2 * (2 * (Λ + W * K + v) + g + 1)))) ≤ δ / 4)
    (s : Fin L → Prop) [DecidablePred s] (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
    (t : Ω → ℝ) (hD : ∀ ω, (D ω).Bounds Δ W Λ v) (hs : ∀ ω p, 0 < (D ω).ε p ↔ s p)
    (hχ : ∀ ω, ∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op (D ω).Himp χ = 0)
    (hA : ∀ ω, ‖A ω‖ ≤ 1) (hB : ∀ ω, ‖B ω‖ ≤ 1) (ht : ∀ ω, |t ω| ≤ T) :
    ∃ (z : Ω → ℂ) (n : ℕ), Computes (gapIn D A B t) {z} n ∧
      (n : ℝ) ≤ gapCost (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
        (Fintype.card (Kept m L K)) k (T * (Λ + W * K + v)) δ ∧
      ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
        ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ := by
  set ΛK := Λ + W * K + v with hΛK
  set d := Fintype.card (Kept m L K) with hd
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos hΔ hΔW hv.le) hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  set S₀ := gapIn D A B t with hS₀
  have iH : mEnt (fun ω => (D ω).Himp) ⊆ S₀ := fun x hx => by simp [hS₀, gapIn, hx]
  have iV : mEnt (fun ω => Matrix.of (D ω).V) ⊆ S₀ := fun x hx => by simp [hS₀, gapIn, hx]
  have iε : vEnt (fun ω p => ((D ω).ε p : ℂ)) ⊆ S₀ := fun x hx => by simp [hS₀, gapIn, hx]
  have iA : mEnt A ⊆ S₀ := fun x hx => by simp [hS₀, gapIn, hx]
  have iB : mEnt B ⊆ S₀ := fun x hx => by simp [hS₀, gapIn, hx]
  have it : (fun ω => (t ω : ℂ)) ∈ S₀ := by simp [hS₀, gapIn]
  -- the matrices
  set H : Ω → Matrix (Kept m L K) (Kept m L K) ℂ := fun ω => keep K (HQ (D ω)) with hH
  have hHh : ∀ ω, (H ω).IsHermitian := fun ω => (HQ_herm (hD ω)).submatrix _
  have hHn : ∀ ω, ‖H ω‖ ≤ ΛK := fun ω => norm_keep_HQ_le (hD ω) K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
  -- the shift of the power method
  set cN : ℕ := ⌈ΛK + g⌉₊ with hcN
  set cQ : ℚ := (cN : ℚ) with hcQ
  have hcR : ((cQ : ℚ) : ℝ) = (cN : ℝ) := by rw [hcQ, Rat.cast_natCast]
  have hc1 : ΛK + g ≤ (cQ : ℝ) := by rw [hcR]; exact Nat.le_ceil _
  have hc2 : (cQ : ℝ) ≤ ΛK + g + 1 := by
    rw [hcR]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have low : ∀ ω, ∃ l, IsLowest (op (H ω)) l ∧ l < (cQ : ℝ) := by
    intro ω
    obtain ⟨l, -, hl, -⟩ := exists_spectral_matrix (hHh ω) g
    exact ⟨l, hl, by linarith [le_abs_self l, abs_lowest_le hl, hHn ω]⟩
  have htr : ∀ ω, ((((cQ : ℝ) : ℂ) • 1 - H ω) ^ 2 ^ k).trace ≠ 0 := by
    intro ω h0
    obtain ⟨l, hl, hlc⟩ := low ω
    obtain ⟨h1, -⟩ := trace_pow_ge (hHh ω) hl ((hHn ω).trans (show ΛK ≤ (cQ : ℝ) by linarith))
      (2 ^ k)
    rw [h0, Complex.zero_re] at h1
    linarith [pow_pos (sub_pos.mpr hlc) (2 ^ k)]
  -- the program before the Taylor steps
  set σ : Ω → Matrix (Kept m L K) (Kept m L K) ℂ := fun ω => powState (cQ : ℝ) (H ω) (2 ^ k)
    with hσ
  set G₁ : Ω → Matrix (Kept m L K) (Kept m L K) ℂ := fun ω => (-(Complex.I * (t ω : ℂ))) • H ω
    with hG₁
  set G₃ : Ω → Matrix (Kept m L K) (Kept m L K) ℂ := fun ω => (Complex.I * (t ω : ℂ)) • H ω
    with hG₃
  set XA : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => keep K (imp (A ω) : Matrix (Occ m L) (Occ m L) ℂ) with hXA
  set XB : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => keep K (imp (B ω) : Matrix (Occ m L) (Occ m L) ℂ) with hXB
  set U : Set (Ω → ℂ) := ({fun _ => (0 : ℂ)} ∪ {fun _ => (1 : ℂ)}) ∪ mEnt XA ∪ mEnt XB ∪
    mEnt σ ∪ (mEnt G₁ ∪ mEnt G₃) with hU
  set F := Fintype.card (Finset (Fin m))
  set I := Fintype.card (Ix m L)
  have cU : Computes S₀ U (I * 1 + d * d * (3 * I + 1) + (2 + d * d * (3 * (F * F) + 1) +
      d * d * (3 * (F * F) + 1) + powCost d k + (4 + d * d * 1 + d * d * 1))) := by
    refine (cost_keepHQ s hs K iH iV iε).bind fun S₁ s1 g1 => ?_
    have c01 : Computes S₁ ({fun _ => (0 : ℂ)} ∪ {fun _ => (1 : ℂ)}) (1 + 1) := by
      have a := (cost_rat (S := S₁) 0).union (cost_rat 1)
      simpa using a
    have cA : Computes S₁ (mEnt XA) _ := cost_keepImp K (iA.trans s1)
    have cB : Computes S₁ (mEnt XB) _ := cost_keepImp K (iB.trans s1)
    have cσ : Computes S₁ (mEnt σ) _ := cost_powState g1 cQ k htr
    have cG : Computes S₁ (mEnt G₁ ∪ mEnt G₃) ((1 + 1 + (1 + 1)) + (d * d * 1 + d * d * 1)) := by
      have e1 : (fun ω => -(Complex.I * (t ω : ℂ))) = fun ω => (-Complex.I) * (t ω : ℂ) := by
        funext ω; ring
      have a1 : Computes S₁ {fun ω => -(Complex.I * (t ω : ℂ))} (1 + 1) := by
        rw [e1]
        exact (cost_gauss (gauss.neg_mem I_mem_gauss)).bind fun S' a b =>
          cost_mul (sub_single.mp b) (a (s1 it))
      have a2 : Computes S₁ {fun ω => Complex.I * (t ω : ℂ)} (1 + 1) :=
        (cost_gauss I_mem_gauss).bind fun S' a b => cost_mul (sub_single.mp b) (a (s1 it))
      exact (a1.union a2).bind fun S₂ s2 g2 =>
        (cost_msmul (g2 (by simp)) (g1.trans s2)).union (cost_msmul (g2 (by simp)) (g1.trans s2))
    exact ((((c01.union cA).union cB).union cσ).union cG).le (le_of_eq (by ring))
  -- the Taylor steps
  have hX : ∀ ω, ‖XA ω‖ ≤ 1 ∧ ‖XB ω‖ ≤ 1 ∧ ‖σ ω‖ ≤ 1 := by
    intro ω
    obtain ⟨l, hl, hlc⟩ := low ω
    exact ⟨(norm_keep_le K _).trans ((norm_imp_le (L := L) _).trans (hA ω)),
      (norm_keep_le K _).trans ((norm_imp_le (L := L) _).trans (hB ω)),
      norm_powState_le (hHh ω) ((hHn ω).trans (by linarith)) hl hlc _⟩
  have hGn : ∀ ω, ‖G₁ ω‖ ≤ T * ΛK ∧ ‖G₃ ω‖ ≤ T * ΛK := by
    intro ω
    have ht' : ‖Complex.I * (t ω : ℂ)‖ ≤ T := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht ω
    constructor
    · refine (norm_smul_le _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul ht' (hHn ω) (norm_nonneg _) hT
    · exact (norm_smul_le _ _).trans (mul_le_mul ht' (hHn ω) (norm_nonneg _) hT)
  have sub : ∀ {Z : Set (Ω → ℂ)}, Z ⊆ U → Z ⊆ S₀ ∪ U := fun h => h.trans Set.subset_union_right
  obtain ⟨z, n₂, cz, hn₂, hz⟩ := cost_trace3 (S := S₀ ∪ U) (g := T * ΛK) (δ := δ / 4) (G₁ := G₁)
    (G₃ := G₃) (X₁ := XA)
    (X₂ := XB) (X₃ := σ) (Or.inr (by simp [hU])) (Or.inr (by simp [hU]))
    (sub (by intro x hx; simp [hU, hx])) (sub (by intro x hx; simp [hU, hx]))
    (sub (by intro x hx; simp [hU, hx])) (sub (by intro x hx; simp [hU, hx]))
    (sub (by intro x hx; simp [hU, hx])) (mul_nonneg hT hΛK0) (by positivity) (by linarith)
    hGn hX
  refine ⟨z, _, cU.bind fun S' h1 h2 => cz.mono (Set.union_subset h1 h2) subset_rfl le_rfl, ?_,
    fun ω P₀ e₀ hG h0 => ?_⟩
  · unfold gapCost; push_cast at hn₂ ⊢; linarith
  -- the error
  obtain ⟨χ, hχ1, hχ0⟩ := hχ ω
  set τ := Real.exp (-ℓ) with hτdef
  have hτ0 : 0 < τ := Real.exp_pos _
  have hgK : 0 ≤ ΛK / g := div_nonneg hΛK0 hg.le
  have hsmall : 12 * (ΛK * τ) ≤ g := by
    have a : 16 * (ΛK / g) * τ ≤ δ / 2 := by
      have : 0 ≤ (16 * (1 + v * T) + 14 * 2 ^ k * v / g) * τ := by positivity
      nlinarith
    have b : ΛK * τ = g * (ΛK / g * τ) := by field_simp
    rw [b]; nlinarith
  have hp := power_error (hD ω) hχ1 hχ0 hG hg h0 (hA ω) (hB ω) (t ω) hℓ hK hsmall hc1 hc2 (2 ^ k)
  have key : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := fun a b c =>
    (norm_sub_le_norm_sub_add_norm_sub a c b).trans_eq (by rw [norm_sub_rev c b])
  refine (key _ _ ((XA ω * (exp (G₁ ω) * (XB ω * σ ω) * exp (G₃ ω))).trace)).trans ?_
  refine (add_le_add (hz ω) hp).trans ?_
  push_cast
  have e1 : 16 * ((1 + v * |t ω|) * τ + ΛK * τ / g) + 14 * 2 ^ k * v * τ / g ≤
      (16 * (1 + v * T + ΛK / g) + 14 * 2 ^ k * v / g) * τ := by
    have : v * |t ω| ≤ v * T := mul_le_mul_of_nonneg_left (ht ω) hv.le
    have e : 16 * ((1 + v * |t ω|) * τ + ΛK * τ / g) + 14 * 2 ^ k * v * τ / g =
        (16 * (1 + v * |t ω| + ΛK / g) + 14 * 2 ^ k * v / g) * τ := by ring
    rw [e]; gcongr
  linarith

end main

/-! ## The choice of the parameters -/

section choice

lemma sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 ≤ 16 * Real.exp (y / 2) := by
  have h := Real.add_one_le_exp (y / 4)
  have h2 : (y / 4) ^ 2 ≤ Real.exp (y / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [← Real.exp_natCast_mul] at h2
  have e : ((2 : ℕ) : ℝ) * (y / 4) = y / 2 := by push_cast; ring
  rw [e] at h2
  nlinarith

lemma two_pow_log (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) ∧ 2 ^ (Nat.log 2 n + 1) ≤ 2 * n + 2 := by
  refine ⟨Nat.lt_pow_succ_log_self (by norm_num) n, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.pow_log_le_self 2 hn.ne'
    rw [pow_succ]; omega

lemma log_card_kept_le (m L K : ℕ) :
    Real.log (Fintype.card (Kept m L K)) ≤ m + K * Real.log (L + 1) := by
  have hL : 0 ≤ Real.log ((L : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hR : 0 ≤ (m : ℝ) + K * Real.log (L + 1) := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card (Kept m L K)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact hR
  have h : (Fintype.card (Kept m L K) : ℝ) ≤ 2 ^ m * ((L : ℝ) + 1) ^ K := by
    exact_mod_cast card_kept_le m L K
  refine (Real.log_le_log (by exact_mod_cast hpos) h).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma exp_tail {P δ ℓ : ℝ} (hP : 0 < P) (hδ : 0 < δ) (hℓ0 : 0 ≤ ℓ)
    (hℓ : 2 * Real.log (64 * P / δ) ≤ ℓ) : P * (1 + ℓ) ^ 2 * Real.exp (-ℓ) ≤ δ / 2 := by
  have hE : (1 + ℓ) ^ 2 * Real.exp (-ℓ) ≤ 32 * Real.exp (-(ℓ / 2)) := by
    have h1 := sq_le_exp (by linarith : (0 : ℝ) ≤ 1 + ℓ)
    have h2 : Real.exp ((1 + ℓ) / 2) * Real.exp (-ℓ) = Real.exp (1 / 2) * Real.exp (-(ℓ / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h4 := Real.exp_pos (-ℓ)
    calc (1 + ℓ) ^ 2 * Real.exp (-ℓ) ≤ 16 * Real.exp ((1 + ℓ) / 2) * Real.exp (-ℓ) :=
          mul_le_mul_of_nonneg_right h1 h4.le
      _ = 16 * (Real.exp (1 / 2) * Real.exp (-(ℓ / 2))) := by rw [mul_assoc, h2]
      _ ≤ 16 * (2 * Real.exp (-(ℓ / 2))) := by gcongr; exact exp_half_le_two
      _ = 32 * Real.exp (-(ℓ / 2)) := by ring
  have hE2 : Real.exp (-(ℓ / 2)) ≤ δ / (64 * P) := by
    have h2 : Real.exp (-(ℓ / 2)) ≤ Real.exp (-Real.log (64 * P / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [show Real.exp (-Real.log (64 * P / δ)) = δ / (64 * P) by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]] at h2
  calc P * (1 + ℓ) ^ 2 * Real.exp (-ℓ) = P * ((1 + ℓ) ^ 2 * Real.exp (-ℓ)) := by ring
    _ ≤ P * (32 * (δ / (64 * P))) := mul_le_mul_of_nonneg_left (hE.trans (by linarith)) hP.le
    _ = δ / 2 := by field_simp; ring

lemma power_steps {d R g δ y : ℝ} (hd : 0 < d) (hR : 0 < R) (hg : 0 < g) (hδ : 0 < δ)
    (hy : 2 * R / g * Real.log (12 * d / δ) ≤ y) :
    3 * d * Real.exp (-(y * g / (2 * R))) ≤ δ / 4 := by
  have h1 : Real.log (12 * d / δ) ≤ y * g / (2 * R) := by
    rw [le_div_iff₀ (by linarith)]
    have e : 2 * R / g * Real.log (12 * d / δ) * g = Real.log (12 * d / δ) * (2 * R) := by
      field_simp
    nlinarith
  have h2 : Real.exp (-(y * g / (2 * R))) ≤ δ / (12 * d) := by
    have := Real.exp_le_exp.mpr (neg_le_neg h1)
    rwa [show Real.exp (-Real.log (12 * d / δ)) = δ / (12 * d) by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]] at this
  calc 3 * d * Real.exp (-(y * g / (2 * R))) ≤ 3 * d * (δ / (12 * d)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = δ / 4 := by field_simp; ring

/-- `Λ + v + W (C + 1)` bounds the truncated Hamiltonian per unit of `1 + ℓ`. -/
noncomputable def gapL1 (Δ W Λ v : ℝ) : ℝ := Λ + v + W * (cutoffConst Δ W Λ v + 1)

/-- `log (12/δ) + m + (C + 1) log (L + 1)` bounds `log (12 d/δ)` per unit of `1 + ℓ`. -/
noncomputable def gapLg (m L : ℕ) (Δ W Λ v δ : ℝ) : ℝ :=
  Real.log (12 / δ) + m + (cutoffConst Δ W Λ v + 1) * Real.log (L + 1)

/-- The constant `P` with `ℓ = max 4 (2 log (64 P/δ))`. -/
noncomputable def gapP (m L : ℕ) (Δ W Λ v g T δ : ℝ) : ℝ :=
  16 * (1 + v * T) + 16 * gapL1 Δ W Λ v / g + 56 * v / g +
    56 * v / g * ((2 * gapL1 Δ W Λ v + g + 1) / g) * gapLg m L Δ W Λ v δ

set_option maxHeartbeats 1000000 in
/-- **The parameters.** `ℓ = max 4 (2 log (64 P/δ))`, `K = ⌈C ℓ/log ℓ⌉` and `2^k` steps of the
    power method meet the conditions of `gapped_discrete_cost`. -/
theorem gapped_params {Δ W Λ v g T δ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ) (hv : 0 < v)
    (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (m L : ℕ) :
    ∃ (ℓ : ℝ) (K k : ℕ), ℓ = max 4 (2 * Real.log (64 * gapP m L Δ W Λ v g T δ / δ)) ∧
      K = ⌈cutoffConst Δ W Λ v * (ℓ / Real.log ℓ)⌉₊ ∧
      (2 ^ k : ℝ) ≤ 4 + 4 * ((2 * gapL1 Δ W Λ v + g + 1) / g) * gapLg m L Δ W Λ v δ *
        (1 + ℓ) ^ 2 ∧
      (16 * (1 + v * T + (Λ + W * K + v) / g) + 14 * 2 ^ k * v / g) * Real.exp (-ℓ) ≤ δ / 2 ∧
      3 * Fintype.card (Kept m L K) *
        Real.exp (-(2 ^ k * g / (2 * (2 * (Λ + W * K + v) + g + 1)))) ≤ δ / 4 := by
  obtain ⟨C, hC⟩ : ∃ C, C = cutoffConst Δ W Λ v := ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ Λ₁, Λ₁ = gapL1 Δ W Λ v := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ : ∃ Lg, Lg = gapLg m L Δ W Λ v δ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = gapP m L Δ W Λ v g T δ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max 4 (2 * Real.log (64 * P / δ)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈C * (ℓ / Real.log ℓ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨ΛK, hΛK⟩ : ∃ ΛK, ΛK = Λ + W * K + v := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card (Kept m L K) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * ΛK + g + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * R / g * Real.log (12 * d / δ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 ⌈x⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hC, ← hΛ₁, ← hLg, ← hP, ← hℓ]
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hC0 : 0 < C := hC ▸ cutoffConst_pos hΔ hΔW hv.le
  have hℓ4 : 4 ≤ ℓ := hℓ ▸ le_max_left _ _
  have hlog : 1 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hu : 1 ≤ 1 + ℓ := by linarith
  have hK1 : (K : ℝ) ≤ C * ℓ + 1 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (ℓ / Real.log ℓ))).le
    have h2 : C * (ℓ / Real.log ℓ) ≤ C * ℓ :=
      mul_le_mul_of_nonneg_left (div_le_self (by linarith) hlog) hC0.le
    rw [hK]; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hΛ₁0 : 0 ≤ Λ₁ := by
    rw [hΛ₁, gapL1, ← hC]; have := mul_nonneg hW (by linarith : 0 ≤ C + 1); linarith
  have hΛKu : ΛK ≤ Λ₁ * (1 + ℓ) := by
    rw [hΛK, hΛ₁, gapL1, ← hC]
    have a : W * (K : ℝ) ≤ W * (C * ℓ + 1) := mul_le_mul_of_nonneg_left hK1 hW
    nlinarith
  have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
  have hRu : R ≤ (2 * Λ₁ + g + 1) * (1 + ℓ) := by rw [hR]; nlinarith
  have hL1 : 0 ≤ Real.log ((L : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hδ12 : 1 ≤ 12 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hLg0 : 0 ≤ Lg := by
    rw [hLg, gapLg, ← hC]
    have := Real.log_nonneg hδ12
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (by linarith : 0 ≤ C + 1) hL1]
  have hd0 : (0 : ℝ) < d := by
    have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by
      have : 0 < C * (ℓ / Real.log ℓ) := mul_pos hC0 (div_pos (by linarith) (by linarith))
      simpa [hK] using this⟩⟩
    rw [hd]; exact_mod_cast Fintype.card_pos
  have hlogd : Real.log (12 * d / δ) ≤ Lg * (1 + ℓ) := by
    have e : 12 * (d : ℝ) / δ = 12 / δ * d := by ring
    rw [e, Real.log_mul (by positivity) hd0.ne']
    have h1 := log_card_kept_le m L K
    rw [← hd] at h1
    have h2 : (K : ℝ) * Real.log (L + 1) ≤ (C * ℓ + 1) * Real.log (L + 1) :=
      mul_le_mul_of_nonneg_right hK1 hL1
    have h3 := Real.log_nonneg hδ12
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hLg, gapLg, ← hC]
    nlinarith [mul_nonneg hC0.le hL1]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by exact_mod_cast hd0)
  have hlogd0 : 0 ≤ Real.log (12 * d / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hR0 : 0 < R := by rw [hR]; linarith
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg (div_nonneg (by linarith) hg.le) hlogd0
  -- the number of squarings
  obtain ⟨k1, k2⟩ := two_pow_log ⌈x⌉₊
  rw [← hk] at k1 k2
  have hk1 : x ≤ 2 ^ k := by
    have := Nat.le_ceil x
    have : (⌈x⌉₊ : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast k1
    push_cast at this; linarith
  have hk2 : (2 ^ k : ℝ) ≤ 2 * x + 4 := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (⌈x⌉₊ : ℝ) + 2 := by exact_mod_cast k2
    have h2 := Nat.ceil_lt_add_one hx0
    push_cast at h1; linarith
  clear k1 k2 hk
  have hxu : x ≤ 2 * ((2 * Λ₁ + g + 1) / g) * Lg * (1 + ℓ) ^ 2 := by
    rw [hx]
    have h1 : 2 * R / g ≤ 2 * ((2 * Λ₁ + g + 1) / g) * (1 + ℓ) := by
      calc 2 * R / g ≤ 2 * ((2 * Λ₁ + g + 1) * (1 + ℓ)) / g :=
            div_le_div_of_nonneg_right (by linarith) hg.le
        _ = _ := by ring
    calc 2 * R / g * Real.log (12 * d / δ) ≤
          (2 * ((2 * Λ₁ + g + 1) / g) * (1 + ℓ)) * (Lg * (1 + ℓ)) :=
        mul_le_mul h1 hlogd hlogd0 (by positivity)
      _ = _ := by ring
  refine ⟨ℓ, K, k, rfl, hK, by linarith, ?_, ?_⟩
  all_goals rw [← hΛK]
  · -- the first condition
    have i3 : 0 ≤ 56 * v / g := div_nonneg (by linarith) hg.le
    have hP0 : 0 < P := by
      rw [hP, gapP, ← hΛ₁, ← hLg]
      have i1 : 0 ≤ v * T := mul_nonneg hv.le hT
      have i2 : 0 ≤ 16 * Λ₁ / g := div_nonneg (by linarith) hg.le
      have i4 : 0 ≤ (2 * Λ₁ + g + 1) / g := div_nonneg (by linarith) hg.le
      have i5 : 0 ≤ 56 * v / g * ((2 * Λ₁ + g + 1) / g) * Lg :=
        mul_nonneg (mul_nonneg i3 i4) hLg0
      linarith
    have hB : 16 * (1 + v * T + ΛK / g) + 14 * 2 ^ k * v / g ≤ P * (1 + ℓ) ^ 2 := by
      have hu2 : 1 + ℓ ≤ (1 + ℓ) ^ 2 := by nlinarith
      have a1 : ΛK / g ≤ Λ₁ / g * (1 + ℓ) ^ 2 := by
        calc ΛK / g ≤ Λ₁ * (1 + ℓ) ^ 2 / g :=
              div_le_div_of_nonneg_right (by nlinarith) hg.le
          _ = _ := by ring
      have a2 : 14 * 2 ^ k * v / g ≤ (56 * v / g + 56 * v / g * ((2 * Λ₁ + g + 1) / g) * Lg) *
          (1 + ℓ) ^ 2 := by
        have b1 : (2 ^ k : ℝ) ≤ 4 * (1 + ℓ) ^ 2 +
            4 * ((2 * Λ₁ + g + 1) / g) * Lg * (1 + ℓ) ^ 2 := by
          have := one_le_pow₀ (n := 2) hu; linarith
        have b2 : 0 ≤ 14 * v / g := div_nonneg (by linarith) hg.le
        calc 14 * 2 ^ k * v / g = 14 * v / g * 2 ^ k := by ring
          _ ≤ 14 * v / g * (4 * (1 + ℓ) ^ 2 + 4 * ((2 * Λ₁ + g + 1) / g) * Lg * (1 + ℓ) ^ 2) :=
            mul_le_mul_of_nonneg_left b1 b2
          _ = _ := by ring
      have a3 : 16 * (1 + v * T) ≤ 16 * (1 + v * T) * (1 + ℓ) ^ 2 :=
        le_mul_of_one_le_right (by have := mul_nonneg hv.le hT; linarith) (one_le_pow₀ hu)
      rw [hP, gapP, ← hΛ₁, ← hLg]
      have e : (16 * (1 + v * T) + 16 * Λ₁ / g + 56 * v / g +
          56 * v / g * ((2 * Λ₁ + g + 1) / g) * Lg) * (1 + ℓ) ^ 2 =
          16 * (1 + v * T) * (1 + ℓ) ^ 2 + 16 * (Λ₁ / g * (1 + ℓ) ^ 2) +
          (56 * v / g + 56 * v / g * ((2 * Λ₁ + g + 1) / g) * Lg) * (1 + ℓ) ^ 2 := by ring
      rw [e]
      linarith
    calc _ ≤ P * (1 + ℓ) ^ 2 * Real.exp (-ℓ) :=
          mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
      _ ≤ δ / 2 := exp_tail hP0 hδ (by linarith) (by rw [hℓ]; exact le_max_right _ _)
  · -- the second condition
    rw [← hd, ← hR]
    exact power_steps hd0 hR0 hg hδ (hx ▸ hk1)

universe u

/-- **Theorem 4 with a count of operations.** For `ℓ = max 4 (2 log (64 P/δ))`, `K = ⌈C ℓ/log ℓ⌉`
    and `2^k ≤ 4 + 4 ((2 Λ₁ + g + 1)/g) L_g (1 + ℓ)^2` steps of the power method, one program
    computes the ground-state correlator of every family of gapped discrete baths with the given
    bounds, sign pattern and zero mode within `δ`, with the number of operations `gapCost`. -/
theorem gapped_cost {Δ W Λ v g T δ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ) (hv : 0 < v)
    (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (m L : ℕ) :
    ∃ (ℓ : ℝ) (K k : ℕ), ℓ = max 4 (2 * Real.log (64 * gapP m L Δ W Λ v g T δ / δ)) ∧
      K = ⌈cutoffConst Δ W Λ v * (ℓ / Real.log ℓ)⌉₊ ∧
      (2 ^ k : ℝ) ≤ 4 + 4 * ((2 * gapL1 Δ W Λ v + g + 1) / g) * gapLg m L Δ W Λ v δ *
        (1 + ℓ) ^ 2 ∧
      ∀ (s : Fin L → Prop) [DecidablePred s] {Ω : Type u} (D : Ω → DiscreteModel m L)
        (A B : Ω → IOp m) (t : Ω → ℝ), (∀ ω, (D ω).Bounds Δ W Λ v) →
        (∀ ω p, 0 < (D ω).ε p ↔ s p) →
        (∀ ω, ∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op (D ω).Himp χ = 0) →
        (∀ ω, ‖A ω‖ ≤ 1) → (∀ ω, ‖B ω‖ ≤ 1) → (∀ ω, |t ω| ≤ T) →
        ∃ (z : Ω → ℂ) (n : ℕ), Computes (gapIn D A B t) {z} n ∧
          (n : ℝ) ≤ gapCost (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
            (Fintype.card (Kept m L K)) k (T * (Λ + W * K + v)) δ ∧
          ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
            ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ := by
  obtain ⟨ℓ, K, k, h1, h2, h3, h4, h5⟩ := gapped_params hΔ hΔW hΛ hv hg hT hδ hδ1 m L
  have hℓ : 4 ≤ ℓ := h1 ▸ le_max_left _ _
  have hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K := h2 ▸ Nat.le_ceil _
  exact ⟨ℓ, K, k, h1, h2, h3, fun s _ Ω D A B t hD hs hχ hA hB ht =>
    gapped_discrete_cost hΔ hΔW hΛ hv hg hT hδ hδ1 hℓ hK k h4 h5 s D A B t hD hs hχ hA hB ht⟩

end choice

end ImpurityComplexity.Quench
