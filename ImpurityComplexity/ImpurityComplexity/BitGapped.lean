import ImpurityComplexity.GappedCost
import ImpurityComplexity.BitQuenchThree

/-!
# Gapped discrete baths with rounding

`bcost_powState`: the power method normalized by the trace after each squaring, so its values are
at most `1` and its divisors at least `1/d`. `gapped_bits`: the program of `gapped_cost` with this
power method, run with every number rounded to `2^{-b}`, computes the ground-state correlator of
gapped discrete baths up to `2δ`, with `b ≤ 2 (n + 1) (2 T Λ_K + log (10 d⁴ R/(min(g,1)³ δ))) + 1`
for `n` operations, the dimension `d` of the kept space and `R` polynomial in the data.
-/

namespace ImpurityComplexity.Power

set_option linter.unusedSectionVars false

open Matrix Arith GappedHam
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One squaring of the power state, normalized by its trace. -/
lemma powState_two_mul (c : ℝ) (T : Matrix n n ℂ) (r : ℕ)
    (h0 : (((c : ℂ) • 1 - T) ^ r).trace ≠ 0) :
    powState c T (2 * r) = ((powState c T r * powState c T r).trace)⁻¹ •
      (powState c T r * powState c T r) := by
  set M := (c : ℂ) • (1 : Matrix n n ℂ) - T
  have e : powState c T r * powState c T r =
      (((M ^ r).trace)⁻¹ * ((M ^ r).trace)⁻¹) • M ^ (2 * r) := by
    rw [powState, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, two_mul]
  rw [e, trace_smul, smul_eq_mul, smul_smul, powState]
  congr 1
  field_simp
  rfl

/-- A Hermitian matrix of trace `1` has `Tr P² ≥ 1/d`. -/
lemma trace_mul_self_ge {P : Matrix n n ℂ} (hP : P.IsHermitian) (h1 : P.trace = 1) :
    1 / (Fintype.card n : ℝ) ≤ ‖(P * P).trace‖ := by
  have e : (P * P).trace = ((∑ i, ∑ j, ‖P i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hP.apply j i, Complex.star_def, Complex.mul_conj']
  have h2 : ∑ i, ‖P i i‖ ^ 2 ≤ ‖(P * P).trace‖ := by
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => ‖P i j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
  have h3 : 1 ≤ ∑ i, ‖P i i‖ := by
    have := norm_sum_le Finset.univ fun i => P i i
    have e1 : ∑ i, P i i = P.trace := rfl
    rw [e1, h1, norm_one] at this
    exact this
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖P i i‖) fun _ => (1 : ℝ)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; exact norm_nonneg _
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast h0
  rw [div_le_iff₀ hd]
  nlinarith

/-- The power state is defined, Hermitian of trace `1` and of norm at most `1` if `‖T‖ < c`. -/
lemma powState_props [Nonempty n] {T : Matrix n n ℂ} (hT : T.IsHermitian) {c g : ℝ} (hg : 0 < g)
    (hc : ‖T‖ + g ≤ c) (r : ℕ) : (((c : ℂ) • 1 - T) ^ r).trace ≠ 0 ∧
      (powState c T r).IsHermitian ∧ (powState c T r).trace = 1 ∧ ‖powState c T r‖ ≤ 1 := by
  obtain ⟨l, -, hl, -⟩ := Quench.exists_spectral_matrix hT g
  have hl1 := Quench.abs_lowest_le hl
  have hlc : l < c := by linarith [le_abs_self l]
  have hcT : ‖T‖ ≤ c := by linarith
  have htr := trace_pow_ge hT hl hcT r
  have h0 : (((c : ℂ) • 1 - T) ^ r).trace ≠ 0 := by
    rw [htr.2]
    have : 0 < (c - l) ^ r := pow_pos (by linarith) r
    exact_mod_cast (this.trans_le htr.1).ne'
  obtain ⟨h1, h2⟩ := powState_density (sub_psd hT hcT) r h0
  exact ⟨h0, h1.isHermitian, h2, Quench.norm_powState_le hT hcT hl hlc r⟩

/-- Operations of the power method normalized after each squaring. -/
def bpowCost (d k : ℕ) : ℕ :=
  d * d * 2 + (d * (0 + 1) + 1 + (d * d * 1 +
    k * (d * d * (2 * d + 1) + (d * (0 + 1) + 1 + d * d * 1))))

lemma bpowCost_eq (d k : ℕ) : bpowCost d k = powCost d k + k * (d * d + d + 1) := by
  unfold bpowCost powCost; ring

section cost
variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ}

/-- **The power method with bounded values.** From the entries of `T`, `k` squarings, each
    followed by the division by the trace, give the entries of `powState c T (2^k)`. Its values are
    at most `R ≥ d (2c + 1)` and its divisors at least `μ` if `μ d ≤ 1` and `μ ≤ g`. -/
theorem bcost_powState [Nonempty n] {T : Ω → Matrix n n ℂ} (hTS : mEnt T ⊆ S) (c : ℚ) (k : ℕ)
    {g : ℝ} (hg : 0 < g) (hT : ∀ ω, (T ω).IsHermitian) (hc : ∀ ω, ‖T ω‖ + g ≤ c)
    (hc0 : (0 : ℝ) ≤ c) (hR : (Fintype.card n : ℝ) * (2 * c + 1) ≤ R)
    (hμ1 : μ * Fintype.card n ≤ 1) (hμg : μ ≤ g) :
    BComputes R μ S (mEnt fun ω => powState c (T ω) (2 ^ k)) (bpowCost (Fintype.card n) k) := by
  set d := Fintype.card n with hd
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hdc : (2 : ℝ) * c ≤ R := by nlinarith
  have hdR : (d : ℝ) ≤ R := by nlinarith
  have h1R : (1 : ℝ) ≤ R := hd1.trans hdR
  have hP := fun ω => powState_props (hT ω) hg (hc ω)
  set M : Ω → Matrix n n ℂ := fun ω => (((c : ℝ) : ℂ)) • 1 - T ω with hM
  have hMe : ∀ ω i j, ‖M ω i j‖ ≤ 2 * c := fun ω i j => by
    have h1 : ‖T ω i j‖ ≤ ‖T ω‖ := norm_apply_le_l2_opNorm _ i j
    have h2 := hc ω
    simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    have : ‖((c : ℝ) : ℂ) * (if i = j then 1 else 0)‖ ≤ c := by
      split_ifs <;> simp [abs_of_nonneg hc0, hc0]
    linarith
  have c1 : BComputes R μ S (mEnt M) (d * d * 2) := by
    have h := BComputes.range (S := S) (R := R) (μ := μ) (k := 2)
      (f := fun p : n × n => fun ω => M ω p.1 p.2) fun p => by
        have e : (fun ω => M ω p.1 p.2) =
            fun ω => (((if p.1 = p.2 then c else 0 : ℚ) : ℂ)) - T ω p.1 p.2 := by
          funext ω
          simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [e]
        refine (bcost_rat _ ?_).bind (k' := 1) fun S' h1 h2 =>
          .op (.sub (sub_single.mp h2) (h1 (mEnt_sub.mp hTS p.1 p.2))) fun ω => ?_
        · split_ifs
          · simp only [Complex.norm_ratCast]
            rw [abs_of_nonneg (by exact_mod_cast hc0)]; linarith
          · simp; linarith
        · have e' := congrFun e ω
          rw [← e']; exact (hMe ω p.1 p.2).trans hdc
    rwa [Fintype.card_prod] at h
  refine c1.bind fun S₁ s1 g1 => ?_
  have c2 : BComputes R μ S₁ {fun ω => (M ω).trace} (d * (0 + 1) + 1) := by
    refine bcost_sum Finset.univ (fun i _ => BComputes.of_subset
      (sub_single.mpr (mEnt_sub.mp g1 i i)) 0) fun ω => ?_
    calc ∑ i, ‖M ω i i‖ ≤ ∑ _i : n, 2 * (c : ℝ) := Finset.sum_le_sum fun i _ => hMe ω i i
      _ = d * (2 * c) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ R := by nlinarith
  refine c2.bind fun S₂ s2 g2 => ?_
  have hdiv0 : ∀ ω, μ ≤ ‖(M ω).trace‖ := fun ω => by
    refine le_trans ?_ (Complex.re_le_norm _)
    have e : (M ω).trace.re = ∑ i, ((c : ℝ) - (T ω i i).re) := by
      simp only [hM, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.re_sum, Complex.sub_re,
        Complex.ofReal_re]
    rw [e]
    have h1 : ∀ i, (c : ℝ) - ‖T ω‖ ≤ (c : ℝ) - (T ω i i).re := fun i => by
      have := (Complex.re_le_norm (T ω i i)).trans (norm_apply_le_l2_opNorm _ i i); linarith
    calc μ ≤ g := hμg
      _ ≤ d * g := le_mul_of_one_le_left hg.le hd1
      _ ≤ ∑ _i : n, ((c : ℝ) - ‖T ω‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (by linarith [hc ω]) (by positivity)
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  have c3 : BComputes R μ S₂ (mEnt fun ω => powState c (T ω) (2 ^ 0)) (d * d * 1) := by
    have h := BComputes.range (S := S₂) (R := R) (μ := μ) (k := 1)
      (f := fun p : n × n => fun ω => powState c (T ω) (2 ^ 0) p.1 p.2) fun p => by
        have e : (fun ω => powState c (T ω) (2 ^ 0) p.1 p.2) =
            fun ω => M ω p.1 p.2 / (M ω).trace := by
          funext ω
          simp only [powState, pow_zero, pow_one, hM, Matrix.smul_apply, smul_eq_mul,
            div_eq_inv_mul]
        rw [e]
        refine .op (.div (s2 (mEnt_sub.mp g1 p.1 p.2)) (sub_single.mp g2) hdiv0) fun ω => ?_
        have e' := congrFun e ω
        rw [← e']
        exact (norm_apply_le_l2_opNorm _ _ _).trans ((hP ω (2 ^ 0)).2.2.2.trans h1R)
    rwa [Fintype.card_prod] at h
  refine c3.bind fun S₃ s3 g3 => ?_
  refine BComputes.loop (T := fun j => mEnt fun ω => powState c (T ω) (2 ^ j)) k g3
    fun j _ S₄ _ hj => ?_
  set P : Ω → Matrix n n ℂ := fun ω => powState c (T ω) (2 ^ j) with hPdef
  have hPe : ∀ ω i l, ‖P ω i l‖ ≤ 1 := fun ω i l =>
    (norm_apply_le_l2_opNorm _ _ _).trans (hP ω (2 ^ j)).2.2.2
  have hP2 : ∀ ω, ‖P ω * P ω‖ ≤ 1 := fun ω =>
    (norm_mul_le _ _).trans (by nlinarith [(hP ω (2 ^ j)).2.2.2, norm_nonneg (P ω)])
  have c4 : BComputes R μ S₄ (mEnt fun ω => P ω * P ω) (d * d * (2 * d + 1)) := by
    have h := BComputes.range (S := S₄) (R := R) (μ := μ)
      (f := fun p : n × n => fun ω => (P ω * P ω) p.1 p.2) fun p => by
        have e : (fun ω => (P ω * P ω) p.1 p.2) =
            fun ω => (fun x => P ω p.1 x) ⬝ᵥ (fun x => P ω x p.2) := by
          funext ω; rw [Matrix.mul_apply']
        rw [e]
        refine bcost_dot (vEnt_sub.mpr fun x => mEnt_sub.mp hj _ _)
          (vEnt_sub.mpr fun x => mEnt_sub.mp hj _ _) fun ω => ?_
        calc ∑ x, ‖P ω p.1 x * P ω x p.2‖ ≤ ∑ _x : n, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              rw [norm_mul]; nlinarith [hPe ω p.1 x, hPe ω x p.2, norm_nonneg (P ω p.1 x),
                norm_nonneg (P ω x p.2)]
          _ = d := by simp [hd]
          _ ≤ R := hdR
    rwa [Fintype.card_prod] at h
  refine c4.bind fun S₅ s5 g5 => ?_
  have c5 : BComputes R μ S₅ {fun ω => (P ω * P ω).trace} (d * (0 + 1) + 1) := by
    refine bcost_sum Finset.univ (fun i _ => BComputes.of_subset
      (sub_single.mpr (mEnt_sub.mp g5 i i)) 0) fun ω => ?_
    calc ∑ i, ‖(P ω * P ω) i i‖ ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (norm_apply_le_l2_opNorm _ _ _).trans (hP2 ω)
      _ = d := by simp [hd]
      _ ≤ R := hdR
  refine c5.bind fun S₆ s6 g6 => ?_
  have hdiv : ∀ ω, μ ≤ ‖(P ω * P ω).trace‖ := fun ω => by
    have h1 := trace_mul_self_ge (hP ω (2 ^ j)).2.1 (hP ω (2 ^ j)).2.2.1
    have h2 : μ ≤ 1 / (d : ℝ) := by rw [le_div_iff₀ (by linarith)]; exact hμ1
    exact h2.trans h1
  have h := BComputes.range (S := S₆) (R := R) (μ := μ) (k := 1)
    (f := fun p : n × n => fun ω => powState c (T ω) (2 ^ (j + 1)) p.1 p.2) fun p => by
      have e : (fun ω => powState c (T ω) (2 ^ (j + 1)) p.1 p.2) =
          fun ω => (P ω * P ω) p.1 p.2 / (P ω * P ω).trace := by
        funext ω
        rw [pow_succ', powState_two_mul _ _ _ (hP ω (2 ^ j)).1]
        simp only [hPdef, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [e]
      refine .op (.div (s6 (mEnt_sub.mp g5 p.1 p.2)) (sub_single.mp g6) hdiv) fun ω => ?_
      have e' := congrFun e ω
      rw [← e']
      exact (norm_apply_le_l2_opNorm _ _ _).trans ((hP ω _).2.2.2.trans h1R)
  rwa [Fintype.card_prod] at h

end cost

end ImpurityComplexity.Power

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix NormedSpace Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

/-! ## The data and the impurity operators with bounds -/

section data

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ}

lemma norm_cs_le (s : Fin L → Prop) [DecidablePred s] (p : Fin L) : ‖cs (m := m) s p‖ ≤ 1 := by
  refine norm_kron_le norm_parity_le ?_
  split_ifs
  · exact norm_jw_le p
  · rw [l2_opNorm_conjTranspose]; exact norm_jw_le p

lemma norm_coef_le (s : Fin L → Prop) [DecidablePred s] (a : Ix m L) : ‖coef s a‖ ≤ 2 := by
  have hd : ∀ α : Fin m, ‖(d α : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := fun α =>
    (norm_imp_le _).trans (norm_jw_le α)
  have hc := norm_cs_le (m := m) s
  have h1 : ∀ X Y : Matrix (Occ m L) (Occ m L) ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖X * Y‖ ≤ 1 :=
    fun X Y hX hY => (norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg Y])
  rcases a with p | p | p | p
  · exact ((norm_imp_le _).trans (norm_single_le' p.1 p.2)).trans (by norm_num)
  · exact (h1 _ _ (by rw [l2_opNorm_conjTranspose]; exact hd p.1) (hc p.2)).trans (by norm_num)
  · exact (h1 _ _ (by rw [l2_opNorm_conjTranspose]; exact hc p.2) (hd p.1)).trans (by norm_num)
  · show ‖(cs s p)ᴴ * cs s p - if s p then 0 else 1‖ ≤ 2
    refine (norm_sub_le _ _).trans ?_
    have a1 := h1 _ _ (by rw [l2_opNorm_conjTranspose]; exact hc p) (hc p)
    have a2 : ‖(if s p then 0 else 1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := by
      split_ifs
      · simp
      · exact norm_one_matrix_le
    linarith

/-- The data of a model with bounds: `Λ` for the impurity, `v` for the couplings, `W` for the
    levels. -/
lemma norm_dat_le {D : DiscreteModel m L} {Δ W Λ v : ℝ} (h : D.Bounds Δ W Λ v) (a : Ix m L) :
    ‖dat D a‖ ≤ Λ + v + W := by
  have hΛ : ‖D.Himp‖ ≤ Λ := norm_of_psd h.imp_nonneg h.imp_le
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hv := h.v_pos
  have hW : 0 ≤ W := h.Δ_pos.le.trans h.Δ_le
  have hV : ∀ α p, ‖D.V α p‖ ≤ v := fun α p => by
    have h1 : ‖D.V α p‖ ≤ √(D.vsq α) := by
      rw [Real.le_sqrt (norm_nonneg _) (by unfold vsq; positivity)]
      exact Finset.single_le_sum (f := fun p => ‖D.V α p‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ p)
    have h2 : √(D.vsq α) ≤ D.v :=
      Finset.single_le_sum (f := fun α => √(D.vsq α)) (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_univ α)
    linarith [h.hyb]
  rcases a with p | p | p | p
  · have := entry_le hΛ p.1 p.2; show ‖D.Himp p.1 p.2‖ ≤ _; linarith
  · have := hV p.1 p.2; show ‖D.V p.1 p.2‖ ≤ _; linarith
  · have := hV p.1 p.2; show ‖star (D.V p.1 p.2)‖ ≤ _; rw [norm_star]; linarith
  · have := h.band p; show ‖((D.ε p : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith

lemma bcost_keepHQ (s : Fin L → Prop) [DecidablePred s] {D : Ω → DiscreteModel m L}
    (hs : ∀ ω p, 0 < (D ω).ε p ↔ s p) (K : ℕ) (hH : mEnt (fun ω => (D ω).Himp) ⊆ S)
    (hV : mEnt (fun ω => Matrix.of (D ω).V) ⊆ S) (hε : vEnt (fun ω p => ((D ω).ε p : ℂ)) ⊆ S)
    {c₀ : ℝ} (hdat : ∀ ω a, ‖dat (D ω) a‖ ≤ c₀) (h2 : 2 ≤ R) (hc : c₀ ≤ R)
    (hR : Fintype.card (Ix m L) * (c₀ * 2) ≤ R) :
    BComputes R μ S (mEnt fun ω => keep K (HQ (D ω))) (Fintype.card (Ix m L) * 1 +
      Fintype.card (Kept m L K) * Fintype.card (Kept m L K) * (3 * Fintype.card (Ix m L) + 1)) := by
  have e : (fun ω => keep K (HQ (D ω))) = fun ω => ∑ a, dat (D ω) a • keep K (coef s a) := by
    funext ω; rw [HQ_lin s (hs ω), keep_sum]
  rw [e]
  refine bcost_lincomb (x := fun a ω => dat (D ω) a) (fun a => ?_)
    (fun a i j => gmat_coef s a i.1 j.1) (fun a ω => hdat ω a)
    (fun a i j => (norm_apply_le_l2_opNorm (coef s a) i.1 j.1).trans (norm_coef_le s a)) h2 hR
  rcases a with p | p | p | p
  · exact .of_subset (sub_single.mpr (mEnt_sub.mp hH p.1 p.2)) 1
  · exact .of_subset (sub_single.mpr (mEnt_sub.mp hV p.1 p.2)) 1
  · exact .op (.conj (mEnt_sub.mp hV p.1 p.2)) fun ω => (hdat ω (.inr (.inr (.inl p)))).trans hc
  · exact .of_subset (sub_single.mpr (vEnt_sub.mp hε p)) 1

lemma bcost_keepImp (K : ℕ) {A : Ω → IOp m} (hA : mEnt A ⊆ S) (hA1 : ∀ ω, ‖A ω‖ ≤ 1)
    (h1 : 1 ≤ R) (hR : (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) ≤ R) :
    BComputes R μ S (mEnt fun ω => keep K (imp (A ω) : Matrix (Occ m L) (Occ m L) ℂ))
      (Fintype.card (Kept m L K) * Fintype.card (Kept m L K) *
        (3 * (Fintype.card (Finset (Fin m)) * Fintype.card (Finset (Fin m))) + 1)) :=
  bcost_linear (keepImp K) (fun i j a b => ((GMat.single i j).kron GMat.one) a.1 b.1) hA
    (c := 1) (q := 1) (fun ω i j => entry_le (hA1 ω) i j)
    (fun p r i j => (norm_apply_le_l2_opNorm (imp (Matrix.single p r 1) :
      Matrix (Occ m L) (Occ m L) ℂ) i.1 j.1).trans ((norm_imp_le _).trans (norm_single_le' p r)))
    h1 (by simpa using hR)

lemma bcost_msmul {ι : Type*} [Fintype ι] {c : Ω → ℂ} {X : Ω → Matrix ι ι ℂ} (hc : c ∈ S)
    (hX : mEnt X ⊆ S) (hR : ∀ ω i j, ‖c ω * X ω i j‖ ≤ R) :
    BComputes R μ S (mEnt fun ω => c ω • X ω) (Fintype.card ι * Fintype.card ι * 1) := by
  have h := BComputes.range (S := S) (R := R) (μ := μ) (k := 1)
    (f := fun p : ι × ι => fun ω => (c ω • X ω) p.1 p.2) fun p => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact bcost_mul hc (mEnt_sub.mp hX p.1 p.2) fun ω => hR ω p.1 p.2
  rwa [Fintype.card_prod] at h

end data

/-! ## The trace by Taylor steps with bounds -/

section trace

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ}

/-- **The trace by Taylor steps with bounded values.** `cost_trace3`, where the values are at most
    `N R` if the inputs are at most `R ≥ 2 evoBound N 3 g 1 2 1`. -/
theorem bcost_trace3 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G₁ G₃ X₁ X₂ X₃ : Ω → Matrix ι ι ℂ} (h0 : (fun _ => (0 : ℂ)) ∈ S)
    (h1 : (fun _ => (1 : ℂ)) ∈ S) (hG₁ : mEnt G₁ ⊆ S) (hG₃ : mEnt G₃ ⊆ S) (hX₁ : mEnt X₁ ⊆ S)
    (hX₂ : mEnt X₂ ⊆ S) (hX₃ : mEnt X₃ ⊆ S) {g δ : ℝ} (hg : 0 ≤ g) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hG : ∀ ω, ‖G₁ ω‖ ≤ g ∧ ‖G₃ ω‖ ≤ g) (hX : ∀ ω, ‖X₁ ω‖ ≤ 1 ∧ ‖X₂ ω‖ ≤ 1 ∧ ‖X₃ ω‖ ≤ 1)
    (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R) (hR : evoBound (Fintype.card ι) 3 g 1 2 1 * (1 + 1) ≤ R) :
    ∃ (z : Ω → ℂ) (n : ℕ), BComputes (Fintype.card ι * R) μ S {z} n ∧
      (n : ℝ) ≤ Fintype.card ι * (colCost (Fintype.card ι) g δ + 2) + 1 ∧
      ∀ ω, ‖z ω - (X₁ ω * (exp (G₁ ω) * (X₂ ω * X₃ ω) * exp (G₃ ω))).trace‖ ≤ δ := by
  set N := Fintype.card ι with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hδ' : 0 < δ / N := div_pos hδ hN0
  have hδ'1 : δ / N < 1 :=
    (div_le_self hδ.le (by rw [hN]; exact_mod_cast Fintype.card_pos)).trans_lt hδ1
  have hR0 : 0 ≤ R := by
    have := (evoBound_spec (N := N) (J := 3) hg le_rfl (by norm_num : (0 : ℝ) ≤ 2)
      zero_le_one).1
    linarith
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
  have hsingle : ∀ i : ι, ‖(Pi.single i 1 : ι → ℂ)‖ ≤ 1 := fun i => by simp [Pi.norm_single]
  have parts := fun i : ι => bevolution_cost (R := R) (μ := μ) l (fun _ => Pi.single i 1)
    (fun _ => Pi.single i 1) (V := 1) (U := 1) hg le_rfl (by norm_num : (0 : ℝ) ≤ 2) le_rfl hδ'
    hδ'1 hl ht (fun ω => by simp [Pi.norm_single]) zero_le_one (fun _ => hsingle i)
    (fun _ => hsingle i) hR
  choose zz nn c1 c2 c3 using parts
  have hlen : l.length = 3 := rfl
  have hc : ∀ i, (nn i : ℝ) ≤ colCost N g δ := by
    intro i; have := c2 i; rw [hlen] at this; unfold colCost; push_cast at this ⊢; linarith
  have hc0 : 0 ≤ colCost N g δ := (Nat.cast_nonneg _).trans (hc (Classical.arbitrary ι))
  have hsub : ∀ i : ι, vEnt (fun _ : Ω => (Pi.single i 1 : ι → ℂ)) ∪
      vEnt (fun _ : Ω => (Pi.single i 1 : ι → ℂ)) ∪ {a | ∃ s ∈ l, a ∈ s.ent} ⊆ S :=
    fun i => Set.union_subset (Set.union_subset (he i) (he i)) hent
  have hNR : R ≤ N * R := le_mul_of_one_le_left hR0 hN1
  have c4 := bcost_sum (S := S) (R := N * R) (μ := μ) (k := ⌈colCost N g δ⌉₊) Finset.univ
    (fun i _ => ((c1 i).mono (hsub i) subset_rfl le_rfl hNR).le
      (Nat.cast_le.mp ((hc i).trans (Nat.le_ceil _)))) fun ω => by
    calc ∑ i, ‖zz i ω‖ ≤ ∑ _i : ι, R := Finset.sum_le_sum fun i _ =>
          ((c1 i).mono (hsub i) subset_rfl le_rfl le_rfl).norm_le hS ω
      _ = N * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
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

/-! ## The program for one family of models -/

section main

/-- A bound for the values of the program of `gapped_cost` before the sum over the columns. -/
noncomputable def gapR (I F d : ℕ) (c₀ ΛK g T : ℝ) : ℝ :=
  (2 * I + 1) * c₀ + F * F + d * (2 * (ΛK + g + 1) + 1) + T * (1 + ΛK) + 2 +
    evoBound d 3 (T * ΛK) 1 2 1 * (1 + 1)

/-- `gapR` without the growth `e^{2 T Λ_K}` of the evolution. -/
noncomputable def gapRp (I F d : ℕ) (c₀ ΛK g T : ℝ) : ℝ :=
  (2 * I + 1) * c₀ + F * F + d * (2 * (ΛK + g + 1) + 1) + T * (1 + ΛK) + 2 +
    36 * ((d : ℝ) + 1) ^ 3 * (1 + T * ΛK)

lemma gapR_le {I F d : ℕ} {c₀ ΛK g T : ℝ} (hc : 0 ≤ c₀) (hΛ : 0 ≤ ΛK) (hg : 0 ≤ g)
    (hT : 0 ≤ T) : gapR I F d c₀ ΛK g T ≤ Real.exp (2 * T * ΛK) * gapRp I F d c₀ ΛK g T := by
  have hE : 1 ≤ Real.exp (2 * T * ΛK) := Real.one_le_exp (by positivity)
  have e : evoBound d 3 (T * ΛK) 1 2 1 * (1 + 1) =
      Real.exp (2 * T * ΛK) * (36 * ((d : ℝ) + 1) ^ 3 * (1 + T * ΛK)) := by
    unfold evoBound; rw [one_pow, show T * ΛK * 2 = 2 * T * ΛK by ring]; ring
  unfold gapR gapRp
  rw [e]
  have hX : 0 ≤ (2 * I + 1) * c₀ + F * F + d * (2 * (ΛK + g + 1) + 1) + T * (1 + ΛK) + 2 := by
    positivity
  nlinarith

variable {Ω : Type*}

set_option maxHeartbeats 1000000 in
/-- **Gapped discrete baths with bounded values.** The program of `gapped_discrete_cost`, with
    the power method normalized after each squaring: its values are at most `d · gapR`, its
    divisors at least `min(g,1)/d`, and it has `k (d² + d + 1)` more operations. -/
theorem gapped_discrete_bcost {Δ W Λ v g T δ ℓ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ)
    (hv : 0 < v) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K) (k : ℕ)
    (hτ : (16 * (1 + v * T + (Λ + W * K + v) / g) + 14 * 2 ^ k * v / g) * Real.exp (-ℓ) ≤ δ / 2)
    (hr : 3 * Fintype.card (Kept m L K) *
      Real.exp (-(2 ^ k * g / (2 * (2 * (Λ + W * K + v) + g + 1)))) ≤ δ / 4)
    (s : Fin L → Prop) [DecidablePred s] (D : Ω → DiscreteModel m L) (A B : Ω → IOp m)
    (t : Ω → ℝ) (hD : ∀ ω, (D ω).Bounds Δ W Λ v) (hs : ∀ ω p, 0 < (D ω).ε p ↔ s p)
    (hχ : ∀ ω, ∃ χ : EuclideanSpace ℂ (Finset (Fin m)), ‖χ‖ = 1 ∧ op (D ω).Himp χ = 0)
    (hA : ∀ ω, ‖A ω‖ ≤ 1) (hB : ∀ ω, ‖B ω‖ ≤ 1) (ht : ∀ ω, |t ω| ≤ T) :
    ∃ (z : Ω → ℂ) (n : ℕ), BComputes (Fintype.card (Kept m L K) *
        gapR (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m))) (Fintype.card (Kept m L K))
          (Λ + v + W) (Λ + W * K + v) g T) (min g 1 / Fintype.card (Kept m L K))
        (gapIn D A B t) {z} n ∧ n ≠ 0 ∧
      (n : ℝ) ≤ gapCost (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
        (Fintype.card (Kept m L K)) k (T * (Λ + W * K + v)) δ +
          k * (Fintype.card (Kept m L K) * Fintype.card (Kept m L K) +
            Fintype.card (Kept m L K) + 1) ∧
      (∀ x ∈ gapIn D A B t, ∀ ω, ‖x ω‖ ≤ gapR (Fintype.card (Ix m L))
        (Fintype.card (Finset (Fin m))) (Fintype.card (Kept m L K)) (Λ + v + W)
          (Λ + W * K + v) g T) ∧
      ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
        ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ := by
  set ΛK := Λ + W * K + v with hΛK
  set d := Fintype.card (Kept m L K) with hd
  set F := Fintype.card (Finset (Fin m)) with hF
  set I := Fintype.card (Ix m L) with hI
  set c₀ := Λ + v + W with hc₀
  set R₁ := gapR I F d c₀ ΛK g T with hR₁
  set μ := min g 1 / d with hμ
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos hΔ hΔW hv.le) hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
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
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  -- the shift of the power method
  set cN : ℕ := ⌈ΛK + g⌉₊ with hcN
  set cQ : ℚ := (cN : ℚ) with hcQ
  have hcR : ((cQ : ℚ) : ℝ) = (cN : ℝ) := by rw [hcQ, Rat.cast_natCast]
  have hc1 : ΛK + g ≤ (cQ : ℝ) := by rw [hcR]; exact Nat.le_ceil _
  have hc2 : (cQ : ℝ) ≤ ΛK + g + 1 := by
    rw [hcR]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hcQ0 : (0 : ℝ) ≤ cQ := by rw [hcR]; positivity
  -- the bounds on the values
  have hEv : 1 ≤ evoBound d 3 (T * ΛK) 1 2 1 :=
    (evoBound_spec (N := d) (J := 3) (by positivity) le_rfl (by norm_num : (0 : ℝ) ≤ 2)
      zero_le_one).1
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hTΛ : 0 ≤ T * ΛK := by positivity
  have hRparts : (2 * I + 1) * c₀ + F * F + d * (2 * (ΛK + g + 1) + 1) + T * (1 + ΛK) + 2 +
      evoBound d 3 (T * ΛK) 1 2 1 * (1 + 1) = R₁ := rfl
  have hR2 : 2 ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    have : 0 ≤ (2 * I + 1) * c₀ := by positivity
    linarith
  have h1R : 1 ≤ R₁ := by linarith
  have hcR₁ : c₀ ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    nlinarith
  have hIR : I * (c₀ * 2) ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    nlinarith
  have hFR : (F : ℝ) * F ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : 0 ≤ (2 * I + 1) * c₀ := by positivity
    linarith
  have hdR : (d : ℝ) * (2 * cQ + 1) ≤ R₁ := by
    have : (d : ℝ) * (2 * cQ + 1) ≤ d * (2 * (ΛK + g + 1) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    have : 0 ≤ (2 * I + 1) * c₀ := by positivity
    linarith
  have hTR : T * (1 + ΛK) ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    have : 0 ≤ (2 * I + 1) * c₀ := by positivity
    linarith
  have hT1 : T ≤ R₁ := by nlinarith
  have hTΛR : T * ΛK ≤ R₁ := by nlinarith
  have hER : evoBound d 3 (T * ΛK) 1 2 1 * (1 + 1) ≤ R₁ := by
    have : 0 ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : 0 ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ F * F := by positivity
    have : 0 ≤ (2 * I + 1) * c₀ := by positivity
    linarith
  have hμd : μ * d = min g 1 := by rw [hμ]; field_simp
  have hμg : μ ≤ g := by
    have : μ ≤ min g 1 := by rw [← hμd]; exact le_mul_of_one_le_right (by positivity) hd1
    exact this.trans (min_le_left _ _)
  have hμ1 : μ * d ≤ 1 := by rw [hμd]; exact min_le_right _ _
  have hdat : ∀ ω a, ‖dat (D ω) a‖ ≤ c₀ := fun ω a => norm_dat_le (hD ω) a
  -- the inputs
  have hin : ∀ x ∈ S₀, ∀ ω, ‖x ω‖ ≤ R₁ := by
    rintro x (((((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx) ω
    · exact (hdat ω (.inl p)).trans hcR₁
    · exact (hdat ω (.inr (.inl p))).trans hcR₁
    · exact (hdat ω (.inr (.inr (.inr p)))).trans hcR₁
    · exact (entry_le (hA ω) p.1 p.2).trans h1R
    · exact (entry_le (hB ω) p.1 p.2).trans h1R
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs]
      exact (ht ω).trans hT1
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
  have htI : ∀ ω, ‖Complex.I * (t ω : ℂ)‖ ≤ T := fun ω => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht ω
  have hGe : ∀ ω i j, ‖-(Complex.I * (t ω : ℂ)) * H ω i j‖ ≤ T * ΛK ∧
      ‖Complex.I * (t ω : ℂ) * H ω i j‖ ≤ T * ΛK := fun ω i j => by
    have h1 := entry_le (hHn ω) i j
    rw [norm_mul, norm_mul, norm_neg]
    exact ⟨mul_le_mul (htI ω) h1 (norm_nonneg _) hT, mul_le_mul (htI ω) h1 (norm_nonneg _) hT⟩
  have cU : BComputes R₁ μ S₀ U (I * 1 + d * d * (3 * I + 1) + (2 + d * d * (3 * (F * F) + 1) +
      d * d * (3 * (F * F) + 1) + bpowCost d k + (4 + d * d * 1 + d * d * 1))) := by
    refine (bcost_keepHQ s hs K iH iV iε hdat hR2 hcR₁ hIR).bind fun S₁ s1 g1 => ?_
    have c01 : BComputes R₁ μ S₁ ({fun _ => (0 : ℂ)} ∪ {fun _ => (1 : ℂ)}) (1 + 1) := by
      have a := (bcost_rat (S := S₁) (R := R₁) (μ := μ) 0 (by simp; linarith)).union
        (bcost_rat 1 (by simpa using h1R))
      simpa using a
    have cA : BComputes R₁ μ S₁ (mEnt XA) _ := bcost_keepImp K (iA.trans s1) hA h1R hFR
    have cB : BComputes R₁ μ S₁ (mEnt XB) _ := bcost_keepImp K (iB.trans s1) hB h1R hFR
    have cσ : BComputes R₁ μ S₁ (mEnt σ) _ := bcost_powState g1 cQ k hg hHh
      (fun ω => by linarith [hHn ω]) hcQ0 hdR hμ1 hμg
    have cG : BComputes R₁ μ S₁ (mEnt G₁ ∪ mEnt G₃)
        ((1 + 1 + (1 + 1)) + (d * d * 1 + d * d * 1)) := by
      have e1 : (fun ω => -(Complex.I * (t ω : ℂ))) = fun ω => (-Complex.I) * (t ω : ℂ) := by
        funext ω; ring
      have a1 : BComputes R₁ μ S₁ {fun ω => -(Complex.I * (t ω : ℂ))} (1 + 1) := by
        rw [e1]
        exact (bcost_gauss (gauss.neg_mem I_mem_gauss) (by simpa using h1R)).bind fun S' a b =>
          bcost_mul (sub_single.mp b) (a (s1 it)) fun ω => by
            rw [neg_mul, norm_neg]; exact (htI ω).trans hT1
      have a2 : BComputes R₁ μ S₁ {fun ω => Complex.I * (t ω : ℂ)} (1 + 1) :=
        (bcost_gauss I_mem_gauss (by simpa using h1R)).bind fun S' a b =>
          bcost_mul (sub_single.mp b) (a (s1 it)) fun ω => (htI ω).trans hT1
      exact (a1.union a2).bind fun S₂ s2 g2 =>
        (bcost_msmul (g2 (by simp)) (g1.trans s2) fun ω i j => (hGe ω i j).1.trans hTΛR).union
          (bcost_msmul (g2 (by simp)) (g1.trans s2) fun ω i j => (hGe ω i j).2.trans hTΛR)
    exact ((((c01.union cA).union cB).union cσ).union cG).le (le_of_eq (by ring))
  -- the Taylor steps
  have low : ∀ ω, ∃ l, IsLowest (op (H ω)) l ∧ l < (cQ : ℝ) := by
    intro ω
    obtain ⟨l, -, hl, -⟩ := exists_spectral_matrix (hHh ω) g
    exact ⟨l, hl, by linarith [le_abs_self l, abs_lowest_le hl, hHn ω]⟩
  have hX : ∀ ω, ‖XA ω‖ ≤ 1 ∧ ‖XB ω‖ ≤ 1 ∧ ‖σ ω‖ ≤ 1 := by
    intro ω
    obtain ⟨l, hl, hlc⟩ := low ω
    exact ⟨(norm_keep_le K _).trans ((norm_imp_le (L := L) _).trans (hA ω)),
      (norm_keep_le K _).trans ((norm_imp_le (L := L) _).trans (hB ω)),
      norm_powState_le (hHh ω) ((hHn ω).trans (by linarith)) hl hlc _⟩
  have hGn : ∀ ω, ‖G₁ ω‖ ≤ T * ΛK ∧ ‖G₃ ω‖ ≤ T * ΛK := by
    intro ω
    constructor
    · refine (norm_smul_le _ _).trans ?_
      rw [norm_neg]; exact mul_le_mul (htI ω) (hHn ω) (norm_nonneg _) hT
    · exact (norm_smul_le _ _).trans (mul_le_mul (htI ω) (hHn ω) (norm_nonneg _) hT)
  have hUb : ∀ x ∈ U, ∀ ω, ‖x ω‖ ≤ R₁ := by
    rintro x (((((hx | hx) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | (⟨p, rfl⟩ | ⟨p, rfl⟩)) ω
    · rw [Set.mem_singleton_iff.mp hx]; simp; linarith
    · rw [Set.mem_singleton_iff.mp hx]; simpa using h1R
    · exact (entry_le (hX ω).1 p.1 p.2).trans h1R
    · exact (entry_le (hX ω).2.1 p.1 p.2).trans h1R
    · exact (entry_le (hX ω).2.2 p.1 p.2).trans h1R
    · exact (entry_le (hGn ω).1 p.1 p.2).trans hTΛR
    · exact (entry_le (hGn ω).2 p.1 p.2).trans hTΛR
  have sub : ∀ {Z : Set (Ω → ℂ)}, Z ⊆ U → Z ⊆ S₀ ∪ U := fun h => h.trans Set.subset_union_right
  obtain ⟨z, n₂, cz, hn₂, hz⟩ := bcost_trace3 (S := S₀ ∪ U) (R := R₁) (μ := μ) (g := T * ΛK)
    (δ := δ / 4) (G₁ := G₁) (G₃ := G₃) (X₁ := XA) (X₂ := XB) (X₃ := σ)
    (Or.inr (by simp [hU])) (Or.inr (by simp [hU]))
    (sub (by intro x hx; simp [hU, hx])) (sub (by intro x hx; simp [hU, hx]))
    (sub (by intro x hx; simp [hU, hx])) (sub (by intro x hx; simp [hU, hx]))
    (sub (by intro x hx; simp [hU, hx])) hTΛ (by positivity) (by linarith)
    hGn hX (by rintro x (hx | hx); exacts [hin x hx, hUb x hx]) hER
  have hR₁d : R₁ ≤ d * R₁ := le_mul_of_one_le_left (by linarith) hd1
  refine ⟨z, _, (cU.mono subset_rfl subset_rfl le_rfl hR₁d).bind fun S' h1 h2 =>
    cz.mono (Set.union_subset h1 h2) subset_rfl le_rfl le_rfl, by omega, ?_, hin,
    fun ω P₀ e₀ hG h0 => ?_⟩
  · rw [bpowCost_eq]
    unfold gapCost; push_cast at hn₂ ⊢; linarith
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

/-! ## The gapped discrete bath with rounding -/

section bits

universe u

set_option maxHeartbeats 1000000 in
/-- **Gapped discrete baths with rounding.** With the parameters of `gapped_cost`, one program
    computes the ground-state correlator of every family of gapped discrete baths with the given
    bounds, sign pattern and zero mode. It has `gapCost + k (d² + d + 1)` operations,
    `k (d² + d + 1)` for the normalization of the power method. Run with every input and every
    step rounded to `2^{-b}`, it computes every value up to `δ`, with
    `b ≤ 2 (n + 1) (2 T Λ_K + log (10 d⁴ R_p/(min(g,1)³ δ))) + 1`, `Λ_K = Λ + W K + v` and `R_p`
    polynomial in `d`, `T`, `Λ_K` and the bounds of the data. All its values and inputs have
    modulus at most `2^b`. The rounded output is within `2δ` of the correlator. -/
theorem gapped_bits {Δ W Λ v g T δ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ) (hv : 0 < v)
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
        ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (gapIn D A B t) {z} n b δ ∧
          (n : ℝ) ≤ gapCost (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
            (Fintype.card (Kept m L K)) k (T * (Λ + W * K + v)) δ +
              k * (Fintype.card (Kept m L K) * Fintype.card (Kept m L K) +
                Fintype.card (Kept m L K) + 1) ∧
          (b : ℝ) ≤ 2 * (n + 1) * (2 * T * (Λ + W * K + v) +
            Real.log (10 * (Fintype.card (Kept m L K) : ℝ) ^ 4 *
              gapRp (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
                (Fintype.card (Kept m L K)) (Λ + v + W) (Λ + W * K + v) g T /
                  (min g 1 ^ 3 * δ))) + 1 ∧
          (∀ x ∈ gapIn D A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
          ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
            ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ := by
  obtain ⟨ℓ, K, k, h1, h2, h3, h4, h5⟩ := gapped_params hΔ hΔW hΛ hv hg hT hδ hδ1 m L
  have hℓ : 4 ≤ ℓ := h1 ▸ le_max_left _ _
  have hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K := h2 ▸ Nat.le_ceil _
  refine ⟨ℓ, K, k, h1, h2, h3, fun s _ Ω D A B t hD hs hχ hA hB ht => ?_⟩
  obtain ⟨z, n, cB, hn0, hn, hin, herr⟩ :=
    gapped_discrete_bcost hΔ hΔW hΛ hv hg hT hδ hδ1 hℓ hK k h4 h5 s D A B t hD hs hχ hA hB ht
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos hΔ hΔW hv.le) hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  set d := Fintype.card (Kept m L K) with hd
  set ΛK := Λ + W * K + v with hΛK
  set R₁ := gapR (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m))) d (Λ + v + W) ΛK g T
    with hR₁
  set Rp := gapRp (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m))) d (Λ + v + W) ΛK g T
    with hRp
  set mg := min g 1 with hmg
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hΛK0 : 0 ≤ ΛK := by rw [hΛK]; positivity
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hmg0 : 0 < mg := lt_min hg one_pos
  have hmg1 : mg ≤ 1 := min_le_right _ _
  have hR1 : 1 ≤ R₁ := by
    have := (hin _ (show (fun ω => (t ω : ℂ)) ∈ gapIn D A B t by simp [gapIn]))
    have hE : 1 ≤ evoBound d 3 (T * ΛK) 1 2 1 :=
      (evoBound_spec (N := d) (J := 3) (by positivity) le_rfl (by norm_num : (0 : ℝ) ≤ 2)
        zero_le_one).1
    have : (0 : ℝ) ≤ (2 * (Fintype.card (Ix m L) : ℝ) + 1) * (Λ + v + W) := by positivity
    have : (0 : ℝ) ≤ (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) := by
      positivity
    have : (0 : ℝ) ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : (0 : ℝ) ≤ T * (1 + ΛK) := by positivity
    rw [hR₁, gapR]; linarith
  have hR : 1 ≤ d * R₁ := one_le_mul_of_one_le_of_one_le hd1 hR1
  have hRd : R₁ ≤ d * R₁ := le_mul_of_one_le_left (by linarith) hd1
  have hμ : 0 < mg / d := by positivity
  have hμ1 : mg / d ≤ 1 := (div_le_one (by linarith)).mpr (hmg1.trans hd1)
  have hδ1' : δ ≤ 1 := by linarith
  have hBit := cB.bitComputes (ε := δ) (fun x hx ω => (hin x hx ω).trans hRd) hR hμ hμ1 hδ hδ1'
  obtain ⟨-, hpow⟩ := bits_spec n hR hμ hμ1 hδ hδ1'
  refine ⟨z, n, _, hBit, hn, ?_, fun x hx ω => ((hin x hx ω).trans hRd).trans (hpow hn0), herr⟩
  have hb := bits_le n hR hμ hμ1 hδ hδ1'
  have hA1 : 1 ≤ 5 * (d * R₁) / (mg / d) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (mg / d) ^ 2 ≤ 1 := pow_le_one₀ hμ.le hμ1
    nlinarith
  have hB1 : 1 ≤ 2 / (mg / d * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : mg / d * δ ≤ 1 * 1 := mul_le_mul hμ1 hδ1' hδ.le zero_le_one
    linarith
  set C := 5 * (d * R₁) / (mg / d) ^ 2 * (2 / (mg / d * δ)) with hC
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hA1 hB1
  have l1 : Real.log (5 * (d * R₁) / (mg / d) ^ 2) ≤ Real.log C :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) hB1)
  have l2 : Real.log (2 / (mg / d * δ)) ≤ Real.log C :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hA1)
  have hRp0 : 0 < Rp := by
    rw [hRp, gapRp]
    have : (0 : ℝ) ≤ (2 * (Fintype.card (Ix m L) : ℝ) + 1) * (Λ + v + W) := by positivity
    have : (0 : ℝ) ≤ (Fintype.card (Finset (Fin m)) : ℝ) * Fintype.card (Finset (Fin m)) := by
      positivity
    have : (0 : ℝ) ≤ d * (2 * (ΛK + g + 1) + 1) := by positivity
    have : (0 : ℝ) ≤ T * (1 + ΛK) := by positivity
    have : (0 : ℝ) ≤ 36 * ((d : ℝ) + 1) ^ 3 * (1 + T * ΛK) := by positivity
    linarith
  have eC : C = 10 * (d : ℝ) ^ 4 * R₁ / (mg ^ 3 * δ) := by
    rw [hC]; field_simp; ring
  have hCle : C ≤ Real.exp (2 * T * ΛK) * (10 * (d : ℝ) ^ 4 * Rp / (mg ^ 3 * δ)) := by
    rw [eC, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp _), mul_assoc _ (Real.exp _)]
    gcongr
    exact gapR_le (by positivity) hΛK0 hg.le hT
  have l3 : Real.log C ≤ 2 * T * ΛK + Real.log (10 * (d : ℝ) ^ 4 * Rp / (mg ^ 3 * δ)) := by
    refine (Real.log_le_log (by linarith) hCle).trans (le_of_eq ?_)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC1
  calc (bits n (d * R₁) (mg / d) δ : ℝ) ≤ 2 * (n * Real.log (5 * (d * R₁) / (mg / d) ^ 2) +
        Real.log (2 / (mg / d * δ))) + 1 := hb
    _ ≤ 2 * (n + 1) * Real.log C + 1 := by nlinarith
    _ ≤ _ := by nlinarith

end bits

end ImpurityComplexity.Quench
