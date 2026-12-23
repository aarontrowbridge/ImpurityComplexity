import ImpurityComplexity.DMFTFullCoupling

/-!
# Kernels of baths with driven couplings

`cpl f K` is the kernel `f_α(z) K_αα'(z, z') f̄_α'(z')`. For `β > 0`, `DB` is stable under
multiplication by couplings `l_α(x)` that depend continuously on the physical time on the real
branches, with `|l_α| ≤ 1` and arbitrary values of modulus at most one on the imaginary leg
(`DB.couple`). So the hybridization functions of baths whose couplings are driven as in the paper
satisfy the hypothesis of `stability_driven`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The kernel `f_α(z) K_αα'(z, z') f̄_α'(z')`. -/
def cpl (f : Fin m → ℝ → ℂ) (K : Lab m → ℂ) (y : Lab m) : ℂ :=
  f y.1.2 y.1.1 * conj (f y.2.2 y.2.1) * K y

lemma norm_cpl_le {f : Fin m → ℝ → ℂ} (hf : ∀ α s, ‖f α s‖ ≤ 1) (K : Lab m → ℂ) (y : Lab m) :
    ‖cpl f K y‖ ≤ ‖K y‖ := by
  rw [cpl, norm_mul, norm_mul, RCLike.norm_conj]
  calc _ ≤ 1 * 1 * ‖K y‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hf _ _) (hf _ _) (norm_nonneg _) zero_le_one) (norm_nonneg _)
    _ = _ := by ring

lemma measurable_cpl {f : Fin m → ℝ → ℂ} (hf : ∀ α, Measurable (f α)) {K : Lab m → ℂ}
    (hK : Measurable K) : Measurable (cpl f K) := by
  refine measurable_of_channels fun c => ?_
  have hK' : Measurable fun q : ℝ × ℝ => K ((q.1, c.1), (q.2, c.2)) :=
    hK.comp ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_snd.prodMk measurable_const))
  exact (((hf c.1).comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp ((hf c.2).comp measurable_snd))).mul hK'

lemma cpl_sub (f : Fin m → ℝ → ℂ) (K K' : Lab m → ℂ) : cpl f (K' - K) = cpl f K' - cpl f K := by
  funext y; simp only [cpl, Pi.sub_apply]; ring

section
variable {Cl : Closed}

lemma aesm_cpl {f : Fin m → ℝ → ℂ} (hf : ∀ α, Measurable (f α)) {K : Lab m → ℂ}
    (hK : AEStronglyMeasurable K (nu2 Cl m)) : AEStronglyMeasurable (cpl f K) (nu2 Cl m) := by
  have h1 : Measurable (cpl f fun _ : Lab m => (1 : ℂ)) := measurable_cpl hf measurable_const
  refine (h1.aestronglyMeasurable.mul hK).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.mul_apply, cpl, mul_one]

lemma integrable_cpl {f : Fin m → ℝ → ℂ} (hf : ∀ α, Measurable (f α)) (hf1 : ∀ α s, ‖f α s‖ ≤ 1)
    {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m)) : Integrable (cpl f K) (nu2 Cl m) :=
  Integrable.mono hK (aesm_cpl hf hK.aestronglyMeasurable)
    (Eventually.of_forall (norm_cpl_le hf1 K))

lemma knr_cpl_le {f : Fin m → ℝ → ℂ} (hf1 : ∀ α s, ‖f α s‖ ≤ 1) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 Cl m)) : knr (nu2 Cl m) (cpl f K) ≤ knr (nu2 Cl m) K :=
  integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hK.norm
    (Eventually.of_forall (norm_cpl_le hf1 K))

variable {k : Kicks Cl}

lemma BathLim.add {K K' : Lab m → ℂ} (hK : Integrable K (nu2 Cl m))
    (hK' : Integrable K' (nu2 Cl m)) (h : BathLim k K) (h' : BathLim k K') :
    BathLim k (K + K') := by
  intro e he
  obtain ⟨A, a1, a2⟩ := h (e / 2) (half_pos he)
  obtain ⟨B, b1, b2⟩ := h' (e / 2) (half_pos he)
  refine ⟨A + B, a1.sum b1, ?_⟩
  have : A + B - (K + K') = (A - K) + (B - K') := by abel
  rw [this]
  exact (knr_add_le (a1.integrable.sub hK) (b1.integrable.sub hK')).trans (by linarith)

lemma BathLim.smul {K : Lab m → ℂ} (h : BathLim k K) {r : ℝ} (hr : 0 ≤ r) :
    BathLim k (r • K) := by
  intro e he
  obtain ⟨A, a1, a2⟩ := h (e / (r + 1)) (div_pos he (by linarith))
  refine ⟨r • A, a1.smul hr, ?_⟩
  rw [← smul_sub, knr_smul hr]
  calc r * _ ≤ r * (e / (r + 1)) := mul_le_mul_of_nonneg_left a2 hr
    _ ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

/-- Two pairs of operators in decoupled systems. -/
lemma cH_utr (A C : Sys k m) {τ τ' : ℝ} (h1 : ∀ x ∈ A.E, x.t ≠ τ) (h2 : ∀ x ∈ A.E, x.t ≠ τ')
    (hne : τ ≠ τ') (B B' : Matrix A.N A.N ℂ) (D D' : Matrix C.N C.N ℂ) :
    utr Cl.toContour (Sys.cH A C) (Sys.cE A C ++ [⟨τ, B ⊗ₖ D, false⟩, ⟨τ', B' ⊗ₖ D', false⟩]) =
      utr Cl.toContour A.H (A.E ++ [⟨τ, B, false⟩, ⟨τ', B', false⟩]) *
        utr Cl.toContour C.H (C.E ++ [⟨τ, D, false⟩, ⟨τ', D', false⟩]) := by
  have hn : Sys.New A ([] : List (Ins A.N)) τ τ' := ⟨by simpa using h1, by simpa using h2, hne⟩
  have h := Sys.ctr_cH_two A C [] (by simpa using A.E_dis) hn B B' D D'
  simp only [List.map_nil, List.append_nil, inv, pow_zero, one_mul] at h
  have hE : ∀ x ∈ Sys.cE A C, x.odd = false := by
    rw [← Sys.couple_E A C 0]; exact (Sys.couple A C 0).E_even
  have hi : inv (Sys.cE A C) = 0 := by simpa [inv] using inv_even_left _ [] hE
  rw [ctr_eq_utr, inv_even_last _ _ rfl, inv_even_last _ _ rfl, hi, pow_zero, one_mul,
    List.append_assoc] at h
  exact h

end

/-! ### The clock attached to a system -/

section
variable {N : ℕ} {T β δ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The operator `μ(j)` of the clock. -/
def mkC (E : ℝ) (μ : ℕ → ℂ) :
    Matrix (clk hT hβ hN hδ hδ1 m E).N (clk hT hβ hN hδ hδ1 m E).N ℂ := mk N μ

variable {hT hβ hN hδ hδ1}

/-- **The system `A` with a clock** that multiplies `a_α` by `μ_α(j)`. -/
def Sys.clocked (A : Sys (fk hT hβ hN hδ hδ1) m) (E : ℝ) (μ : Fin m → ℕ → ℂ)
    (hμ : ∀ α j, ‖μ α j‖ ≤ 1) : Sys (fk hT hβ hN hδ hδ1) m where
  N := A.N × (clk hT hβ hN hδ hδ1 m E).N
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := Sys.cH A (clk hT hβ hN hδ hδ1 m E)
  P := A.P ⊗ₖ (1 : Matrix (clk hT hβ hN hδ hδ1 m E).N (clk hT hβ hN hδ hδ1 m E).N ℂ)
  V i := A.V i ⊗ₖ (clk hT hβ hN hδ hδ1 m E).V i
  a α := A.a α ⊗ₖ mkC hT hβ hN hδ hδ1 E (μ α)
  H_herm := Sys.cH_herm _ _
  P_herm := by rw [Matrix.IsHermitian, conjTranspose_kronecker, A.P_herm.eq, conjTranspose_one]
  P_sq := by rw [← mul_kronecker_mul, A.P_sq, Matrix.one_mul, one_kronecker_one]
  PH := by
    rw [Sys.cH, Matrix.mul_add, Matrix.add_mul]
    simp only [← mul_kronecker_mul, A.PH, Matrix.mul_one, Matrix.one_mul]
  V_unit i := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, A.V_unit, (clk hT hβ hN hδ hδ1 m E).V_unit,
      one_kronecker_one]
  PV i := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, A.PV, Matrix.one_mul, Matrix.mul_one]
  a_norm α := norm_kron (A.a_norm α) (norm_mk (hμ α))
  Pa α := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, A.Pa, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp

/-- **Piecewise constant couplings.** The kernel `μ_α(j(σ)) μ̄_α'(j(σ')) K_A` is a limit of bath
    kernels: attach a clock and let the energy of its states `j ≥ 1` go to infinity. -/
lemma clock_K (hβ0 : 0 < β) (A : Sys (fk hT hβ hN hδ hδ1) m) {μ : Fin m → ℕ → ℂ}
    (hμ : ∀ α j, ‖μ α j‖ ≤ 1) :
    BathLim (fk hT hβ hN hδ hδ1) (cpl (fun α s => μ α (st T N δ s)) A.K) := by
  intro ε hε
  set V := (nu2 (kel hT hβ) m).real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  set M2 := (kel hT hβ).M * (kel hT hβ).M
  have hM2 : 0 ≤ M2 := mul_nonneg (M_nonneg _) (M_nonneg _)
  -- a large energy
  have hlim : Tendsto (fun E : ℝ => M2 * (2 * (N * Real.exp (-(β * E)))) * V) atTop (𝓝 0) := by
    have h1 : Tendsto (fun E : ℝ => Real.exp (-(β * E))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ0)
    have h2 := (((h1.const_mul (N : ℝ)).const_mul 2).const_mul M2).mul_const V
    simpa using h2
  obtain ⟨E, hE⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨(A.clocked E μ hμ).K, Cone.single _, (knr_le_of_ae ?_).trans hE.le⟩
  set C := clk hT hβ hN hδ hδ1 m E
  set η := N * Real.exp (-(β * E))
  have hη : 0 ≤ η := by positivity
  filter_upwards [ae_avoid A] with y hy
  obtain ⟨h1, h2, hne⟩ := hy
  have h1C : ∀ x ∈ C.E, x.t ≠ y.1.1 := Sys.E_time A C h1
  have h2C : ∀ x ∈ C.E, x.t ≠ y.2.1 := Sys.E_time A C h2
  have hEq : (A.clocked E μ hμ).E = Sys.cE A C := Sys.couple_E A C 0
  have c1 := Sys.cor_A A hne h1 h2 (A.a y.1.2) (A.a y.2.2)ᴴ
  have c2 := Sys.cor_A (A.clocked E μ hμ) hne (Sys.E_time A _ h1) (Sys.E_time A _ h2)
    ((A.clocked E μ hμ).a y.1.2) ((A.clocked E μ hμ).a y.2.2)ᴴ
  have e : ((A.clocked E μ hμ).a y.2.2)ᴴ =
      (A.a y.2.2)ᴴ ⊗ₖ mkC hT hβ hN hδ hδ1 E (fun j => conj (μ y.2.2 j)) := by
    change (A.a y.2.2 ⊗ₖ mkC hT hβ hN hδ hδ1 E (μ y.2.2))ᴴ = _
    rw [conjTranspose_kronecker]
    congr 1
    exact mk_conj _
  set U := utr (kel hT hβ).toContour C.H (C.E ++
    [⟨y.1.1, mkC hT hβ hN hδ hδ1 E (μ y.1.2), false⟩,
      ⟨y.2.1, mkC hT hβ hN hδ hδ1 E (fun j => conj (μ y.2.2 j)), false⟩])
  have c3 := cH_utr A C h1 h2 hne (A.a y.1.2) (A.a y.2.2)ᴴ (mkC hT hβ hN hδ hδ1 E (μ y.1.2))
    (mkC hT hβ hN hδ hδ1 E (fun j => conj (μ y.2.2 j)))
  rw [← e, ← hEq] at c3
  have c4 : (A.clocked E μ hμ).cor (gblk (A.clocked E μ hμ).a
      (fun α => ((A.clocked E μ hμ).a α)ᴴ) y) = A.cor (gblk A.a (fun α => (A.a α)ᴴ) y) * U := by
    refine c2.trans (Eq.trans (congrArg _ c3) ?_)
    rw [← mul_assoc]
    exact congrArg (· * U) c1.symm
  have hZ : (A.clocked E μ hμ).Z = A.Z * C.Z := by
    have h := Sys.zf_couple A C
    rw [← h, zf, show Hl (Sys.cH A C) (Sys.cB A C) 0 = Sys.cH A C by simp [Hl]]
    rfl
  have hU : ‖U - μ y.1.2 (st T N δ y.1.1) * conj (μ y.2.2 (st T N δ y.2.1))‖ ≤ η :=
    clk_utr hT hβ hN hδ hδ1 E (hμ y.1.2) (μ' := fun j => conj (μ y.2.2 j))
      (fun j => by rw [RCLike.norm_conj]; exact hμ _ _)
      (dis_two C h1C h2C hne _ _ _ _) hne
  have hCZ : C.Z = 1 + η := clk_Z hT hβ hN hδ hδ1 E
  have hZA : (A.Z : ℂ) ≠ 0 := by exact_mod_cast A.Z_pos.ne'
  have hZC : (C.Z : ℂ) ≠ 0 := by exact_mod_cast C.Z_pos.ne'
  set ν := μ y.1.2 (st T N δ y.1.1) * conj (μ y.2.2 (st T N δ y.2.1))
  have hν : ‖ν‖ ≤ 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul (hμ _ _) (hμ _ _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have e5 : ((A.clocked E μ hμ).K - cpl (fun α s => μ α (st T N δ s)) A.K) y =
      A.K y * (((U - ν) + ν * (1 - C.Z)) / C.Z) := by
    simp only [Pi.sub_apply, cpl, Sys.K, c4, hZ]
    push_cast
    field_simp
    ring
  rw [e5, norm_mul]
  refine mul_le_mul (A.norm_K_le y) ?_ (norm_nonneg _) hM2
  have hC1 : 1 ≤ C.Z := by rw [hCZ]; linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg C.Z_pos.le,
    div_le_iff₀ C.Z_pos]
  have h6 : ‖ν * (1 - (C.Z : ℂ))‖ ≤ η := by
    rw [norm_mul, hCZ]
    have : (1 : ℂ) - ((1 + η : ℝ) : ℂ) = ((-η : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη]
    calc _ ≤ 1 * η := mul_le_mul_of_nonneg_right hν hη
      _ = η := one_mul _
  calc _ ≤ η + η := (norm_add_le _ _).trans (add_le_add hU h6)
    _ ≤ 2 * η * 1 := by linarith
    _ ≤ 2 * η * C.Z := mul_le_mul_of_nonneg_left hC1 (by positivity)

lemma measurable_st : Measurable (st T N δ) := by
  classical
  have h : st T N δ = fun t => ∑ j ∈ Finset.range N, if Drive.Act T N δ t j then 1 else 0 := by
    funext t
    rw [st, Finset.card_filter]
  rw [h]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const

/-- Piecewise constant couplings for all kernels of the cone. -/
lemma clock_cone (hβ0 : 0 < β) {μ : Fin m → ℕ → ℂ} (hμ : ∀ α j, ‖μ α j‖ ≤ 1) {K : Lab m → ℂ}
    (h : Cone (fk hT hβ hN hδ hδ1) m K) :
    BathLim (fk hT hβ hN hδ hδ1) (cpl (fun α s => μ α (st T N δ s)) K) := by
  have hf : ∀ α, Measurable fun s => μ α (st T N δ s) := fun α =>
    (measurable_from_nat (f := μ α)).comp measurable_st
  induction h with
  | zero =>
    have : cpl (fun α s => μ α (st T N δ s)) (0 : Lab m → ℂ) = 0 := by funext y; simp [cpl]
    rw [this]
    exact fun e he => ⟨0, Cone.zero, by simpa [knr] using he.le⟩
  | @add K hK A w hw ih =>
    have : cpl (fun α s => μ α (st T N δ s)) (K + w • A.K) =
        cpl (fun α s => μ α (st T N δ s)) K + w • cpl (fun α s => μ α (st T N δ s)) A.K := by
      funext y
      simp only [cpl, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      ring
    rw [this]
    exact BathLim.add (integrable_cpl hf (fun α s => hμ _ _) hK.integrable)
      ((integrable_cpl hf (fun α s => hμ _ _) A.integrable_K).smul w) ih
      ((clock_K hβ0 A hμ).smul hw)

end

end

end ImpurityComplexity.Hyb
