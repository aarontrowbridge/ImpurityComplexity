import ImpurityComplexity.DMFTFullStep

/-!
# A bath of many copies

Coupling an impurity `S₀` to `M` copies of a system `A`, each with strength `O(M^{-1/2})`, gives in
the limit `M → ∞` the functional of the kernel `w K_A`, with `K_A` the Green's function of `A`: the
bath of a Bethe lattice with many neighbours. `App S₀ K` says that the functional of the kernel `K`
is a limit, uniform in the insertions, of normalized correlators of finite systems that contain
`S₀`. It holds at `K = 0`, is preserved when `w K_A` is added (`App.add`), and passes to
`L¹` limits (`App.limit`). A kernel with this property is dominated by its partition function
(`App.dom`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Integrability of the first-order term -/

section
variable {n : Type*} [Fintype n] [DecidableEq n] {Y : Type*} [MeasurableSpace Y]
  {c : List (Ins n) → ℂ} {ν : Measure Y} {b : Y → List (Ins n)} {B : ℝ} [IsFiniteMeasure ν]

lemma integrable_first (h : Base c b ν B) {X : List (Ins n)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    {K δ : Y → ℂ} (hK : Integrable K ν) (hδ : Integrable δ ν) :
    Integrable (fun y => δ y * phyb c ν b K (X ++ b y)) ν := by
  have hbl : ∀ y, bl b (fun _ : Fin 1 => y) = b y := fun y => by simp [bl]
  have hX' : ∀ y, ∀ x ∈ X ++ b y, ‖x.op‖ ≤ 1 := fun y x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hX x hx
    · exact h.norm y x hx
  have hmp := (measurePreserving_funUnique ν (Fin 1)).symm
  have hr : ∀ r : ℕ, Integrable (fun y => δ y * pterm c ν b K (X ++ b y) r) ν := by
    intro r
    have h1 := ((integrable_psplit h hX hK hδ 1 r).integral_prod_left).const_mul
      ((r.factorial : ℂ)⁻¹)
    have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h1
    refine h2.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, psplit, pterm, ← hbl y]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext v
    have e : (MeasurableEquiv.funUnique (Fin 1) Y).symm y = fun _ => y := rfl
    simp only [e, Finset.univ_unique, Finset.prod_singleton]
    ring
  have hm : AEStronglyMeasurable (fun y => δ y * phyb c ν b K (X ++ b y)) ν := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N y =>
      ∑ r ∈ Finset.range N, δ y * pterm c ν b K (X ++ b y) r)
      (fun N => (integrable_finsetSum _ fun r _ => hr r).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [← Finset.mul_sum]
    exact ((summable_pterm h (hX' y) hK).hasSum.tendsto_sum_nat).const_mul _
  refine Integrable.mono' (hδ.norm.const_mul (B * Real.exp (knr ν K))) hm
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_phyb_le h (hX' y) hK) (norm_nonneg _)

end

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ}

/-- Admissible external insertions: graded contractions at distinct points of the contour, away
    from the kicks. -/
structure Adx (S : Sys k m) (X : List (Ins S.N)) : Prop where
  graded : ∀ x ∈ X, Graded S.P x
  norm : ∀ x ∈ X, ‖x.op‖ ≤ 1
  mem : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b
  dis : Dis (S.E ++ X)

lemma adx_nil (S : Sys k m) : Adx S [] := ⟨by simp, by simp, by simp, by simpa using S.E_dis⟩

lemma Sys.blk_graded (S : Sys k m) (y : Lab m) : ∀ x ∈ S.blk y, Graded S.P x := by
  intro x hx
  simp only [Sys.blk, gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [Graded, ite_true, neg_one_smul]; exact S.PaH _
  · simp only [Graded, ite_true, neg_one_smul]; exact S.Pa _

/-- Adding pairs at almost all labels keeps a list admissible. -/
lemma Adx.labels {S : Sys k m} {X : List (Ins S.N)} (h : Adx S X) (r : ℕ) :
    ∀ᵐ p ∂pnu (nu2 Cl m) r, Adx S (X ++ bl S.blk p) := by
  filter_upwards [ae_dis (Cl := Cl) h.dis (fun α => (S.a α)ᴴ) S.a r] with p ⟨h1, h2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by rw [← List.append_assoc]; exact h1⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.graded x hx
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_graded y x hy
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.norm x hx
    · obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
      exact S.blk_norm y x hy
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.mem x hx
    · exact h2 x hx

lemma Adx.label {S : Sys k m} {X : List (Ins S.N)} (h : Adx S X) :
    ∀ᵐ y ∂nu2 Cl m, Adx S (X ++ S.blk y) := by
  have h1 := h.labels 1
  have hmp := (measurePreserving_funUnique (nu2 Cl m) (Fin 1)).symm
  have h2 := hmp.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with y hy
  have e : bl S.blk ((MeasurableEquiv.funUnique (Fin 1) (Lab m)).symm y) = S.blk y := by
    have : (MeasurableEquiv.funUnique (Fin 1) (Lab m)).symm y = fun _ => y := rfl
    rw [this]; simp [bl]
  rwa [e] at hy

/-! ### Systems that contain the impurity -/

/-- A finite system `S` that contains the impurity `S₀` through the map `em` of operators, with a
    normalization `z`. -/
structure Rz (S₀ : Sys k m) where
  S : Sys k m
  em : Matrix S₀.N S₀.N ℂ → Matrix S.N S.N ℂ
  z : ℝ
  z_pos : 0 < z
  em_norm : ∀ X, ‖em X‖ ≤ ‖X‖
  em_a : ∀ α, em (S₀.a α) = S.a α
  em_aH : ∀ α, em (S₀.a α)ᴴ = (S.a α)ᴴ
  em_grade : ∀ (X : Matrix S₀.N S₀.N ℂ) (c : ℂ), S₀.P * X = c • (X * S₀.P) →
    S.P * em X = c • (em X * S.P)

namespace Rz

variable {S₀ : Sys k m}

/-- The impurity itself. -/
def refl (S₀ : Sys k m) : Rz S₀ where
  S := S₀
  em X := X
  z := 1
  z_pos := one_pos
  em_norm _ := le_rfl
  em_a _ := rfl
  em_aH _ := rfl
  em_grade _ _ h := h

/-- An insertion of the impurity in the larger system. -/
def ins (R : Rz S₀) (x : Ins S₀.N) : Ins R.S.N := ⟨x.t, R.em x.op, x.odd⟩

/-- The normalized correlators. -/
def L (R : Rz S₀) (X : List (Ins S₀.N)) : ℂ := R.S.cor (X.map R.ins) / R.z

/-- One more copy of `A`. -/
def next (R : Rz S₀) (A : Sys k m) (g : ℝ) : Rz S₀ where
  S := Sys.couple R.S A g
  em X := R.em X ⊗ₖ (1 : Matrix A.N A.N ℂ)
  z := R.z * A.Z
  z_pos := mul_pos R.z_pos A.Z_pos
  em_norm X := (norm_kron_one _).trans (R.em_norm X)
  em_a α := by rw [R.em_a]; rfl
  em_aH α := by
    rw [R.em_aH]
    change _ = (R.S.a α ⊗ₖ (1 : Matrix A.N A.N ℂ))ᴴ
    rw [conjTranspose_kronecker, conjTranspose_one]
  em_grade X c h := by
    change (R.S.P ⊗ₖ A.P) * (R.em X ⊗ₖ (1 : Matrix A.N A.N ℂ)) =
      c • ((R.em X ⊗ₖ (1 : Matrix A.N A.N ℂ)) * (R.S.P ⊗ₖ A.P))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, R.em_grade X c h, Matrix.mul_one, Matrix.one_mul,
      smul_kronecker]

lemma blk_map (R : Rz S₀) (y : Lab m) : (S₀.blk y).map R.ins = R.S.blk y := by
  simp only [Sys.blk, gblk, List.map_cons, List.map_nil, ins, R.em_a, R.em_aH]

lemma adx_map (R : Rz S₀) {X : List (Ins S₀.N)} (h : Adx S₀ X) : Adx R.S (X.map R.ins) where
  graded x hx := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact R.em_grade _ _ (h.graded w hw)
  norm x hx := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact (R.em_norm _).trans (h.norm w hw)
  mem x hx := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact h.mem w hw
  dis := by
    have h1 : ∀ {N : Type} [Fintype N] [DecidableEq N] (l : List (Ins N)),
        Dis l ↔ (l.map Ins.t).Pairwise (· ≠ ·) := fun l => by rw [Dis, List.pairwise_map]
    have h2 : (S₀.E ++ X).map Ins.t = (R.S.E ++ X.map R.ins).map Ins.t := by
      rw [List.map_append, List.map_append, Sys.E, Sys.E, kickList, kickList, List.map_ofFn,
        List.map_ofFn, List.map_map]
      rfl
    have h3 := h.dis
    rw [h1, h2, ← h1] at h3
    exact h3

lemma L_nil (R : Rz S₀) : R.L [] = ((R.S.Z / R.z : ℝ) : ℂ) := by
  rw [L, List.map_nil, Sys.cor, List.append_nil, R.S.ctr_E, Complex.ofReal_div]

lemma L_nil_pos (R : Rz S₀) : 0 < R.S.Z / R.z := div_pos R.S.Z_pos R.z_pos

/-- Correlators of admissible insertions are bounded by the partition function. -/
lemma norm_L_le (R : Rz S₀) {X : List (Ins S₀.N)} (h : ∀ x ∈ X, ‖x.op‖ ≤ 1) :
    ‖R.L X‖ ≤ R.S.Z / R.z := by
  rw [L, norm_div, Complex.norm_real, Real.norm_of_nonneg R.z_pos.le]
  refine div_le_div_of_nonneg_right (R.S.cor_norm fun x hx => ?_) R.z_pos.le
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact (R.em_norm _).trans (h w hw)

/-- **One more copy**, for the normalized correlators. -/
lemma next_L (R : Rz S₀) {A : Sys k m} (hA : Sys.NoAnom A) {X : List (Ins S₀.N)} (hX : Adx S₀ X)
    {g : ℝ} (hg : 0 ≤ g) :
    ‖(R.next A g).L X - R.L X -
        ((g * (2 * m : ℝ)⁻¹) ^ 2 : ℝ) * ∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m‖ ≤
      len Cl ^ 3 * Real.exp (len Cl * g) * g ^ 3 * (R.S.Z / R.z) := by
  have hz := R.z_pos
  have hz' : (R.z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hZ' : (A.Z : ℂ) ≠ 0 := by exact_mod_cast A.Z_pos.ne'
  have h' := R.adx_map hX
  have h := Sys.couple_step R.S A hA h'.graded h'.norm h'.mem h'.dis hg
  have e1 : (R.next A g).L X =
      (Sys.couple R.S A g).cor ((X.map R.ins).map (Sys.up R.S A)) / A.Z / R.z := by
    have e0 : (R.next A g).S.cor (X.map (R.next A g).ins) =
        (Sys.couple R.S A g).cor ((X.map R.ins).map (Sys.up R.S A)) :=
      congrArg (Sys.couple R.S A g).cor
        (List.map_map (f := R.ins) (g := Sys.up R.S A) (l := X)).symm
    have e3 : (R.next A g).z = R.z * A.Z := rfl
    rw [L, e0, e3, div_div, Complex.ofReal_mul, mul_comm (R.z : ℂ)]
  have e2 : ∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m =
      (∫ y, A.K y * R.S.cor (X.map R.ins ++ R.S.blk y) ∂nu2 Cl m) / R.z := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [L, List.map_append, blk_map, mul_div_assoc]
  rw [e1, e2, L, ← mul_div_assoc, ← sub_div, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hz.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hz.le

end Rz

/-! ### Approximable kernels -/

/-- The functional of the kernel `K` on labels for the impurity `S₀` with its kicks. -/
def Sys.Phi (S₀ : Sys k m) (K : Lab m → ℂ) (X : List (Ins S₀.N)) : ℂ :=
  phyb S₀.cor (nu2 Cl m) S₀.blk K X

/-- The operators `a_α` are nilpotent. -/
def Sys.Nil (S₀ : Sys k m) : Prop := ∀ α, S₀.a α * S₀.a α = 0

/-- The normalized correlators of `R` are within `e` of the functional of `K`. -/
def Close {S₀ : Sys k m} (R : Rz S₀) (K : Lab m → ℂ) (e : ℝ) : Prop :=
  ∀ X, Adx S₀ X → ‖R.L X - S₀.Phi K X‖ ≤ e

/-- **Approximable kernels.** The functional of `K` is a limit, uniform in the admissible
    insertions, of normalized correlators of finite systems that contain the impurity. -/
def App (S₀ : Sys k m) (K : Lab m → ℂ) : Prop := ∀ e > 0, ∃ R : Rz S₀, Close R K e

variable {S₀ : Sys k m}

lemma exp_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 - x ≤ x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h0])
  exact (le_abs_self _).trans h

/-- The error after one more copy. -/
lemma close_next (hs : S₀.Nil) {R : Rz S₀} {A : Sys k m} (hA : Sys.NoAnom A) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 Cl m)) {e g Q : ℝ} (hR : Close R K e) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hQ : S₀.Z * Real.exp (knr (nu2 Cl m) K) ≤ Q)
    (hκ : (g * (2 * m : ℝ)⁻¹) ^ 2 * knr (nu2 Cl m) A.K ≤ 1) :
    Close (R.next A g) (K + ((g * (2 * m : ℝ)⁻¹) ^ 2 : ℝ) • A.K)
      (e * (1 + ((g * (2 * m : ℝ)⁻¹) ^ 2 * knr (nu2 Cl m) A.K +
          len Cl ^ 3 * Real.exp (len Cl) * g ^ 3)) +
        (len Cl ^ 3 * Real.exp (len Cl) * g ^ 3 * Q +
          Q * ((g * (2 * m : ℝ)⁻¹) ^ 2 * knr (nu2 Cl m) A.K) ^ 2)) := by
  intro X hX
  set h : ℝ := (g * (2 * m : ℝ)⁻¹) ^ 2 with hh
  set κ := knr (nu2 Cl m) A.K
  have hh0 : 0 ≤ h := sq_nonneg _
  have hκ0 : 0 ≤ κ := knr_nonneg _
  have hℓ := len_nonneg Cl
  have hb := S₀.base hs
  have hAi := A.integrable_K
  -- the step of the systems
  have h1 := R.next_L hA hX hg
  -- the step of the functional
  have hδ : Integrable (h • A.K) (nu2 Cl m) := hAi.smul h
  have h2 := norm_phyb_add_first hb hX.norm hK hδ
  have hkn : knr (nu2 Cl m) (h • A.K) = h * κ := by
    change ∫ y, ‖(h • A.K) y‖ ∂nu2 Cl m = h * ∫ y, ‖A.K y‖ ∂nu2 Cl m
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [abs_of_nonneg hh0]
  have hint : ∫ y, (h • A.K) y * phyb S₀.cor (nu2 Cl m) S₀.blk K (X ++ S₀.blk y) ∂nu2 Cl m =
      (h : ℂ) * ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Pi.smul_apply, Complex.real_smul, Sys.Phi, mul_assoc]
  rw [hint, hkn] at h2
  have h2' := h2.trans (mul_le_mul hQ (exp_quad (mul_nonneg hh0 hκ0) hκ)
    (by linarith [Real.add_one_le_exp (h * κ)])
    ((mul_nonneg S₀.Z_pos.le (Real.exp_pos _).le).trans hQ))
  -- the first-order terms
  have hi1 : Integrable (fun y => A.K y * R.L (X ++ S₀.blk y)) (nu2 Cl m) := by
    have hm : Measurable fun y => A.K y * R.L (X ++ S₀.blk y) := by
      refine A.measurable_K.mul ?_
      have := (Sys.measurable_cor_blk R.S (X.map R.ins)).div_const (R.z : ℂ)
      refine (congrArg Measurable (funext fun y => ?_)).mp this
      simp only [Rz.L, List.map_append, Rz.blk_map]
    refine Integrable.mono' (hAi.norm.mul_const (R.S.Z / R.z)) hm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (R.norm_L_le fun x hx => ?_) (norm_nonneg _)
    rcases List.mem_append.mp hx with hx | hx
    · exact hX.norm x hx
    · exact S₀.blk_norm y x hx
  have hi2 : Integrable (fun y => A.K y * S₀.Phi K (X ++ S₀.blk y)) (nu2 Cl m) :=
    integrable_first hb hX.norm hK hAi
  have h3 : ‖(∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m) -
      ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m‖ ≤ κ * e := by
    rw [← integral_sub hi1 hi2]
    refine (norm_integral_le_of_norm_le (hAi.norm.mul_const e) ?_).trans_eq
      (integral_mul_const _ _)
    filter_upwards [hX.label] with y hy
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hR _ hy) (norm_nonneg _)
  -- the partition function of the systems
  have hz : R.S.Z / R.z ≤ Q + e := by
    have a1 := hR [] (adx_nil S₀)
    have a2 := norm_phyb_le hb (X := []) (by simp) hK
    have a3 : ‖R.L []‖ = R.S.Z / R.z := by
      rw [R.L_nil, Complex.norm_real, Real.norm_of_nonneg R.L_nil_pos.le]
    have a4 := norm_sub_norm_le (R.L []) (S₀.Phi K [])
    have a5 : ‖S₀.Phi K []‖ ≤ Q := a2.trans hQ
    linarith
  have hexp : Real.exp (len Cl * g) ≤ Real.exp (len Cl) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1' := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (pow_nonneg hℓ 3)) (pow_nonneg hg 3)) hz R.L_nil_pos.le
    (by positivity))
  have h4 := hR X hX
  have e1 : (R.next A g).L X - S₀.Phi (K + h • A.K) X =
      ((R.next A g).L X - R.L X - h * ∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m) -
      (S₀.Phi (K + h • A.K) X - S₀.Phi K X - h * ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m) +
      (R.L X - S₀.Phi K X) + h * ((∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m) -
        ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have n1 := norm_add_le (((R.next A g).L X - R.L X -
      h * ∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m) -
      (S₀.Phi (K + h • A.K) X - S₀.Phi K X - h * ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m))
      (R.L X - S₀.Phi K X)
  have n2 := norm_sub_le ((R.next A g).L X - R.L X -
      h * ∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m)
      (S₀.Phi (K + h • A.K) X - S₀.Phi K X - h * ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m)
  have n3 : ‖(h : ℂ) * ((∫ y, A.K y * R.L (X ++ S₀.blk y) ∂nu2 Cl m) -
        ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m)‖ ≤ h * (κ * e) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0]
    exact mul_le_mul_of_nonneg_left h3 hh0
  have h2'' : ‖S₀.Phi (K + h • A.K) X - S₀.Phi K X -
      h * ∫ y, A.K y * S₀.Phi K (X ++ S₀.blk y) ∂nu2 Cl m‖ ≤ Q * (h * κ) ^ 2 := h2'
  linarith

end

end ImpurityComplexity.Hyb
