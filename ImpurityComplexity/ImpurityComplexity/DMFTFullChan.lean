import ImpurityComplexity.DMFTFullDrivenDom

/-!
# One hybridization function for all channels

A function `κ` on `C × C` gives the kernel `labK κ` on labels that couples every channel to a bath
of its own with the same hybridization function: `K_αα' = δ_αα' κ`. Its norm is `m ‖κ‖₁`
(`knr_labK`). `diagK α₀ K` is this kernel for the entry `K_{α₀ α₀}`; it maps the cone of bath
kernels into itself (`Cone.diag`), and `DB` is closed under it and under `L¹` limits.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {Cl : Closed} {m : ℕ}

/-! ### Times and channels -/

/-- Separate the points of a label from its channels. -/
def sepL (y : Lab m) : (ℝ × ℝ) × (Fin m × Fin m) := ((y.1.1, y.2.1), (y.1.2, y.2.2))

lemma measurable_sepL : Measurable (sepL (m := m)) := measurable_times.prodMk measurable_chans

lemma sepL_preserving : MeasurePreserving (sepL (m := m)) (nu2 Cl m)
    ((cm2 Cl).prod (Measure.count.prod Measure.count)) := by
  let ct : Measure (Fin m) := Measure.count
  have h1 := measurePreserving_prodAssoc (cm Cl) ct (nu1 Cl m)
  have h2 := (measurePreserving_prodAssoc ct (cm Cl) ct).symm
  have h3 : MeasurePreserving (Prod.map Prod.swap id) ((ct.prod (cm Cl)).prod ct)
      (((cm Cl).prod ct).prod ct) :=
    (Measure.measurePreserving_swap (μ := ct) (ν := cm Cl)).prod (MeasurePreserving.id ct)
  have h4 := measurePreserving_prodAssoc (cm Cl) ct ct
  have h5 := (MeasurePreserving.id (cm Cl)).prod ((h4.comp h3).comp h2)
  have h6 := (measurePreserving_prodAssoc (cm Cl) (cm Cl) (ct.prod ct)).symm
  exact (h6.comp h5).comp h1

lemma integral_sepL {g : (ℝ × ℝ) × (Fin m × Fin m) → ℝ}
    (hg : AEStronglyMeasurable g ((cm2 Cl).prod (Measure.count.prod Measure.count))) :
    ∫ y, g (sepL y) ∂nu2 Cl m = ∫ p, g p ∂(cm2 Cl).prod (Measure.count.prod Measure.count) := by
  rw [← (sepL_preserving (Cl := Cl) (m := m)).map_eq] at hg ⊢
  exact (integral_map measurable_sepL.aemeasurable hg).symm

lemma measurePreserving_fst_sepL :
    QuasiMeasurePreserving (fun y : Lab m => (y.1.1, y.2.1)) (nu2 Cl m) (cm2 Cl) :=
  (Measure.quasiMeasurePreserving_fst (μ := cm2 Cl)
    (ν := (Measure.count.prod Measure.count : Measure (Fin m × Fin m)))).comp
      sepL_preserving.quasiMeasurePreserving

/-- The kernel `K_αα' = δ_αα' κ`. -/
def labK (κ : ℝ × ℝ → ℂ) (y : Lab m) : ℂ := if y.1.2 = y.2.2 then κ (y.1.1, y.2.1) else 0

/-- The indicator of equal channels. -/
def eqc (c : Fin m × Fin m) : ℂ := if c.1 = c.2 then 1 else 0

lemma labK_eq (κ : ℝ × ℝ → ℂ) : labK (m := m) κ = fun y => κ (sepL y).1 * eqc (sepL y).2 := by
  funext y
  by_cases h : y.1.2 = y.2.2 <;> simp [labK, eqc, sepL, h]

lemma measurable_eqc : Measurable (eqc (m := m)) := measurable_of_finite _

lemma measurable_labK {κ : ℝ × ℝ → ℂ} (h : Measurable κ) : Measurable (labK (m := m) κ) := by
  rw [labK_eq]
  exact (h.comp (measurable_fst.comp measurable_sepL)).mul
    (measurable_eqc.comp (measurable_snd.comp measurable_sepL))

lemma integrable_labK {κ : ℝ × ℝ → ℂ} (h : Integrable κ (cm2 Cl)) :
    Integrable (labK (m := m) κ) (nu2 Cl m) := by
  have h1 : Integrable (fun p : (ℝ × ℝ) × (Fin m × Fin m) => κ p.1 * eqc p.2)
      ((cm2 Cl).prod (Measure.count.prod Measure.count)) := h.mul_prod Integrable.of_finite
  rw [labK_eq]
  exact (sepL_preserving.integrable_comp h1.aestronglyMeasurable).mpr h1

/-- **The norm of `labK κ`** is `m ‖κ‖₁`. -/
lemma knr_labK {κ : ℝ × ℝ → ℂ} (h : Integrable κ (cm2 Cl)) :
    knr (nu2 Cl m) (labK κ) = m * knorm (cm Cl) κ := by
  have h1 : knr (nu2 Cl m) (labK κ) = ∫ y, (fun p : (ℝ × ℝ) × (Fin m × Fin m) =>
      ‖κ p.1‖ * ‖eqc p.2‖) (sepL y) ∂nu2 Cl m := by
    rw [knr, labK_eq]
    simp only [norm_mul]
  have h2 : Integrable (fun p : (ℝ × ℝ) × (Fin m × Fin m) => ‖κ p.1‖ * ‖eqc p.2‖)
      ((cm2 Cl).prod (Measure.count.prod Measure.count)) := h.norm.mul_prod
        (Integrable.of_finite (f := fun c : Fin m × Fin m => ‖eqc c‖))
  rw [h1, integral_sepL h2.aestronglyMeasurable,
    integral_prod_mul (f := fun q => ‖κ q‖) (g := fun c => ‖eqc (m := m) c‖), mul_comm]
  congr 1
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_count, eqc]
  have : ∀ x : Fin m, ∑ y : Fin m, ‖(if x = y then (1 : ℂ) else 0)‖ = 1 := fun x => by
    rw [Finset.sum_eq_single x] <;> simp +contextual [eq_comm]
  simp [this]

/-- The entry `(α₀, α₀)` of a kernel. -/
def entry (α₀ : Fin m) (K : Lab m → ℂ) (q : ℝ × ℝ) : ℂ := K ((q.1, α₀), (q.2, α₀))

lemma measurable_entry (α₀ : Fin m) {K : Lab m → ℂ} (h : Measurable K) :
    Measurable (entry α₀ K) :=
  h.comp ((measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const))

lemma knorm_entry_le (α₀ : Fin m) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 Cl m)) :
    Integrable (entry α₀ K) (cm2 Cl) ∧ knorm (cm Cl) (entry α₀ K) ≤ knr (nu2 Cl m) K := by
  let g : (ℝ × ℝ) × (Fin m × Fin m) → ℂ := fun p => K ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hgm : Measurable g := hm.comp
    (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hg : Integrable g ((cm2 Cl).prod (Measure.count.prod Measure.count)) :=
    (sepL_preserving.integrable_comp hgm.aestronglyMeasurable).mp hK
  have hs : ∀ c : Fin m × Fin m, Integrable (fun q => g (q, c)) (cm2 Cl) := by
    have h1 := hg.prod_left_ae
    intro c
    have h2 := (ae_iff.mp h1)
    by_contra hc
    have h3 : (Measure.count.prod Measure.count : Measure (Fin m × Fin m)) {c} ≤ 0 := by
      rw [← h2]; exact measure_mono (Set.singleton_subset_iff.mpr hc)
    have h4 : ({c} : Set (Fin m × Fin m)) = {c.1} ×ˢ {c.2} := by ext x; simp [Prod.ext_iff]
    rw [h4, Measure.prod_prod, Measure.count_singleton, Measure.count_singleton] at h3
    simp at h3
  refine ⟨hs (α₀, α₀), ?_⟩
  have h1 : knr (nu2 Cl m) K = ∫ p, ‖g p‖ ∂(cm2 Cl).prod (Measure.count.prod Measure.count) :=
    integral_sepL (g := fun p => ‖g p‖) hgm.norm.aestronglyMeasurable
  rw [h1, integral_prod_symm _ hg.norm, integral_prod _ Integrable.of_finite]
  simp only [integral_count]
  have hn : ∀ c, 0 ≤ ∫ q, ‖g (q, c)‖ ∂cm2 Cl := fun c => integral_nonneg fun _ => norm_nonneg _
  calc knorm (cm Cl) (entry α₀ K) = ∫ q, ‖g (q, (α₀, α₀))‖ ∂cm2 Cl := rfl
    _ ≤ ∑ β, ∫ q, ‖g (q, (α₀, β))‖ ∂cm2 Cl :=
      Finset.single_le_sum (f := fun β => ∫ q, ‖g (q, (α₀, β))‖ ∂cm2 Cl) (fun β _ => hn (α₀, β))
        (Finset.mem_univ α₀)
    _ ≤ ∑ α, ∑ β, ∫ q, ‖g (q, (α, β))‖ ∂cm2 Cl :=
      Finset.single_le_sum (f := fun α => ∑ β, ∫ q, ‖g (q, (α, β))‖ ∂cm2 Cl)
        (fun α _ => Finset.sum_nonneg fun β _ => hn (α, β)) (Finset.mem_univ α₀)

/-- The kernel `δ_αα' K_{α₀ α₀}`. -/
def diagK (α₀ : Fin m) (K : Lab m → ℂ) : Lab m → ℂ := labK (entry α₀ K)

lemma knr_diagK_sub (α₀ : Fin m) {K K' : Lab m → ℂ} (hm : Measurable K) (hm' : Measurable K')
    (hK : Integrable K (nu2 Cl m)) (hK' : Integrable K' (nu2 Cl m)) :
    knr (nu2 Cl m) (diagK α₀ K' - diagK α₀ K) ≤ m * knr (nu2 Cl m) (K' - K) := by
  have h1 : diagK α₀ K' - diagK α₀ K = labK (entry α₀ (K' - K)) := by
    funext y
    simp only [diagK, labK, entry, Pi.sub_apply]
    split_ifs <;> simp
  rw [h1, knr_labK (knorm_entry_le α₀ (hm'.sub hm) (hK'.sub hK)).1]
  exact mul_le_mul_of_nonneg_left (knorm_entry_le α₀ (hm'.sub hm) (hK'.sub hK)).2
    (Nat.cast_nonneg m)

/-! ### The cone -/

variable {k : Kicks Cl}

/-- The system `A` with its operator `α₀` in the channel `β` and nothing in the other channels. -/
def Sys.chan (A : Sys k m) (α₀ β : Fin m) : Sys k m where
  N := A.N
  ft := A.ft
  de := A.de
  ne := A.ne
  H := A.H
  P := A.P
  V := A.V
  a γ := if γ = β then A.a α₀ else 0
  H_herm := A.H_herm
  P_herm := A.P_herm
  P_sq := A.P_sq
  PH := A.PH
  V_unit := A.V_unit
  PV := A.PV
  a_norm γ := by split_ifs; exacts [A.a_norm α₀, by simp]
  Pa γ := by split_ifs; exacts [A.Pa α₀, by simp]

lemma utr_zero_op {N : Type*} [Fintype N] [DecidableEq N] (C : Contour) (H : Matrix N N ℂ)
    {l : List (Ins N)} {x : Ins N} (hx : x ∈ l) (h0 : x.op = 0) : utr C H l = 0 := by
  have h : prodH C H (tsort l) = 0 := by
    rw [prodH]
    refine List.prod_eq_zero (List.mem_map.mpr ⟨x, mem_tsort.2 hx, ?_⟩)
    rw [h0]; simp [heis]
  rw [utr, h]; simp

lemma chan_K (A : Sys k m) (α₀ β : Fin m) (y : Lab m) : (A.chan α₀ β).K y =
    if y.1.2 = β ∧ y.2.2 = β then A.K ((y.1.1, α₀), (y.2.1, α₀)) else 0 := by
  have hE : (A.chan α₀ β).E = A.E := rfl
  have hcor : ∀ L : List (Ins A.N), (A.chan α₀ β).cor L = A.cor L := fun _ => rfl
  by_cases h : y.1.2 = β ∧ y.2.2 = β
  · rw [ite_eq_left h, Sys.K, Sys.K]
    have e : gblk (A.chan α₀ β).a (fun α => ((A.chan α₀ β).a α)ᴴ) y =
        gblk A.a (fun α => (A.a α)ᴴ) ((y.1.1, α₀), (y.2.1, α₀)) := by
      simp only [gblk, Sys.chan, h.1, h.2, ite_true]
    rw [e]
    rfl
  · rw [ite_eq_right h, Sys.K]
    have h0 : (A.chan α₀ β).cor (gblk (A.chan α₀ β).a (fun α => ((A.chan α₀ β).a α)ᴴ) y) = 0 := by
      rw [Sys.cor, ctr_eq_utr]
      rcases not_and_or.mp h with h1 | h1
      · rw [utr_zero_op _ _ (x := ⟨y.1.1, (A.chan α₀ β).a y.1.2, true⟩)
          (List.mem_append_right _ (by simp [gblk])) (ite_eq_right h1), mul_zero]
      · rw [utr_zero_op _ _ (x := ⟨y.2.1, ((A.chan α₀ β).a y.2.2)ᴴ, true⟩)
          (List.mem_append_right _ (by simp [gblk])) (by
            change (if y.2.2 = β then A.a α₀ else 0)ᴴ = 0
            rw [ite_eq_right h1, conjTranspose_zero]), mul_zero]
    rw [h0, zero_div, mul_zero]

lemma diagK_eq (A : Sys k m) (α₀ : Fin m) : diagK α₀ A.K = ∑ β, (A.chan α₀ β).K := by
  funext y
  rw [Finset.sum_apply]
  simp only [chan_K, diagK, labK, entry]
  by_cases h : y.1.2 = y.2.2
  · rw [ite_eq_left h, Finset.sum_eq_single y.1.2]
    · rw [ite_eq_left ⟨rfl, h.symm⟩]
    · intro β _ hβ
      exact ite_eq_right fun h' => hβ h'.1.symm
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro β _
    exact ite_eq_right fun h' => h (h'.1.trans h'.2.symm)

/-- **The cone is stable under `diagK`.** -/
lemma Cone.diag (α₀ : Fin m) {K : Lab m → ℂ} (h : Cone k m K) : Cone k m (diagK α₀ K) := by
  induction h with
  | zero =>
    have : diagK α₀ (0 : Lab m → ℂ) = 0 := by funext y; simp [diagK, labK, entry]
    rw [this]; exact Cone.zero
  | @add K _ A w hw ih =>
    have e : diagK α₀ (K + w • A.K) = diagK α₀ K + w • ∑ β, (A.chan α₀ β).K := by
      rw [← diagK_eq]
      funext y
      simp only [diagK, labK, entry, Pi.add_apply, Pi.smul_apply]
      split_ifs <;> simp
    rw [e]
    refine ih.sum (Cone.smul ?_ hw)
    have : ∀ s : Finset (Fin m), Cone k m (∑ β ∈ s, (A.chan α₀ β).K) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Cone.zero
      | insert β s hβ ih =>
        rw [Finset.sum_insert hβ]
        exact (Cone.single _).sum ih
    exact this _

/-! ### Kernels of driven baths -/

section DB
variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β}

lemma knr_tri {K K' K'' : Lab m → ℂ} (h : Integrable (K - K') (nu2 Cl m))
    (h' : Integrable (K' - K'') (nu2 Cl m)) :
    knr (nu2 Cl m) (K - K'') ≤ knr (nu2 Cl m) (K - K') + knr (nu2 Cl m) (K' - K'') := by
  have e : K - K'' = (K - K') + (K' - K'') := by abel
  rw [e]
  exact knr_add_le h h'

/-- **`DB` is closed in `L¹`.** -/
theorem DB.limit {K : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m))
    (h : ∀ e > 0, ∃ K', Integrable K' (nu2 (kel hT hβ) m) ∧ DB hT hβ K' ∧
      knr (nu2 (kel hT hβ) m) (K' - K) ≤ e) : DB hT hβ K := by
  intro δs hδs e he
  obtain ⟨K', hK', hd, hk⟩ := h (e / 2) (half_pos he)
  filter_upwards [hd δs hδs (e / 2) (half_pos he)] with J hJ
  obtain ⟨K'', hc, hk'⟩ := hJ
  exact ⟨K'', hc, (knr_tri (hc.integrable.sub hK') (hK'.sub hK)).trans (by linarith)⟩

lemma DB.smul {K : Lab m → ℂ} (h : DB hT hβ K) {r : ℝ} (hr : 0 ≤ r) : DB hT hβ (r • K) := by
  intro δs hδs e he
  filter_upwards [h δs hδs (e / (r + 1)) (div_pos he (by linarith))] with J hJ
  obtain ⟨K', hc, hk⟩ := hJ
  refine ⟨r • K', hc.smul hr, ?_⟩
  rw [← smul_sub, knr_smul hr]
  calc r * _ ≤ r * (e / (r + 1)) := mul_le_mul_of_nonneg_left hk hr
    _ ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

lemma DB.congr {K K' : Lab m → ℂ} (h : DB hT hβ K) (he : K =ᵐ[nu2 (kel hT hβ) m] K') :
    DB hT hβ K' := by
  intro δs hδs e he0
  filter_upwards [h δs hδs e he0] with J hJ
  obtain ⟨K'', hc, hk⟩ := hJ
  refine ⟨K'', hc, (integral_congr_ae ?_).trans_le hk⟩
  filter_upwards [he] with y hy
  simp [hy]

/-- **`DB` is stable under `diagK`.** -/
theorem DB.diag (α₀ : Fin m) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) (h : DB hT hβ K) : DB hT hβ (diagK α₀ K) := by
  intro δs hδs e he
  have hm' : (0 : ℝ) < m := by exact_mod_cast (Fin.pos α₀)
  filter_upwards [h δs hδs (e / m) (div_pos he hm')] with J hJ
  obtain ⟨K', hc, hk⟩ := hJ
  refine ⟨diagK α₀ K', hc.diag α₀, (knr_diagK_sub α₀ hm hc.measurable hK hc.integrable).trans ?_⟩
  calc (m : ℝ) * _ ≤ m * (e / m) := mul_le_mul_of_nonneg_left hk hm'.le
    _ = e := by field_simp

/-- A kernel in the cone of all kicks is a kernel of a driven bath. -/
lemma DB.of_cone {K : Lab m → ℂ} (h : ∀ k : Kicks (kel hT hβ), Cone k m K) : DB hT hβ K := by
  intro δs hδs e he
  refine Eventually.of_forall fun J => ⟨K, h _, ?_⟩
  rw [sub_self]
  simpa [knr] using he.le

end DB

end

end ImpurityComplexity.Hyb
