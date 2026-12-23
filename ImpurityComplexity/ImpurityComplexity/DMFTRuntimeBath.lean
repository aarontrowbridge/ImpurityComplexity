import ImpurityComplexity.DMFTMultiModel

/-!
# Integrating out one bath for each channel

`bath_integration` integrates out a bath that couples to one operator. Here `m` channels `d_α` each
couple to a bath of their own with the same levels and amplitudes. `channels_integration`: the
contour-ordered trace of the coupled system is the functional `phyb` of the uncoupled system for the
kernel `δ_αα' K_b`. The baths are integrated out one after the other, with the shift identity of
`phyb`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

open private integrable_bathK from ImpurityComplexity.BathIntegration

variable {m : ℕ}

/-! ### Labels of one channel -/

/-- The label with the channel `j` at both points. -/
def embC (j : Fin m) (q : ℝ × ℝ) : Lab m := ((q.1, j), (q.2, j))

/-- The kernel `κ` in the channel `j` and nothing in the others. -/
def oneC (j : Fin m) (κ : ℝ × ℝ → ℂ) (y : Lab m) : ℂ :=
  if y.1.2 = j ∧ y.2.2 = j then κ (y.1.1, y.2.1) else 0

lemma measurable_embC (j : Fin m) : Measurable (embC j) :=
  (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)

lemma map_embC (Cl : Closed) (j : Fin m) : (cm2 Cl).map (embC j) =
    (nu2 Cl m).restrict {y | y.1.2 = j ∧ y.2.2 = j} := by
  have h1 : (cm Cl).map (fun x => (x, j)) = (nu1 Cl m).restrict {x | x.2 = j} := by
    have hs : {x : ℝ × Fin m | x.2 = j} = Set.univ ×ˢ {j} := by ext x; simp
    rw [hs, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
      Measure.count_singleton, one_smul, Measure.prod_dirac]
  have h2 : {y : Lab m | y.1.2 = j ∧ y.2.2 = j} =
      {x : ℝ × Fin m | x.2 = j} ×ˢ {x : ℝ × Fin m | x.2 = j} := by ext y; simp
  have hm : Measurable fun x : ℝ => (x, j) := measurable_id.prodMk measurable_const
  rw [h2, ← Measure.prod_restrict, ← h1, Measure.map_prod_map _ _ hm hm]
  rfl

/-- The labels of the channel `j`. -/
def chS (j : Fin m) : Set (Lab m) := {y | y.1.2 = j ∧ y.2.2 = j}

lemma measurableSet_chS (j : Fin m) : MeasurableSet (chS j) :=
  (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)

/-- `a` labels of the channel `j`. -/
def embA (j : Fin m) (a : ℕ) (p : Fin a → ℝ × ℝ) : Fin a → Lab m := fun i => embC j (p i)

lemma measurableEmbedding_embA (j : Fin m) (a : ℕ) : MeasurableEmbedding (embA j a) := by
  have hE : Measurable (embA j a) := measurable_pi_iff.mpr fun i =>
    (measurable_embC j).comp (measurable_pi_apply i)
  have hg : Measurable fun (u : Fin a → Lab m) (i : Fin a) => ((u i).1.1, (u i).2.1) :=
    measurable_pi_iff.mpr fun i => measurable_times.comp (measurable_pi_apply i)
  refine MeasurableEmbedding.of_measurable_inverse hE ?_ hg fun p => rfl
  have hr : Set.range (embA j a) = Set.univ.pi fun _ => chS j := by
    ext u
    constructor
    · rintro ⟨p, rfl⟩ i _
      exact ⟨rfl, rfl⟩
    · intro hu
      refine ⟨fun i => ((u i).1.1, (u i).2.1), funext fun i => ?_⟩
      obtain ⟨h1, h2⟩ := hu i (Set.mem_univ i)
      exact Prod.ext (Prod.ext rfl h1.symm) (Prod.ext rfl h2.symm)
  rw [hr]
  exact MeasurableSet.univ_pi fun _ => measurableSet_chS j

lemma map_embA (Cl : Closed) (j : Fin m) (a : ℕ) : (pm (cm Cl) a).map (embA j a) =
    (pnu (nu2 Cl m) a).restrict (Set.univ.pi fun _ => chS j) := by
  rw [Measure.restrict_pi_pi]
  have h := map_embC Cl j
  change _ = Measure.pi fun _ => (nu2 Cl m).restrict {y | y.1.2 = j ∧ y.2.2 = j}
  rw [← h]
  exact Measure.pi_map_pi fun i => (measurable_embC j).aemeasurable

/-- Integration over the labels of one channel. -/
lemma integral_oneC (Cl : Closed) (j : Fin m) (κ : ℝ × ℝ → ℂ) (a : ℕ)
    (F : (Fin a → Lab m) → ℂ) :
    ∫ u, (∏ i, oneC j κ (u i)) * F u ∂pnu (nu2 Cl m) a =
      ∫ p, (∏ i, κ (p i)) * F (embA j a p) ∂pm (cm Cl) a := by
  have h1 : ∫ u, (∏ i, oneC j κ (u i)) * F u ∂pnu (nu2 Cl m) a =
      ∫ u in Set.univ.pi fun _ => chS j, (∏ i, oneC j κ (u i)) * F u ∂pnu (nu2 Cl m) a := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at hu
    obtain ⟨i, hi⟩ := hu
    have h0 : oneC j κ (u i) = 0 := ite_eq_right hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  rw [h1, ← map_embA, (measurableEmbedding_embA j a).integral_map]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [embA, embC, oneC]

/-! ### The coupled system -/

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- **A system with a bath for each channel**: `HS` commutes with the modes `c α p`, the coupling
    operators `d α` anticommute with them. -/
structure ChanBath (HS : Matrix n n ℂ) (d : Fin m → Matrix n n ℂ)
    (c : Fin m → Fin k → Matrix n n ℂ) : Prop where
  car : ∀ α p β q, c α p * (c β q)ᴴ + (c β q)ᴴ * c α p = if α = β ∧ p = q then 1 else 0
  cc : ∀ α p β q, c α p * c β q + c β q * c α p = 0
  dc : ∀ α β p, d α * c β p = -(c β p * d α)
  dcH : ∀ α β p, d α * (c β p)ᴴ = -((c β p)ᴴ * d α)
  hs : ∀ α p, HS * c α p = c α p * HS
  herm : HS.IsHermitian
  dn : ∀ α, ‖d α‖ ≤ 1
  dd : ∀ α, d α * d α = 0

/-- The Hamiltonian in which the channels `S` are coupled to their baths. -/
def chH (HS : Matrix n n ℂ) (d : Fin m → Matrix n n ℂ) (c : Fin m → Fin k → Matrix n n ℂ)
    (ε : Fin k → ℝ) (v : Fin k → ℂ) (S : Finset (Fin m)) : Matrix n n ℂ :=
  HS + ∑ α, ∑ p, (ε p : ℂ) • ((c α p)ᴴ * c α p) + ∑ α ∈ S, hybB (d α) (c α) v

/-- The kernel of the baths of the channels `S`. -/
def chK (Cl : Closed) (ε : Fin k → ℝ) (v : Fin k → ℂ) (S : Finset (Fin m)) : Lab m → ℂ :=
  ∑ α ∈ S, oneC α (bathK Cl ε v)

namespace ChanBath

variable {HS : Matrix n n ℂ} {d : Fin m → Matrix n n ℂ} {c : Fin m → Fin k → Matrix n n ℂ}
  (h : ChanBath HS d c) (ε : Fin k → ℝ) (v : Fin k → ℂ)
include h

lemma cHcH (α : Fin m) (p : Fin k) (β : Fin m) (q : Fin k) :
    (c α p)ᴴ * (c β q)ᴴ = -((c β q)ᴴ * (c α p)ᴴ) := by
  have h1 := h.cc β q α p
  have h2 := congrArg conjTranspose h1
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2

lemma dHc (α β : Fin m) (p : Fin k) : (d α)ᴴ * c β p = -(c β p * (d α)ᴴ) := by
  have h2 := congrArg conjTranspose (h.dcH α β p)
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h2
  rw [h2, neg_neg]

/-- The rest of the Hamiltonian, seen from the channel `j`. -/
lemma rest_isBath {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S) :
    IsBathOf (HS + ∑ α ∈ Finset.univ.erase j, ∑ p, (ε p : ℂ) • ((c α p)ᴴ * c α p) +
      ∑ α ∈ S, hybB (d α) (c α) v) (d j) (c j) := by
  have hne : ∀ α, α ≠ j → ∀ p q, c α p * (c j q)ᴴ = -((c j q)ᴴ * c α p) := fun α hα p q => by
    have h1 := h.car α p j q
    rw [ite_eq_right fun h' => hα h'.1] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hne' : ∀ α, α ≠ j → ∀ p q, (c α p)ᴴ * c j q = -(c j q * (c α p)ᴴ) := fun α hα p q => by
    have h1 := h.car j q α p
    rw [ite_eq_right fun h' => hα h'.1.symm] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hcc : ∀ α p q, c α p * c j q = -(c j q * c α p) := fun α p q =>
    eq_neg_of_add_eq_zero_left (h.cc α p j q)
  have two : ∀ {X Y Z : Matrix n n ℂ}, X * Z = -(Z * X) → Y * Z = -(Z * Y) →
      X * Y * Z = Z * (X * Y) := fun {X Y Z} h1 h2 => by
    rw [Matrix.mul_assoc, h2, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  refine ⟨fun p q => ?_, fun p q => h.cc j p j q, fun p => h.dc j j p, fun p => h.dcH j j p,
    fun q => ?_, ?_⟩
  · have := h.car j p j q
    simpa using this
  · rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.hs]
    congr 1
    · congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαj := Finset.ne_of_mem_erase hα
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, two (hne' α hαj p q) (hcc α p q)]
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαj : α ≠ j := fun h' => hj (h' ▸ hα)
      rw [hybB, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, two (h.dHc α j q) (hcc α p q), two (hne' α hαj p q) (h.dc α j q)]
  · have h1 : (∑ α ∈ Finset.univ.erase j, ∑ p, (ε p : ℂ) • ((c α p)ᴴ * c α p))ᴴ =
        ∑ α ∈ Finset.univ.erase j, ∑ p, (ε p : ℂ) • ((c α p)ᴴ * c α p) := by
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal]
    have h2 : (∑ α ∈ S, hybB (d α) (c α) v)ᴴ = ∑ α ∈ S, hybB (d α) (c α) v := by
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun α _ => (hybB_herm (d α) (c α) v).eq
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_add, h.herm.eq, h1, h2]

omit h in
lemma chH_split (S : Finset (Fin m)) (j : Fin m) :
    bathH (HS + ∑ α ∈ Finset.univ.erase j, ∑ p, (ε p : ℂ) • ((c α p)ᴴ * c α p) +
      ∑ α ∈ S, hybB (d α) (c α) v) (c j) ε = chH HS d c ε v S := by
  rw [bathH, chH, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  abel

omit h in
lemma chH_insert {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S) :
    chH HS d c ε v (insert j S) = chH HS d c ε v S + hybB (d j) (c j) v := by
  rw [chH, chH, Finset.sum_insert hj]; abel

/-- Insertions that are compatible with the baths. -/
structure _root_.ImpurityComplexity.Hyb.ChanIns (Cl : Closed)
    (c : Fin m → Fin k → Matrix n n ℂ) (Y : List (Ins n)) : Prop where
  norm : ∀ x ∈ Y, ‖x.op‖ ≤ 1
  mem : ∀ x ∈ Y, x.t ∈ Set.Icc Cl.a Cl.b
  even : Even (nodd Y)
  gr : ∀ y ∈ Y, ∀ β p, c β p * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * c β p) ∧
    (c β p)ᴴ * y.op = (if y.odd then -1 else 1 : ℂ) • (y.op * (c β p)ᴴ)

lemma blk_ins {Cl : Closed} {Y : List (Ins n)} (hY : ChanIns Cl c Y) {a : ℕ} {u : Fin a → Lab m}
    (hu : ∀ i, (u i).1.1 ∈ Set.Icc Cl.a Cl.b ∧ (u i).2.1 ∈ Set.Icc Cl.a Cl.b) :
    ChanIns Cl c (Y ++ bl (gblk (fun α => (d α)ᴴ) d) u) := by
  have hmem : ∀ x ∈ bl (gblk (fun α => (d α)ᴴ) d) u, (∃ i α, x = ⟨(u i).1.1, (d α)ᴴ, true⟩) ∨
      ∃ i α, x = ⟨(u i).2.1, d α, true⟩ := by
    intro x hx
    simp only [bl, gblk, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    obtain ⟨y, ⟨i, rfl⟩, rfl | rfl⟩ := hx
    · exact Or.inl ⟨i, _, rfl⟩
    · exact Or.inr ⟨i, _, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, fun x hx β p => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hY.norm x hx
    · rcases hmem x hx with ⟨i, α, rfl⟩ | ⟨i, α, rfl⟩
      · dsimp only; rw [Matrix.l2_opNorm_conjTranspose]; exact h.dn α
      · exact h.dn α
  · rcases List.mem_append.mp hx with hx | hx
    · exact hY.mem x hx
    · rcases hmem x hx with ⟨i, α, rfl⟩ | ⟨i, α, rfl⟩
      · exact (hu i).1
      · exact (hu i).2
  · rw [nodd, List.countP_append]
    refine hY.even.add ?_
    have : ∀ l : List (Lab m), Even ((l.flatMap (gblk (fun α => (d α)ᴴ) d)).countP
        fun y => y.odd) := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [List.flatMap_cons, List.countP_append]
        exact Even.add (by simp [gblk]) ih
    exact this _
  · rcases List.mem_append.mp hx with hx | hx
    · exact hY.gr x hx β p
    · rcases hmem x hx with ⟨i, α, rfl⟩ | ⟨i, α, rfl⟩
      · simp only [ite_true, neg_one_smul]
        refine ⟨by rw [h.dHc, neg_neg], ?_⟩
        have h2 := congrArg conjTranspose (h.dc α β p)
        rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul] at h2
        exact h2
      · simp only [ite_true, neg_one_smul]
        exact ⟨by rw [h.dc, neg_neg], by rw [h.dcH, neg_neg]⟩

/-- The uncoupled system satisfies the hypotheses of `phyb`. -/
lemma base (Cl : Closed) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    Base (ctr Cl.toContour H) (gblk (fun α => (d α)ᴴ) d) (nu2 Cl m)
      (heat H Cl.β).trace.re where
  bound L hL := norm_ctr_le Cl.toContour hH L hL
  norm y x hx := by
    simp only [gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · dsimp only; rw [Matrix.l2_opNorm_conjTranspose]; exact h.dn _
    · exact h.dn _
  perm {L L'} hp X hX := by
    clear hX
    have hs' : ∀ α, (d α)ᴴ * (d α)ᴴ = 0 := fun α => by
      rw [← conjTranspose_mul, h.dd, conjTranspose_zero]
    induction hp generalizing X with
    | nil => rfl
    | cons q _ ih => simpa [List.flatMap_cons, gblk] using ih (X ++ gblk (fun α => (d α)ᴴ) d q)
    | swap q q' l =>
      simpa [List.flatMap_cons, gblk] using
        ctr_swap_blocks Cl.toContour H X (l.flatMap (gblk (fun α => (d α)ᴴ) d))
          (x₁ := ⟨q'.1.1, (d q'.1.2)ᴴ, true⟩)
          (x₂ := ⟨q'.2.1, d q'.2.2, true⟩) (y₁ := ⟨q.1.1, (d q.1.2)ᴴ, true⟩)
          (y₂ := ⟨q.2.1, d q.2.2, true⟩) ⟨rfl, rfl, rfl, rfl⟩ ⟨hs' _, h.dd _⟩
    | trans _ _ ih₁ ih₂ => exact (ih₁ X).trans (ih₂ X)
  meas X r _ := (measurable_gblk Cl.toContour H X (fun α => (d α)ᴴ) d r).aestronglyMeasurable

end ChanBath

/-- The indicator of the channel `j` at both points. -/
def indC (j : Fin m) (c : Fin m × Fin m) : ℂ := if c.1 = j ∧ c.2 = j then 1 else 0

lemma oneC_eq (j : Fin m) (κ : ℝ × ℝ → ℂ) :
    oneC j κ = fun y => κ (sepL y).1 * indC j (sepL y).2 := by
  funext y
  by_cases h : y.1.2 = j ∧ y.2.2 = j <;> simp [oneC, indC, sepL, h]

lemma integrable_oneC (Cl : Closed) (j : Fin m) {κ : ℝ × ℝ → ℂ} (hκ : Integrable κ (cm2 Cl)) :
    Integrable (oneC j κ) (nu2 Cl m) := by
  have h1 : Integrable (fun p : (ℝ × ℝ) × (Fin m × Fin m) => κ p.1 * indC j p.2)
      ((cm2 Cl).prod (Measure.count.prod Measure.count)) := hκ.mul_prod Integrable.of_finite
  rw [oneC_eq]
  exact (sepL_preserving.integrable_comp h1.aestronglyMeasurable).mpr h1

lemma integrable_chK (Cl : Closed) (ε : Fin k → ℝ) (v : Fin k → ℂ) (S : Finset (Fin m)) :
    Integrable (chK Cl ε v S) (nu2 Cl m) :=
  integrable_finsetSum' _ fun α _ => integrable_oneC Cl α (integrable_bathK Cl ε v)

/-- **Integrating out the baths of all channels.** For every set `S` of coupled channels the
    contour-ordered trace of the coupled system equals the functional of the uncoupled system for
    the kernel `∑_{α ∈ S} δ_αα'α K_b`. -/
theorem channels_integration (Cl : Closed) {HS : Matrix n n ℂ} {d : Fin m → Matrix n n ℂ}
    {c : Fin m → Fin k → Matrix n n ℂ} (h : ChanBath HS d c) (ε : Fin k → ℝ) (v : Fin k → ℂ)
    (S : Finset (Fin m)) : ∀ Y : List (Ins n), ChanIns Cl c Y →
      ctr Cl.toContour (chH HS d c ε v S) Y =
        phyb (ctr Cl.toContour (chH HS d c ε v ∅)) (nu2 Cl m) (gblk (fun α => (d α)ᴴ) d)
          (chK Cl ε v S) Y := by
  induction S using Finset.induction_on with
  | empty =>
    intro Y _
    have : chK (m := m) Cl ε v ∅ = 0 := by simp [chK]
    rw [this, phyb_zero]
  | @insert j S hj ih =>
    intro Y hY
    have hB := h.rest_isBath ε v hj
    have hs := ChanBath.chH_split (HS := HS) (d := d) (c := c) ε v S j
    have hH0 : (chH HS d c ε v ∅).IsHermitian := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin m)) with h0 | ⟨i, -⟩
      · exact absurd (Finset.mem_univ j) (by rw [h0]; simp)
      · rw [← ChanBath.chH_split (HS := HS) (d := d) (c := c) ε v ∅ j]
        exact bathH_herm (h.rest_isBath ε v (Finset.notMem_empty j)) ε
    have hK := integrable_chK (m := m) Cl ε v S
    have hδ := integrable_oneC Cl j (integrable_bathK Cl ε v)
    have e1 : chK Cl ε v (insert j S) = chK Cl ε v S + oneC j (bathK Cl ε v) := by
      rw [chK, chK, Finset.sum_insert hj, add_comm]
    rw [ChanBath.chH_insert ε v hj, ← hs, bath_integration Cl _ (d j) (c j) ε v hB (h.dn j)
      (h.dd j) Y hY.norm hY.mem hY.even (fun y hy p => hY.gr y hy j p), hs, e1,
      phyb_add (h.base Cl hH0) hY.norm hK hδ, hyb]
    congr 1
    funext a
    rw [term]
    congr 1
    have e2 : ∫ u, (∏ i, oneC j (bathK Cl ε v) (u i)) *
          phyb (ctr Cl.toContour (chH HS d c ε v ∅)) (nu2 Cl m) (gblk (fun α => (d α)ᴴ) d)
            (chK Cl ε v S) (Y ++ bl (gblk (fun α => (d α)ᴴ) d) u) ∂pnu (nu2 Cl m) a =
        ∫ u, (∏ i, oneC j (bathK Cl ε v) (u i)) * ctr Cl.toContour (chH HS d c ε v S)
          (Y ++ bl (gblk (fun α => (d α)ᴴ) d) u) ∂pnu (nu2 Cl m) a := by
      refine integral_congr_ae ?_
      filter_upwards [ae_labels (Cl := Cl) (m := m) ∅ a] with u hu
      rw [ih _ (h.blk_ins hY fun i => ⟨(hu.1 i).2.2.2.1, (hu.1 i).2.2.2.2⟩)]
    rw [e2, integral_oneC]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have e3 : bl (gblk (fun α => (d α)ᴴ) d) (embA j a p) = pairs (d j) p := by
      rw [bl, pairs, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
      rfl
    simp only [e3]

/-- The kernel of all baths is `δ_αα' K_b`. -/
lemma chK_univ (Cl : Closed) (ε : Fin k → ℝ) (v : Fin k → ℂ) :
    chK (m := m) Cl ε v Finset.univ = labK (bathK Cl ε v) := by
  funext y
  rw [chK, Finset.sum_apply]
  simp only [oneC, labK]
  by_cases hy : y.1.2 = y.2.2
  · rw [ite_eq_left hy, Finset.sum_eq_single y.1.2]
    · rw [ite_eq_left ⟨rfl, hy.symm⟩]
    · intro b _ hb; exact ite_eq_right fun h => hb h.1.symm
    · simp
  · rw [ite_eq_right hy]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hy (h.1.trans h.2.symm)

end

end ImpurityComplexity.Hyb
