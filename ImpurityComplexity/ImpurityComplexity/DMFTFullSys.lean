import ImpurityComplexity.DMFTFullTaylor

/-!
# Finite fermionic systems with kicks on a contour

`Kicks` is a finite set of points of the contour at which every system may receive a unitary `V` or
its adjoint, such that the kicks cancel around the closed contour. They stand for a drive that is
constant in the interaction picture between the kicks. A `Sys k m` is a finite system with a
constant Hamiltonian, a fermion parity, kicks, and `m` odd operators `a_α`. `Sys.K` is its contour
Green's function `⟨T_C a_α(σ) a_α'†(σ')⟩` as a kernel on `(C × m)²`, weighted by `-ż(σ) ż(σ')`.
The correlators of a system satisfy the hypotheses of `phyb` (`Sys.base`), and pairs of insertions
stand at distinct points for almost all labels (`Sys.ae_dis`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Kronecker Matrix.Norms.L2Operator

open private trace_heat_pos_re from ImpurityComplexity.DMFTUnconditional

/-! ### Labels -/

/-- A pair of contour points with a channel at each. -/
abbrev Lab (m : ℕ) : Type := (ℝ × Fin m) × (ℝ × Fin m)

/-- Lebesgue measure in the parameters and counting measure in the channels. -/
abbrev nu1 (Cl : Closed) (m : ℕ) : Measure (ℝ × Fin m) := (cm Cl).prod Measure.count

/-- The measure on labels. -/
abbrev nu2 (Cl : Closed) (m : ℕ) : Measure (Lab m) := (nu1 Cl m).prod (nu1 Cl m)

variable {n : Type*} [Fintype n] [DecidableEq n] {Cl : Closed} {m : ℕ}

/-- The odd insertions `A_α(σ) D_α'(σ')` of a label. -/
def gblk (A D : Fin m → Matrix n n ℂ) (y : Lab m) : List (Ins n) :=
  [⟨y.1.1, A y.1.2, true⟩, ⟨y.2.1, D y.2.2, true⟩]

lemma measurable_times : Measurable fun y : Lab m => (y.1.1, y.2.1) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

lemma measurable_chans : Measurable fun y : Lab m => (y.1.2, y.2.2) :=
  (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)

lemma measurable_gblk_fixed (C : Contour) (H : Matrix n n ℂ) (Z : List (Ins n))
    (A D : Fin m → Matrix n n ℂ) (r : ℕ) (c : Fin r → Fin m × Fin m) :
    Measurable fun q : Fin r → ℝ × ℝ => ctr C H (Z ++
      (List.ofFn fun j => ((((q j).1, (c j).1), ((q j).2, (c j).2)) : Lab m)).flatMap
        (gblk A D)) := by
  have h := measurable_ctr (Ω := Fin r → ℝ × ℝ) C H
    (Z.map (fun x => (fun _ => x.t, x.op, x.odd)) ++ (List.finRange r).flatMap fun j =>
      [(fun q => (q j).1, A (c j).1, true), (fun q => (q j).2, D (c j).2, true)]) (by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, -, rfl⟩ | ⟨j, rfl | rfl⟩
      · exact measurable_const
      · exact measurable_fst.comp (measurable_pi_apply j)
      · exact measurable_snd.comp (measurable_pi_apply j))
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  congr 1
  simp only [List.map_append, List.map_map, List.ofFn_eq_map, List.flatMap_map,
    List.map_flatMap]
  congr 1
  conv_rhs => rw [← List.map_id Z]
  rfl

lemma measurable_split_labels (r : ℕ) : Measurable fun p : Fin r → Lab m =>
    ((fun j => ((p j).1.1, (p j).2.1)), (fun j => ((p j).1.2, (p j).2.2))) :=
  (measurable_pi_iff.mpr fun j => measurable_times.comp (measurable_pi_apply j)).prodMk
    (measurable_pi_iff.mpr fun j => measurable_chans.comp (measurable_pi_apply j))

lemma measurable_gblk (C : Contour) (H : Matrix n n ℂ) (Z : List (Ins n))
    (A D : Fin m → Matrix n n ℂ) (r : ℕ) :
    Measurable fun p : Fin r → Lab m => ctr C H (Z ++ bl (gblk A D) p) := by
  have hG := measurable_from_prod_countable_left
    (f := fun x : (Fin r → ℝ × ℝ) × (Fin r → Fin m × Fin m) => ctr C H (Z ++
      (List.ofFn fun j => ((((x.1 j).1, (x.2 j).1), ((x.1 j).2, (x.2 j).2)) : Lab m)).flatMap
        (gblk A D)))
    fun c => measurable_gblk_fixed C H Z A D r c
  have h := hG.comp (measurable_split_labels r)
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  rfl

lemma measurable_gblk1 (C : Contour) (H : Matrix n n ℂ) (Z : List (Ins n))
    (A D : Fin m → Matrix n n ℂ) :
    Measurable fun y : Lab m => ctr C H (Z ++ gblk A D y) := by
  have h1 : Measurable fun y : Lab m => fun _ : Fin 1 => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  refine (congrArg Measurable (funext fun y => ?_)).mp ((measurable_gblk C H Z A D 1).comp h1)
  simp [bl]

/-! ### Labels with distinct points -/

lemma ae_point (c : ℝ) : ∀ᵐ x ∂nu1 Cl m, x.1 ≠ c := by
  have h : ∀ᵐ s ∂cm Cl, s ≠ c := by
    rw [cm]
    exact ae_restrict_of_ae (by rw [ae_iff]; simp)
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma ae_label {F : Finset ℝ} : ∀ᵐ y ∂nu2 Cl m, y.1.1 ∉ F ∧ y.2.1 ∉ F ∧ y.1.1 ≠ y.2.1 ∧
    y.1.1 ∈ Set.Icc Cl.a Cl.b ∧ y.2.1 ∈ Set.Icc Cl.a Cl.b := by
  have h1 : ∀ᵐ x ∂nu1 Cl m, x.1 ∉ F := by
    have : ∀ᵐ x ∂nu1 Cl m, ∀ c : F, x.1 ≠ (c : ℝ) := ae_all_iff.mpr fun c => ae_point (c : ℝ)
    exact this.mono fun x hx hF => hx ⟨x.1, hF⟩ rfl
  have h2 : ∀ᵐ x ∂nu1 Cl m, x.1 ∈ Set.Icc Cl.a Cl.b := by
    have h : ∀ᵐ s ∂cm Cl, s ∈ Set.Icc Cl.a Cl.b := by
      rw [cm]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => Set.Ioc_subset_Icc_self hs
    exact Measure.quasiMeasurePreserving_fst.ae h
  have h3 : ∀ᵐ y ∂nu2 Cl m, y.1.1 ≠ y.2.1 := by
    have hm : MeasurableSet {y : Lab m | y.1.1 = y.2.1} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    rw [ae_iff]
    have hs : {y : Lab m | ¬y.1.1 ≠ y.2.1} = {y : Lab m | y.1.1 = y.2.1} := by ext; simp
    rw [hs, Measure.prod_apply hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    have := ae_point (Cl := Cl) (m := m) x.1
    rw [ae_iff] at this
    simp only [Pi.zero_apply]
    convert this using 2
    ext y; simp [eq_comm]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1,
    h3, Measure.quasiMeasurePreserving_fst.ae h2, Measure.quasiMeasurePreserving_snd.ae h2]
    with y a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5⟩

/-- The times of a label. -/
def tms (y : Lab m) : Finset ℝ := {y.1.1, y.2.1}

/-- For almost all labels all points are distinct, in the contour, and none lies in a given finite
    set. -/
lemma ae_labels (F : Finset ℝ) (r : ℕ) : ∀ᵐ p ∂pnu (nu2 Cl m) r,
    (∀ j, (p j).1.1 ∉ F ∧ (p j).2.1 ∉ F ∧ (p j).1.1 ≠ (p j).2.1 ∧
      (p j).1.1 ∈ Set.Icc Cl.a Cl.b ∧ (p j).2.1 ∈ Set.Icc Cl.a Cl.b) ∧
    ∀ i j, i ≠ j → Disjoint (tms (p i)) (tms (p j)) := by
  have h1 : ∀ᵐ p ∂pnu (nu2 Cl m) r, ∀ j, (p j).1.1 ∉ F ∧ (p j).2.1 ∉ F ∧ (p j).1.1 ≠ (p j).2.1 ∧
      (p j).1.1 ∈ Set.Icc Cl.a Cl.b ∧ (p j).2.1 ∈ Set.Icc Cl.a Cl.b := ae_all_iff.mpr fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => nu2 Cl m) j).ae ae_label
  have h2 : ∀ᵐ p ∂pnu (nu2 Cl m) r, ∀ q : {q : Fin r × Fin r // q.1 ≠ q.2},
      Disjoint (tms (p q.1.1)) (tms (p q.1.2)) := by
    refine ae_all_iff.mpr fun ⟨⟨i, j⟩, hij⟩ => ?_
    simp only at hij ⊢
    cases r with
    | zero => exact Fin.elim0 i
    | succ k =>
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => nu2 Cl m) j
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
      have hne : ∀ f g : Lab m → ℝ, Measurable f → Measurable g →
          (∀ c, ∀ᵐ y ∂nu2 Cl m, g y ≠ c) →
          ∀ᵐ p ∂pnu (nu2 Cl m) (k + 1), f (p (j.succAbove i')) ≠ g (p j) := by
        intro f g hf hg h0
        have hm : MeasurableSet {x : Lab m × (Fin k → Lab m) | g x.1 = f (x.2 i')} :=
          measurableSet_eq_fun (hg.comp measurable_fst)
            (hf.comp ((measurable_pi_apply i').comp measurable_snd))
        have hz : ((nu2 Cl m).prod (pnu (nu2 Cl m) k)) {x | g x.1 = f (x.2 i')} = 0 := by
          rw [Measure.prod_apply_symm hm]
          refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun p => ?_)
          have := h0 (f (p i'))
          rw [ae_iff] at this
          simpa using this
        have hae : ∀ᵐ x ∂(nu2 Cl m).prod (pnu (nu2 Cl m) k), f (x.2 i') ≠ g x.1 := by
          rw [ae_iff]
          simpa [eq_comm] using hz
        exact hmp.quasiMeasurePreserving.ae hae
      have hf1 : Measurable fun y : Lab m => y.1.1 := measurable_fst.comp measurable_fst
      have hf2 : Measurable fun y : Lab m => y.2.1 := measurable_fst.comp measurable_snd
      have c1 : ∀ c, ∀ᵐ y ∂nu2 Cl m, y.1.1 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_fst.ae (ae_point c)
      have c2 : ∀ c, ∀ᵐ y ∂nu2 Cl m, y.2.1 ≠ c := fun c =>
        Measure.quasiMeasurePreserving_snd.ae (ae_point c)
      filter_upwards [hne _ _ hf1 hf1 c1, hne _ _ hf1 hf2 c2, hne _ _ hf2 hf1 c1,
        hne _ _ hf2 hf2 c2] with p a1 a2 a3 a4
      simp only [tms, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨a1, a2⟩, a3, a4⟩
  filter_upwards [h1, h2] with p a1 a2
  exact ⟨a1, fun i j hij => a2 ⟨(i, j), hij⟩⟩

/-- Adding the insertions of almost all labels keeps the points distinct. -/
lemma ae_dis {Z : List (Ins n)} (hZ : Dis Z) (A D : Fin m → Matrix n n ℂ) (r : ℕ) :
    ∀ᵐ p ∂pnu (nu2 Cl m) r, Dis (Z ++ bl (gblk A D) p) ∧
      ∀ x ∈ bl (gblk A D) p, x.t ∈ Set.Icc Cl.a Cl.b := by
  filter_upwards [ae_labels (Cl := Cl) (Z.map Ins.t).toFinset r] with p ⟨h1, h2⟩
  have hmem : ∀ x ∈ bl (gblk A D) p, ∃ j, x.t ∈ tms (p j) := by
    intro x hx
    simp only [bl, gblk, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    obtain ⟨y, ⟨j, rfl⟩, rfl | rfl⟩ := hx
    · exact ⟨j, by simp [tms]⟩
    · exact ⟨j, by simp [tms]⟩
  have hF : ∀ j, ∀ t ∈ tms (p j), t ∉ (Z.map Ins.t).toFinset ∧ t ∈ Set.Icc Cl.a Cl.b := by
    intro j t ht
    simp only [tms, Finset.mem_insert, Finset.mem_singleton] at ht
    obtain ⟨a1, a2, -, a4, a5⟩ := h1 j
    rcases ht with rfl | rfl
    · exact ⟨a1, a4⟩
    · exact ⟨a2, a5⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Dis, List.pairwise_append]
    refine ⟨hZ, ?_, fun x hx y hy he => ?_⟩
    · have hfin : ∀ l : List (Fin r), l.Nodup →
          (l.flatMap fun j => gblk A D (p j)).Pairwise fun x y => x.t ≠ y.t := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons i l ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨?_, ih hnd.2, fun x hx y hy he => ?_⟩
          · simpa [gblk] using (h1 i).2.2.1
          · obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
            have hij : i ≠ j := fun h => hnd.1 (h ▸ hj)
            have hx' : x.t ∈ tms (p i) := by
              simp only [gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> simp [tms]
            have hy' : y.t ∈ tms (p j) := by
              simp only [gblk, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> simp [tms]
            exact Finset.disjoint_left.mp (h2 i j hij) hx' (he ▸ hy')
      have heq : bl (gblk A D) p = (List.finRange r).flatMap fun j => gblk A D (p j) := by
        simp [bl, List.ofFn_eq_map, List.flatMap_map]
      rw [heq]
      exact hfin _ (List.nodup_finRange r)
    · obtain ⟨j, hj⟩ := hmem y hy
      refine (hF j _ hj).1 ?_
      rw [← he, List.mem_toFinset]
      exact List.mem_map_of_mem hx
  · obtain ⟨j, hj⟩ := hmem x hx
    exact (hF j _ hj).2

/-! ### Kicks -/

/-- The insertions of kicks: at the point `τ j` the unitary `V (idx j)` or its adjoint. -/
def kickList {J r : ℕ} (τ : Fin J → ℝ) (idx : Fin J → Fin r) (adj : Fin J → Bool)
    {N : Type*} [Fintype N] [DecidableEq N] (V : Fin r → Matrix N N ℂ) : List (Ins N) :=
  List.ofFn fun j => ⟨τ j, if adj j then (V (idx j))ᴴ else V (idx j), false⟩

/-- **Kicks on a closed contour.** Each unitary is applied and undone along the contour so that
    without other insertions the kicks have no effect, for every system. -/
structure Kicks (Cl : Closed) where
  J : ℕ
  r : ℕ
  τ : Fin J → ℝ
  idx : Fin J → Fin r
  adj : Fin J → Bool
  mem : ∀ j, τ j ∈ Set.Icc Cl.a Cl.b
  inj : Function.Injective τ
  neutral : ∀ (N : Type) [Fintype N] [DecidableEq N] (H : Matrix N N ℂ)
    (V : Fin r → Matrix N N ℂ), H.IsHermitian → (∀ i, (V i)ᴴ * V i = 1) →
      ctr Cl.toContour H (kickList τ idx adj V) = (heat H Cl.β).trace

/-- No kicks. -/
def Kicks.none (Cl : Closed) : Kicks Cl where
  J := 0
  r := 0
  τ := Fin.elim0
  idx := Fin.elim0
  adj := Fin.elim0
  mem j := Fin.elim0 j
  inj j := Fin.elim0 j
  neutral _ _ _ H V _ _ := by simp [kickList, ctr_nil]

/-! ### Systems -/

/-- **A finite fermionic system on a contour with kicks**: a constant Hamiltonian, the parity `P`,
    the unitaries of the kicks, and `m` odd contractions `a_α`. -/
structure Sys (k : Kicks Cl) (m : ℕ) where
  N : Type
  ft : Fintype N
  de : DecidableEq N
  ne : Nonempty N
  H : Matrix N N ℂ
  P : Matrix N N ℂ
  V : Fin k.r → Matrix N N ℂ
  a : Fin m → Matrix N N ℂ
  H_herm : H.IsHermitian
  P_herm : P.IsHermitian
  P_sq : P * P = 1
  PH : P * H = H * P
  V_unit : ∀ i, (V i)ᴴ * V i = 1
  PV : ∀ i, P * V i = V i * P
  a_norm : ∀ α, ‖a α‖ ≤ 1
  Pa : ∀ α, P * a α = -(a α * P)

namespace Sys

attribute [instance] Sys.ft Sys.de Sys.ne

variable {k : Kicks Cl} (S : Sys k m)

/-- The kicks of the system. -/
def E : List (Ins S.N) := kickList k.τ k.idx k.adj S.V

/-- The partition function. -/
def Z : ℝ := (heat S.H Cl.β).trace.re

lemma norm_of_unit {N : Type*} [Fintype N] [DecidableEq N] {U : Matrix N N ℂ} (h : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖(1 : Matrix N N ℂ)‖ := by
    rw [← h, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  have h2 := norm_one_matrix_le (n := N)
  nlinarith [norm_nonneg U]

lemma E_ok : ∀ x ∈ S.E, ‖x.op‖ ≤ 1 ∧ x.t ∈ Set.Icc Cl.a Cl.b := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  refine ⟨?_, k.mem j⟩
  dsimp only
  split_ifs
  · rw [Matrix.l2_opNorm_conjTranspose]; exact norm_of_unit (S.V_unit _)
  · exact norm_of_unit (S.V_unit _)

lemma E_dis : Dis S.E := by
  rw [E, kickList, Dis, List.pairwise_ofFn]
  intro i j hij h
  exact hij.ne (k.inj h)

lemma PVH (i : Fin k.r) : S.P * (S.V i)ᴴ = (S.V i)ᴴ * S.P := by
  have h := congrArg conjTranspose (S.PV i)
  rw [conjTranspose_mul, conjTranspose_mul, S.P_herm.eq] at h
  exact h.symm

lemma PaH (α : Fin m) : S.P * (S.a α)ᴴ = -((S.a α)ᴴ * S.P) := by
  have h := congrArg conjTranspose (S.Pa α)
  rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, S.P_herm.eq] at h
  rw [h, neg_neg]

lemma E_graded : ∀ x ∈ S.E, Graded S.P x := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  simp only [Graded, Bool.false_eq_true, ite_false, one_smul]
  split_ifs
  · exact S.PVH _
  · exact S.PV _

lemma E_even : ∀ x ∈ S.E, x.odd = false := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  rfl

lemma trace_heat : (heat S.H Cl.β).trace = S.Z := by
  exact Complex.ext rfl (trace_heat_pos_re S.H_herm Cl.β).2

lemma Z_pos : 0 < S.Z := (trace_heat_pos_re S.H_herm Cl.β).1

/-- Without other insertions the trace is the partition function. -/
lemma ctr_E : ctr Cl.toContour S.H S.E = S.Z := by
  rw [E, k.neutral S.N S.H S.V S.H_herm S.V_unit, S.trace_heat]

lemma norm_ctr {L : List (Ins S.N)} (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1) :
    ‖ctr Cl.toContour S.H L‖ ≤ S.Z := norm_ctr_le Cl.toContour S.H_herm L hL

/-- The correlators of the system with its kicks. -/
def cor (L : List (Ins S.N)) : ℂ := ctr Cl.toContour S.H (S.E ++ L)

/-- The insertions `a_α†(σ) a_α'(σ')`. -/
def blk (y : Lab m) : List (Ins S.N) := gblk (fun α => (S.a α)ᴴ) S.a y

lemma blk_norm (y : Lab m) : ∀ x ∈ S.blk y, ‖x.op‖ ≤ 1 := by
  intro x hx
  simp only [blk, gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [Matrix.l2_opNorm_conjTranspose]; exact S.a_norm _
  · exact S.a_norm _

/-- **The Green's function of a system** as a kernel on labels,
    `-ż(σ) ż(σ') ⟨T_C a_α(σ) a_α'†(σ')⟩`. -/
def K (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) * (S.cor (gblk S.a (fun α => (S.a α)ᴴ) y) / S.Z)

lemma measurable_K : Measurable S.K := by
  have h1 : Measurable fun y : Lab m => Cl.dz y.1.1 :=
    Cl.dz_meas.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun y : Lab m => Cl.dz y.2.1 :=
    Cl.dz_meas.comp (measurable_fst.comp measurable_snd)
  exact (h1.mul h2).neg.mul ((measurable_gblk1 _ _ _ _ _).div_const _)

lemma norm_K_le (y : Lab m) : ‖S.K y‖ ≤ Cl.M * Cl.M := by
  have hn : ‖S.cor (gblk S.a (fun α => (S.a α)ᴴ) y) / S.Z‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg S.Z_pos.le, div_le_one S.Z_pos]
    refine S.norm_ctr fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact (S.E_ok x hx).1
    · simp only [gblk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact S.a_norm _
      · rw [Matrix.l2_opNorm_conjTranspose]; exact S.a_norm _
  rw [K, norm_mul, norm_neg, norm_mul]
  calc _ ≤ (Cl.M * Cl.M) * 1 := mul_le_mul (mul_le_mul (Cl.dz_le _) (Cl.dz_le _) (norm_nonneg _)
        (M_nonneg Cl)) hn (norm_nonneg _) (mul_nonneg (M_nonneg Cl) (M_nonneg Cl))
    _ = _ := mul_one _

lemma integrable_K : Integrable S.K (nu2 Cl m) :=
  Integrable.mono' (integrable_const (Cl.M * Cl.M)) S.measurable_K.aestronglyMeasurable
    (Filter.Eventually.of_forall S.norm_K_le)

/-- For nilpotent `a_α` the correlators do not depend on the order of the labels, and the
    functional `phyb` is defined. -/
lemma base (hs : ∀ α, S.a α * S.a α = 0) : Base S.cor S.blk (nu2 Cl m) S.Z where
  bound L hL := S.norm_ctr fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (S.E_ok x hx).1
    · exact hL x hx
  norm := S.blk_norm
  perm {L L'} h X _ := by
    simp only [cor, ← List.append_assoc]
    generalize S.E ++ X = X'
    induction h generalizing X' with
    | nil => rfl
    | cons q _ ih =>
      simpa [List.flatMap_cons, blk, gblk] using ih (X' ++ S.blk q)
    | swap q q' l =>
      have hs' : ∀ α, (S.a α)ᴴ * (S.a α)ᴴ = 0 := fun α => by
        rw [← conjTranspose_mul, hs, conjTranspose_zero]
      simpa [List.flatMap_cons, blk, gblk] using
        ctr_swap_blocks Cl.toContour S.H X' (l.flatMap S.blk) (x₁ := ⟨q'.1.1, (S.a q'.1.2)ᴴ, true⟩)
          (x₂ := ⟨q'.2.1, S.a q'.2.2, true⟩) (y₁ := ⟨q.1.1, (S.a q.1.2)ᴴ, true⟩)
          (y₂ := ⟨q.2.1, S.a q.2.2, true⟩) ⟨rfl, rfl, rfl, rfl⟩ ⟨hs' _, hs _⟩
    | trans _ _ ih₁ ih₂ => exact (ih₁ X').trans (ih₂ X')
  meas X r _ := by
    have h := measurable_gblk Cl.toContour S.H (S.E ++ X) (fun α => (S.a α)ᴴ) S.a r
    simp only [List.append_assoc] at h
    exact h.aestronglyMeasurable

end Sys

end

end ImpurityComplexity.Hyb
