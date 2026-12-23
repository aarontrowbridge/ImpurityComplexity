import ImpurityComplexity.DMFTLengthsContour
import ImpurityComplexity.DMFTMultiModel

/-!
# Contour stability with drives on folds of different lengths

`stability_lengths` is the contour stability lemma of the paper in continuous time for a contour
with `P + 1` folds of any lengths `t 0, …, t P ≥ 0`: the impurity Hamiltonian and the couplings are
driven, there are any number of channels and insertions, `β ≥ 0`, the bath is discrete or
continuous, the perturbed kernel is any integrable kernel, and the constant is `4`.
`stability_lengths_model` is the lemma for an impurity on Fock space with a continuous parity-even
Hamiltonian. The folds are made equally long (`Exc.bath`), where `stability_folds` applies: the
functional of a driven bath is dominated by its partition function (`dom_lengths`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {Cl Cl' : Closed} {m : ℕ}

/-! ### The functional on any contour -/

/-- The same impurity on another contour. -/
def Sys.on (S : Sys (Kicks.none Cl) m) (Cl' : Closed) : Sys (Kicks.none Cl') m where
  N := S.N
  ft := S.ft
  de := S.de
  ne := S.ne
  H := S.H
  P := S.P
  V i := Fin.elim0 i
  a := S.a
  H_herm := S.H_herm
  P_herm := S.P_herm
  P_sq := S.P_sq
  PH := S.PH
  V_unit i := Fin.elim0 i
  PV i := Fin.elim0 i
  a_norm := S.a_norm
  Pa := S.Pa

namespace Drive

variable {S : Sys (Kicks.none Cl) m} (D : Drive S)

/-- The same drive on another contour. -/
def on (Cl' : Closed) : Drive (S.on Cl') where
  u := D.u
  u0 := D.u0
  unit := D.unit
  cont := D.cont
  par := D.par

/-- **The hybridization functional of a driven impurity on a closed contour**, for a kernel `K` on
    labels, `∑ₙ (1/n!) ∫ ∏ K(y_j) ⟨T_C X ∏ a†a(y_j)⟩`. The impurity starts in the thermal state of
    its Hamiltonian at time `0`; an insertion `A` at the point `z` stands for
    `e^{τH} u(x)† A u(x) e^{-τH}` with `x = Re z`, `τ = -Im z`. -/
def cPhi (K : Lab m → ℂ) (X : List (Ins S.N)) : ℂ := rPhi Cl D.W S.H S.a K X

/-- On folds of equal length this is the functional of `stability_folds`. -/
lemma cPhi_multi {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {P : ℕ} {S : ImpM hT hβ P m} (D : Drive S)
    (K : Lab m → ℂ) (X : List (Ins S.N)) : D.cPhi K X = D.mPhi K X := rfl

lemma twist_unit (Cl' : Closed) : UnitAt fun t => D.W (Cl'.z t).re :=
  fun _ => ⟨D.W_unit _, unit_comm (D.W_unit _)⟩

lemma cperm (hs : S.Nil) {L L' : List (Lab m)} (h : L.Perm L') : ∀ X : List (Ins S.N),
    tctr Cl.toContour (fun t => D.W (Cl.z t).re) S.H (X ++ L.flatMap S.blk) =
      tctr Cl.toContour (fun t => D.W (Cl.z t).re) S.H (X ++ L'.flatMap S.blk) := by
  induction h with
  | nil => intro X; rfl
  | cons q _ ih =>
    intro X
    simpa [List.flatMap_cons, Sys.blk, gblk] using ih (X ++ S.blk q)
  | swap q q' l =>
    intro X
    have hs' : ∀ α, (S.a α)ᴴ * (S.a α)ᴴ = 0 := fun α => by
      rw [← conjTranspose_mul, hs α, conjTranspose_zero]
    simpa [List.flatMap_cons, Sys.blk, gblk] using
      tctr_swap_blocks Cl.toContour (H := S.H) (D.twist_unit Cl) X (l.flatMap S.blk)
        (x₁ := ⟨q'.1.1, (S.a q'.1.2)ᴴ, true⟩)
        (x₂ := ⟨q'.2.1, S.a q'.2.2, true⟩) (y₁ := ⟨q.1.1, (S.a q.1.2)ᴴ, true⟩)
        (y₂ := ⟨q.2.1, S.a q.2.2, true⟩) ⟨rfl, rfl, rfl, rfl⟩ ⟨hs' _, hs _⟩
  | trans _ _ ih₁ ih₂ => intro X; exact (ih₁ X).trans (ih₂ X)

/-- The correlators satisfy the hypotheses of `phyb`. -/
lemma cbase (hs : S.Nil) : Base (tctr Cl.toContour (fun t => D.W (Cl.z t).re) S.H)
    (gblk (fun α => (S.a α)ᴴ) S.a) (nu2 Cl m) S.Z where
  bound L hL := norm_tctr_le _ S.H_herm (D.twist_unit Cl) L hL
  norm := S.blk_norm
  perm {L L'} h X _ := D.cperm hs h X
  meas X r _ := by
    have hw : Continuous fun t => D.W (Cl.z t).re :=
      D.W_cont.comp (Complex.continuous_re.comp Cl.cont)
    have h := (measurable_tctr_labels (Ω := Unit) Cl.toContour S.H hw
      (X.map fun x => (fun _ => x.t, x.op, x.odd))
      (by intro e he; obtain ⟨x, -, rfl⟩ := List.mem_map.mp he; exact measurable_const)
      (fun α => (S.a α)ᴴ) S.a r).comp (measurable_const.prodMk measurable_id :
        Measurable fun p : Fin r → Lab m => ((), p))
    refine Measurable.aestronglyMeasurable ((congrArg Measurable (funext fun p => ?_)).mp h)
    simp only [Function.comp_apply, List.map_map]
    congr 2
    conv_rhs => rw [← List.map_id X]
    rfl

end Drive

/-! ### Dominance by the partition function -/

/-- Graded contractions at distinct points of the contour. -/
structure AdmC (Cl : Closed) {n : Type*} [Fintype n] [DecidableEq n] (Pm : Matrix n n ℂ)
    (X : List (Ins n)) : Prop where
  graded : ∀ x ∈ X, Graded Pm x
  norm : ∀ x ∈ X, ‖x.op‖ ≤ 1
  mem : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b
  dis : Dis X

/-- The functional is dominated by its real value without insertions. -/
def DomC {S : Sys (Kicks.none Cl) m} (D : Drive S) (K : Lab m → ℂ) : Prop :=
  ∀ X, AdmC Cl S.P X → ‖D.cPhi K X‖ ≤ (D.cPhi K []).re ∧ (D.cPhi K []).im = 0

lemma admC_nil {n : Type*} [Fintype n] [DecidableEq n] (Pm : Matrix n n ℂ) :
    AdmC Cl Pm ([] : List (Ins n)) := ⟨by simp, by simp, by simp, by simp [Dis]⟩

lemma AdmC.move (E : Exc Cl Cl') {n : Type*} [Fintype n] [DecidableEq n] {Pm : Matrix n n ℂ}
    {X : List (Ins n)} (h : AdmC Cl Pm X) : AdmC Cl' Pm (X.map (rt E.g)) where
  graded x hx := by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h.graded y hy
  norm x hx := by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h.norm y hy
  mem x hx := by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (E.maps _ (h.mem y hy)).1
  dis := List.pairwise_map.mpr (h.dis.imp fun hne he => hne (E.mono.injective he))

/-- **Dominance passes to the contour without the excursion**, for discrete baths. -/
lemma DomC.move (E : Exc Cl Cl') {S : Sys (Kicks.none Cl) m} {D : Drive S} (hs : S.Nil)
    {f f' : Fin m → ℝ → ℂ} (hm' : ∀ α, Measurable (f' α)) (hf1 : ∀ α s, ‖f' α s‖ ≤ 1)
    (hff : ∀ᵐ s ∂cm Cl, ∀ α, f' α (E.g s) = f α s)
    (hf : ∀ α, ∀ s ∈ Set.Ioo (E.c - E.r) (E.c + E.r), f' α (2 * E.c - s) = f' α s)
    {q : ℕ} (ω : Fin q → ℝ) (V : Fin m → Fin q → ℂ)
    (h : DomC (D.on Cl') (cpl f' (bathKer Cl' ω V))) : DomC D (cpl f (bathKer Cl ω V)) := by
  have key : ∀ X, AdmC Cl S.P X → (D.on Cl').cPhi (cpl f' (bathKer Cl' ω V)) (X.map (rt E.g)) =
      D.cPhi (cpl f (bathKer Cl ω V)) X := fun X hX =>
    E.bath ((D.on Cl').cbase hs) hm' hf1 hff hf ω V hX.norm hX.mem
  intro X hX
  have h1 := h _ (hX.move E)
  have h2 : (D.on Cl').cPhi (cpl f' (bathKer Cl' ω V)) [] = D.cPhi (cpl f (bathKer Cl ω V)) [] :=
    key [] (admC_nil _)
  rw [← key X hX, ← h2]
  exact h1

/-! ### Folds of different lengths -/

/-- **Driven couplings along the folds**: `λ_α(Re z)` on the real branches, `l0` on the imaginary
    leg. -/
def CouplingDrive.lens (Λ : CouplingDrive m) (t : ℕ → ℝ) (β : ℝ) (P : ℕ) (α : Fin m) (s : ℝ) : ℂ :=
  if 0 < s ∧ s < 2 * Ap t (P + 1) then Λ.l α (lz t β P s).re else Λ.l0 α

lemma CouplingDrive.lens_le (Λ : CouplingDrive m) (t : ℕ → ℝ) (β : ℝ) (P : ℕ) (α : Fin m)
    (s : ℝ) : ‖Λ.lens t β P α s‖ ≤ 1 := by
  unfold CouplingDrive.lens; split_ifs; exacts [Λ.le _ _, Λ.le0 _]

lemma CouplingDrive.measurable_lens (Λ : CouplingDrive m) (t : ℕ → ℝ) (β : ℝ) (P : ℕ)
    (α : Fin m) : Measurable (Λ.lens t β P α) :=
  Measurable.ite (p := fun s => 0 < s ∧ s < 2 * Ap t (P + 1)) measurableSet_Ioo
    ((Λ.cont α).measurable.comp (Complex.continuous_re.comp (lz_cont t β P)).measurable)
    measurable_const

section lengths
variable {β T : ℝ} {P : ℕ}

/-- **A driven bath on folds of any lengths is dominated**, for discrete baths. -/
theorem dom_lengths (hT : 0 < T) (hβ : 0 ≤ β) (Λ : CouplingDrive m) {q : ℕ} (ω : Fin q → ℝ)
    (V : Fin m → Fin q → ℂ) : ∀ (n : ℕ) (t : ℕ → ℝ) (ht : ∀ k, 0 ≤ t k)
      (hL : 0 < 2 * Ap t (P + 1) + β), (∀ k ≤ P, t k ≤ T) → (∀ k, n ≤ k → k ≤ P → t k = T) →
        ∀ {S : Sys (Kicks.none (lengths t β P ht hβ hL)) m} (D : Drive S), S.Nil →
          DomC D (cpl (Λ.lens t β P) (bathKer (lengths t β P ht hβ hL) ω V)) := by
  intro n
  induction n with
  | zero =>
    intro t ht hL _ h S D hs
    have h' : ∀ k ≤ P, t k = T := fun k hk => h k (Nat.zero_le _) hk
    have hA : 2 * Ap t (P + 1) = 2 * ((P + 1) * T) := by
      rw [Ap_const h' le_rfl]; push_cast; ring
    refine DomC.move (excMulti hT hβ ht h' hL) hs (Λ.measurable_folds T β P) (Λ.folds_le T β P)
      (Eventually.of_forall fun s α => ?_) (fun α s hs' => ?_) ω V ?_
    · show Λ.folds T β P α s = Λ.lens t β P α s
      rw [CouplingDrive.folds, CouplingDrive.lens, hA, lz_const h']
    · have h1 : s ∈ Set.Ioo ((0 : ℝ) - 0) (0 + 0) := hs'
      simp at h1
    · intro X hX
      set D' := D.on (multi T β P hT hβ)
      set K := cpl (Λ.folds T β P) (bathKer (multi T β P hT hβ) ω V)
      obtain ⟨h1, h2⟩ := folds_isBath (hT := hT) (hβ := hβ) Λ (integrable_bathKer _ ω V)
        (isBath_bathKer _ ω V)
      obtain ⟨Z, -, hZ, hdom⟩ := D'.fold.dom hs h1 h2
      have e : ∀ X, D'.cPhi K X = D'.fold.Phi K X := fun X => D'.mPhi_eq K X
      have e0 : D'.cPhi K [] = (Z : ℂ) := (e []).trans hZ
      have eX : ‖D'.cPhi K X‖ ≤ Z :=
        (congrArg norm (e X)).trans_le (hdom X ⟨hX.graded, hX.norm, hX.mem, hX.dis⟩)
      rw [e0, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨eX, rfl⟩
  | succ n ih =>
    intro t ht hL hle h S D hs
    by_cases hn : n ≤ P
    · have htn := hle n hn
      have ht' := update_nonneg ht htn
      have hL' := update_pos ht htn hn hL
      have hA := Ap_update_lt (t := t) (T := T) (show n < P + 1 by omega)
      have h1 := Ap_lt ht (show n < P + 1 by omega)
      have h2 := Ap_nonneg ht n
      have h3 := ht n
      refine DomC.move (excFold ht htn hn hβ hL) hs
        (Λ.measurable_lens (Function.update t n T) β P)
        (Λ.lens_le (Function.update t n T) β P) ?_ ?_ ω V ?_
      · filter_upwards [Exc.ae_mem (lengths t β P ht hβ hL),
          Exc.ae_countable _ (Set.countable_singleton (2 * Ap t n + t n))] with s hs1 hs2 α
        have hs0 : 0 < s := hs1.1
        have hs2' : s ≠ 2 * Ap t n + t n := hs2
        show Λ.lens (Function.update t n T) β P α (ga t n T s) = Λ.lens t β P α s
        have hiff : (0 < ga t n T s ∧ ga t n T s < 2 * Ap (Function.update t n T) (P + 1)) ↔
            (0 < s ∧ s < 2 * Ap t (P + 1)) := by
          rw [hA, ga]
          rcases lt_or_gt_of_ne hs2' with h4 | h4
          · rw [ite_eq_right (not_lt.mpr h4.le)]
            constructor <;> intro _ <;> constructor <;> linarith
          · rw [ite_eq_left h4]
            constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith
        unfold CouplingDrive.lens
        rw [lz_ga ht htn hn hβ s]
        exact if_congr hiff rfl rfl
      · intro α s hs'
        have hs1 : s ∈ Set.Ioo (2 * Ap t n + T - (T - t n)) (2 * Ap t n + T + (T - t n)) := hs'
        show Λ.lens (Function.update t n T) β P α (2 * (2 * Ap t n + T) - s) =
          Λ.lens (Function.update t n T) β P α s
        have a1 := hs1.1
        have a2 := hs1.2
        unfold CouplingDrive.lens
        rw [lz_sym ht htn hn hβ hs1, ite_eq_left ⟨by linarith, by rw [hA]; linarith⟩,
          ite_eq_left ⟨by linarith, by rw [hA]; linarith⟩]
      · refine ih _ ht' hL' (fun k hk => ?_) (fun k hk1 hk2 => ?_) _ hs
        · by_cases h4 : k = n
          · subst h4; rw [Function.update_self]
          · rw [Function.update_of_ne h4]; exact hle k hk
        · by_cases h4 : k = n
          · subst h4; rw [Function.update_self]
          · rw [Function.update_of_ne h4]; exact h k (by omega) hk2
    · exact ih t ht hL hle (fun k hk1 hk2 => absurd (hk1.trans hk2) hn) D hs

end lengths

/-! ### Stability from dominance -/

section stable
variable {S : Sys (Kicks.none Cl) m} {D : Drive S}

/-- Dominance passes to limits in `L¹`. -/
lemma DomC.limit (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m))
    (h : ∀ e > 0, ∃ K', Integrable K' (nu2 Cl m) ∧ DomC D K' ∧ knr (nu2 Cl m) (K' - K) ≤ e) :
    DomC D K := by
  have hb := D.cbase hs
  set W := S.Z * Real.exp (knr (nu2 Cl m) K)
  have hW : 0 < W := mul_pos S.Z_pos (Real.exp_pos _)
  have hW1 : 0 < W + 1 := by linarith
  have key : ∀ r > 0, ∀ X, AdmC Cl S.P X → ‖D.cPhi K X‖ ≤ (D.cPhi K []).re + 2 * r ∧
      |(D.cPhi K []).im| ≤ r := by
    intro r hr X hX
    have he : 0 < Real.log (1 + r / (W + 1)) := Real.log_pos (by
      have : 0 < r / (W + 1) := by positivity
      linarith)
    obtain ⟨K', hi, hd, hk⟩ := h _ he
    have hsub : ∀ Y, AdmC Cl S.P Y → ‖D.cPhi K' Y - D.cPhi K Y‖ ≤ r := by
      intro Y hY
      refine (norm_phyb_sub_le hb hY.norm hK hi).trans ?_
      have h1 : Real.exp (knr (nu2 Cl m) (K' - K)) ≤ 1 + r / (W + 1) := by
        have := Real.exp_le_exp.mpr hk
        rwa [Real.exp_log (by positivity)] at this
      calc W * (Real.exp (knr (nu2 Cl m) (K' - K)) - 1) ≤ W * (r / (W + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hW.le
        _ ≤ r := by
            rw [mul_div_assoc', div_le_iff₀ hW1]; nlinarith
    have a1 := hsub X hX
    have a2 := hsub [] (admC_nil _)
    obtain ⟨b1, b2⟩ := hd X hX
    have a3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans a2)).2
    have a4 := (Complex.abs_im_le_norm _).trans a2
    rw [Complex.sub_re] at a3
    rw [Complex.sub_im, b2, zero_sub, abs_neg] at a4
    refine ⟨?_, a4⟩
    have a5 := norm_sub_norm_le (D.cPhi K X) (D.cPhi K' X)
    rw [norm_sub_rev] at a5
    linarith
  intro X hX
  constructor
  · refine le_of_forall_pos_le_add fun r hr => ?_
    have := (key (r / 2) (half_pos hr) X hX).1
    linarith
  · refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (abs_nonneg _))
    rw [zero_add]
    exact (key r hr X hX).2

/-- Adding pairs at almost all labels keeps a list admissible. -/
lemma AdmC.labels {X : List (Ins S.N)} (h : AdmC Cl S.P X) (r : ℕ) :
    ∀ᵐ p ∂pnu (nu2 Cl m) r, AdmC Cl S.P (X ++ bl (gblk (fun α => (S.a α)ᴴ) S.a) p) := by
  filter_upwards [ae_dis (Cl := Cl) h.dis (fun α => (S.a α)ᴴ) S.a r] with p hp
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hp.1⟩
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
    · exact hp.2 x hx

/-- A dominated functional has a positive partition function. -/
lemma DomC.pos (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m)) (h : DomC D K) :
    0 < (D.cPhi K []).re ∧ D.cPhi K [] = ((D.cPhi K []).re : ℂ) := by
  have hb := D.cbase hs
  have h0 := h [] (admC_nil _)
  refine ⟨lt_of_le_of_ne ((norm_nonneg _).trans h0.1) fun h1 => ?_,
    Complex.ext rfl (by simp [h0.2])⟩
  have h2 := norm_phyb_add_sub_le hb (X := []) (by simp) hK hK.neg (B' := 0) fun a =>
    ((admC_nil (Cl := Cl) S.P).labels a).mono fun u hu => (h _ hu).1.trans h1.symm.le
  have h3 : D.cPhi K [] = 0 := Complex.ext h1.symm h0.2
  have h4 : phyb (tctr Cl.toContour (fun t => D.W (Cl.z t).re) S.H) (nu2 Cl m)
      (gblk (fun α => (S.a α)ᴴ) S.a) K [] = 0 := h3
  rw [zero_mul, add_neg_cancel, phyb_zero, h4, sub_zero, tctr_nil] at h2
  have h5 : (heat S.H Cl.β).trace = S.Z := S.trace_heat
  rw [h5, Complex.norm_real, Real.norm_of_nonneg S.Z_pos.le] at h2
  exact absurd h2 (not_le.mpr S.Z_pos)

/-- **Contour stability around a dominated kernel**, on any closed contour. -/
theorem DomC.stability (hs : S.Nil) {K K' : Lab m → ℂ} (hK : Integrable K (nu2 Cl m))
    (hK' : Integrable K' (nu2 Cl m)) (h : DomC D K) (hε : knr (nu2 Cl m) (K' - K) ≤ 1 / 4)
    {X : List (Ins S.N)} (hX : AdmC Cl S.P X) :
    D.cPhi K' [] ≠ 0 ∧ ‖D.cPhi K X / D.cPhi K []‖ ≤ 1 ∧
      ‖D.cPhi K' X / D.cPhi K' [] - D.cPhi K X / D.cPhi K []‖ ≤
        4 * knr (nu2 Cl m) (K' - K) := by
  obtain ⟨hZ, hZK⟩ := h.pos hs hK
  set Z := (D.cPhi K []).re
  have hb := D.cbase hs
  have hZn : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have hN := norm_phyb_add_sub_le hb hX.norm hK (hK'.sub hK) (B' := Z) fun a =>
    (hX.labels a).mono fun u hu => (h _ hu).1
  have hD := norm_phyb_add_sub_le hb (X := []) (by simp) hK (hK'.sub hK) (B' := Z) fun a =>
    ((admC_nil (Cl := Cl) S.P).labels a).mono fun u hu => (h _ hu).1
  rw [add_sub_cancel] at hN hD
  change ‖D.cPhi K' X - D.cPhi K X‖ ≤ _ at hN
  change ‖D.cPhi K' [] - D.cPhi K []‖ ≤ _ at hD
  have hG : ‖D.cPhi K X / (Z : ℂ)‖ ≤ 1 := by
    rw [norm_div, hZn, div_le_one hZ]; exact (h X hX).1
  rw [hZK] at hD ⊢
  obtain ⟨h1, h2⟩ := ratio_stability hZ (knr_nonneg _) hε hG
    (by rw [div_le_iff₀ hZ, mul_comm]; exact hN) (by rw [div_le_iff₀ hZ, mul_comm]; exact hD)
  exact ⟨h1, hG, h2⟩

end stable

/-! ### The lemma -/

section main
variable {t : ℕ → ℝ} {β : ℝ} {P : ℕ}

/-- **Contour stability in continuous time with drives on folds of any lengths.** The contour
    `lengths t β P` has `P + 1` folds of the real times `t 0, …, t P ≥ 0` and the imaginary leg of
    length `β ≥ 0`; its length `2 (t 0 + ⋯ + t P) + β` is positive (`arcLen_lengths`). The impurity
    `S` has a finite dimension and starts in the thermal state of its Hamiltonian at time `0`; it is
    driven on every fold with the propagators `D.u` of one time-dependent parity-even Hamiltonian,
    and couples to the bath through the nilpotent odd operators `a_α` of `m` channels with the
    amplitudes `λ_α(x)`, `|λ_α| ≤ 1`, continuous in the physical time on the real branches. The
    exact kernel is `K = λ_α K₀_αα' λ̄_α'` for the kernel `K₀` of any bath, discrete or continuous
    (`IsBath`, `isBath_specK`). For every integrable kernel `K'` with `‖K' - K‖₁ ≤ 1/4` and all
    insertions `X` of any number of contractions of definite parity at distinct points of the
    contour, `Z_{K'} ≠ 0`, the correlator at `K` is bounded by one, and the correlators at `K'` and
    `K` differ by at most `4 ‖K' - K‖₁`. -/
theorem stability_lengths (ht : ∀ k, 0 ≤ t k) (hβ : 0 ≤ β) (hL : 0 < 2 * Ap t (P + 1) + β)
    {S : Sys (Kicks.none (lengths t β P ht hβ hL)) m} (D : Drive S) (hs : S.Nil)
    (Λ : CouplingDrive m) {K₀ K K' : Lab m → ℂ}
    (hi : Integrable K₀ (nu2 (lengths t β P ht hβ hL) m))
    (h₀ : IsBath (lengths t β P ht hβ hL) K₀) (hKd : K = cpl (Λ.lens t β P) K₀)
    (hK' : Integrable K' (nu2 (lengths t β P ht hβ hL) m))
    (hε : knr (nu2 (lengths t β P ht hβ hL) m) (K' - K) ≤ 1 / 4) {X : List (Ins S.N)}
    (hX : Adx S X) :
    D.cPhi K' [] ≠ 0 ∧ ‖D.cPhi K X / D.cPhi K []‖ ≤ 1 ∧
      ‖D.cPhi K' X / D.cPhi K' [] - D.cPhi K X / D.cPhi K []‖ ≤
        4 * knr (nu2 (lengths t β P ht hβ hL) m) (K' - K) := by
  subst hKd
  set C := lengths t β P ht hβ hL
  have hm := Λ.measurable_lens t β P
  have h1 := Λ.lens_le t β P
  have hK := integrable_cpl (Cl := C) hm h1 hi
  -- a common upper bound of the lengths
  have hT0 : 0 ≤ ∑ k ∈ Finset.range (P + 1), t k := Finset.sum_nonneg fun k _ => ht k
  have hle : ∀ k ≤ P, t k ≤ 1 + ∑ k ∈ Finset.range (P + 1), t k := fun k hk => by
    have := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith
  have hd : DomC D (cpl (Λ.lens t β P) K₀) := by
    refine DomC.limit hs hK fun e he => ?_
    obtain ⟨r, ω, V, h⟩ := h₀ e he
    have hb := integrable_bathKer (m := m) C ω V
    refine ⟨_, integrable_cpl (Cl := C) hm h1 hb, dom_lengths (by linarith) hβ Λ ω V (P + 1) t ht hL
      hle (fun k hk1 hk2 => absurd hk2 (by omega)) D hs, ?_⟩
    rw [← cpl_sub]
    exact (knr_cpl_le (Cl := C) h1 (hb.sub hi)).trans h
  exact hd.stability hs hK hK' hε
    ⟨hX.graded, hX.norm, hX.mem, (List.pairwise_append.mp hX.dis).2.1⟩

/-- **The contour stability lemma for the impurity of the paper, on folds of lengths at most `T`.**
    The impurity has `m` spin-orbitals and the Hamiltonian `h(x)`, continuous on `[0, T]`, Hermitian
    and parity-even; it starts in the thermal state of `h(0)` at `β ≥ 0`, and its spin-orbitals
    couple with amplitudes `λ_α(x)`, `|λ_α| ≤ 1`, to the bath with the kernel `K₀`. The contour has
    `P + 1` folds of the lengths `0 ≤ t k ≤ T`. There are propagators `D.u` with `D.u(0) = 1` and
    `u' = -i h(x) u` on every fold such that for all integrable kernels `K'` within `1/4` of the
    exact kernel `K = λ K₀ λ̄` and all admissible insertions `X`, the correlators at `K'` and `K`
    differ by at most `4 ‖K' - K‖₁`. -/
theorem stability_lengths_model {T : ℝ} (hT : 0 < T) (ht : ∀ k, 0 ≤ t k) (htT : ∀ k ≤ P, t k ≤ T)
    (hβ : 0 ≤ β) (hL : 0 < 2 * Ap t (P + 1) + β)
    (h : ℝ → Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) (hc : ContinuousOn h (Set.Icc 0 T))
    (hh : ∀ x ∈ Set.Icc 0 T, (h x).IsHermitian)
    (hp : ∀ x ∈ Set.Icc 0 T, parity (Fin m) * h x = h x * parity (Fin m))
    (Λ : CouplingDrive m) :
    let C : Closed := lengths t β P ht hβ hL
    let h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    let S : Sys (Kicks.none C) m := fockSys C (h 0) (hh 0 h0) (hp 0 h0)
    let hS : ℝ → Matrix S.N S.N ℂ := h
    ∃ D : Drive S, (∀ k ≤ P, ∀ x ∈ Set.Icc 0 (t k),
        HasDerivWithinAt D.u ((-I) • (hS x * D.u x)) (Set.Icc 0 (t k)) x) ∧
      ∀ K₀ K' : Lab m → ℂ, Integrable K₀ (nu2 C m) → IsBath C K₀ → Integrable K' (nu2 C m) →
        let K := cpl (Λ.lens t β P) K₀
        knr (nu2 C m) (K' - K) ≤ 1 / 4 → ∀ X : List (Ins S.N), Adx S X →
          D.cPhi K' [] ≠ 0 ∧ ‖D.cPhi K X / D.cPhi K []‖ ≤ 1 ∧
            ‖D.cPhi K' X / D.cPhi K' [] - D.cPhi K X / D.cPhi K []‖ ≤
              4 * knr (nu2 C m) (K' - K) := by
  intro C h0 S hS
  obtain ⟨D, hD⟩ := Drive.exists_of_hamiltonian_folds (S.on (multi T β P hT hβ)) hS hc hh hp
  refine ⟨D.on C, fun k hk x hx => ?_, ?_⟩
  · have hsub : Set.Icc 0 (t k) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right (htT k hk)
    exact (hD x (hsub hx)).mono hsub
  intro K₀ K' hi hb hK' K hε X hX
  exact stability_lengths ht hβ hL (S := S) (D.on C) (fockSys_nil C (h 0) (hh 0 h0) (hp 0 h0)) Λ hi
    hb rfl hK' hε hX

end main

end

end ImpurityComplexity.Hyb
