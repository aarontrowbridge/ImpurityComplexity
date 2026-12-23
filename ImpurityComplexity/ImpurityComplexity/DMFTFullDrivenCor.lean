import ImpurityComplexity.DMFTFullDrive
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Correlators of a driven impurity

`Drive.Phi` is the hybridization functional of an impurity driven with the propagators `u`, on the
one-fold contour, for any integrable kernel with several channels. It is the limit of the
functionals of the impurity with kicks (`Drive.phi_tendsto`). `DB K` says that `K` is a limit of
kernels of baths, for every choice of the kick times; such kernels are dominated by their partition
function (`Drive.dom`), which gives the contour stability lemma for driven impurities
(`stability_driven`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ}

/-- An impurity on the one-fold contour, without kicks. -/
abbrev Imp (hT : 0 < T) (hβ : 0 ≤ β) (m : ℕ) := Sys (Kicks.none (kel hT hβ)) m

namespace Drive

variable {S : Imp hT hβ m} (D : Drive S)

lemma wd_unit : UnitAt (D.wd T β) := fun _ => ⟨D.W_unit _, unit_comm (D.W_unit _)⟩

lemma wd_cont : Continuous (D.wd T β) :=
  D.W_cont.comp (Complex.continuous_re.comp (kel hT hβ).cont)

/-- **The correlators of the driven impurity**, from the thermal state of its Hamiltonian at time
    `0`: an insertion `A` at the point `z` stands for `e^{τH} u(x)† A u(x) e^{-τH}` with `x = Re z`
    and `τ = -Im z` (`twist_drivenOp`). -/
def cor (L : List (Ins S.N)) : ℂ := tctr (kel hT hβ).toContour (D.wd T β) S.H L

/-- The correlators are jointly measurable in external times and labels. -/
lemma measurable_cor {Ω : Type*} [MeasurableSpace Ω]
    (Tl : List ((Ω → ℝ) × Matrix S.N S.N ℂ × Bool)) (hTl : ∀ e ∈ Tl, Measurable e.1)
    (A B : Fin m → Matrix S.N S.N ℂ) (r : ℕ) :
    Measurable fun q : Ω × (Fin r → Lab m) =>
      D.cor (Tl.map (fun e => ⟨e.1 q.1, e.2.1, e.2.2⟩) ++ bl (gblk A B) q.2) :=
  measurable_tctr_labels _ S.H D.wd_cont Tl hTl A B r

lemma norm_cor {L : List (Ins S.N)} (hL : ∀ x ∈ L, ‖x.op‖ ≤ 1) : ‖D.cor L‖ ≤ S.Z :=
  norm_tctr_le _ S.H_herm D.wd_unit L hL

lemma cor_nil : D.cor [] = S.Z := by rw [cor, tctr_nil]; exact S.trace_heat

lemma perm_aux (hs : S.Nil) {L L' : List (Lab m)} (h : L.Perm L') : ∀ X : List (Ins S.N),
    D.cor (X ++ L.flatMap S.blk) = D.cor (X ++ L'.flatMap S.blk) := by
  induction h with
  | nil => intro X; rfl
  | cons q _ ih =>
    intro X
    simpa [List.flatMap_cons, Sys.blk, gblk] using ih (X ++ S.blk q)
  | swap q q' l =>
    intro X
    have hs' : ∀ α, (S.a α)ᴴ * (S.a α)ᴴ = 0 := fun α => by
      rw [← conjTranspose_mul, hs α, conjTranspose_zero]
    simpa [List.flatMap_cons, Sys.blk, gblk, cor] using
      tctr_swap_blocks (kel hT hβ).toContour (H := S.H) D.wd_unit X (l.flatMap S.blk)
        (x₁ := ⟨q'.1.1, (S.a q'.1.2)ᴴ, true⟩)
        (x₂ := ⟨q'.2.1, S.a q'.2.2, true⟩) (y₁ := ⟨q.1.1, (S.a q.1.2)ᴴ, true⟩)
        (y₂ := ⟨q.2.1, S.a q.2.2, true⟩) ⟨rfl, rfl, rfl, rfl⟩ ⟨hs' _, hs _⟩
  | trans _ _ ih₁ ih₂ => intro X; exact (ih₁ X).trans (ih₂ X)

/-- The correlators satisfy the hypotheses of `phyb`. -/
lemma base (hs : S.Nil) : Base D.cor S.blk (nu2 (kel hT hβ) m) S.Z where
  bound L hL := D.norm_cor hL
  norm := S.blk_norm
  perm {L L'} h X _ := D.perm_aux hs h X
  meas X r _ := by
    have h := (D.measurable_cor (Ω := Unit) (X.map fun x => (fun _ => x.t, x.op, x.odd))
      (by intro e he; obtain ⟨x, -, rfl⟩ := List.mem_map.mp he; exact measurable_const)
      (fun α => (S.a α)ᴴ) S.a r).comp (measurable_const.prodMk measurable_id :
        Measurable fun p : Fin r → Lab m => ((), p))
    refine Measurable.aestronglyMeasurable ((congrArg Measurable (funext fun p => ?_)).mp h)
    simp only [Function.comp_apply, List.map_map]
    congr 2
    conv_rhs => rw [← List.map_id X]
    rfl

/-! ### The impurity with the kicks of the drive -/

variable {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1)

/-- The impurity with the kicks that reproduce the drive at `J + 1` times. -/
def SJ (J : ℕ) : Sys (kJ hT hβ hδs J) m :=
  S.withV (kJ hT hβ hδs J) (fun i : Fin (J + 1) => D.kick T (J + 1) (δs J) i)
    (fun _ => D.kick_unit _) (fun _ => D.kick_par _)

lemma SJ_nil (hs : S.Nil) (J : ℕ) : (D.SJ hδs J).Nil := hs

/-- The kicks as insertions of the impurity. -/
def EJ (J : ℕ) : List (Ins S.N) := (D.SJ hδs J).E

/-- **The correlators with kicks** are those with the twist of the kicks. -/
lemma SJ_cor (J : ℕ) {L : List (Ins S.N)} (hd : Dis (D.EJ hδs J ++ L)) :
    (D.SJ hδs J).cor L = ctr (kel hT hβ).toContour S.H (L.map (tw (D.tJ hT hβ δs J))) := by
  have h := ctr_fold hT hβ (J + 1) (δs J) (Nat.succ_pos J) (hδs J).1 (hδs J).2 S.H_herm
    (V := fun i : Fin (J + 1) => D.kick T (J + 1) (δs J) i) (fun _ => D.kick_unit _) L hd
  have hj : jsR (trp T (J + 1) (δs J) (ext1 (N := J + 1)
      fun i : Fin (J + 1) => D.kick T (J + 1) (δs J) i)) 0 (J + 1) =
      jsR (trp T (J + 1) (δs J) (D.kick T (J + 1) (δs J))) 0 (J + 1) := by
    rw [jsR_eq, jsR_eq]
    congr 1
    funext j
    simp [trp, ext1, j.2]
  rw [hj] at h
  exact h

/-- Insertions that avoid the kicks at all stages. -/
def Avoid (L : List (Ins S.N)) : Prop := ∀ J, Dis (D.EJ hδs J ++ L)

lemma ctr_eq_sorted {H : Matrix S.N S.N ℂ} (w : ℝ → Matrix S.N S.N ℂ) {L : List (Ins S.N)}
    (hd : Dis L) : ctr (kel hT hβ).toContour H (L.map (tw w)) = (-1) ^ inv L *
      (heat H β * ((tsort L).map fun y =>
        heis H ((kel hT hβ).z y.t) ((w y.t)ᴴ * y.op * w y.t)).prod).trace := by
  rw [← tctr_eq _ hd, tctr, prodH, List.map_map]
  rfl

/-- **The correlators with kicks converge to those of the driven impurity.** -/
theorem cor_tendsto {L : List (Ins S.N)} (h : D.Avoid hδs L) :
    Tendsto (fun J => (D.SJ hδs J).cor L) atTop (𝓝 (D.cor L)) := by
  have hL : Dis L := (List.pairwise_append.mp (h 0)).2.1
  have h1 : ∀ J, (D.SJ hδs J).cor L = _ := fun J =>
    (D.SJ_cor hδs J (h J)).trans (ctr_eq_sorted (hT := hT) (hβ := hβ) _ hL)
  have h2 : D.cor L = _ := (tctr_eq _ hL).trans (ctr_eq_sorted (hT := hT) (hβ := hβ) _ hL)
  simp only [h1, h2]
  refine Tendsto.const_mul _ ((continuous_trace.tendsto _).comp (Tendsto.const_mul _ ?_))
  refine tendsto_list_prod _ fun y _ => ?_
  have ht := D.twist_tendsto hT hβ hδs y.t
  have htH : Tendsto (fun J => (D.tJ hT hβ δs J y.t)ᴴ) atTop (𝓝 (D.wd T β y.t)ᴴ) :=
    ((Continuous.matrix_conjTranspose continuous_id).tendsto _).comp ht
  unfold heis
  exact (tendsto_const_nhds.mul ((htH.mul tendsto_const_nhds).mul ht)).mul tendsto_const_nhds

/-! ### The functional -/

/-- **The hybridization functional of the driven impurity** for a kernel `K` on labels:
    `∑ₙ (1/n!) ∫ ∏ K(y_j) ⟨T_C X ∏ a†a(y_j)⟩`. -/
def Phi (K : Lab m → ℂ) (X : List (Ins S.N)) : ℂ := phyb D.cor (nu2 (kel hT hβ) m) S.blk K X

/-- **The functionals with kicks converge** to the functional of the driven impurity. -/
theorem phi_tendsto (hs : S.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 (kel hT hβ) m))
    {X : List (Ins S.N)} (hX : ∀ x ∈ X, ‖x.op‖ ≤ 1) (h : D.Avoid hδs X) :
    Tendsto (fun J => (D.SJ hδs J).Phi K X) atTop (𝓝 (D.Phi K X)) := by
  have hbJ := fun J => (D.SJ hδs J).base (D.SJ_nil hδs hs J)
  have hb := D.base hs
  have hblk : ∀ J, (D.SJ hδs J).blk = S.blk := fun _ => rfl
  have hZ : ∀ J, (D.SJ hδs J).Z = S.Z := fun _ => rfl
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun r => S.Z * (knr (nu2 (kel hT hβ) m) K ^ r / r.factorial))
    (((hasSum_exp _).summable).mul_left _) (fun r => ?_)
    (Eventually.of_forall fun J r => norm_pterm_le (hbJ J) hX hK r)
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence
    (fun p => S.Z * ∏ j, ‖K (p j)‖)
    (fun J => (integrable_prod_c (hbJ J) hX fun _ => hK).aestronglyMeasurable)
    ((integrable_prod_nrm hK r).const_mul _) (fun J => Eventually.of_forall fun p => ?_) ?_
  · rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hbJ J).le hX p) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · have hae : ∀ᵐ p ∂pnu (nu2 (kel hT hβ) m) r, D.Avoid hδs (X ++ bl S.blk p) := by
      refine ae_all_iff.mpr fun J => ?_
      filter_upwards [ae_dis (Cl := kel hT hβ) (h J) (fun α => (S.a α)ᴴ) S.a r] with p hp
      rw [← List.append_assoc]
      exact hp.1
    filter_upwards [hae] with p hp
    exact (D.cor_tendsto hδs hp).const_mul _

end Drive

end

end ImpurityComplexity.Hyb
