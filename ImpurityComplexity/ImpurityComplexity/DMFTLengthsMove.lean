import ImpurityComplexity.DMFTLengthsCut

/-!
# Removing an excursion from the contour

`Exc Cl Cl'`: the contour `Cl'` is `Cl` with an excursion inserted, along which it runs forward and
back over the same real times. `rPhi` is the hybridization functional of a driven impurity on any
closed contour. `Exc.bath`: at the kernels of discrete baths with driven couplings the functionals
on the two contours agree, for all insertions on `Cl`. In the proof the excursion is dropped by
`cut_term`, and the rest of `Cl'` is `Cl`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {Cl Cl' : Closed} {m : ℕ}

/-- **The hybridization functional of a driven impurity on a closed contour**: the twist `W` at the
    physical time `Re z`, the Hamiltonian `H` at time `0` and the operators `A_α`. -/
def rPhi (Cl : Closed) (W : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ)
    (K : Lab m → ℂ) (X : List (Ins n)) : ℂ :=
  phyb (tctr Cl.toContour (fun t => W (Cl.z t).re) H) (nu2 Cl m) (gblk (fun α => (A α)ᴴ) A) K X

/-- **The contour `Cl'` is `Cl` with an excursion** over the parameters `(c - r, c + r)`; the point
    `s` of `Cl` is the point `g s` of `Cl'`. -/
structure Exc (Cl Cl' : Closed) where
  g : ℝ → ℝ
  c : ℝ
  r : ℝ
  β_eq : Cl'.β = Cl.β
  mono : StrictMono g
  z_eq : ∀ s ∈ Set.Icc Cl.a Cl.b, Cl'.z (g s) = Cl.z s
  maps : ∀ s ∈ Set.Icc Cl.a Cl.b, g s ∈ Set.Icc Cl'.a Cl'.b ∧ g s ∉ Set.Ioo (c - r) (c + r)
  push : MeasurePreserving g (cm Cl) ((cm Cl').restrict (Set.Ioo (c - r) (c + r))ᶜ)
  inside : Set.Ioo (c - r) (c + r) ⊆ Set.Ioc Cl'.a Cl'.b
  sym : ∀ s ∈ Set.Ioo (c - r) (c + r), Cl'.z (2 * c - s) = Cl'.z s
  slope : ∀ᵐ s ∂cm Cl, HasDerivAt g 1 s

namespace Exc

variable (E : Exc Cl Cl')

lemma ae_countable (Cl : Closed) {S : Set ℝ} (hS : S.Countable) : ∀ᵐ s ∂cm Cl, s ∉ S :=
  ae_restrict_of_ae (hS.ae_notMem volume)

lemma ae_mem (Cl : Closed) : ∀ᵐ s ∂cm Cl, s ∈ Set.Ioo Cl.a Cl.b := by
  have h1 : ∀ᵐ s ∂cm Cl, s ∈ Set.Ioc Cl.a Cl.b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [h1, ae_countable Cl (Set.countable_singleton Cl.b)] with s a b
  exact ⟨a.1, lt_of_le_of_ne a.2 b⟩

/-- The directions agree. -/
lemma dz_eq : ∀ᵐ s ∂cm Cl, Cl'.dz (E.g s) = Cl.dz s := by
  have h1 : (E.g ⁻¹' (Cl'.S ∪ {Cl'.a, Cl'.b})).Countable :=
    (Cl'.hS.union (Set.toFinite _).countable).preimage E.mono.injective
  filter_upwards [ae_mem Cl, ae_countable Cl Cl.hS, ae_countable Cl h1, E.slope]
    with s a1 a2 a3 a4
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at a3
  have hm := (E.maps s ⟨a1.1.le, a1.2.le⟩).1
  have h2 := Cl'.hdz (E.g s) ⟨⟨lt_of_le_of_ne hm.1 (Ne.symm a3.2.1),
    lt_of_le_of_ne hm.2 a3.2.2⟩, a3.1⟩
  have h3 := HasDerivAt.scomp s (h := E.g) (g₁ := Cl'.z) h2 a4
  rw [one_smul] at h3
  have h4 : Cl.z =ᶠ[𝓝 s] Cl'.z ∘ E.g := by
    filter_upwards [isOpen_Ioo.mem_nhds a1] with q hq
    exact (E.z_eq q ⟨hq.1.le, hq.2.le⟩).symm
  exact (h3.congr_of_eventuallyEq h4).unique (Cl.hdz s ⟨a1, a2⟩)

/-- On the excursion the direction changes sign between the branches. -/
lemma dz_flip : ∀ᵐ s ∂cm Cl', s ∈ Set.Ioo (E.c - E.r) (E.c + E.r) →
    Cl'.dz (2 * E.c - s) = -Cl'.dz s := by
  have hinj : Function.Injective fun s : ℝ => 2 * E.c - s := fun a b h => by
    have h' : 2 * E.c - a = 2 * E.c - b := h
    linarith
  have h1 : ((fun s : ℝ => 2 * E.c - s) ⁻¹' (Cl'.S ∪ {Cl'.b})).Countable :=
    (Cl'.hS.union (Set.countable_singleton _)).preimage hinj
  filter_upwards [ae_mem Cl', ae_countable Cl' Cl'.hS, ae_countable Cl' h1] with s a1 a2 a3 hs
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, not_or] at a3
  have hs' : 2 * E.c - s ∈ Set.Ioo (E.c - E.r) (E.c + E.r) :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hm := E.inside hs'
  have h2 := Cl'.hdz (2 * E.c - s) ⟨⟨hm.1, lt_of_le_of_ne hm.2 a3.2⟩, a3.1⟩
  have h3 : HasDerivAt (fun s : ℝ => 2 * E.c - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (2 * E.c)
  have h4 := HasDerivAt.scomp s (h := fun s : ℝ => 2 * E.c - s) (g₁ := Cl'.z) h2 h3
  have h5 : Cl'.z =ᶠ[𝓝 s] Cl'.z ∘ fun s : ℝ => 2 * E.c - s := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    exact (E.sym q hq).symm
  have h6 := (h4.congr_of_eventuallyEq h5).unique (Cl'.hdz s ⟨a1, a2⟩)
  rw [neg_smul, one_smul] at h6
  rw [← h6, neg_neg]

/-- The label on `Cl'`. -/
def g2 : Lab m → Lab m := Prod.map (Prod.map E.g id) (Prod.map E.g id)

lemma g2_preserving : MeasurePreserving (E.g2 (m := m)) (nu2 Cl m)
    ((nu2 Cl' m).restrict (offS m E.c E.r)) := by
  have h1 : MeasurePreserving (Prod.map E.g id) (nu1 Cl m)
      ((nu1 Cl' m).restrict ((Set.Ioo (E.c - E.r) (E.c + E.r))ᶜ ×ˢ Set.univ)) := by
    have h := E.push.prod (MeasurePreserving.id (Measure.count (α := Fin m)))
    have e : ((cm Cl').restrict (Set.Ioo (E.c - E.r) (E.c + E.r))ᶜ).prod
        (Measure.count (α := Fin m)) =
        (nu1 Cl' m).restrict ((Set.Ioo (E.c - E.r) (E.c + E.r))ᶜ ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rwa [e] at h
  have h2 : MeasurePreserving (E.g2 (m := m)) ((nu1 Cl m).prod (nu1 Cl m)) _ := h1.prod h1
  have e2 : ((nu1 Cl' m).restrict ((Set.Ioo (E.c - E.r) (E.c + E.r))ᶜ ×ˢ Set.univ)).prod
      ((nu1 Cl' m).restrict ((Set.Ioo (E.c - E.r) (E.c + E.r))ᶜ ×ˢ Set.univ)) =
      (nu2 Cl' m).restrict (offS m E.c E.r) := Measure.prod_restrict _ _
  rwa [e2] at h2

/-- The correlators on `Cl'` at the images of the points of `Cl`. -/
lemma tctr_g2 {W : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {A B : Fin m → Matrix n n ℂ} {k : ℕ}
    {X : List (Ins n)} (hX : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) {p : Fin k → Lab m}
    (hp : ∀ j, (p j).1.1 ∈ Set.Icc Cl.a Cl.b ∧ (p j).2.1 ∈ Set.Icc Cl.a Cl.b) :
    tctr Cl'.toContour (fun t => W (Cl'.z t).re) H
        (X.map (rt E.g) ++ bl (gblk A B) fun j => E.g2 (p j)) =
      tctr Cl.toContour (fun t => W (Cl.z t).re) H (X ++ bl (gblk A B) p) := by
  have e1 : X.map (rt E.g) ++ bl (gblk A B) (fun j => E.g2 (p j)) =
      (X ++ bl (gblk A B) p).map (rt E.g) := by
    rw [List.map_append]
    unfold bl
    rw [List.map_flatMap, List.ofFn_eq_map, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
    rfl
  have hmem : ∀ x ∈ X ++ bl (gblk A B) p, x.t ∈ Set.Icc Cl.a Cl.b := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hX x hx
    · simp only [bl, gblk, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      obtain ⟨y, ⟨j, rfl⟩, rfl | rfl⟩ := hx
      · exact (hp j).1
      · exact (hp j).2
  rw [e1]
  refine tctr_rt E.β_eq (fun x _ y _ h => E.mono h) fun x hx => ?_
  rw [E.z_eq _ (hmem x hx)]; exact ⟨rfl, rfl⟩

/-- One term of the functionals. -/
lemma move_term {W : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {A B : Fin m → Matrix n n ℂ} {b : ℝ}
    (hb : Base (tctr Cl'.toContour (fun t => W (Cl'.z t).re) H) (gblk A B) (nu2 Cl' m) b)
    {K K' : Lab m → ℂ} (hK' : Integrable K' (nu2 Cl' m)) (hf : FlipK Cl' E.c E.r K')
    (hKK : ∀ᵐ y ∂nu2 Cl m, K' (E.g2 y) = K y) {X : List (Ins n)} (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1)
    (hX : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) (k : ℕ) :
    ∫ p, (∏ j, K' (p j)) * tctr Cl'.toContour (fun t => W (Cl'.z t).re) H
        (X.map (rt E.g) ++ bl (gblk A B) p) ∂pnu (nu2 Cl' m) k =
      ∫ p, (∏ j, K (p j)) * tctr Cl.toContour (fun t => W (Cl.z t).re) H
        (X ++ bl (gblk A B) p) ∂pnu (nu2 Cl m) k := by
  have hX1' : ∀ x ∈ X.map (rt E.g), ‖x.op‖ ≤ 1 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hX1 y hy
  have hX' : ∀ x ∈ X.map (rt E.g), x.t ∉ Set.Ioo (E.c - E.r) (E.c + E.r) := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (E.maps _ (hX y hy)).2
  have hz : ∀ s ∈ Set.Ioo (E.c - E.r) (E.c + E.r), Cl'.z (2 * E.c - s) = Cl'.z s ∧
      W (Cl'.z (2 * E.c - s)).re = W (Cl'.z s).re := fun s hs => by
    rw [E.sym s hs]; exact ⟨rfl, rfl⟩
  set F : (Fin k → Lab m) → ℂ := fun p => (∏ j, K' (p j)) *
    tctr Cl'.toContour (fun t => W (Cl'.z t).re) H (X.map (rt E.g) ++ bl (gblk A B) p) with hF
  have hFi : Integrable F (pnu (nu2 Cl' m) k) := integrable_prod_c hb hX1' fun _ => hK'
  have h0 : ∫ p, F p ∂pnu (nu2 Cl' m) k =
      ∫ p in Set.pi Set.univ fun _ => offS m E.c E.r, F p ∂pnu (nu2 Cl' m) k :=
    cut_term (w := fun t => W (Cl'.z t).re) hb E.inside hz hK' hf hX1' hX'
  have hr := Measure.restrict_pi_pi (fun _ : Fin k => nu2 Cl' m) fun _ => offS m E.c E.r
  have hmp := measurePreserving_pi (fun _ : Fin k => nu2 Cl m)
    (fun _ => (nu2 Cl' m).restrict (offS m E.c E.r)) (f := fun _ => E.g2) fun _ => E.g2_preserving
  have hFm : AEStronglyMeasurable F
      (Measure.pi fun _ : Fin k => (nu2 Cl' m).restrict (offS m E.c E.r)) := by
    rw [← hr]; exact hFi.aestronglyMeasurable.restrict
  have h3 := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hFm)
  rw [hmp.map_eq, ← hr, ← h0] at h3
  refine h3.trans (integral_congr_ae ?_)
  have h4 : ∀ᵐ p ∂pnu (nu2 Cl m) k, ∀ j : Fin k, K' (E.g2 (p j)) = K (p j) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => nu2 Cl m) j).ae hKK
  filter_upwards [h4, ae_labels (Cl := Cl) (m := m) ∅ k] with p a1 a2
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => a1 j)
    (E.tctr_g2 hX fun j => (a2.1 j).2.2.2)

/-- **The functionals agree** for a kernel that changes sign between the branches of the excursion
    and restricts to `K` on `Cl`. -/
theorem move {W : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {A : Fin m → Matrix n n ℂ} {b : ℝ}
    (hb : Base (tctr Cl'.toContour (fun t => W (Cl'.z t).re) H) (gblk (fun α => (A α)ᴴ) A)
      (nu2 Cl' m) b) {K K' : Lab m → ℂ} (hK' : Integrable K' (nu2 Cl' m))
    (hf : FlipK Cl' E.c E.r K') (hKK : ∀ᵐ y ∂nu2 Cl m, K' (E.g2 y) = K y) {X : List (Ins n)}
    (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hX : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) :
    rPhi Cl' W H A K' (X.map (rt E.g)) = rPhi Cl W H A K X :=
  tsum_congr fun k => congrArg (fun x => (k.factorial : ℂ)⁻¹ * x)
    (E.move_term hb hK' hf hKK hX1 hX k)

/-! ### Discrete baths -/

lemma level_move {y : Lab m} (h1 : y.1.1 ∈ Set.Icc Cl.a Cl.b) (h2 : y.2.1 ∈ Set.Icc Cl.a Cl.b)
    (ω : ℝ) : level Cl' ((E.g2 y).1.1, (E.g2 y).2.1) ω = level Cl (y.1.1, y.2.1) ω := by
  show level Cl' (E.g y.1.1, E.g y.2.1) ω = _
  simp only [level, E.z_eq _ h1, E.z_eq _ h2, E.β_eq, E.mono.le_iff_le]

/-- The order of two points does not change if the one closer to the tip moves. -/
lemma le_mirr {c s s' : ℝ} (h : |s - c| < |s' - c|) :
    (s' ≤ 2 * c - s ↔ s' ≤ s) ∧ (2 * c - s ≤ s' ↔ s ≤ s') := by
  have h1 := le_abs_self (s - c)
  have h2 := neg_abs_le (s - c)
  rcases lt_abs.mp h with h3 | h3
  · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith,
      fun _ => by linarith⟩⟩
  · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith,
      fun _ => by linarith⟩⟩

/-- **The kernel of a discrete bath changes sign between the branches of an excursion.** -/
lemma flip_bath {f : Fin m → ℝ → ℂ} (hf : ∀ α, ∀ s ∈ Set.Ioo (E.c - E.r) (E.c + E.r),
    f α (2 * E.c - s) = f α s) {q : ℕ} (ω : Fin q → ℝ) (V : Fin m → Fin q → ℂ) :
    FlipK Cl' E.c E.r (cpl f (bathKer Cl' ω V)) := by
  have h1 : ∀ᵐ x ∂nu1 Cl' m, x.1 ∈ Set.Ioo (E.c - E.r) (E.c + E.r) →
      Cl'.dz (2 * E.c - x.1) = -Cl'.dz x.1 := Measure.quasiMeasurePreserving_fst.ae E.dz_flip
  constructor
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with y hy hin hlt
    have e : ∀ p, level Cl' (2 * E.c - y.1.1, y.2.1) (ω p) = level Cl' (y.1.1, y.2.1) (ω p) :=
      fun p => by simp only [level, E.sym _ hin, (le_mirr hlt).1]
    simp only [cpl, bathKer, flb, mirr_in hin, hf _ _ hin, hy hin, e]
    ring
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1] with y hy hin hlt
    have e : ∀ p, level Cl' (y.1.1, 2 * E.c - y.2.1) (ω p) = level Cl' (y.1.1, y.2.1) (ω p) :=
      fun p => by simp only [level, E.sym _ hin, (le_mirr hlt).2]
    simp only [cpl, bathKer, flb, mirr_in hin, hf _ _ hin, hy hin, e]
    ring

/-- **An excursion of the contour does not change the functional at the kernels of discrete baths**
    with driven couplings: `f` on `Cl` and `f'` on `Cl'` are the same couplings, and equal on the
    two branches of the excursion. -/
theorem bath {W : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ} {A : Fin m → Matrix n n ℂ} {b : ℝ}
    (hb : Base (tctr Cl'.toContour (fun t => W (Cl'.z t).re) H) (gblk (fun α => (A α)ᴴ) A)
      (nu2 Cl' m) b) {f f' : Fin m → ℝ → ℂ} (hm' : ∀ α, Measurable (f' α))
    (hf1 : ∀ α s, ‖f' α s‖ ≤ 1) (hff : ∀ᵐ s ∂cm Cl, ∀ α, f' α (E.g s) = f α s)
    (hf : ∀ α, ∀ s ∈ Set.Ioo (E.c - E.r) (E.c + E.r), f' α (2 * E.c - s) = f' α s)
    {q : ℕ} (ω : Fin q → ℝ) (V : Fin m → Fin q → ℂ) {X : List (Ins n)}
    (hX1 : ∀ x ∈ X, ‖x.op‖ ≤ 1) (hX : ∀ x ∈ X, x.t ∈ Set.Icc Cl.a Cl.b) :
    rPhi Cl' W H A (cpl f' (bathKer Cl' ω V)) (X.map (rt E.g)) =
      rPhi Cl W H A (cpl f (bathKer Cl ω V)) X := by
  refine E.move hb (integrable_cpl hm' hf1 (integrable_bathKer Cl' ω V)) (E.flip_bath hf ω V) ?_
    hX1 hX
  have h1 : ∀ᵐ x ∂nu1 Cl m, (Cl'.dz (E.g x.1) = Cl.dz x.1 ∧ ∀ α, f' α (E.g x.1) = f α x.1) ∧
      x.1 ∈ Set.Ioo Cl.a Cl.b :=
    Measure.quasiMeasurePreserving_fst.ae ((E.dz_eq.and hff).and (ae_mem Cl))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h1] with y a1 a2
  have e := E.level_move (m := m) (y := y) ⟨a1.2.1.le, a1.2.2.le⟩ ⟨a2.2.1.le, a2.2.2.le⟩
  show f' y.1.2 (E.g y.1.1) * conj (f' y.2.2 (E.g y.2.1)) *
    (-(Cl'.dz (E.g y.1.1) * Cl'.dz (E.g y.2.1)) *
      ∑ p, V y.1.2 p * conj (V y.2.2 p) *
        level Cl' ((E.g2 y).1.1, (E.g2 y).2.1) (ω p)) = _
  simp only [a1.1.1, a2.1.1, a1.1.2, a2.1.2, e]
  rfl

end Exc

end

end ImpurityComplexity.Hyb
