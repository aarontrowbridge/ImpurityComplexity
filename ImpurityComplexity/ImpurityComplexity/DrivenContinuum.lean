import ImpurityComplexity.DrivenRefine

/-! # Continuous baths with moving levels

A continuous bath `Γ` whose level `x` has energy `ε x v` at time `v`, one fold, driven impurity.
Its correlator is the limit over discrete baths with Lipschitz levels that reproduce the driven
kernel `J(s, s', u)` (`IsDrivenCorrC`); it exists and is unique (`exists_corrC`,
`IsDrivenCorrC.unique`). Auxiliary modes with frequencies frozen on `N` steps per leg that
reproduce `J` to `η` give it to `4 η W² + 2 ℓ (1 + b) T² / N` (`continuum_moving`); for
rescaled bands one rule with `O(log² (1/ε))` nodes serves all drives (`band_moving`).
-/

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Thermofield Sectorial DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m L : ℕ} {β : ℝ} {J : Type*} [Fintype J] [LinearOrder J] (G' : Fam J m)

/-- Generator of the impurity and auxiliary modes in real time, with frequencies `w`. -/
noncomputable def auxGenD (β : ℝ) (h : IOp m) (lam : Fin m → ℂ) (w : J → ℂ) :
    Matrix (AuxIx m J) (AuxIx m J) ℂ :=
  ext _ (lgen true h) + ∑ k, (G'.tune w).z true k • (efd (sp (pp m)) k * ef (sp (pp m)) k) +
    ∑ c : Fin (4 * m), ext _ (cl lam true (dec c) •
        eo (dd (dec c).2 (dag (dec c).1)) (lft (dec c).1) true) *
      (∑ k, G'.fv (Fam.ty (dec c).1) (dec c).2 1 0 0 k • ef (sp (pp m)) k +
        ∑ k, G'.y β true (dec c).1 (dec c).2 k • efd (sp (pp m)) k)

/-- Evolution along the driven contour. -/
noncomputable def auxProdD (β : ℝ) (h₀ : IOp m) (l : List (Step m × (J → ℂ))) :
    Matrix (AuxIx m J) (AuxIx m J) ℂ :=
  l.foldr (fun s Y => ext _ (eo s.1.A s.1.left s.1.o) *
      exp ((s.1.t : ℂ) • auxGenD G' β s.1.h s.1.lam s.2) * Y)
    (ext _ (eo 1 true false) * exp ((β : ℂ) • auxGen G' β false h₀ fun _ => 1) * 1)

noncomputable def auxValD (β : ℝ) (h₀ : IOp m) (l : List (Step m × (J → ℂ))) : ℂ :=
  fn (vac _ (vc 1)) (vac _ (vc 1)) (auxProdD G' β h₀ l)

lemma smallD_eq_aux (D : DiscreteModel m L) (h₀ : IOp m) (H : pp m * h₀ = h₀ * pp m) (hβ : 0 ≤ β)
    (l : List (DStep m L J)) :
    smallD D G' β h₀ H hβ l = auxValD G' β h₀ (l.map fun s => (s.toStep, s.w)) := by
  have e : full ((contourD D G' l h₀ H hβ).map segS) =
      auxProdD G' β h₀ (l.map fun s => (s.toStep, s.w)) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      have : full ((contourD D G' (s :: l) h₀ H hβ).map segS) =
        ext _ (eo s.A s.left s.o) * exp ((s.t : ℂ) • auxGenD G' β s.h s.lam s.w) *
          full ((contourD D G' l h₀ H hβ).map segS) := rfl
      rw [this, ih]; rfl
  rw [smallD, e, auxValD]
  show fn (vac _ (vc 1 ᵥ* Jb D β)) _ _ = _
  rw [trace_Jb]; rfl


/-! ## Steps with auxiliary frequencies -/

/-- A step with the frequencies of the auxiliary modes. -/
abbrev AStep (m : ℕ) (I : Type*) := Step m × (I → ℂ)

section astep
variable {I : Type*}

/-- Duration of the steps `l`. -/
def durA (l : List (AStep m I)) : ℝ := (l.map fun x => x.1.t).sum

lemma durA_cons (x : AStep m I) (l : List (AStep m I)) : durA (x :: l) = x.1.t + durA l := by
  simp [durA]

lemma durA_append (l l' : List (AStep m I)) : durA (l ++ l') = durA l + durA l' := by
  simp [durA]

lemma durA_nonneg (l : List (AStep m I)) : 0 ≤ durA l := List.sum_nonneg (by
  intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.1.t_nonneg)

/-- Phases of the steps `l` at time `s`, latest step first. -/
noncomputable def phA : List (AStep m I) → ℝ → I → ℂ
  | [], _ => 0
  | x :: r, s => phA r s + ((min (max (s - durA r) 0) x.1.t : ℝ) : ℂ) • x.2

lemma phase_eq_phA (f : DStep m L J → I → ℂ) :
    ∀ (d : List (DStep m L J)) (s : ℝ), phase f d s = phA (d.map fun x => (x.toStep, f x)) s
  | [], _ => rfl
  | x :: r, s => by
    have e : dur r = durA (r.map fun x => (x.toStep, f x)) := by
      simp [dur, durA, Function.comp_def]
    rw [phase, List.map_cons, phA, phase_eq_phA f r s, e]

lemma phA_append (l l' : List (AStep m I)) (s : ℝ) :
    phA (l ++ l') s = phA l' s + phA l (s - durA l') := by
  induction l generalizing s with
  | nil => simp [phA]
  | cons x l ih =>
    rw [List.cons_append, phA, phA, ih, durA_append, add_assoc, sub_sub, add_comm (durA l)]

lemma clamp_add {s D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    min (max s 0) D + min (max (s - D) 0) t = min (max s 0) (t + D) := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; simp [hD, ht]; positivity
  rcases le_total s D with h' | h'
  · rw [max_eq_left h, max_eq_right (by linarith), min_eq_left h', min_eq_left ht,
      min_eq_left (by linarith : s ≤ t + D)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith), min_eq_right h']
    rcases le_total (s - D) t with h'' | h''
    · rw [min_eq_left h'', min_eq_left (by linarith)]; ring
    · rw [min_eq_right h'', min_eq_right (by linarith)]; ring

lemma phA_const {w : I → ℂ} : ∀ (ys : List (AStep m I)), (∀ y ∈ ys, y.2 = w) → ∀ s,
    phA ys s = ((min (max s 0) (durA ys) : ℝ) : ℂ) • w
  | [], _, s => by simp [phA, durA]
  | y :: ys, h, s => by
    rw [phA, phA_const ys (fun y hy => h y (List.mem_cons_of_mem _ hy)) s,
      h y List.mem_cons_self, ← add_smul, ← Complex.ofReal_add,
      clamp_add (durA_nonneg ys) y.1.t_nonneg, durA_cons]

/-- `l` is `l'` with some constant steps cut into pieces with the same drive and frequencies. -/
inductive Split : List (AStep m I) → List (AStep m I) → Prop
  | nil : Split [] []
  | keep (x : AStep m I) {l l' : List (AStep m I)} : Split l l' → Split (x :: l) (x :: l')
  | grp (x : AStep m I) (ys : List (AStep m I)) {l l' : List (AStep m I)} :
      (∀ y ∈ ys, y.1.h = x.1.h ∧ y.1.lam = x.1.lam ∧ y.2 = x.2 ∧ y.1.A = 1 ∧ y.1.left = true ∧
        y.1.o = false) → x.1.A = 1 → x.1.left = true → x.1.o = false → durA ys = x.1.t →
      Split l l' → Split (ys ++ l) (x :: l')

namespace Split

lemma durA_eq {l l' : List (AStep m I)} (h : Split l l') : durA l = durA l' := by
  induction h with
  | nil => rfl
  | keep x _ ih => rw [durA_cons, durA_cons, ih]
  | grp x ys _ _ _ _ ht _ ih => rw [durA_append, durA_cons, ih, ht]

lemma phA_eq {l l' : List (AStep m I)} (h : Split l l') (s : ℝ) : phA l s = phA l' s := by
  induction h generalizing s with
  | nil => rfl
  | keep x hs ih => rw [phA, phA, ih, hs.durA_eq]
  | grp x ys hy _ _ _ ht hs ih =>
    rw [phA_append, phA, ih, hs.durA_eq, phA_const ys (fun y hy' => (hy y hy').2.2.1), ht]

end Split

end astep

lemma eo_one : eo (1 : IOp m) true false = 1 := by
  unfold eo eop; simp [sl_one]

lemma auxProdD_split {l l' : List (AStep m J)} (h : Split l l') (h₀ : IOp m) :
    auxProdD G' β h₀ l = auxProdD G' β h₀ l' := by
  set F : AStep m J → Matrix (AuxIx m J) (AuxIx m J) ℂ → Matrix (AuxIx m J) (AuxIx m J) ℂ :=
    fun s Y => ext _ (eo s.1.A s.1.left s.1.o) * exp ((s.1.t : ℂ) •
        auxGenD G' β s.1.h s.1.lam s.2) * Y
  have key : ∀ Y, l.foldr F Y = l'.foldr F Y := by
    induction h with
    | nil => exact fun _ => rfl
    | keep x _ ih => intro Y; rw [List.foldr_cons, List.foldr_cons, ih]
    | grp x ys hy hA hl ho ht _ ih =>
      intro Y
      rw [List.foldr_append, ih, List.foldr_cons]
      set X := auxGenD G' β x.1.h x.1.lam x.2
      have hg : ∀ (zs : List (AStep m J)), (∀ y ∈ zs, y.1.h = x.1.h ∧ y.1.lam = x.1.lam ∧
          y.2 = x.2 ∧ y.1.A = 1 ∧ y.1.left = true ∧ y.1.o = false) → ∀ Z,
          zs.foldr F Z = exp ((durA zs : ℂ) • X) * Z := by
        intro zs
        induction zs with
        | nil => intro _ Z; simp [durA]
        | cons y zs ihz =>
          intro hz Z
          obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hz y List.mem_cons_self
          rw [List.foldr_cons, ihz (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
          show ext _ (eo y.1.A y.1.left y.1.o) * exp ((y.1.t : ℂ) •
              auxGenD G' β y.1.h y.1.lam y.2) *
            (exp ((durA zs : ℂ) • X) * Z) = _
          rw [e1, e2, e3, e4, e5, e6, eo_one, ext_one, Matrix.one_mul, ← Matrix.mul_assoc,
            ← exp_add_commute (((Commute.refl X).smul_left _).smul_right _), ← add_smul,
            durA_cons]
          push_cast; rfl
      rw [hg ys hy]
      show _ = ext _ (eo x.1.A x.1.left x.1.o) * exp ((x.1.t : ℂ) • X) * _
      rw [hA, hl, ho, eo_one, ext_one, Matrix.one_mul, ht]
  exact key _


/-! ## Phases of slowly varying rates -/

section track
variable {I : Type*}

lemma phA_top : ∀ (r : List (AStep m I)) {s : ℝ}, durA r ≤ s → phA r s = phA r (durA r)
  | [], _, _ => rfl
  | x :: r, s, hs => by
    rw [durA_cons] at hs
    have ht := x.1.t_nonneg
    have hr := durA_nonneg r
    have e1 : min (max (s - durA r) 0) x.1.t = x.1.t :=
      min_eq_right (le_max_of_le_left (by linarith))
    have e2 : min (max (durA (x :: r) - durA r) 0) x.1.t = x.1.t :=
      min_eq_right (le_max_of_le_left (by rw [durA_cons]; linarith))
    simp only [phA]
    rw [phA_top r (by linarith), phA_top r (s := durA (x :: r)) (by rw [durA_cons]; linarith),
      e1, e2]

/-- The rates of the steps `l`, placed after time `o`, stay within `δ` of `F` on their pieces. -/
def Tr (i : I) (F : ℝ → ℂ) (δ : ℝ) : ℝ → List (AStep m I) → Prop
  | _, [] => True
  | o, x :: r => (∀ v ∈ Set.Ioc (o + durA r) (o + durA r + x.1.t), ‖x.2 i - F v‖ ≤ δ) ∧
      Tr i F δ o r

lemma Tr.append {i : I} {F : ℝ → ℂ} {δ o : ℝ} {l' : List (AStep m I)} :
    ∀ {l : List (AStep m I)}, Tr i F δ (o + durA l') l → Tr i F δ o l' → Tr i F δ o (l ++ l')
  | [], _, h' => h'
  | x :: l, ⟨h1, h2⟩, h' => ⟨fun v hv => by
      have e : durA (l.append l') = durA l + durA l' := durA_append l l'
      obtain ⟨a, b⟩ := hv
      rw [e] at a b
      exact h1 v ⟨by linarith, by linarith⟩, Tr.append h2 h'⟩

/-- **Phases of slowly varying rates.** If the rates stay within `δ` of `F`, the phase at time
    `s` is within `δ s` of `∫₀ˢ F`. -/
lemma phA_track {i : I} {F : ℝ → ℂ} (hF : Continuous F) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ l : List (AStep m I), Tr i F δ 0 l → ∀ s, 0 ≤ s → s ≤ durA l →
      ‖phA l s i - ∫ v in (0 : ℝ)..s, F v‖ ≤ δ * s
  | [], _, s, h0, h1 => by
    have : s = 0 := le_antisymm (by simpa [durA] using h1) h0
    subst this; simp [phA]
  | x :: r, ⟨hx, hr⟩, s, h0, h1 => by
    have hD := durA_nonneg r
    rcases le_total s (durA r) with hs | hs
    · have e : min (max (s - durA r) 0) x.1.t = 0 := by
        rw [max_eq_right (by linarith)]; exact min_eq_left x.1.t_nonneg
      simp only [phA, e, Complex.ofReal_zero, zero_smul, add_zero]
      exact phA_track hF hδ r hr s h0 hs
    · rw [durA_cons] at h1
      have e : min (max (s - durA r) 0) x.1.t = s - durA r := by
        rw [max_eq_left (by linarith)]; exact min_eq_left (by linarith)
      have ih := phA_track hF hδ r hr (durA r) hD le_rfl
      have hi : ∀ a b : ℝ, IntervalIntegrable F MeasureTheory.volume a b :=
        fun a b => hF.intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (durA r)) (hi (durA r) s)]
      simp only [phA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
      rw [phA_top r hs]
      have h2 : ‖((s - durA r : ℝ) : ℂ) * x.2 i - ∫ v in durA r..s, F v‖ ≤ δ * (s - durA r) := by
        have e2 : ((s - durA r : ℝ) : ℂ) * x.2 i = ∫ v in durA r..s, x.2 i := by
          rw [intervalIntegral.integral_const, Complex.real_smul]
        rw [e2, ← intervalIntegral.integral_sub intervalIntegrable_const (hi _ _)]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := durA r) (b := s)
          (C := δ) (f := fun v => x.2 i - F v) fun v hv => by
            rw [Set.uIoc_of_le hs] at hv
            exact hx v ⟨by simpa using hv.1, by simp only [zero_add]; linarith [hv.2]⟩
        rwa [abs_of_nonneg (by linarith)] at this
      calc _ = ‖(phA r (durA r) i - ∫ v in (0 : ℝ)..durA r, F v) +
            (((s - durA r : ℝ) : ℂ) * x.2 i - ∫ v in durA r..s, F v)‖ := by congr 1; ring
        _ ≤ δ * durA r + δ * (s - durA r) := norm_add_le_of_le ih h2
        _ = δ * s := by ring

lemma phA_im (i : I) : ∀ l : List (AStep m I), (∀ x ∈ l, (x.2 i).im = 0) → ∀ s,
    (phA l s i).im = 0
  | [], _, _ => by simp [phA]
  | x :: r, h, s => by
    have h1 := phA_im i r (fun x hx => h x (List.mem_cons_of_mem _ hx)) s
    have h2 := h x List.mem_cons_self
    simp only [phA, Pi.add_apply, Pi.smul_apply, Complex.add_im, h1, zero_add]
    simp [Complex.mul_im, h2]

end track


/-! ## The steps of the legs -/

/-- Duration of the legs `l`. -/
def durL (l : List (Leg m)) : ℝ := (l.map Leg.t).sum

lemma durL_cons (g : Leg m) (l : List (Leg m)) : durL (g :: l) = g.t + durL l := by simp [durL]

lemma durL_nonneg (l : List (Leg m)) : 0 ≤ durL l := List.sum_nonneg (by
  intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)

/-- The legs `l` with bath levels `E v` at global time `v`, counted from the start of real time. -/
def lift (E : ℝ → Fin L → ℝ) : List (Leg m) → List (LLeg m L)
  | [] => []
  | g :: r => ⟨g, fun s => E (durL r + s)⟩ :: lift E r

/-- `k` constant steps of length `τ` of the leg `g` that starts at global time `o`, with the global
    times of their left ends. -/
def asched (g : Leg m) (o τ : ℝ) (hτ : 0 ≤ τ) : ℕ → List (Step m × ℝ)
  | 0 => []
  | k + 1 => (⟨g.h (k * τ), g.lam (k * τ), τ, 1, true, false, g.h_even _, g.lam_le _, hτ,
      by simp [sg]⟩, o + k * τ) :: asched g o τ hτ k

/-- `N` constant steps for each leg, with the global times of their left ends. -/
noncomputable def sched (N : ℕ) : List (Leg m) → List (Step m × ℝ)
  | [] => []
  | g :: r => ((g.last, durL r + 0) :: asched g (durL r) (g.t / N)
      (div_nonneg g.t_nonneg N.cast_nonneg) N) ++ sched N r

/-- **The auxiliary steps**: `N` constant steps for each leg, on which the auxiliary frequencies
    are `W v`, `v` the global time of the left end. -/
noncomputable def coarse {I : Type*} (N : ℕ) (W : ℝ → I → ℂ) (l : List (Leg m)) :
    List (AStep m I) :=
  (sched N l).map fun x => (x.1, W x.2)

lemma asched_fst (g : Leg m) (o τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ k, (asched g o τ hτ k).map Prod.fst = g.steps τ hτ k
  | 0 => rfl
  | k + 1 => by rw [asched, List.map_cons, asched_fst g o τ hτ k]; rfl

/-- The drive of the auxiliary steps is `Leg.refine N`. -/
lemma coarse_fst {I : Type*} (N : ℕ) (W : ℝ → I → ℂ) :
    ∀ l : List (Leg m), (coarse N W l).map Prod.fst = l.flatMap (Leg.refine N)
  | [] => rfl
  | g :: r => by
    have := coarse_fst N W r
    simp only [coarse, List.map_map] at this ⊢
    rw [sched, List.map_append, List.flatMap_cons, ← this, List.map_cons, Leg.refine,
      ← asched_fst g (durL r) _ _ N]
    rfl

namespace LLeg

/-- `k` constant steps of length `τ`: step `j` has the drive of time `a j`, the levels of time
    `b j` and the auxiliary frequencies `w (c j)`. -/
def wsteps (g : LLeg m L) (w : ℝ → J → ℂ) (τ : ℝ) (hτ : 0 ≤ τ) (a b c : ℕ → ℝ) :
    ℕ → List (DStep m L J)
  | 0 => []
  | k + 1 => ⟨⟨⟨g.h (a k), g.lam (a k), τ, 1, true, false, g.h_even _, g.lam_le _, hτ,
      by simp [sg]⟩, g.e (b k)⟩, w (c k)⟩ :: wsteps g w τ hτ a b c k

/-- `N M` constant steps: drive frozen at the left ends of `N` groups of `M`, levels at the left
    ends of the steps. -/
noncomputable def cfine (N M : ℕ) (g : LLeg m L) : List (LStep m L) :=
  g.last :: g.steps (g.t / (N * M : ℕ)) (div_nonneg g.t_nonneg (Nat.cast_nonneg _))
    (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ))) (N * M)

/-- `cfine`, with the auxiliary frequencies `w` frozen like the drive. -/
noncomputable def wfine (N M : ℕ) (w : ℝ → J → ℂ) (g : LLeg m L) : List (DStep m L J) :=
  ⟨g.last, w 0⟩ :: g.wsteps w (g.t / (N * M : ℕ)) (div_nonneg g.t_nonneg (Nat.cast_nonneg _))
    (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ)))
    (fun j => (j / M : ℕ) * (g.t / N)) (N * M)

end LLeg

/-- The bath steps with levels `E` and auxiliary frequencies `W`. -/
noncomputable def dfine (N M : ℕ) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    List (Leg m) → List (DStep m L J)
  | [] => []
  | g :: r => LLeg.wfine N M (fun s => W (durL r + s)) ⟨g, fun s => E (durL r + s)⟩ ++
      dfine N M E W r

section wsteps
variable (g : LLeg m L) (w : ℝ → J → ℂ) (τ : ℝ) (hτ : 0 ≤ τ)

lemma wsteps_toLStep (a b c : ℕ → ℝ) :
    ∀ k, (g.wsteps w τ hτ a b c k).map (·.toLStep) = g.steps τ hτ a b k
  | 0 => rfl
  | k + 1 => by
    rw [LLeg.wsteps, List.map_cons, wsteps_toLStep a b c k]
    rfl

lemma wsteps_add (a b c : ℕ → ℝ) (n : ℕ) : ∀ j, g.wsteps w τ hτ a b c (n + j) =
    g.wsteps w τ hτ (fun i => a (n + i)) (fun i => b (n + i)) (fun i => c (n + i)) j ++
      g.wsteps w τ hτ a b c n
  | 0 => rfl
  | j + 1 => by
    rw [← add_assoc, LLeg.wsteps, wsteps_add a b c n j, LLeg.wsteps, List.cons_append]

lemma mem_wsteps {a b c : ℕ → ℝ} {s : DStep m L J} : ∀ {k : ℕ}, s ∈ g.wsteps w τ hτ a b c k →
    ∃ j < k, s.h = g.h (a j) ∧ s.lam = g.lam (a j) ∧ s.t = τ ∧ s.A = 1 ∧ s.left = true ∧
      s.o = false ∧ s.e = g.e (b j) ∧ s.w = w (c j)
  | 0, h => by simp [LLeg.wsteps] at h
  | k + 1, h => by
    rw [LLeg.wsteps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, k.lt_succ_self, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, h⟩ := mem_wsteps h
      exact ⟨j, hj.trans k.lt_succ_self, h⟩

lemma durA_wsteps {I : Type*} (f : DStep m L J → I → ℂ) (a b c : ℕ → ℝ) :
    ∀ k, durA ((g.wsteps w τ hτ a b c k).map fun x => (x.toStep, f x)) = k * τ
  | 0 => by simp [durA, LLeg.wsteps]
  | k + 1 => by
    rw [LLeg.wsteps, List.map_cons, durA_cons, durA_wsteps f a b c k]; push_cast; ring

end wsteps

lemma dfine_toLStep (N M : ℕ) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    ∀ l : List (Leg m), (dfine N M E W l).map (·.toLStep) = (lift E l).flatMap (LLeg.cfine N M)
  | [] => rfl
  | g :: r => by
    rw [dfine, List.map_append, dfine_toLStep N M E W r, lift, List.flatMap_cons]
    congr 1
    rw [LLeg.wfine, List.map_cons, wsteps_toLStep]
    rfl

lemma durA_dfine {I : Type*} (N M : ℕ) (hN : N ≠ 0) (hM : M ≠ 0) (E : ℝ → Fin L → ℝ)
    (W : ℝ → J → ℂ) (f : DStep m L J → I → ℂ) :
    ∀ l : List (Leg m), durA ((dfine N M E W l).map fun x => (x.toStep, f x)) = durL l
  | [] => rfl
  | g :: r => by
    rw [dfine, List.map_append, durA_append, durA_dfine N M hN hM E W f r, LLeg.wfine,
      List.map_cons, durA_cons, durA_wsteps, durL_cons]
    have : ((N * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hN hM
    show 0 + _ + _ = _
    field_simp; ring

/-- **The fine steps split the auxiliary steps.** -/
lemma dfine_split (N M : ℕ) (hN : N ≠ 0) (hM : M ≠ 0) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    ∀ l : List (Leg m), Split ((dfine N M E W l).map fun x => (x.toStep, x.w)) (coarse N W l)
  | [] => Split.nil
  | g :: r => by
    have ih := dfine_split N M hN hM E W r
    simp only [coarse] at ih ⊢
    rw [dfine, sched, List.map_append, List.map_append, LLeg.wfine, List.map_cons,
      List.cons_append, List.map_cons, List.cons_append]
    rw [add_zero]
    refine Split.keep _ ?_
    set G : LLeg m L := ⟨g, fun s => E (durL r + s)⟩
    set w : ℝ → J → ℂ := fun s => W (durL r + s)
    have hτ : 0 ≤ g.t / ((N * M : ℕ) : ℝ) := div_nonneg g.t_nonneg (Nat.cast_nonneg _)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have key : ∀ k : ℕ, Split (((G.wsteps w (g.t / (N * M : ℕ)) hτ
        (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ)))
        (fun j => (j / M : ℕ) * (g.t / N)) (k * M)).map fun x => (x.toStep, x.w)) ++
          ((dfine N M E W r).map fun x => (x.toStep, x.w)))
        (((asched g (durL r) (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) k).map
          fun x => (x.1, W x.2)) ++ (sched N r).map fun x => (x.1, W x.2)) := by
      intro k
      induction k with
      | zero => simpa [LLeg.wsteps, asched] using ih
      | succ k ihk =>
        rw [add_mul, one_mul, wsteps_add, List.map_append, List.append_assoc, asched,
          List.map_cons, List.cons_append]
        refine Split.grp _ _ (fun y hy => ?_) rfl rfl rfl ?_ ihk
        · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, e1, e2, -, e4, e5, e6, -, e8⟩ := mem_wsteps G w _ hτ hy'
          have hd : (k * M + j) / M = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hM),
              Nat.div_eq_of_lt hj, zero_add]
          refine ⟨?_, ?_, ?_, e4, e5, e6⟩
          · show y'.h = g.h (k * (g.t / N)); rw [e1, hd]
          · show y'.lam = g.lam (k * (g.t / N)); rw [e2, hd]
          · show y'.w = W (durL r + k * (g.t / N)); rw [e8, hd]
        · rw [durA_wsteps]
          show (M : ℝ) * (g.t / ((N * M : ℕ) : ℝ)) = g.t / N
          push_cast; field_simp
    simpa using key N


/-! ## The phases along the steps -/

lemma durA_asched {I : Type*} (W : ℝ → I → ℂ) (g : Leg m) (o τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ k, durA ((asched g o τ hτ k).map fun x => (x.1, W x.2)) = k * τ
  | 0 => by simp [durA, asched]
  | k + 1 => by
    rw [asched, List.map_cons, durA_cons, durA_asched W g o τ hτ k]; push_cast; ring

lemma durA_coarse {I : Type*} {N : ℕ} (hN : N ≠ 0) (W : ℝ → I → ℂ) :
    ∀ l : List (Leg m), durA (coarse N W l) = durL l
  | [] => rfl
  | g :: r => by
    have := durA_coarse hN W r
    simp only [coarse] at this ⊢
    rw [sched, List.map_append, durA_append, this, List.map_cons, durA_cons, durA_asched,
      durL_cons]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    show 0 + _ + _ = _
    field_simp; ring

/-- The auxiliary steps follow `W`, if `W` is Lipschitz. -/
lemma coarse_track {I : Type*} {N : ℕ} (hN : N ≠ 0) (W : ℝ → I → ℂ) (i : I) {ℓ T : ℝ}
    (hℓ : 0 ≤ ℓ) (hW : ∀ v v', ‖W v i - W v' i‖ ≤ ℓ * |v - v'|) :
    ∀ l : List (Leg m), (∀ g ∈ l, g.t ≤ T) → Tr i (fun v => W v i) (ℓ * T / N) 0 (coarse N W l)
  | [], _ => trivial
  | g :: r, hl => by
    have ih := coarse_track hN W i hℓ hW r fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hgT := hl g List.mem_cons_self
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    simp only [coarse] at ih ⊢
    rw [sched, List.map_append]
    refine Tr.append ?_ ih
    rw [List.map_cons]
    refine ⟨fun v hv => ?_, ?_⟩
    · exfalso; obtain ⟨a, b⟩ := hv
      have : (g.last.t : ℝ) = 0 := rfl
      simp only [this, add_zero] at b; linarith
    · have hτ : 0 ≤ g.t / N := div_nonneg g.t_nonneg N.cast_nonneg
      have key : ∀ k, Tr i (fun v => W v i) (ℓ * T / N) (0 + durA (coarse N W r))
          ((asched g (durL r) (g.t / N) hτ k).map fun x => (x.1, W x.2)) := by
        intro k
        induction k with
        | zero => trivial
        | succ k ihk =>
          rw [asched, List.map_cons]
          refine ⟨fun v hv => ?_, ihk⟩
          rw [durA_asched, zero_add, durA_coarse hN] at hv
          obtain ⟨a, b⟩ := hv
          show ‖W (durL r + k * (g.t / N)) i - W v i‖ ≤ _
          refine (hW _ _).trans ?_
          rw [abs_of_nonpos (by linarith)]
          calc ℓ * -(durL r + k * (g.t / N) - v) ≤ ℓ * (g.t / N) := by gcongr; linarith
            _ ≤ ℓ * (T / N) := by gcongr
            _ = ℓ * T / N := by ring
      simpa [coarse] using key N

/-- The levels of the bath along the fine steps follow `E`. -/
lemma dfine_track {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ)
    (p : Fin L) {ℓ T : ℝ} (hℓ : 0 ≤ ℓ) (hE : ∀ v v', |E v p - E v' p| ≤ ℓ * |v - v'|) :
    ∀ l : List (Leg m), (∀ g ∈ l, g.t ≤ T) →
      Tr p (fun v => (E v p : ℂ)) (ℓ * T / (N * M : ℕ)) 0
        ((dfine N M E W l).map fun x => (x.toStep, fun q => (x.e q : ℂ)))
  | [], _ => trivial
  | g :: r, hl => by
    have ih := dfine_track hN hM E W p hℓ hE r fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hgT := hl g List.mem_cons_self
    have hK : (0 : ℝ) < (N * M : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero hN hM)
    rw [dfine, List.map_append]
    refine Tr.append ?_ ih
    rw [LLeg.wfine, List.map_cons]
    refine ⟨fun v hv => ?_, ?_⟩
    · exfalso; obtain ⟨a, b⟩ := hv
      have : ((⟨(⟨g, fun s => E (durL r + s)⟩ : LLeg m L).last, (fun s => W (durL r + s)) 0⟩ :
        DStep m L J).t : ℝ) = 0 := rfl
      rw [this, add_zero] at b; linarith
    · set G : LLeg m L := ⟨g, fun s => E (durL r + s)⟩
      have hτ : 0 ≤ g.t / ((N * M : ℕ) : ℝ) := div_nonneg g.t_nonneg (Nat.cast_nonneg _)
      have key : ∀ k, Tr p (fun v => (E v p : ℂ)) (ℓ * T / (N * M : ℕ))
          (0 + durA ((dfine N M E W r).map fun x => (x.toStep, fun q => (x.e q : ℂ))))
          ((G.wsteps (fun s => W (durL r + s)) (g.t / (N * M : ℕ)) hτ
            (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ)))
            (fun j => (j / M : ℕ) * (g.t / N)) k).map
              fun x => (x.toStep, fun q => (x.e q : ℂ))) := by
        intro k
        induction k with
        | zero => trivial
        | succ k ihk =>
          rw [LLeg.wsteps, List.map_cons]
          refine ⟨fun v hv => ?_, ihk⟩
          rw [durA_wsteps, zero_add, durA_dfine N M hN hM] at hv
          obtain ⟨a, b⟩ := hv
          show ‖((E (durL r + k * (g.t / (N * M : ℕ))) p : ℝ) : ℂ) - (E v p : ℂ)‖ ≤ _
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine (hE _ _).trans ?_
          rw [abs_of_nonpos (by linarith)]
          have : (⟨(⟨⟨g.h ((k / M : ℕ) * (g.t / N)), g.lam ((k / M : ℕ) * (g.t / N)),
              g.t / (N * M : ℕ), 1, true, false, g.h_even _, g.lam_le _, hτ, by simp [sg]⟩,
              G.e (k * (g.t / (N * M : ℕ)))⟩ : LStep m L), (fun s => W (durL r + s))
              ((k / M : ℕ) * (g.t / N))⟩ : DStep m L J).t = g.t / (N * M : ℕ) := rfl
          rw [this] at b
          calc ℓ * -(durL r + k * (g.t / (N * M : ℕ)) - v) ≤ ℓ * (g.t / (N * M : ℕ)) := by
                gcongr; linarith
            _ ≤ ℓ * (T / (N * M : ℕ)) := by gcongr
            _ = ℓ * T / (N * M : ℕ) := by ring
      exact key (N * M)


/-! ## Freezing the drive on groups of steps -/

section near
variable (D : DiscreteModel m L)

/-- On one leg, freezing the drive in groups of `M` steps costs `ℓ (1 + b) t² / N`. -/
lemma prod_cfine_sub {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    {g : LLeg m L} (hg : g.toLeg.Good ℓ) :
    ‖prodL (stepH D g (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ))))
        (g.t / (N * M : ℕ)) (N * M) -
      prodL (stepH D g (fun j => j * (g.t / (N * M : ℕ))) (fun j => j * (g.t / (N * M : ℕ))))
        (g.t / (N * M : ℕ)) (N * M)‖ ≤ ℓ * (1 + b) * g.t ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hH := herm_stepH D hg.1
  refine (prodL_sub_le (hH _ _) (hH _ _) (div_nonneg g.t_nonneg (Nat.cast_nonneg _)) (N * M)
    (κ := ℓ * (1 + b) * (g.t / N)) fun j hj => ?_).trans_eq ?_
  · obtain ⟨g1, g2, g3⟩ := grid g.t_nonneg hN hM hj
    simp only [stepH]
    rw [HL_sub, sub_self, Hlev_zero, add_zero]
    refine (legH_lip D hg hℓ hb _ g2 _ g1).trans ?_
    rw [abs_sub_comm]
    gcongr
  · rw [Nat.cast_mul]; field_simp

/-- **Freezing the drive on groups of `M` steps** costs `ℓ (1 + b) T² / N`, uniformly in the
    levels. -/
lemma near_cfine {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (ρ : Matrix (Occ m L) (Occ m L) ℂ) : ∀ l : List (LLeg m L), (∀ g ∈ l, g.toLeg.Good ℓ) →
      Near ρ (ℓ * (1 + b) * (l.map fun g => g.t).sum ^ 2 / N)
        (stateL D (l.flatMap (LLeg.cfine N M)) ρ) (stateL D (l.flatMap (LLeg.refine (N * M))) ρ)
  | [], _ => by
    have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
    exact ⟨1, 1, 1, 1, by simp [stateL], by simp [stateL], h0, h0, h0, h0, by simp, by simp⟩
  | g :: l, hl => by
    have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
    have hg := hl g List.mem_cons_self
    have h1 := near_cfine hℓ hb hN hM ρ l fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have ht : 0 ≤ (l.map fun g => g.t).sum := List.sum_nonneg (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg)
    rw [List.flatMap_cons, List.flatMap_cons, LLeg.cfine, LLeg.refine, List.cons_append,
      List.cons_append, stateL_last, stateL_last, stateL_steps D hg.1, stateL_steps D hg.1,
      List.map_cons, List.sum_cons]
    exact ((h1.conj (norm_prodL (herm_stepH D hg.1 _ _) _ _)
      (norm_prodL (herm_stepH D hg.1 _ _) _ _) (prod_cfine_sub D hℓ hb hN hM hg)).mono
        (steps_arith hℓ hb0 ht g.t_nonneg N.cast_nonneg)).act _ hg.2.1

end near


/-! ## Exchanging a bath with moving levels -/

/-- The driven kernel of the bath `D` whose level `p` has energy `E v p` at time `v`:
    `∑ a b g_u(ε(0)) e^{-i ∫_{s'}^s E}`. -/
noncomputable def kerB (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (β : ℝ) (α α' : Fin m)
    (s s' u : ℝ) : ℂ :=
  (physFam D).KD β α α' (fun p => ((Rescaled.prim (fun v => E v p) s -
    Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) u

/-- The levels `E` are Lipschitz in time with constant `ℓ`. -/
def LevLip (E : ℝ → Fin L → ℝ) (ℓ : ℝ) : Prop := ∀ p v v', |E v p - E v' p| ≤ ℓ * |v - v'|

/-- **The auxiliary correlator with driven frequencies.** -/
noncomputable def auxCorrD (β : ℝ) (h₀ : IOp m) (l : List (AStep m J)) : ℂ :=
  auxValD G' β h₀ l / auxValD G' β h₀ []

lemma Leg.Good.mono {g : Leg m} {ℓ ℓ' : ℝ} (h : g.Good ℓ) (hℓ : ℓ ≤ ℓ') : g.Good ℓ' := by
  refine ⟨h.1, h.2.1, fun s hs s' hs' => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 s hs s' hs'
  have := abs_nonneg (s - s')
  exact ⟨h1.trans (by gcongr), fun α => (h2 α).trans (by gcongr)⟩

lemma lift_t (E : ℝ → Fin L → ℝ) :
    ∀ l : List (Leg m), ((lift E l).map fun g => g.t).sum = durL l
  | [] => rfl
  | g :: r => by rw [lift, List.map_cons, List.sum_cons, lift_t E r, durL_cons]

lemma lift_good {E : ℝ → Fin L → ℝ} {ℓ ℓE : ℝ} (hE : LevLip E ℓE) :
    ∀ l : List (Leg m), (∀ g ∈ l, g.Good ℓ) → ∀ g ∈ lift E l, g.Good (max ℓ ℓE)
  | [], _ => by simp [lift]
  | g :: r, hl => by
    intro G hG
    rw [lift, List.mem_cons] at hG
    rcases hG with rfl | hG
    · refine ⟨(hl g List.mem_cons_self).mono (le_max_left _ _), fun s _ s' _ p => ?_⟩
      refine (hE p _ _).trans ?_
      rw [add_sub_add_left_eq_sub]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    · exact lift_good hE r (fun g hg => hl g (List.mem_cons_of_mem _ hg)) G hG

lemma lift_toLeg (E : ℝ → Fin L → ℝ) {ℓ : ℝ} :
    ∀ l : List (Leg m), (∀ g ∈ l, g.Good ℓ) → ∀ g ∈ lift E l, g.toLeg.Good ℓ
  | [], _ => by simp [lift]
  | g :: r, hl => by
    intro G hG
    rw [lift, List.mem_cons] at hG
    rcases hG with rfl | hG
    · exact hl g List.mem_cons_self
    · exact lift_toLeg E r (fun g hg => hl g (List.mem_cons_of_mem _ hg)) G hG

lemma dfine_ok {N M : ℕ} (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) {ℓ : ℝ} :
    ∀ l : List (Leg m), (∀ g ∈ l, g.Good ℓ) →
      ∀ s ∈ dfine N M E W l, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1
  | [], _ => by simp [dfine]
  | g :: r, hl => by
    intro s hs
    have hg := hl g List.mem_cons_self
    rw [dfine, List.mem_append, LLeg.wfine, List.mem_cons] at hs
    rcases hs with (rfl | hs) | hs
    · exact ⟨hg.1 0, hg.2.1⟩
    · obtain ⟨j, -, e1, -, -, e4, -⟩ := mem_wsteps _ _ _ _ hs
      rw [e1, e4]; exact ⟨hg.1 _, norm_one_matrix_le⟩
    · exact dfine_ok E W r (fun g hg => hl g (List.mem_cons_of_mem _ hg)) s hs

lemma dur_eq_durA {I : Type*} (f : DStep m L J → I → ℂ) (d : List (DStep m L J)) :
    dur d = durA (d.map fun x => (x.toStep, f x)) := by
  simp [dur, durA, Function.comp_def]

lemma prim_eq (f : ℝ → ℝ) (s : ℝ) :
    ∫ v in (0 : ℝ)..s, (f v : ℂ) = ((Rescaled.prim f s : ℝ) : ℂ) :=
  intervalIntegral.integral_ofReal

/-- **A bath with moving levels can be exchanged for auxiliary modes, kernel form.** Let the
    drive be Lipschitz with constant `ℓ` and the levels `E` Lipschitz in time. If the auxiliary
    family `G'`, with frequencies `W v` on the steps of `coarse N W l`, reproduces the driven
    kernel of the bath up to `η`, the correlators differ by at most `4 η W² + 2 ℓ (1 + b) T²/N`,
    `W = 4 m (T + β)`, `b ≥ v`. The bound does not depend on the levels. -/
theorem exchange_moving (D : DiscreteModel m L) {E : ℝ → Fin L → ℝ} {ℓE : ℝ} (hℓE : 0 ≤ ℓE)
    (hE : LevLip E ℓE) {ℓ b T η : ℝ} (hβ : 0 < β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b) {h₀ : IOp m}
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (Leg m)}
    (hl : ∀ g ∈ l, g.Good ℓ) (hT : durL l ≤ T) {Y : Matrix (Occ m L) (Occ m L) ℂ}
    (hY : DrivenL D (heat (HW D h₀ fun _ => 1) β) (lift E l) Y) (W : ℝ → J → ℂ) {N : ℕ}
    (hN : N ≠ 0) (hη : 0 ≤ η) (hs : η * (4 * m * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durL l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
        kerB D E β α α' s s' u‖ ≤ η) :
    auxValD G' β h₀ [] ≠ 0 ∧
      ‖auxCorrD G' β h₀ (coarse N W l) - Y.trace / (heat (HW D h₀ fun _ => 1) β).trace‖ ≤
        4 * (η * (4 * m * (T + β)) ^ 2) + 2 * (ℓ * (1 + b) * T ^ 2 / N) := by
  set Wd : ℝ := 4 * m * (T + β) with hWd
  set ℓ' := max ℓ ℓE
  have hℓ' : 0 ≤ ℓ' := le_max_of_le_left hℓ
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hT
  have hgT : ∀ g ∈ l, g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hT
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  set C0 : ℝ := 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 + (2 * (1 + b) + 8 * b ^ 2 * Wd ^ 2) * ℓ' * T ^ 2
  have hC0 : 0 ≤ C0 := by positivity
  have main : ∀ κ > 0, auxValD G' β h₀ [] ≠ 0 ∧
      ‖auxCorrD G' β h₀ (coarse N W l) - Y.trace / (heat (HW D h₀ fun _ => 1) β).trace‖ ≤
        4 * (η * Wd ^ 2) + 2 * (ℓ * (1 + b) * T ^ 2 / N) + κ := by
    intro κ hκ
    have hgap : 0 < min κ (1 / 4 - η * Wd ^ 2) := lt_min hκ (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (C0 / min κ (1 / 4 - η * Wd ^ 2))
    have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    have hMne : M ≠ 0 := by rintro rfl; simp at hM0
    have hNM : N * M ≠ 0 := Nat.mul_ne_zero hN hMne
    have hK0 : (0 : ℝ) < (N * M : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hNM
    have hMK : (M : ℝ) ≤ (N * M : ℕ) := by
      push_cast; nlinarith
    have hC : C0 / (N * M : ℕ) ≤ min κ (1 / 4 - η * Wd ^ 2) := by
      rw [div_lt_iff₀ hgap] at hM
      rw [div_le_iff₀ hK0]
      nlinarith [min_le_left κ (1 / 4 - η * Wd ^ 2)]
    set δ : ℝ := ℓE * T / (N * M : ℕ) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    set η' : ℝ := η + b ^ 2 * (2 * δ * T) with hη'
    have hη'0 : 0 ≤ η' := by positivity
    have e1 : 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 / (N * M : ℕ) =
        4 * (b ^ 2 * (2 * δ * T)) * Wd ^ 2 := by
      rw [hδ]; field_simp; ring
    have hsm : η' * Wd ^ 2 ≤ 1 / 4 := by
      have : 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 / (N * M : ℕ) ≤ C0 / (N * M : ℕ) := by
        gcongr; have : 0 ≤ (2 * (1 + b) + 8 * b ^ 2 * Wd ^ 2) * ℓ' * T ^ 2 := by positivity
        linarith
      rw [e1] at this
      have h2 := hC.trans (min_le_right _ _)
      nlinarith
    set d := dfine N M E W l
    have hd : ∀ s ∈ d, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := dfine_ok E W l hl
    have hdur : dur d ≤ T := by
      rw [dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne]; exact hT
    have hsplit := dfine_split N M hN hMne E W l
    have hc : DClose D β G' η' d := by
      intro s s' hs' hss hsd α α' u hu huβ
      have hsT : s ≤ durL l := by
        rw [dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne] at hsd; exact hsd
      have w1 : phW d s - phW d s' = phA (coarse N W l) s - phA (coarse N W l) s' := by
        simp only [phW]
        rw [phase_eq_phA, phase_eq_phA, hsplit.phA_eq, hsplit.phA_eq]
      have k1 := hK α α' s s' u hs' hss hsT hu huβ
      rw [← w1] at k1
      set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => E v p) s -
        Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)
      have hθ : ∀ p, ‖(phE d s - phE d s') p - θ p‖ ≤ 2 * δ * T := by
        intro p
        have hcont : Continuous fun v => (E v p : ℂ) := by
          refine Complex.continuous_ofReal.comp ?_
          refine (LipschitzWith.of_dist_le_mul (K := ℓE.toNNReal) fun v v' => ?_).continuous
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hℓE]; exact hE p v v'
        have hdT : durA (d.map fun x => (x.toStep, fun q => (x.e q : ℂ))) = durL l :=
          durA_dfine N M hN hMne E W _ l
        have tr := dfine_track hN hMne E W p hℓE (hE p) l hgT
        have hsd2 : s ≤ durA (d.map fun x => (x.toStep, fun q => (x.e q : ℂ))) := by
          rw [← dur_eq_durA]; exact hsd
        have a1 := phA_track hcont hδ0 _ tr s (hs'.trans hss) hsd2
        have a2 := phA_track hcont hδ0 _ tr s' hs' (hss.trans hsd2)
        rw [prim_eq] at a1 a2
        have e : (phE d s - phE d s') p - θ p =
            (phA (d.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s p -
              ((Rescaled.prim (fun v => E v p) s : ℝ) : ℂ)) -
            (phA (d.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s' p -
              ((Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) := by
          simp only [phE, θ, Pi.sub_apply]
          rw [phase_eq_phA, phase_eq_phA]; push_cast; ring
        rw [e]
        refine (norm_sub_le_of_le a1 a2).trans ?_
        nlinarith
      have hr1 : ∀ p, ((phE d s - phE d s') p).im = 0 := fun p => by
        have a1 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s
        have a2 := phase_im (fun x p => (x.e p : ℂ)) p d (fun x _ => by simp) s'
        simp only [Pi.sub_apply, Complex.sub_im, phE, a1, a2, sub_zero]
      have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
      have k2 := KD_phys_sub D hu huβ α α' (by positivity) hr1 hr2 hθ
      have k3 : D.v ^ 2 * (2 * δ * T) ≤ b ^ 2 * (2 * δ * T) := by gcongr
      calc _ = ‖(G'.KD β α α' (phW d s - phW d s') u - kerB D E β α α' s s' u) +
            ((physFam D).KD β α α' θ u - (physFam D).KD β α α' (phE d s - phE d s') u)‖ := by
            congr 1; simp only [kerB, θ]; abel
        _ ≤ η + b ^ 2 * (2 * δ * T) := norm_add_le_of_le k1 (k2.trans k3)
    obtain ⟨k1, k2⟩ := one_foldD D G' H hh hβ d hd hdur hη'0 hc hsm
    have e0 : smallD D G' β h₀ H hβ.le [] = auxValD G' β h₀ [] := smallD_eq_aux G' D h₀ H hβ.le []
    have ed : smallD D G' β h₀ H hβ.le d = auxValD G' β h₀ (coarse N W l) := by
      rw [smallD_eq_aux, auxValD, auxValD, auxProdD_split G' hsplit]
    rw [e0, ed, dfine_toLStep] at k2
    rw [e0] at k1
    refine ⟨k1, ?_⟩
    have a2 := near_ratio (herm_HW D hh fun _ => 1) hβ.le
      (near_cfine D hℓ hb hN hMne (heat (HW D h₀ fun _ => 1) β) (lift E l) (lift_toLeg E l hl))
    have a3 := drivenL_sub_unif D hβ hℓ' hb hNM H hh (lift_good hE l hl)
      ((lift_t E l).trans_le hT) hY
    rw [lift_t] at a2
    have a2' : 2 * (ℓ * (1 + b) * durL l ^ 2 / N) ≤ 2 * (ℓ * (1 + b) * T ^ 2 / N) := by
      have := durL_nonneg l
      gcongr
    have hfin : 4 * (η' * Wd ^ 2) + (2 * (1 + b) + 8 * b ^ 2 * Wd ^ 2) * ℓ' * T ^ 2 / (N * M : ℕ)
        = 4 * (η * Wd ^ 2) + C0 / (N * M : ℕ) := by
      have : C0 / (N * M : ℕ) = 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 / (N * M : ℕ) +
          (2 * (1 + b) + 8 * b ^ 2 * Wd ^ 2) * ℓ' * T ^ 2 / (N * M : ℕ) := add_div _ _ _
      rw [this, e1, hη']; ring
    have hC' := hC.trans (min_le_left _ _)
    unfold auxCorrD
    have t1 := norm_sub_le_norm_sub_add_norm_sub (auxValD G' β h₀ (coarse N W l) /
      auxValD G' β h₀ []) (corrL D β h₀ ((lift E l).flatMap (LLeg.cfine N M)))
      (Y.trace / (heat (HW D h₀ fun _ => 1) β).trace)
    have t2 := norm_sub_le_norm_sub_add_norm_sub
      (corrL D β h₀ ((lift E l).flatMap (LLeg.cfine N M)))
      (corrL D β h₀ ((lift E l).flatMap (LLeg.refine (N * M))))
      (Y.trace / (heat (HW D h₀ fun _ => 1) β).trace)
    rw [norm_sub_rev] at a3
    have := a2.trans a2'
    unfold corrL at t1 t2 a3 k2
    linarith
  exact ⟨(main 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (main κ hκ).2⟩


/-! ## Continuous baths with moving levels -/

section continuum
open MeasureTheory
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ → ℝ → ℝ}

/-- The discrete bath `D` with levels `E` reproduces the driven kernel `J(s, s', u)` of the
    continuous bath `Γ`, whose level `x` has energy `ε x v` at time `v`, up to `η`. -/
def DApprox (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (ε : ℝ → ℝ → ℝ) (β T η : ℝ) : Prop :=
  ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ T → 0 ≤ u → u ≤ β →
    ‖kerB D E β α α' s s' u - Rescaled.drivenFam Γ β u ε s s' α α'‖ ≤ η

/-- Discrete baths with Lipschitz levels approximate the continuous bath to every precision. -/
def Approximable (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ → ℝ → ℝ) (β T : ℝ) : Prop :=
  ∀ η > 0, ∃ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓ : ℝ), 0 ≤ ℓ ∧ LevLip E ℓ ∧
    DApprox D E Γ ε β T η

/-- `c` is the correlator of the continuous bath `Γ` with moving levels `ε` for the driven legs
    `l`: the limit over discrete baths with Lipschitz levels that approximate the driven kernel of
    the correlators given by Schrödinger's equation. -/
def IsDrivenCorrC (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ → ℝ → ℝ) (β T : ℝ) (h₀ : IOp m)
    (l : List (Leg m)) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ η > 0, ∀ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓ : ℝ), 0 ≤ ℓ →
    LevLip E ℓ → DApprox D E Γ ε β T η → ∀ Y, DrivenL D (heat (HW D h₀ fun _ => 1) β) (lift E l) Y →
      ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - c‖ ≤ κ

lemma DApprox.mono {D : DiscreteModel m L} {E : ℝ → Fin L → ℝ} {T η η' : ℝ}
    (h : DApprox D E Γ ε β T η) (hη : η ≤ η') : DApprox D E Γ ε β T η' :=
  fun α α' s s' u h1 h2 h3 h4 h5 => (h α α' s s' u h1 h2 h3 h4 h5).trans hη

lemma kerB_zero (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (α α' : Fin m) (u : ℝ) :
    kerB D E β α α' 0 0 u = (physFam D).K β α α' 0 u := by
  rw [kerB, ← Fam.KD_const]; congr 1; funext p; simp

lemma norm_drivenFam_zero (hi : Integrable fun x : ℝ => Γ x) {u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) :
    ‖Rescaled.drivenFam Γ β u ε 0 0‖ ≤ ∫ x : ℝ, ‖Γ x‖ := by
  unfold Rescaled.drivenFam
  refine norm_integral_le_of_norm_le hi.norm (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact (mul_le_mul_of_nonneg_right (Rescaled.norm_gu_real hu huβ _) (norm_nonneg _)).trans_eq
    (one_mul _)

/-- Discrete baths that approximate the driven kernel have bounded hybridization. -/
lemma v_leC (hi : Integrable fun x : ℝ => Γ x) {T η : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    {D : DiscreteModel m L} {E : ℝ → Fin L → ℝ} (hD : DApprox D E Γ ε β T η) (hη : η ≤ 1) :
    D.v ≤ Folds.bΓ Γ := by
  have key : ∀ α, D.vsq α ≤ 4 * (∫ x : ℝ, ‖Γ x‖) + 2 := by
    intro α
    have hI : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
    have h1 : ∀ u, 0 ≤ u → u ≤ β → ‖(physFam D).K β α α 0 u‖ ≤ (∫ x : ℝ, ‖Γ x‖) + 1 := by
      intro u h1 h2
      have a1 := (hD α α 0 0 u le_rfl le_rfl hT h1 h2).trans hη
      rw [kerB_zero] at a1
      have a2 := (norm_apply_le_l2_opNorm (Rescaled.drivenFam Γ β u ε 0 0) α α).trans
        (norm_drivenFam_zero hi h1 h2)
      calc _ = ‖((physFam D).K β α α 0 u - Rescaled.drivenFam Γ β u ε 0 0 α α) +
            Rescaled.drivenFam Γ β u ε 0 0 α α‖ := by rw [sub_add_cancel]
        _ ≤ 1 + ∫ x : ℝ, ‖Γ x‖ := norm_add_le_of_le a1 a2
        _ = _ := by ring
    have h0 : 0 ≤ D.vsq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : D.vsq α = ‖((D.vsq α : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
    rw [h2, vsq_eq D β]
    refine (norm_add_le_of_le (h1 0 le_rfl hβ) (h1 β hβ le_rfl)).trans ?_
    linarith
  unfold Folds.bΓ
  rw [DiscreteModel.v]
  refine (Finset.sum_le_sum fun α _ => Real.sqrt_le_sqrt (key α)).trans_eq ?_
  simp

/-- The bath's own levels on `N` constant steps reproduce its driven kernel up to
    `b² 2 ℓ T² / N`. -/
lemma coarse_self (D : DiscreteModel m L) {E : ℝ → Fin L → ℝ} {ℓE : ℝ} (hℓE : 0 ≤ ℓE)
    (hE : LevLip E ℓE) {N : ℕ} (hN : N ≠ 0) {l : List (Leg m)} {T b : ℝ} (hlT : durL l ≤ T)
    (hb : D.v ≤ b) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s) (hsl : s ≤ durL l) (hu : 0 ≤ u)
    (huβ : u ≤ β) (α α' : Fin m) :
    ‖(physFam D).KD β α α' (phA (coarse N (fun v p => (E v p : ℂ)) l) s -
        phA (coarse N (fun v p => (E v p : ℂ)) l) s') u - kerB D E β α α' s s' u‖ ≤
      b ^ 2 * (2 * (ℓE * T / N) * T) := by
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hgT : ∀ g ∈ l, g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hlT
  set c := coarse N (fun v p => (E v p : ℂ)) l
  set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => E v p) s -
    Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)
  have hδ : 0 ≤ ℓE * T / N := by positivity
  have hθ : ∀ p, ‖(phA c s - phA c s') p - θ p‖ ≤ 2 * (ℓE * T / N) * T := by
    intro p
    have hcont : Continuous fun v => (E v p : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      refine (LipschitzWith.of_dist_le_mul (K := ℓE.toNNReal) fun v v' => ?_).continuous
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hℓE]; exact hE p v v'
    have tr := coarse_track hN (fun v p => (E v p : ℂ)) p hℓE (fun v v' => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hE p v v') l hgT
    have hd : s ≤ durA c := by rw [durA_coarse hN]; exact hsl
    have a1 := phA_track hcont hδ c tr s (hs'.trans hss) hd
    have a2 := phA_track hcont hδ c tr s' hs' (hss.trans hd)
    rw [prim_eq] at a1 a2
    have e : (phA c s - phA c s') p - θ p =
        (phA c s p - ((Rescaled.prim (fun v => E v p) s : ℝ) : ℂ))
        - (phA c s' p - ((Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) := by
      simp only [θ, Pi.sub_apply]; push_cast; ring
    rw [e]
    refine (norm_sub_le_of_le a1 a2).trans ?_
    have : s ≤ T := hsl.trans hlT
    nlinarith
  have hre : ∀ p, ∀ x ∈ c, (x.2 p).im = 0 := fun p x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp
  have hr1 : ∀ p, ((phA c s - phA c s') p).im = 0 := fun p => by
    simp only [Pi.sub_apply, Complex.sub_im, phA_im p c (hre p) s, phA_im p c (hre p) s', sub_zero]
  have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
  have k := KD_phys_sub D hu huβ α α' (δ := 2 * (ℓE * T / N) * T)
      (by positivity) hr2 hr1 fun p => by
    rw [norm_sub_rev]; exact hθ p
  have k3 : D.v ^ 2 * (2 * (ℓE * T / N) * T) ≤ b ^ 2 * (2 * (ℓE * T / N) * T) := by gcongr
  exact k.trans k3

variable {T ℓ : ℝ} {h₀ : IOp m} {l : List (Leg m)}

/-- **Two approximating baths have close correlators**: `4 (η₁ + η₂) W²`, `W = 4 m (T + β)`. -/
lemma pair_close (hi : Integrable fun x : ℝ => Γ x) (hβ : 0 < β) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ) (hlT : durL l ≤ T)
    {L₁ : ℕ} {D₁ : DiscreteModel m L₁} {E₁ : ℝ → Fin L₁ → ℝ} {ℓ₁ η₁ : ℝ} (h₁ : 0 ≤ ℓ₁)
    (hE₁ : LevLip E₁ ℓ₁) (hη₁ : 0 ≤ η₁) (hη₁' : η₁ ≤ 1) (hD₁ : DApprox D₁ E₁ Γ ε β T η₁)
    {Y₁ : Matrix (Occ m L₁) (Occ m L₁) ℂ} (hY₁ : DrivenL D₁ (heat (HW D₁ h₀ fun _ => 1) β)
      (lift E₁ l) Y₁)
    {L₂ : ℕ} {D₂ : DiscreteModel m L₂} {E₂ : ℝ → Fin L₂ → ℝ} {ℓ₂ η₂ : ℝ} (h₂ : 0 ≤ ℓ₂)
    (hE₂ : LevLip E₂ ℓ₂) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1) (hD₂ : DApprox D₂ E₂ Γ ε β T η₂)
    {Y₂ : Matrix (Occ m L₂) (Occ m L₂) ℂ} (hY₂ : DrivenL D₂ (heat (HW D₂ h₀ fun _ => 1) β)
      (lift E₂ l) Y₂)
    (hs : (η₁ + η₂) * (4 * m * (T + β)) ^ 2 < 1 / 4) :
    ‖Y₁.trace / (heat (HW D₁ h₀ fun _ => 1) β).trace -
      Y₂.trace / (heat (HW D₂ h₀ fun _ => 1) β).trace‖ ≤
        4 * ((η₁ + η₂) * (4 * m * (T + β)) ^ 2) := by
  set Wd : ℝ := 4 * m * (T + β) with hWd
  set b := Folds.bΓ Γ
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hb0 : 0 ≤ b := Folds.bΓ_nonneg Γ
  have hb₁ := v_leC hi hβ.le hT0 hD₁ hη₁'
  have hb₂ := v_leC hi hβ.le hT0 hD₂ hη₂'
  set C1 : ℝ := 16 * b ^ 2 * ℓ₂ * T ^ 2 * Wd ^ 2 + 4 * ℓ * (1 + b) * T ^ 2
  have hC1 : 0 ≤ C1 := by positivity
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  have hgap : 0 < min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2) := lt_min hκ (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (C1 / min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNe : N ≠ 0 := by rintro rfl; simp at hN0
  have hC : C1 / N < min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2) := by
    rw [div_lt_iff₀ hgap] at hN
    rw [div_lt_iff₀ hN0]; linarith
  set ρ : ℝ := b ^ 2 * (2 * (ℓ₂ * T / N) * T)
  have hρ0 : 0 ≤ ρ := by positivity
  have eρ : 8 * (ρ * Wd ^ 2) + 4 * (ℓ * (1 + b) * T ^ 2 / N) = C1 / N := by
    simp only [ρ, C1]; field_simp; ring
  have hρs : ρ * Wd ^ 2 ≤ C1 / N := by
    have : 0 ≤ 4 * (ℓ * (1 + b) * T ^ 2 / N) := by positivity
    nlinarith
  set W : ℝ → Fin L₂ → ℂ := fun v p => (E₂ v p : ℂ)
  have k2 : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durL l → 0 ≤ u → u ≤ β →
      ‖(physFam D₂).KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
        kerB D₂ E₂ β α α' s s' u‖ ≤ ρ :=
    fun α α' s s' u h1 h2 h3 h4 h5 => coarse_self D₂ h₂ hE₂ hNe hlT hb₂ h1 h2 h3 h4 h5 α α'
  have k1 : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durL l → 0 ≤ u → u ≤ β →
      ‖(physFam D₂).KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
        kerB D₁ E₁ β α α' s s' u‖ ≤ ρ + η₂ + η₁ := by
    intro α α' s s' u h1 h2 h3 h4 h5
    have a1 := k2 α α' s s' u h1 h2 h3 h4 h5
    have a2 := hD₂ α α' s s' u h1 h2 (h3.trans hlT) h4 h5
    have a3 := hD₁ α α' s s' u h1 h2 (h3.trans hlT) h4 h5
    rw [norm_sub_rev] at a3
    calc _ = ‖((physFam D₂).KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
          kerB D₂ E₂ β α α' s s' u) + (kerB D₂ E₂ β α α' s s' u -
            Rescaled.drivenFam Γ β u ε s s' α α') +
          (Rescaled.drivenFam Γ β u ε s s' α α' - kerB D₁ E₁ β α α' s s' u)‖ := by
          congr 1; ring
      _ ≤ ρ + η₂ + η₁ := norm_add₃_le.trans (by linarith)
  have hs1 : (ρ + η₂ + η₁) * Wd ^ 2 < 1 / 4 := by
    have := hC.trans_le (min_le_right _ _); nlinarith
  have hs2 : ρ * Wd ^ 2 < 1 / 4 := by
    have : 0 ≤ (η₁ + η₂) * Wd ^ 2 := by positivity
    linarith
  obtain ⟨-, e1⟩ := exchange_moving (physFam D₂) D₁ h₁ hE₁ hβ hℓ hb₁ H hh hl hlT hY₁ W hNe
    (by positivity) hs1 k1
  obtain ⟨-, e2⟩ := exchange_moving (physFam D₂) D₂ h₂ hE₂ hβ hℓ hb₂ H hh hl hlT hY₂ W hNe
    hρ0 hs2 k2
  rw [norm_sub_rev] at e1
  have := hC.le.trans (min_le_left _ _)
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (auxCorrD (physFam D₂) β h₀ (coarse N W l)) _
    _ ≤ 4 * ((ρ + η₂ + η₁) * Wd ^ 2) + 2 * (ℓ * (1 + b) * T ^ 2 / N) +
        (4 * (ρ * Wd ^ 2) + 2 * (ℓ * (1 + b) * T ^ 2 / N)) := add_le_add e1 e2
    _ = 4 * ((η₁ + η₂) * Wd ^ 2) + (8 * (ρ * Wd ^ 2) + 4 * (ℓ * (1 + b) * T ^ 2 / N)) := by ring
    _ ≤ _ := by rw [eρ]; linarith

lemma exists_drivenC (hA : Approximable Γ ε β T) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ) {η : ℝ}
    (hη : 0 < η) : ∃ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓE : ℝ)
      (Y : Matrix (Occ m L) (Occ m L) ℂ), 0 ≤ ℓE ∧ LevLip E ℓE ∧ DApprox D E Γ ε β T η ∧
        DrivenL D (heat (HW D h₀ fun _ => 1) β) (lift E l) Y := by
  obtain ⟨L, D, E, ℓE, h1, h2, h3⟩ := hA η hη
  obtain ⟨Y, hY⟩ := exists_drivenL D (heat (HW D h₀ fun _ => 1) β) (le_max_of_le_left hℓ)
    (lift E l) (lift_good h2 l hl)
  exact ⟨L, D, E, ℓE, Y, h1, h2, h3, hY⟩

/-- **The correlator of the continuous bath with moving levels is unique.** -/
lemma IsDrivenCorrC.unique (hA : Approximable Γ ε β T) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ)
    {c c' : ℂ} (h : IsDrivenCorrC Γ ε β T h₀ l c) (h' : IsDrivenCorrC Γ ε β T h₀ l c') :
    c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨e, he, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨e', he', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, D, E, ℓE, Y, h1, h2, h3, hY⟩ := exists_drivenC (h₀ := h₀) hA hℓ hl (lt_min he he')
  have a1 := h L D E ℓE h1 h2 (h3.mono (min_le_left _ _)) Y hY
  have a2 := h' L D E ℓE h1 h2 (h3.mono (min_le_right _ _)) Y hY
  rw [norm_sub_rev] at a1
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub c (Y.trace / (heat (HW D h₀ fun _ => 1) β).trace) c']

/-- **The correlator of the continuous bath with moving levels exists**, if discrete baths with
    Lipschitz levels approximate its driven kernel. -/
theorem exists_corrC (hi : Integrable fun x : ℝ => Γ x) (hA : Approximable Γ ε β T) (hβ : 0 < β)
    (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.Good ℓ)
    (hlT : durL l ≤ T) : ∃ c, IsDrivenCorrC Γ ε β T h₀ l c := by
  set Wd : ℝ := 4 * m * (T + β) with hWd
  set e0 : ℝ := 1 / (16 * (Wd ^ 2 + 1)) with he0
  have hW2 : 0 ≤ Wd ^ 2 := sq_nonneg _
  have he0p : 0 < e0 := by positivity
  have he01 : e0 ≤ 1 := by rw [he0, div_le_one (by positivity)]; linarith
  have he0W : 2 * e0 * Wd ^ 2 < 1 / 4 := by
    rw [he0]; rw [show 2 * (1 / (16 * (Wd ^ 2 + 1))) * Wd ^ 2 = Wd ^ 2 / (8 * (Wd ^ 2 + 1)) by
      field_simp; ring, div_lt_iff₀ (by positivity)]; linarith
  set e : ℕ → ℝ := fun n => e0 / (n + 1) with he
  have hep : ∀ n, 0 < e n := fun n => by positivity
  have hee : ∀ n, e n ≤ e0 := fun n => div_le_self he0p.le (by linarith [n.cast_nonneg (α := ℝ)])
  choose Ln Dn En ℓn Yn h1 h2 h3 h4 using fun n => exists_drivenC (h₀ := h₀) hA hℓ hl (hep n)
  set z : ℕ → ℂ := fun n => (Yn n).trace / (heat (HW (Dn n) h₀ fun _ => 1) β).trace
  have P : ∀ n (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓE η : ℝ)
      (Y : Matrix (Occ m L) (Occ m L) ℂ), 0 ≤ ℓE → LevLip E ℓE → 0 ≤ η → η ≤ e0 →
      DApprox D E Γ ε β T η → DrivenL D (heat (HW D h₀ fun _ => 1) β) (lift E l) Y →
      ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - z n‖ ≤ 4 * ((η + e n) * Wd ^ 2) := by
    intro n L D E ℓE η Y k1 k2 k3 k4 k5 k6
    refine pair_close hi hβ H hh hℓ hl hlT k1 k2 k3 (k4.trans he01) k5 k6 (h1 n) (h2 n)
      (hep n).le ((hee n).trans he01) (h3 n) (h4 n) ?_
    have := hee n
    nlinarith
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 8 * e0 * Wd ^ 2 * (1 / ((N : ℝ) + 1))) ?_ ?_
    · intro n k N hn hk
      rw [dist_eq_norm]
      refine (P k _ (Dn n) (En n) (ℓn n) (e n) (Yn n) (h1 n) (h2 n) (hep n).le (hee n) (h3 n)
        (h4 n)).trans ?_
      have b : ∀ j : ℕ, N ≤ j → e j ≤ e0 * (1 / ((N : ℝ) + 1)) := fun j hj => by
        simp only [he]
        rw [div_eq_mul_one_div]
        gcongr
      nlinarith [b n hn, b k hk]
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 * e0 * Wd ^ 2)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun κ hκ => ?_⟩
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (16 * e0 * Wd ^ 2 / κ)
  set n := max N0 N1
  refine ⟨e n, hep n, fun L D E ℓE k1 k2 k3 Y k4 => ?_⟩
  have a1 := P n L D E ℓE (e n) Y k1 k2 (hep n).le (hee n) k3 k4
  have a2 := (hN0 n (le_max_left _ _)).le
  rw [dist_eq_norm] at a2
  have a3 : 4 * ((e n + e n) * Wd ^ 2) ≤ κ / 2 := by
    have hn1 : (N1 : ℝ) ≤ n := by exact_mod_cast le_max_right N0 N1
    rw [div_lt_iff₀ hκ] at hN1
    have : e n * (n + 1) = e0 := by simp only [he]; field_simp
    nlinarith
  calc _ ≤ ‖Y.trace / (heat (HW D h₀ fun _ => 1) β).trace - z n‖ + ‖z n - c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ κ := by linarith

/-- **The continuous bath with moving levels can be exchanged for auxiliary modes.** If the
    auxiliary family `G'`, with frequencies `W v` on the `N` constant steps per leg of
    `coarse N W l`, reproduces the driven kernel `J(s, s', u)` of the continuous bath up to `η`,
    its correlator equals the correlator of the continuous bath up to
    `4 η W² + 2 ℓ (1 + b) T² / N`, `W = 4 m (T + β)`, where `b` depends only on `Γ`. -/
theorem continuum_moving (hi : Integrable fun x : ℝ => Γ x) (hA : Approximable Γ ε β T)
    (hβ : 0 < β) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ)
    (hl : ∀ g ∈ l, g.Good ℓ) (hlT : durL l ≤ T) {c : ℂ} (hc : IsDrivenCorrC Γ ε β T h₀ l c)
    (W : ℝ → J → ℂ) {N : ℕ} (hN : N ≠ 0) {η : ℝ} (hη : 0 ≤ η)
    (hs : η * (4 * m * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durL l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
        Rescaled.drivenFam Γ β u ε s s' α α'‖ ≤ η) :
    auxValD G' β h₀ [] ≠ 0 ∧ ‖auxCorrD G' β h₀ (coarse N W l) - c‖ ≤
      4 * (η * (4 * m * (T + β)) ^ 2) + 2 * (ℓ * (1 + Folds.bΓ Γ) * T ^ 2 / N) := by
  set Wd : ℝ := 4 * m * (T + β) with hWd
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hW2 : 0 ≤ Wd ^ 2 := sq_nonneg _
  have key : ∀ κ > 0, auxValD G' β h₀ [] ≠ 0 ∧ ‖auxCorrD G' β h₀ (coarse N W l) - c‖ ≤
      4 * (η * Wd ^ 2) + 2 * (ℓ * (1 + Folds.bΓ Γ) * T ^ 2 / N) + κ := by
    intro κ hκ
    obtain ⟨e, he, hce⟩ := hc (κ / 2) (by positivity)
    set ηB : ℝ := min (min e 1) (min ((1 / 4 - η * Wd ^ 2) / (2 * (Wd ^ 2 + 1)))
      (κ / (8 * (Wd ^ 2 + 1))))
    have hgap : 0 < 1 / 4 - η * Wd ^ 2 := by linarith
    have hB0 : 0 < ηB := lt_min (lt_min he one_pos) (lt_min (by positivity) (by positivity))
    have hB1 : ηB ≤ e := (min_le_left _ _).trans (min_le_left _ _)
    have hB2 : ηB ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hB3 : ηB * Wd ^ 2 < 1 / 4 - η * Wd ^ 2 := by
      have h : ηB ≤ (1 / 4 - η * Wd ^ 2) / (2 * (Wd ^ 2 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hB4 : 4 * (ηB * Wd ^ 2) ≤ κ / 2 := by
      have h : ηB ≤ κ / (8 * (Wd ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    obtain ⟨L, D, E, ℓE, Y, h1, h2, h3, hY⟩ := exists_drivenC (h₀ := h₀) hA hℓ hl hB0
    have hb := v_leC hi hβ.le hT0 h3 hB2
    have hK' : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durL l → 0 ≤ u → u ≤ β →
        ‖G'.KD β α α' (phA (coarse N W l) s - phA (coarse N W l) s') u -
          kerB D E β α α' s s' u‖ ≤ η + ηB := by
      intro α α' s s' u k1 k2 k3 k4 k5
      have a1 := hK α α' s s' u k1 k2 k3 k4 k5
      have a2 := h3 α α' s s' u k1 k2 (k3.trans hlT) k4 k5
      rw [norm_sub_rev] at a2
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)
    obtain ⟨k1, k2⟩ := exchange_moving G' D h1 h2 hβ hℓ hb H hh hl hlT hY W hN
      (by positivity) (by linarith) hK'
    have k3 := hce L D E ℓE h1 h2 (h3.mono hB1) Y hY
    refine ⟨k1, (norm_sub_le_norm_sub_add_norm_sub _
      (Y.trace / (heat (HW D h₀ fun _ => 1) β).trace) _).trans ?_⟩
    nlinarith
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (key κ hκ).2⟩

end continuum


/-! ## Discrete baths with moving levels approximate the continuous bath -/

section cells
open MeasureTheory
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ → ℝ → ℝ}

/-- The integrand of the driven kernel on the axis. -/
noncomputable def FD (ε : ℝ → ℝ → ℝ) (β s s' u x : ℝ) : ℂ :=
  gu β u (ε x 0) * Complex.exp (-Complex.I *
    ((Rescaled.prim (ε x) s - Rescaled.prim (ε x) s' : ℝ) : ℂ))

lemma norm_FD_le {β s s' u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (x : ℝ) : ‖FD ε β s s' u x‖ ≤ 1 := by
  rw [FD, norm_mul, Rescaled.norm_phase, mul_one]; exact Rescaled.norm_gu_real hu huβ _

lemma continuous_gu2 (β : ℝ) : Continuous fun p : ℝ × ℝ => gu β p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => Complex.exp ((p.1 : ℂ) * p.2) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => 1 + Complex.exp ((β : ℂ) * p.2) := by fun_prop
  refine h1.div h2 fun p => ?_
  have := one_add_exp_real_ne (β * p.2)
  push_cast at this; exact this

lemma gu_uniform (β R : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ d > 0, ∀ u ∈ Set.Icc 0 β,
    ∀ y ∈ Set.Icc (-R) R, ∀ y' ∈ Set.Icc (-R) R, |y - y'| < d →
      ‖gu β u y - gu β u y'‖ ≤ κ := by
  have hK : IsCompact (Set.Icc (0 : ℝ) β ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (continuous_gu2 β).continuousOn) κ hκ
  refine ⟨d, hd, fun u hu y hy y' hy' hyy => ?_⟩
  have := h (u, y) ⟨hu, hy⟩ (u, y') ⟨hu, hy'⟩ (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hd hyy)
  rw [dist_eq_norm] at this
  exact this.le

section lip
variable {ℓx ℓv T : ℝ} (hx : ∀ x y, ∀ v ∈ Set.Icc 0 T, |ε x v - ε y v| ≤ ℓx * |x - y|)
  (hv : ∀ x v v', |ε x v - ε x v'| ≤ ℓv * (1 + |x|) * |v - v'|)

include hv in
lemma cont_lev (x : ℝ) : Continuous (ε x) :=
  (LipschitzWith.of_dist_le_mul (K := (ℓv * (1 + |x|)).toNNReal) fun v v' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (hv x v v').trans (by gcongr; exact Real.le_coe_toNNReal _)).continuous

include hx hv in
lemma prim_sub (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    |Rescaled.prim (ε x) s - Rescaled.prim (ε y) s| ≤ ℓx * |x - y| * s := by
  unfold Rescaled.prim
  rw [← intervalIntegral.integral_sub ((cont_lev hv x).intervalIntegrable _ _)
    ((cont_lev hv y).intervalIntegrable _ _), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv' => ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hs])
  rw [Set.uIoc_of_le hs] at hv'
  rw [Real.norm_eq_abs]; exact hx x y v ⟨hv'.1.le, hv'.2.trans hsT⟩

include hx in
lemma cont_lev0 (hT : 0 ≤ T) : Continuous fun x => ε x 0 :=
  (LipschitzWith.of_dist_le_mul (K := ℓx.toNNReal) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (hx x y 0 ⟨le_rfl, hT⟩).trans (by gcongr; exact Real.le_coe_toNNReal _)).continuous

include hx hv in
lemma phase_sub {s s' : ℝ} (hs : s ∈ Set.Icc 0 T) (hs' : s' ∈ Set.Icc 0 T) (x y : ℝ) :
    ‖Complex.exp (-Complex.I * ((Rescaled.prim (ε x) s - Rescaled.prim (ε x) s' : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * ((Rescaled.prim (ε y) s - Rescaled.prim (ε y) s' : ℝ) : ℂ))‖ ≤
        ℓx * |x - y| * (s + s') := by
  refine (norm_exp_sub_real (Complex.ofReal_im _) (Complex.ofReal_im _)).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have a1 := prim_sub hx hv x y hs.1 hs.2
  have a2 := prim_sub hx hv x y hs'.1 hs'.2
  calc _ = |(Rescaled.prim (ε x) s - Rescaled.prim (ε y) s) -
        (Rescaled.prim (ε x) s' - Rescaled.prim (ε y) s')| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

include hx hv in
lemma continuous_FD {s s' : ℝ} (hs : s ∈ Set.Icc 0 T) (hs' : s' ∈ Set.Icc 0 T) (β u : ℝ) :
    Continuous fun x => FD ε β s s' u x := by
  refine ((Rescaled.continuous_gu β u).comp (cont_lev0 hx (hs.1.trans hs.2))).mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  have h : ∀ r ∈ Set.Icc 0 T, Continuous fun x => Rescaled.prim (ε x) r := fun r hr =>
    (LipschitzWith.of_dist_le_mul (K := (ℓx * r).toNNReal) fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (prim_sub hx hv x y hr.1 hr.2).trans (by
        rw [mul_right_comm]; gcongr; exact Real.le_coe_toNNReal _)).continuous
  exact (h s hs).sub (h s' hs')

include hx hv in
lemma FD_sub {β s s' u : ℝ} (hs : s ∈ Set.Icc 0 T) (hs' : s' ∈ Set.Icc 0 T) (hu : 0 ≤ u)
    (huβ : u ≤ β) (x y : ℝ) :
    ‖FD ε β s s' u x - FD ε β s s' u y‖ ≤
      ‖gu β u (ε x 0) - gu β u (ε y 0)‖ + ℓx * |x - y| * (s + s') := by
  unfold FD
  set px := Complex.exp (-Complex.I *
    ((Rescaled.prim (ε x) s - Rescaled.prim (ε x) s' : ℝ) : ℂ))
  set py := Complex.exp (-Complex.I *
    ((Rescaled.prim (ε y) s - Rescaled.prim (ε y) s' : ℝ) : ℂ))
  have e : gu β u (ε x 0) * px - gu β u (ε y 0) * py =
      (gu β u (ε x 0) - gu β u (ε y 0)) * px + gu β u (ε y 0) * (px - py) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Rescaled.norm_phase, mul_one]
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Rescaled.norm_gu_real hu huβ _)).trans
      (phase_sub hx hv hs hs' x y)

end lip

lemma integrable_FD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E}
    {β s s' u : ℝ} (hc : Continuous fun x => FD ε β s s' u x)
    (hi : Integrable g) (hu : 0 ≤ u) (huβ : u ≤ β) :
    Integrable fun x : ℝ => FD ε β s s' u x • g x :=
  Integrable.bdd_smul hi 1 hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_FD_le hu huβ x)

/-- `m` levels in cell `i < N`, with amplitudes `V i`, whose energies follow the label `p i`. -/
lemma kerB_cell {N : ℕ} (p : ℕ → ℝ) (V : ℕ → Matrix (Fin m) (Fin m) ℂ) (s s' u : ℝ)
    (α α' : Fin m) :
    kerB (cellModel (N := N) (fun i => ε (p i) 0) V)
      (fun v k => ε (p (finProdFinEquiv.symm k).1) v) β α α' s s' u =
      (∑ i ∈ Finset.range N, FD ε β s s' u (p i) • (V i * (V i)ᴴ)) α α' := by
  have h1 : kerB (cellModel (N := N) (fun i => ε (p i) 0) V)
      (fun v k => ε (p (finProdFinEquiv.symm k).1) v) β α α' s s' u = ∑ q : Fin N × Fin m,
        V q.1 α q.2 * conj (V q.1 α' q.2) * FD ε β s s' u (p q.1) :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [h1, Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [conjTranspose_apply, Complex.star_def]; ring

/-- **Discrete baths with moving levels approximate the continuous bath**, if the levels are
    Lipschitz in the label and, up to a factor `1 + |x|`, in time. -/
theorem exists_moving (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {ℓx ℓv T : ℝ} (hT : 0 ≤ T) (hℓv : 0 ≤ ℓv)
    (hx : ∀ x y, ∀ v ∈ Set.Icc 0 T, |ε x v - ε y v| ≤ ℓx * |x - y|)
    (hv : ∀ x v v', |ε x v - ε x v'| ≤ ℓv * (1 + |x|) * |v - v'|) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓ : ℝ), 0 ≤ ℓ ∧ LevLip E ℓ ∧
      DApprox D E Γ ε β T η := by
  set g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun x => Γ x with hg
  set I : ℝ := ∫ x, ‖g x‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hℓx : 0 ≤ ℓx := by
    have := hx 1 0 0 ⟨le_rfl, hT⟩
    simp only [sub_zero, abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∫ x in (Set.Ioc (-R) R)ᶜ, ‖g x‖ ≤ η / 4 := by
    have h1 : Filter.Tendsto (fun n : ℕ => ∫ x in Set.Ioc (-(n : ℝ)) n, ‖g x‖) Filter.atTop
        (nhds I) := by
      have := intervalIntegral_tendsto_integral hi.norm
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr fun n => ?_
      rw [intervalIntegral.integral_of_le]; · rfl
      show -(n : ℝ) ≤ n
      linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) (η / 4) (by positivity)
    refine ⟨(N + 1 : ℕ), by positivity, ?_⟩
    have h3 := hN (N + 1) (by omega)
    have h4 := integral_add_compl (measurableSet_Ioc (a := -((N + 1 : ℕ) : ℝ)) (b := (N + 1 : ℕ)))
      hi.norm
    rw [Real.dist_eq] at h3
    have h5 := (abs_lt.mp h3).1
    linarith
  set κ : ℝ := η / (8 * (I + 1))
  have hκ : 0 < κ := by positivity
  set R' : ℝ := |ε 0 0| + ℓx * R
  have hR' : ∀ x ∈ Set.Icc (-R) R, ε x 0 ∈ Set.Icc (-R') R' := fun x hx' => by
    have a1 := hx x 0 0 ⟨le_rfl, hT⟩
    have a2 : |x| ≤ R := abs_le.mpr hx'
    have a3 : |ε x 0| ≤ R' := by
      calc |ε x 0| = |(ε x 0 - ε 0 0) + ε 0 0| := by ring_nf
        _ ≤ |ε x 0 - ε 0 0| + |ε 0 0| := abs_add_le _ _
        _ ≤ ℓx * |x - 0| + |ε 0 0| := by linarith
        _ ≤ R' := by rw [sub_zero]; nlinarith
    exact abs_le.mp a3
  obtain ⟨d0, hd0, hgu⟩ := gu_uniform β R' hκ
  set d : ℝ := min (d0 / (ℓx + 1)) (κ / ((ℓx + 1) * (2 * T + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / d)
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have : 0 < 2 * R / d := by positivity
      simp at hN; linarith
    · exact h
  set w : ℝ := 2 * R / N with hw
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hw0 : 0 < w := by positivity
  have hwd : w < d := by
    rw [hw, div_lt_iff₀ hNR]; rw [div_lt_iff₀ hd] at hN; linarith
  have hclose : ∀ u ∈ Set.Icc 0 β, ∀ s s', s ∈ Set.Icc 0 T → s' ∈ Set.Icc 0 T →
      ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, |x - y| ≤ w →
        ‖FD ε β s s' u x - FD ε β s s' u y‖ ≤ 2 * κ := by
    intro u hu s s' hs hs' x hx' y hy hxy
    refine (FD_sub hx hv hs hs' hu.1 hu.2 x y).trans ?_
    have hxyd : |x - y| ≤ d := hxy.trans hwd.le
    have b1 : ‖gu β u (ε x 0) - gu β u (ε y 0)‖ ≤ κ := by
      refine hgu u hu _ (hR' x hx') _ (hR' y hy) ?_
      calc |ε x 0 - ε y 0| ≤ ℓx * |x - y| := hx x y 0 ⟨le_rfl, hT⟩
        _ ≤ ℓx * (d0 / (ℓx + 1)) := by
          gcongr; exact hxyd.trans (min_le_left _ _)
        _ < d0 := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    have b2 : ℓx * |x - y| * (s + s') ≤ κ := by
      have e1 : |x - y| ≤ κ / ((ℓx + 1) * (2 * T + 1)) := hxyd.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at e1
      have e2 : ℓx * (s + s') ≤ (ℓx + 1) * (2 * T + 1) := by nlinarith [hs.1, hs'.1, hs.2, hs'.2]
      calc ℓx * |x - y| * (s + s') = |x - y| * (ℓx * (s + s')) := by ring
        _ ≤ |x - y| * ((ℓx + 1) * (2 * T + 1)) := by gcongr
        _ ≤ κ := e1
    linarith
  let p : ℕ → ℝ := fun i => -R + i * w
  have hpmono : Monotone p := fun i j h => by
    show -R + i * w ≤ -R + j * w
    gcongr
  have hp0 : p 0 = -R := by simp [p]
  have hpN : p N = R := by show -R + N * (2 * R / N) = R; field_simp; ring
  have hstep : ∀ i, p (i + 1) = p i + w := fun i => by simp only [p]; push_cast; ring
  have hpR : ∀ i, i ≤ N → p i ∈ Set.Icc (-R) R := fun i hi' =>
    ⟨hp0 ▸ hpmono (Nat.zero_le i), hpN ▸ hpmono hi'⟩
  let A : ℕ → Set ℝ := fun i => Set.Ioc (p i) (p (i + 1))
  have hAm : ∀ i, MeasurableSet (A i) := fun _ => measurableSet_Ioc
  choose V hV using fun i => integral_factor (A := A i) hi.integrableOn hp
  refine ⟨N * m, cellModel (fun i => ε (p i) 0) V,
    fun v k => ε (p (finProdFinEquiv.symm k).1) v, ℓv * (1 + R), by positivity, ?_, ?_⟩
  · intro k v v'
    have h1 : |p (finProdFinEquiv.symm k).1| ≤ R :=
      abs_le.mpr (hpR _ (finProdFinEquiv.symm k).1.isLt.le)
    refine (hv _ v v').trans ?_
    gcongr
  intro α α' s s' u hs' hss hsT hu huβ
  have hsa : s ∈ Set.Icc 0 T := ⟨hs'.trans hss, hsT⟩
  have hsa' : s' ∈ Set.Icc 0 T := ⟨hs', hss.trans hsT⟩
  have hc := continuous_FD hx hv hsa hsa' β u
  have hK : kerB (cellModel (N := N) (fun i => ε (p i) 0) V)
      (fun v k => ε (p (finProdFinEquiv.symm k).1) v) β α α' s s' u =
      (∑ i ∈ Finset.range N, FD ε β s s' u (p i) • ∫ x in A i, g x) α α' := by
    rw [kerB_cell]
    simp only [hV]
  have hFi : Integrable fun x => FD ε β s s' u x • g x := integrable_FD hc hi hu huβ
  have hsplit : ∀ f : ℝ → Matrix (Fin m) (Fin m) ℂ, Integrable f →
      ∫ x in Set.Ioc (-R) R, f x = ∑ i ∈ Finset.range N, ∫ x in A i, f x := by
    intro f hf
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N) (f := f)
      (μ := volume) (fun k _ => hf.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hsplitn : ∫ x in Set.Ioc (-R) R, ‖g x‖ = ∑ i ∈ Finset.range N, ∫ x in A i, ‖g x‖ := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := N)
      (f := fun x => ‖g x‖) (μ := volume) (fun k _ => hi.norm.intervalIntegrable)
    rw [hp0, hpN, intervalIntegral.integral_of_le (by linarith)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hpmono (Nat.le_succ i))]
  have hmain : ‖(∑ i ∈ Finset.range N, FD ε β s s' u (p i) • ∫ x in A i, g x) -
      ∫ x in Set.Ioc (-R) R, FD ε β s s' u x • g x‖ ≤ η / 4 := by
    rw [hsplit _ hFi, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ i ∈ Finset.range N, ‖FD ε β s s' u (p i) • (∫ x in A i, g x) -
        ∫ x in A i, FD ε β s s' u x • g x‖ ≤ 2 * κ * ∫ x in A i, ‖g x‖ := by
      intro i hiN
      have hiN' : i + 1 ≤ N := Finset.mem_range.mp hiN
      rw [← integral_smul, ← integral_sub (hi.integrableOn.fun_smul _) hFi.integrableOn,
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.norm.integrableOn.const_mul _) ?_
      refine (ae_restrict_iff' (hAm i)).mpr (Filter.Eventually.of_forall fun x hx' => ?_)
      rw [← sub_smul, norm_smul]
      have b1 := hpR i (by omega)
      have b2 := hpR (i + 1) hiN'
      have b3 := hstep i
      have b4 : p i < x := hx'.1
      have b5 : x ≤ p (i + 1) := hx'.2
      gcongr
      refine hclose u ⟨hu, huβ⟩ s s' hsa hsa' _ b1 _ ⟨by linarith [b1.1], by linarith [b2.2]⟩ ?_
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, ← hsplitn]
    have h1 : ∫ x in Set.Ioc (-R) R, ‖g x‖ ≤ I :=
      setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    calc _ ≤ 2 * κ * (I + 1) := by gcongr; linarith
      _ = η / 4 := by simp only [κ]; field_simp; ring
  have htail : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x‖ ≤ η / 4 := by
    have : ‖∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x‖ ≤
        ∫ x in (Set.Ioc (-R) R)ᶜ, ‖g x‖ := by
      refine norm_integral_le_of_norm_le hi.norm.integrableOn
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_FD_le hu huβ x)
    linarith
  have hfull : Rescaled.drivenFam Γ β u ε s s' = (∫ x in Set.Ioc (-R) R, FD ε β s s' u x • g x) +
      ∫ x in (Set.Ioc (-R) R)ᶜ, FD ε β s s' u x • g x :=
    (integral_add_compl measurableSet_Ioc hFi).symm
  rw [hK, ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  rw [hfull, ← sub_sub]
  calc _ ≤ η / 4 + η / 4 := norm_sub_le_of_le hmain htail
    _ ≤ η := by linarith

lemma approximable (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {ℓx ℓv T : ℝ} (hT : 0 ≤ T) (hℓv : 0 ≤ ℓv)
    (hx : ∀ x y, ∀ v ∈ Set.Icc 0 T, |ε x v - ε y v| ≤ ℓx * |x - y|)
    (hv : ∀ x v v', |ε x v - ε x v'| ≤ ℓv * (1 + |x|) * |v - v'|) :
    Approximable Γ ε β T := fun _ hη => exists_moving hi hp hT hℓv hx hv hη

end cells


/-! ## Rescaled bands -/

section band
open MeasureTheory

lemma phA_lin {I : Type*} (c : I → ℂ) (W₁ W₂ : ℝ → I → ℂ) (s : ℝ) (k : I) :
    ∀ r : List (Step m × ℝ),
      phA (r.map fun x => (x.1, fun k => c k * W₁ x.2 k + W₂ x.2 k)) s k =
        c k * phA (r.map fun x => (x.1, W₁ x.2)) s k + phA (r.map fun x => (x.1, W₂ x.2)) s k
  | [] => by simp [phA]
  | x :: r => by
    have ih := phA_lin c W₁ W₂ s k r
    simp only [List.map_cons, phA, Pi.add_apply, Pi.smul_apply, durA, List.map_map,
      Function.comp_def, ih, smul_eq_mul]
    ring

lemma phA_idx {I : Type*} (f : ℝ → ℂ) (s : ℝ) (k : I) :
    ∀ r : List (Step m × ℝ), phA (r.map fun x => (x.1, fun _ : I => f x.2)) s k =
      phA (r.map fun x => (x.1, fun _ : Unit => f x.2)) s ()
  | [] => by simp [phA]
  | x :: r => by
    have ih := phA_idx f s k r
    simp only [List.map_cons, phA, Pi.add_apply, Pi.smul_apply, durA, List.map_map,
      Function.comp_def, ih]

lemma phA_mono {I : Type*} (k : I) : ∀ r : List (AStep m I),
    (∀ x ∈ r, (x.2 k).im = 0 ∧ 0 ≤ (x.2 k).re) → ∀ {s s' : ℝ}, s' ≤ s →
      (phA r s' k).re ≤ (phA r s k).re
  | [], _, _, _, _ => by simp [phA]
  | x :: r, h, s, s', hs => by
    have ih := phA_mono k r (fun y hy => h y (List.mem_cons_of_mem _ hy)) hs
    have hx := (h x List.mem_cons_self).2
    simp only [phA, Pi.add_apply, Pi.smul_apply, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    have : min (max (s' - durA r) 0) x.1.t ≤ min (max (s - durA r) 0) x.1.t := by
      gcongr
    nlinarith

/-- The node of the auxiliary mode `k` of the rule `q`. -/
def node (q : List (ℂ × ℂ)) (k : Lex (Fin q.length × Fin m)) : ℂ := (q.get (ofLex k).1).1

/-- The auxiliary modes of the rule `q` for a band whose energies at time `0` are `c z`. -/
noncomputable def bandFam (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (c : ℝ) :
    Fam (Lex (Fin q.length × Fin m)) m :=
  ⟨fun k => c * node q k, (ruleFam Γ q).a, (ruleFam Γ q).b⟩

lemma bandFam_KD (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (c : ℝ) (θ : ℂ → ℂ)
    (α α' : Fin m) (u : ℝ) :
    (bandFam Γ q c).KD β α α' (fun k => θ (node q k)) u =
      ruleSum q (fun z => (gu β u (c * z) * Complex.exp (-Complex.I * θ z)) • Γ z) α α' := by
  have h1 : (bandFam Γ q c).KD β α α' (fun k => θ (node q k)) u = ∑ p : Fin q.length × Fin m,
      (if α = p.2 then 1 else 0) * ((q.get p.1).2 * Γ (q.get p.1).1 p.2 α') *
        (gu β u (c * (q.get p.1).1) * Complex.exp (-Complex.I * θ (q.get p.1).1)) := rfl
  have h2 : q = List.ofFn q.get := (List.ofFn_get q).symm
  have h3 : ruleSum q (fun z => (gu β u (c * z) * Complex.exp (-Complex.I * θ z)) • Γ z) =
      ∑ i, (q.get i).2 • ((gu β u (c * (q.get i).1) *
        Complex.exp (-Complex.I * θ (q.get i).1)) • Γ (q.get i).1) := by
    conv_lhs => rw [h2]
    exact Sectorial.ruleSum_ofFn _ _
  rw [h1, Fintype.sum_prod_type, h3, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ.symm]) (by simp)]
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [ite_true, one_mul]
  ring

variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- The rates of the rescaled band `α(v) z + μ(v)` on the nodes `z` of `q`. -/
noncomputable def bandW (q : List (ℂ × ℂ)) (α μ : ℝ → ℝ) (v : ℝ)
    (k : Lex (Fin q.length × Fin m)) : ℂ :=
  node q k * α v + μ v

lemma lip_cont {f : ℝ → ℝ} {ℓ : ℝ} (h : ∀ v v', |f v - f v'| ≤ ℓ * |v - v'|) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ℓ.toNNReal) fun v v' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (h v v').trans (by gcongr; exact Real.le_coe_toNNReal _)).continuous

lemma coarse_prim {f : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ v v', |f v - f v'| ≤ ℓ * |v - v'|)
    {N : ℕ} (hN : N ≠ 0) {l : List (Leg m)} {T : ℝ} (hlT : durL l ≤ T) {s : ℝ} (hs : 0 ≤ s)
    (hsl : s ≤ durL l) :
    |(phA (coarse N (fun v (_ : Unit) => (f v : ℂ)) l) s ()).re - Rescaled.prim f s| ≤
      ℓ * T ^ 2 / N := by
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hgT : ∀ g ∈ l, g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hlT
  have tr := coarse_track hN (fun v (_ : Unit) => (f v : ℂ)) () hℓ (fun v v' => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h v v') l hgT
  have hd : s ≤ durA (coarse N (fun v (_ : Unit) => (f v : ℂ)) l) := by
    rw [durA_coarse hN]; exact hsl
  have a1 := phA_track (Complex.continuous_ofReal.comp (lip_cont h)) (by positivity) _ tr s hs hd
  simp only [Function.comp_def] at a1
  rw [prim_eq] at a1
  have a2 := Complex.abs_re_le_norm (phA (coarse N (fun v (_ : Unit) => (f v : ℂ)) l) s () -
    ((Rescaled.prim f s : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at a2
  refine a2.trans (a1.trans ?_)
  have : s ≤ T := hsl.trans hlT
  rw [show ℓ * T ^ 2 / N = ℓ * T / N * T by ring]
  gcongr

/-- **Kernel of the rule on a rescaled band.** With the rates frozen on `N` steps per leg, the
    auxiliary modes of a rule `q` for `Γ` reproduce the driven family of the band up to the error
    of the rule, plus the error of the frozen drive. -/
lemma band_kernel {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ F, Sectorial.Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    {C' a : ℝ} (hC' : 0 ≤ C') (hC : ∀ β u s s' R : ℝ, 0 ≤ u → u ≤ β → 1 ≤ R →
      ‖(∫ x : ℝ, (gu β u x * Complex.exp (-Complex.I * x * s)) • Γ x) -
        ∫ x : ℝ, (gu β u x * Complex.exp (-Complex.I * x * s')) • Γ x‖ ≤
          C' * (R * |s - s'| + R ^ (-a)))
    (hi : Integrable fun x : ℝ => Γ x) {α μ : ℝ → ℝ} {ℓα ℓμ : ℝ} (hα : ∀ v, 0 ≤ α v)
    (hμ0 : μ 0 = 0) (hℓα : 0 ≤ ℓα) (hℓμ : 0 ≤ ℓμ) (hαL : ∀ v v', |α v - α v'| ≤ ℓα * |v - v'|)
    (hμL : ∀ v v', |μ v - μ v'| ≤ ℓμ * |v - v'|) {N : ℕ} (hN : N ≠ 0) {l : List (Leg m)} {T : ℝ}
    (hlT : durL l ≤ T) {R : ℝ} (hR : 1 ≤ R) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hsl : s ≤ durL l) (hu : 0 ≤ u) (huβ : u ≤ β) (i j : Fin m) :
    ‖(bandFam Γ q (α 0)).KD β i j (phA (coarse N (bandW q α μ) l) s -
        phA (coarse N (bandW q α μ) l) s') u -
          Rescaled.drivenFam Γ β u (Rescaled.band α μ) s s' i j‖
      ≤ ε + (∫ x : ℝ, ‖Γ x‖) * (2 * (ℓμ * T ^ 2 / N)) +
        C' * (R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) := by
  set cα := coarse N (fun v (_ : Unit) => (α v : ℂ)) l
  set cμ := coarse N (fun v (_ : Unit) => (μ v : ℂ)) l
  set A : ℝ := (phA cα s ()).re - (phA cα s' ()).re
  set M : ℝ := (phA cμ s ()).re - (phA cμ s' ()).re
  have hreal : ∀ (f : ℝ → ℝ) r, phA (coarse N (fun v (_ : Unit) => (f v : ℂ)) l) r () =
      ((phA (coarse N (fun v (_ : Unit) => (f v : ℂ)) l) r ()).re : ℂ) := fun f r =>
    Complex.ext rfl (by
      rw [Complex.ofReal_im]
      exact phA_im () _ (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp) r)
  have hlin : ∀ r (k : Lex (Fin q.length × Fin m)), phA (coarse N (bandW q α μ) l) r k =
      node q k * phA cα r () + phA cμ r () := fun r k => by
    have e := phA_lin (node q) (fun v _ => (α v : ℂ)) (fun v _ => (μ v : ℂ)) r k (sched N l)
    rw [phA_idx (fun v => (α v : ℂ)), phA_idx (fun v => (μ v : ℂ))] at e
    exact e
  have hph : (phA (coarse N (bandW q α μ) l) s - phA (coarse N (bandW q α μ) l) s') =
      fun (k : Lex (Fin q.length × Fin m)) => node q k * (A : ℂ) + (M : ℂ) := by
    funext k
    rw [Pi.sub_apply, hlin, hlin, hreal α s, hreal α s', hreal μ s, hreal μ s']
    simp only [A, M]; push_cast; ring
  have hA : 0 ≤ A := sub_nonneg.mpr (phA_mono () cα (fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp [hα]) hss)
  have hαc := lip_cont hαL
  have hμc := lip_cont hμL
  have hαi : ∀ r, IntervalIntegrable α volume 0 r := fun r => hαc.intervalIntegrable _ _
  have hμi : ∀ r, IntervalIntegrable μ volume 0 r := fun r => hμc.intervalIntegrable _ _
  set ΔA : ℝ := Rescaled.prim α s - Rescaled.prim α s'
  set ΔM : ℝ := Rescaled.prim μ s - Rescaled.prim μ s'
  have eA : |A - ΔA| ≤ 2 * (ℓα * T ^ 2 / N) := by
    have a1 := coarse_prim hℓα hαL hN hlT (hs'.trans hss) hsl
    have a2 := coarse_prim hℓα hαL hN hlT hs' (hss.trans hsl)
    calc |A - ΔA| = |((phA cα s ()).re - Rescaled.prim α s) -
          ((phA cα s' ()).re - Rescaled.prim α s')| := by simp only [A, ΔA]; ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have eM : |M - ΔM| ≤ 2 * (ℓμ * T ^ 2 / N) := by
    have a1 := coarse_prim hℓμ hμL hN hlT (hs'.trans hss) hsl
    have a2 := coarse_prim hℓμ hμL hN hlT hs' (hss.trans hsl)
    calc |M - ΔM| = |((phA cμ s ()).re - Rescaled.prim μ s) -
          ((phA cμ s' ()).re - Rescaled.prim μ s')| := by simp only [M, ΔM]; ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  set β' := (α 0 : ℝ) * β
  set u' := (α 0 : ℝ) * u
  have hu' : 0 ≤ u' := mul_nonneg (hα 0) hu
  have huβ' : u' ≤ β' := mul_le_mul_of_nonneg_left huβ (hα 0)
  obtain ⟨FN, hFN⟩ : ∃ F : ℂ → ℂ,
      F = fun ω => gu β' u' ω * Complex.exp (-Complex.I * ω * (A : ℂ)) :=
    ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F : ℂ → ℂ,
      F = fun ω => gu β' u' ω * Complex.exp (-Complex.I * ω * (ΔA : ℂ)) := ⟨_, rfl⟩
  obtain ⟨pM, hpM⟩ : ∃ c : ℂ, c = Complex.exp (-Complex.I * (M : ℂ)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ c : ℂ, c = Complex.exp (-Complex.I * (ΔM : ℂ)) := ⟨_, rfl⟩
  have hRS : ruleSum q (fun z => (gu β u (α 0 * z) *
      Complex.exp (-Complex.I * (z * (A : ℂ) + (M : ℂ)))) • Γ z) =
      pM • ruleSum q (fun z => FN z • Γ z) := by
    rw [← Rescaled.ruleSum_smul]
    congr 1; funext z
    rw [smul_smul, Rescaled.gu_scale, hFN, hpM]
    congr 1
    rw [show -Complex.I * (z * (A : ℂ) + (M : ℂ)) = -Complex.I * (M : ℂ) +
      -Complex.I * z * (A : ℂ) by ring, Complex.exp_add]
    ring
  have hK : (bandFam Γ q (α 0)).KD β i j (phA (coarse N (bandW q α μ) l) s -
      phA (coarse N (bandW q α μ) l) s') u = (pM • ruleSum q (fun z => FN z • Γ z)) i j := by
    rw [hph, bandFam_KD Γ q (α 0) (fun z => z * (A : ℂ) + (M : ℂ)), hRS]
  have hJ : Rescaled.drivenFam Γ β u (Rescaled.band α μ) s s' = p • ∫ x : ℝ, F0 x • Γ x := by
    rw [Rescaled.drivenFam_band' (hαi s) (hαi s') (hμi s) (hμi s') hμ0 β u, hp, hF0]
  have b1 : ‖ruleSum q (fun z => FN z • Γ z) - ∫ x : ℝ, FN x • Γ x‖ ≤ ε := by
    rw [norm_sub_rev]
    exact hq FN (hFN ▸ Sectorial.adm_kernel hu' huβ' hA)
  have hI0 : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  have b2 : ‖∫ x : ℝ, FN x • Γ x‖ ≤ ∫ x : ℝ, ‖Γ x‖ := by
    refine norm_integral_le_of_norm_le hi.norm (Filter.Eventually.of_forall fun x => ?_)
    rw [hFN, norm_smul, norm_mul, show -Complex.I * (x : ℂ) * (A : ℂ) =
      -Complex.I * ((x * A : ℝ) : ℂ) by push_cast; ring, Rescaled.norm_phase, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (Rescaled.norm_gu_real hu' huβ' _)
  have b3 : ‖pM - p‖ ≤ 2 * (ℓμ * T ^ 2 / N) := by
    rw [hpM, hp]
    refine (norm_exp_sub_real (Complex.ofReal_im _) (Complex.ofReal_im _)).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact eM
  have b4 : ‖(∫ x : ℝ, FN x • Γ x) - ∫ x : ℝ, F0 x • Γ x‖ ≤
      C' * (R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) := by
    rw [hFN, hF0]
    refine (hC β' u' A ΔA R hu' huβ' hR).trans ?_
    gcongr
  have hpn : ‖p‖ = 1 := by rw [hp]; exact Rescaled.norm_phase _
  have hpMn : ‖pM‖ = 1 := by rw [hpM]; exact Rescaled.norm_phase _
  rw [hK, hJ, ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ i j).trans ?_
  have e : pM • ruleSum q (fun z => FN z • Γ z) - p • ∫ x : ℝ, F0 x • Γ x =
      pM • (ruleSum q (fun z => FN z • Γ z) - ∫ x : ℝ, FN x • Γ x) +
        ((pM - p) • (∫ x : ℝ, FN x • Γ x) +
          p • ((∫ x : ℝ, FN x • Γ x) - ∫ x : ℝ, F0 x • Γ x)) := by
    simp only [smul_sub, sub_smul]; abel
  rw [e]
  have c1 : ‖pM • (ruleSum q (fun z => FN z • Γ z) - ∫ x : ℝ, FN x • Γ x)‖ ≤ ε := by
    rw [norm_smul, hpMn, one_mul]; exact b1
  have c2 : ‖(pM - p) • (∫ x : ℝ, FN x • Γ x)‖ ≤
      (∫ x : ℝ, ‖Γ x‖) * (2 * (ℓμ * T ^ 2 / N)) := by
    rw [norm_smul, mul_comm]; gcongr
  have c3 : ‖p • ((∫ x : ℝ, FN x • Γ x) - ∫ x : ℝ, F0 x • Γ x)‖ ≤
      C' * (R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) := by
    rw [norm_smul, hpn, one_mul]; exact b4
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add c1 (norm_add_le_of_le c2 c3)
    _ = _ := by ring

lemma band_approximable (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {α μ : ℝ → ℝ} {ℓα ℓμ : ℝ} (hα : ∀ v, 0 ≤ α v) (hℓα : 0 ≤ ℓα) (hℓμ : 0 ≤ ℓμ)
    (hαL : ∀ v v', |α v - α v'| ≤ ℓα * |v - v'|) (hμL : ∀ v v', |μ v - μ v'| ≤ ℓμ * |v - v'|)
    {T : ℝ} (hT : 0 ≤ T) : Approximable Γ (Rescaled.band α μ) β T := by
  refine approximable hi hp hT (add_nonneg hℓα hℓμ) (ℓx := α 0 + ℓα * T) (fun x y v hv => ?_)
    (fun x v v' => ?_)
  · have h1 : α v ≤ α 0 + ℓα * T := by
      have := hαL v 0
      rw [sub_zero, abs_of_nonneg hv.1] at this
      linarith [le_abs_self (α v - α 0), mul_le_mul_of_nonneg_left hv.2 hℓα]
    simp only [Rescaled.band]
    rw [show α v * x + μ v - (α v * y + μ v) = α v * (x - y) by ring, abs_mul,
      abs_of_nonneg (hα v)]
    gcongr
  · simp only [Rescaled.band]
    rw [show α v * x + μ v - (α v' * x + μ v') = (α v - α v') * x + (μ v - μ v') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a1 := hαL v v'
    have a2 := hμL v v'
    have a3 := abs_nonneg x
    have a4 := abs_nonneg (v - v')
    nlinarith [mul_le_mul_of_nonneg_right a1 a3, mul_nonneg hℓα a4,
      mul_nonneg (mul_nonneg hℓμ a3) a4]

/-- **Proposition 3(a) for the continuous bath with moving levels.** For a sectorial `Γ`, one rule
    `q` with `O(log² (1/ε))` nodes serves all rescaled bands `α(v) x + μ(v)` with `α ≥ 0`: its
    auxiliary modes, with the rates frozen on `N` steps per leg, give the correlator `c` of the
    continuous bath up to `4 η W² + 2 ℓ (1 + b) T² / N`, `W = 4 m (T + β)`, where
    `η = ε + C' (2 ℓ_μ T² / N + R · 2 ℓ_α T² / N + R^{-a})` for any `R ≥ 1`. -/
theorem band_moving {S : Finset ℝ} {σ C r a : ℝ} (G : Sectorial.IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K C' : ℝ, 0 < K ∧ 0 ≤ C' ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      ∀ (α μ : ℝ → ℝ) (ℓα ℓμ : ℝ), (∀ v, 0 ≤ α v) → μ 0 = 0 → 0 ≤ ℓα → 0 ≤ ℓμ →
      (∀ v v', |α v - α v'| ≤ ℓα * |v - v'|) → (∀ v v', |μ v - μ v'| ≤ ℓμ * |v - v'|) →
      ∀ (β T ℓ : ℝ) (h₀ : IOp m) (l : List (Leg m)) (c : ℂ), 0 < β →
      pp m * h₀ = h₀ * pp m → h₀.IsHermitian → 0 ≤ ℓ → (∀ g ∈ l, g.Good ℓ) → durL l ≤ T →
      IsDrivenCorrC Γ (Rescaled.band α μ) β T h₀ l c →
      ∀ (N : ℕ) (R η : ℝ), N ≠ 0 → 1 ≤ R →
      ε + C' * (2 * (ℓμ * T ^ 2 / N) + R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) ≤ η →
      η * (4 * m * (T + β)) ^ 2 < 1 / 4 →
      auxValD (bandFam Γ q (α 0)) β h₀ [] ≠ 0 ∧
        ‖auxCorrD (bandFam Γ q (α 0)) β h₀ (coarse N (bandW q α μ) l) - c‖ ≤
          4 * (η * (4 * m * (T + β)) ^ 2) + 2 * (ℓ * (1 + Folds.bΓ Γ) * T ^ 2 / N) := by
  have hi := Rescaled.integrable_sectorial G
  obtain ⟨K, hK, hQ⟩ := Sectorial.quadrature G
  obtain ⟨C₁, hC₁, hC⟩ := Rescaled.fam_sub_le_sectorial G
  have hI0 : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K, C₁ + ∫ x : ℝ, ‖Γ x‖, hK, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨q, hq1, -, -, hq⟩ := hQ ε hε hε2
  refine ⟨q, hq1, fun α μ ℓα ℓμ hα hμ0 hℓα hℓμ hαL hμL β T ℓ h₀ l c hβ H hh hℓ hl hlT hc N R η hN
    hR hη hs => ?_⟩
  have hT0 : 0 ≤ T := (durL_nonneg l).trans hlT
  have hη0 : 0 ≤ η := by
    have : 0 ≤ (C₁ + ∫ x : ℝ, ‖Γ x‖) * (2 * (ℓμ * T ^ 2 / N) + R * (2 * (ℓα * T ^ 2 / N)) +
      R ^ (-a)) := by positivity
    linarith
  refine continuum_moving (bandFam Γ q (α 0)) hi
    (band_approximable hi hp hα hℓα hℓμ hαL hμL hT0) hβ H hh hℓ hl hlT hc _ hN hη0 hs ?_
  intro i j s s' u h1 h2 h3 h4 h5
  refine (band_kernel (fun F hF => (hq F hF).2) hC₁ hC hi hα hμ0 hℓα hℓμ hαL hμL hN hlT hR
    h1 h2 h3 h4 h5 i j).trans (le_trans ?_ hη)
  have e1 : 0 ≤ 2 * (ℓμ * T ^ 2 / N) := by positivity
  have e2 : 0 ≤ R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a) := by positivity
  nlinarith

end band

end ImpurityComplexity.Exchange
