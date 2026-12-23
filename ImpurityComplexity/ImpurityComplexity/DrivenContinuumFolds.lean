import ImpurityComplexity.FloquetContinuum

/-! # Continuous baths with moving levels on several folds

`exchange_folds`: on `P + 1` folds, a discrete bath whose levels move continuously can be
exchanged for auxiliary modes whose frequencies are frozen on `N` steps per leg (`frz`), up to
`4 η W² + 4 (P + 1) ℓ (1 + b) T² / N`, `W = 4 m (P + 1) (T + β)`, uniformly in the levels. The
correlator of a continuous bath with moving levels on the folds is the limit over discrete baths
that approximate its driven kernel (`IsDrivenCorrCF`); it exists and is unique
(`exists_corrCF`, `IsDrivenCorrCF.unique`), and `continuum_folds` is the exchange in the
continuum. `band_folds` and `floquet_folds` are Proposition 3(a) and 3(c) on `P + 1` folds.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Thermofield Exchange Sectorial ComplexConjugate
open ModeWords hiding sg
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

variable {m L P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

/-! ## Cutting steps into pieces -/

/-- `l` is `l'` with some identity steps cut into pieces with the same drive, frequencies and
    couplings of the auxiliary modes; on steps of no duration the frequencies may differ. The
    levels and couplings of the bath are arbitrary. -/
inductive GSplit {L L' : ℕ} : List (GStep m L P J) → List (GStep m L' P J) → Prop
  | nil : GSplit [] []
  | keep (x : GStep m L P J) (y : GStep m L' P J) {l : List (GStep m L P J)}
      {l' : List (GStep m L' P J)} : x.toFStep = y.toFStep → (x.t = 0 ∨ x.w = y.w) →
      x.cp.a = y.cp.a → x.cp.b = y.cp.b → GSplit l l' → GSplit (x :: l) (y :: l')
  | grp (ys : List (GStep m L P J)) (y : GStep m L' P J) {l : List (GStep m L P J)}
      {l' : List (GStep m L' P J)} :
      (∀ x ∈ ys, x.h = y.h ∧ x.lam = y.lam ∧ x.w = y.w ∧ x.cp.a = y.cp.a ∧ x.cp.b = y.cp.b ∧
        x.A = 1 ∧ x.left = true ∧ x.o = false) → y.A = 1 → y.left = true → y.o = false →
      (ys.map (·.t)).sum = y.t → GSplit l l' → GSplit (ys ++ l) (y :: l')

section split
variable {L' : ℕ} (G' : Fam J m) {β : ℝ}

lemma GSplit.append {l₁ l₂ : List (GStep m L P J)} {l₁' l₂' : List (GStep m L' P J)}
    (h₁ : GSplit l₁ l₁') (h₂ : GSplit l₂ l₂') : GSplit (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | keep x y e1 e2 e3 e4 _ ih => exact GSplit.keep x y e1 e2 e3 e4 ih
  | grp ys y e1 e2 e3 e4 e5 _ ih =>
    rw [List.append_assoc]; exact GSplit.grp ys y e1 e2 e3 e4 e5 ih

lemma auxProdG_gsplit {l : List (GStep m L P J)} {l' : List (GStep m L' P J)} (h : GSplit l l')
    (h₀ : IOp m) : auxProdG G' β h₀ l = auxProdG G' β h₀ l' := by
  unfold auxProdG
  generalize (ext _ (dr (sp (pp m)) false (0 : Fin (P + 1)) (eo 1 true false)) *
    exp ((β : ℂ) • auxGenF G' P β false h₀ fun _ => 1) * 1 :
      Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) = Y
  induction h with
  | nil => rfl
  | keep x y e1 e2 e3 e4 _ ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    have h1 : x.o = y.o := congrArg (fun s => s.o) e1
    have h2 : x.fold = y.fold := congrArg (fun s => s.fold) e1
    have h3 : x.A = y.A := congrArg (fun s => s.A) e1
    have h4 : x.left = y.left := congrArg (fun s => s.left) e1
    have h5 : x.t = y.t := congrArg (fun s => s.t) e1
    have h6 : x.h = y.h := congrArg (fun s => s.h) e1
    have h7 : x.lam = y.lam := congrArg (fun s => s.lam) e1
    have h8 : exp ((x.t : ℂ) • auxGenG G' β P x.h x.lam x.w x.cp.a x.cp.b) =
        exp ((y.t : ℂ) • auxGenG G' β P y.h y.lam y.w y.cp.a y.cp.b) := by
      rw [← h5, h6, h7, e3, e4]
      rcases e2 with e | e
      · rw [e]; simp
      · rw [e]
    rw [h1, h2, h3, h4, h8]
  | grp ys y hy hA hl ho ht _ ih =>
    rw [List.foldr_append, ih, List.foldr_cons]
    set X := auxGenG G' β P y.h y.lam y.w y.cp.a y.cp.b
    have hg : ∀ (zs : List (GStep m L P J)), (∀ x ∈ zs, x.h = y.h ∧ x.lam = y.lam ∧
        x.w = y.w ∧ x.cp.a = y.cp.a ∧ x.cp.b = y.cp.b ∧ x.A = 1 ∧ x.left = true ∧
          x.o = false) → ∀ Z : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ,
        zs.foldr (fun s Y => ext _ (dr (sp (pp m)) s.o s.fold (eo s.A s.left s.o)) *
          exp ((s.t : ℂ) • auxGenG G' β P s.h s.lam s.w s.cp.a s.cp.b) * Y) Z =
          exp ((((zs.map (·.t)).sum : ℝ) : ℂ) • X) * Z := by
      intro zs
      induction zs with
      | nil => intro _ Z; simp
      | cons z zs ihz =>
        intro hz Z
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hz z List.mem_cons_self
        rw [List.foldr_cons, ihz (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
        rw [e1, e2, e3, e4, e5, e6, e7, e8, eo_one, dr_one, ext_one, Matrix.one_mul,
          ← Matrix.mul_assoc, ← exp_add_commute (((Commute.refl X).smul_left _).smul_right _),
          ← add_smul, List.map_cons, List.sum_cons]
        push_cast; rfl
    rw [hg ys hy]
    rw [hA, hl, ho, eo_one, dr_one, ext_one, Matrix.one_mul, ht]

lemma cov_even {A B : List (FStep m P)} (hA : ∀ x ∈ A, x.o = false) (k : Fin (P + 1)) :
    cov (A ++ B) k = cov B k := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.cons_append, cov, ih fun x hx => hA x (List.mem_cons_of_mem _ hx),
      hA a List.mem_cons_self]
    simp

lemma sgnF_even {A B : List (FStep m P)} (hA : ∀ x ∈ A, x.o = false) :
    sgnF (A ++ B) = sgnF B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.cons_append, sgnF, ih fun x hx => hA x (List.mem_cons_of_mem _ hx),
      hA a List.mem_cons_self]
    simp

lemma sgn_gsplit {l : List (GStep m L P J)} {l' : List (GStep m L' P J)} (h : GSplit l l') :
    (∀ k, cov (l.map (·.toFStep)) k = cov (l'.map (·.toFStep)) k) ∧
      sgnF (l.map (·.toFStep)) = sgnF (l'.map (·.toFStep)) := by
  induction h with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | keep x y e1 _ _ _ _ ih =>
    constructor
    · intro k; simp only [List.map_cons, cov, e1, ih.1]
    · simp only [List.map_cons, sgnF, e1, ih.1, ih.2]
  | grp ys y hy _ _ ho _ _ ih =>
    have he : ∀ x ∈ ys.map (·.toFStep), x.o = false := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact (hy z hz).2.2.2.2.2.2.2
    rw [List.map_append, List.map_cons]
    refine ⟨fun k => ?_, ?_⟩
    · rw [cov_even he, cov, ih.1, ho]; simp
    · rw [sgnF_even he, sgnF, ih.2, ho]; simp

lemma auxCorrG_gsplit {l : List (GStep m L P J)} {l' : List (GStep m L' P J)} (h : GSplit l l')
    (h₀ : IOp m) : auxCorrG G' β h₀ l = auxCorrG G' β h₀ l' := by
  unfold auxCorrG auxValG sgnG
  rw [auxProdG_gsplit G' h, (sgn_gsplit h).2]

/-- The auxiliary frequencies as steps. -/
def wA {L : ℕ} (l : List (GStep m L P J)) : List (AStep m J) := l.map fun x => (x.toStep, x.w)

lemma durA_wA {L : ℕ} (l : List (GStep m L P J)) : durA (wA l) = (l.map (·.t)).sum := by
  simp [wA, durA, Function.comp_def]

lemma phA_gsplit {l : List (GStep m L P J)} {l' : List (GStep m L' P J)} (h : GSplit l l') :
    durA (wA l) = durA (wA l') ∧ ∀ s, phA (wA l) s = phA (wA l') s := by
  induction h with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | keep x y e1 e2 _ _ _ ih =>
    have h5 : x.t = y.t := congrArg (fun s => s.t) e1
    have hst : x.toStep = y.toStep := congrArg (fun s => s.toStep) e1
    refine ⟨?_, fun s => ?_⟩
    · simp only [wA, List.map_cons, durA_cons] at ih ⊢
      rw [h5, ih.1]
    · simp only [wA, List.map_cons, phA] at ih ⊢
      rw [ih.2, ih.1, hst]
      rcases e2 with e | e
      · have e' : y.toStep.t = 0 := by rw [← hst]; exact e
        rw [e']; simp
      · rw [e]
  | grp ys y hy _ _ _ ht _ ih =>
    have hd : durA (wA ys) = y.t := by rw [durA_wA, ht]
    refine ⟨?_, fun s => ?_⟩
    · simp only [wA, List.map_append, List.map_cons, durA_append, durA_cons] at ih hd ⊢
      rw [ih.1, hd]
    · simp only [wA, List.map_append, List.map_cons] at ih hd ⊢
      rw [phA_append, phA, ih.2, ih.1, phA_const (ys.map fun x => (x.toStep, x.w))
        (fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact (hy x hx).2.2.1), hd]

end split

/-! ## The fine steps of the fold legs -/

/-- A step of one fold as a step on fold `j`, with couplings `c`. -/
def toG (j : Fin (P + 1)) (c : Cpl m L J) (d : DStep m L J) : GStep m L P J :=
  ⟨⟨d.toStep, j⟩, d.e, d.w, c⟩

/-- Duration of the fold legs `l`. -/
def durF (l : List (FLeg m P)) : ℝ := durL (l.map (·.toLeg))

lemma durF_cons (g : FLeg m P) (l : List (FLeg m P)) : durF (g :: l) = g.t + durF l := by
  rw [durF, List.map_cons, durL_cons]; rfl

lemma durF_nonneg (l : List (FLeg m P)) : 0 ≤ durF l := durL_nonneg _

lemma durF_eq (l : List (FLeg m P)) : durF l = (l.map fun g => g.t).sum := by
  simp [durF, durL, Function.comp_def]

/-- **The fine steps**: on each leg `N M` constant steps, the drive and the frequencies `W` frozen
    on groups of `M`, the levels `E` at the left ends of the steps, couplings `c`. -/
noncomputable def dfineF (c : Cpl m L J) (N M : ℕ) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    List (FLeg m P) → List (GStep m L P J)
  | [] => []
  | g :: r => (LLeg.wfine N M (fun s => W (durF r + s)) ⟨g.toLeg, fun s => E (durF r + s)⟩).map
      (toG g.fold c) ++ dfineF c N M E W r

lemma dfineF_toD (c : Cpl m L J) (N M : ℕ) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    ∀ l : List (FLeg m P), (dfineF c N M E W l).map (·.toD) = dfine N M E W (l.map (·.toLeg))
  | [] => rfl
  | g :: r => by
    have e : (GStep.toD ∘ toG g.fold c : DStep m L J → DStep m L J) = id := rfl
    rw [dfineF, List.map_append, List.map_map, dfineF_toD c N M E W r, List.map_cons, dfine, e,
      List.map_id]
    rfl

lemma tdur_append (A B : List (FStep m P)) : tdur (A ++ B) = tdur A + tdur B := by
  simp [tdur]

lemma frz_append (G' : Fam J m) (W : ℝ → J → ℂ) : ∀ A B : List (FStep m P),
    frz G' W (A ++ B) = frz G' (fun v => W (tdur B + v)) A ++ frz G' W B
  | [], _ => rfl
  | a :: A, B => by
    rw [List.cons_append, frz, frz, frz_append G' W A B, tdur_append, add_comm (tdur A)]
    rfl

lemma tdur_steps (g : Leg m) (τ : ℝ) (hτ : 0 ≤ τ) (j : Fin (P + 1)) :
    ∀ k, tdur ((g.steps τ hτ k).map fun s => (⟨s, j⟩ : FStep m P)) = k * τ
  | 0 => by simp [tdur, Leg.steps]
  | k + 1 => by
    rw [Leg.steps, List.map_cons]
    have := tdur_steps g τ hτ j k
    simp only [tdur, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; ring

lemma tdur_refine {N : ℕ} (hN : N ≠ 0) (g : FLeg m P) : tdur (FLeg.refine N g) = g.t := by
  rw [FLeg.refine, Leg.refine, List.map_cons]
  have := tdur_steps g.toLeg (g.t / N) (div_nonneg g.t_nonneg N.cast_nonneg) g.fold N
  simp only [tdur, List.map_cons, List.sum_cons] at this ⊢
  rw [this]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  show 0 + _ = _
  field_simp
  ring

lemma tdur_flat {N : ℕ} (hN : N ≠ 0) :
    ∀ l : List (FLeg m P), tdur (l.flatMap (FLeg.refine N)) = durF l
  | [] => by simp [tdur, durF, durL]
  | g :: r => by rw [List.flatMap_cons, tdur_append, tdur_refine hN, tdur_flat hN r, durF_cons]

lemma wA_frz (G' : Fam J m) (W : ℝ → J → ℂ) :
    ∀ l : List (FStep m P), wA (frz G' W l) = fzA W l
  | [] => rfl
  | s :: r => by rw [frz, fzA, ← wA_frz G' W r]; rfl

/-- **The fine steps split the frozen steps.** -/
lemma gsplit_dfineF (G' : Fam J m) {c : Cpl m L J} (hca : c.a = G'.a) (hcb : c.b = G'.b)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    ∀ l : List (FLeg m P), GSplit (dfineF c N M E W l) (frz G' W (l.flatMap (FLeg.refine N)))
  | [] => GSplit.nil
  | g :: r => by
    rw [dfineF, List.flatMap_cons, frz_append, tdur_flat hN]
    refine GSplit.append ?_ (gsplit_dfineF G' hca hcb hN hM E W r)
    set G : LLeg m L := ⟨g.toLeg, fun s => E (durF r + s)⟩
    set w : ℝ → J → ℂ := fun s => W (durF r + s)
    rw [LLeg.wfine, List.map_cons, FLeg.refine, Leg.refine, List.map_cons, frz]
    refine GSplit.keep _ _ rfl (Or.inl rfl) hca hcb ?_
    have hτ : 0 ≤ g.t / ((N * M : ℕ) : ℝ) := div_nonneg g.t_nonneg (Nat.cast_nonneg _)
    have hτN : 0 ≤ g.t / N := div_nonneg g.t_nonneg N.cast_nonneg
    have key : ∀ k : ℕ, GSplit ((G.wsteps w (g.t / (N * M : ℕ)) hτ
        (fun j => (j / M : ℕ) * (g.t / N)) (fun j => j * (g.t / (N * M : ℕ)))
        (fun j => (j / M : ℕ) * (g.t / N)) (k * M)).map (toG g.fold c))
        (frz G' w ((g.toLeg.steps (g.t / N) hτN k).map fun s => (⟨s, g.fold⟩ : FStep m P))) := by
      intro k
      induction k with
      | zero => simp only [Nat.zero_mul, LLeg.wsteps, Leg.steps, List.map_nil, frz]; exact .nil
      | succ k ihk =>
        rw [add_mul, one_mul, wsteps_add, List.map_append, Leg.steps, List.map_cons, frz]
        refine GSplit.grp _ _ (fun y hy => ?_) rfl rfl rfl ?_ ihk
        · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
          obtain ⟨j, hj, e1, e2, -, e4, e5, e6, -, e8⟩ := mem_wsteps G w _ hτ hy'
          have hd : (k * M + j) / M = k := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hM),
              Nat.div_eq_of_lt hj, zero_add]
          refine ⟨?_, ?_, ?_, hca, hcb, e4, e5, e6⟩
          · show y'.h = g.h (k * (g.t / N)); rw [e1, hd]
          · show y'.lam = g.lam (k * (g.t / N)); rw [e2, hd]
          · show y'.w = W (durF r + tdur ((g.toLeg.steps (g.t / N) hτN k).map
              fun s => (⟨s, g.fold⟩ : FStep m P)))
            rw [e8, hd, tdur_steps]
        · have := durA_wsteps G w _ hτ (fun x => x.w) (fun i => (((k * M + i) / M : ℕ) : ℝ) *
            (g.t / N)) (fun i => ((k * M + i : ℕ) : ℝ) * (g.t / (N * M : ℕ)))
            (fun i => (((k * M + i) / M : ℕ) : ℝ) * (g.t / N)) M
          simp only [durA, List.map_map, Function.comp_def] at this
          simp only [List.map_map, Function.comp_def]
          rw [show (fun x => (toG g.fold c x : GStep m L P J).t) = fun x => x.t from rfl, this]
          show (M : ℝ) * (g.t / ((N * M : ℕ) : ℝ)) = g.t / N
          have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
          push_cast; field_simp
    simpa using key N

/-! ## Fold legs with moving levels -/

/-- A fold leg whose bath level `p` has energy `e s p` at time `s`. -/
structure FLLeg (m L P : ℕ) extends LLeg m L where
  fold : Fin (P + 1)

/-- The fold legs `l` with bath levels `E v` at global time `v`. -/
def liftF (E : ℝ → Fin L → ℝ) : List (FLeg m P) → List (FLLeg m L P)
  | [] => []
  | g :: r => ⟨⟨g.toLeg, fun s => E (durF r + s)⟩, g.fold⟩ :: liftF E r

/-- The forward branch of fold `k`; `U g` is the propagator of the leg `g`. -/
noncomputable def fwdM (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (FLLeg m L P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (if g.fold = k ∧ g.left = true then imp g.A else 1) * (U g * fwdM U l k)
/-- The backward branch of fold `k`. -/
noncomputable def bwdM (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ) :
    List (FLLeg m L P) → Fin (P + 1) → Matrix (Occ m L) (Occ m L) ℂ
  | [], _ => 1
  | g :: l, k => (bwdM U l k * (U g)ᴴ) * (if g.fold = k ∧ g.left = false then imp g.A else 1)

/-- **The contour word with moving levels** `B_P A_P ⋯ B_1 A_1 B_0 A_0`. -/
noncomputable def CwM (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ) (l : List (FLLeg m L P)) :
    Matrix (Occ m L) (Occ m L) ℂ :=
  oP (P + 1) fun k => bwdM U l k * fwdM U l k

/-- `U` gives the propagators of the legs `l`, by Schrödinger's equation with moving levels. -/
def PropsM (D : DiscreteModel m L) (l : List (FLLeg m L P))
    (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  ∀ g ∈ l, IsProp (legHL D g.toLLeg) g.t (U g)

/-- The contour-ordered correlator with moving levels, in the thermal state of `H(h₀)`. -/
noncomputable def corrM (D : DiscreteModel m L) (β : ℝ) (h₀ : IOp m) (l : List (FLLeg m L P))
    (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ) : ℂ :=
  (CwM U l * heat (HW D h₀ fun _ => 1) β).trace / (heat (HW D h₀ fun _ => 1) β).trace

lemma liftG_good {E : ℝ → Fin L → ℝ} {ℓ ℓE : ℝ} (hE : LevLip E ℓE) {g : Leg m} (o : ℝ)
    (hg : g.Good ℓ) : (⟨g, fun s => E (o + s)⟩ : LLeg m L).Good (max ℓ ℓE) := by
  refine ⟨hg.mono (le_max_left _ _), fun s _ s' _ p => ?_⟩
  refine (hE p _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

lemma liftF_good {E : ℝ → Fin L → ℝ} {ℓ ℓE : ℝ} (hE : LevLip E ℓE) :
    ∀ l : List (FLeg m P), (∀ g ∈ l, g.toLeg.Good ℓ) →
      ∀ g ∈ liftF E l, g.toLLeg.Good (max ℓ ℓE)
  | [], _ => by simp [liftF]
  | g :: r, hl => by
    intro G hG
    rw [liftF, List.mem_cons] at hG
    rcases hG with rfl | hG
    · exact liftG_good hE _ (hl g List.mem_cons_self)
    · exact liftF_good hE r (fun g hg => hl g (List.mem_cons_of_mem _ hg)) G hG

/-- The propagators exist. -/
lemma exists_propsM (D : DiscreteModel m L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {l : List (FLLeg m L P)}
    (hl : ∀ g ∈ l, g.toLLeg.Good ℓ) : ∃ U, PropsM D l U := by
  classical
  have h : ∀ g : FLLeg m L P, ∃ V, g ∈ l → IsProp (legHL D g.toLLeg) g.t V := by
    intro g
    by_cases hg : g ∈ l
    · have hv : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hL := legHL_lip D (hl g hg) hℓ (le_refl D.v)
      have hc : ContinuousOn (legHL D g.toLLeg) (Set.Icc 0 g.t) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := (ℓ * (1 + (D.v + L))).toNNReal)
          fun s hs s' hs' => ?_).continuousOn
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        exact hL s hs s' hs'
      obtain ⟨V, hV⟩ := exists_isProp g.t_nonneg hc
      exact ⟨V, fun _ => hV⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose U hU using h
  exact ⟨U, hU⟩

/-! ## Constant steps approximate the moving levels on every branch -/

section trotter
variable (D : DiscreteModel m L) (G' : Fam J m)

/-- The constant steps apply `prodL` on every branch. -/
lemma words_wsteps {G : LLeg m L} (hg : ∀ s, (G.h s).IsHermitian) (w : ℝ → J → ℂ) (τ : ℝ)
    (hτ : 0 ≤ τ) (a b c : ℕ → ℝ) (j : Fin (P + 1)) (rest : List (GStep m L P J))
    (i : Fin (P + 1)) : ∀ k : ℕ,
    fwdG D (((G.wsteps w τ hτ a b c k).map (toG j (base D G'))) ++ rest) i =
        prodL (stepH D G a b) τ k * fwdG D rest i ∧
      bwdG D (((G.wsteps w τ hτ a b c k).map (toG j (base D G'))) ++ rest) i =
        bwdG D rest i * (prodL (stepH D G a b) τ k)ᴴ
  | 0 => by simp [LLeg.wsteps, prodL]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := words_wsteps hg w τ hτ a b c j rest i k
    rw [LLeg.wsteps, List.map_cons, List.cons_append, fwdG, bwdG, h1, h2,
      prodL_conj (herm_stepH D hg a b), prodL]
    simp only [toG, imp_one, ite_self, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    exact ⟨rfl, rfl⟩

/-- The fine steps of a leg apply `prodL`, then the operator. -/
lemma words_wfine {G : LLeg m L} (hg : ∀ s, (G.h s).IsHermitian) (N M : ℕ) (w : ℝ → J → ℂ)
    (j : Fin (P + 1)) (rest : List (GStep m L P J)) (i : Fin (P + 1)) :
    fwdG D ((LLeg.wfine N M w G).map (toG j (base D G')) ++ rest) i =
        (if j = i ∧ G.left = true then imp G.A else 1) *
          (prodL (stepH D G (fun k => ((k / M : ℕ) : ℝ) * (G.t / N))
            (fun k => (k : ℝ) * (G.t / (N * M : ℕ)))) (G.t / (N * M : ℕ)) (N * M) *
              fwdG D rest i) ∧
      bwdG D ((LLeg.wfine N M w G).map (toG j (base D G')) ++ rest) i =
        (bwdG D rest i * (prodL (stepH D G (fun k => ((k / M : ℕ) : ℝ) * (G.t / N))
            (fun k => (k : ℝ) * (G.t / (N * M : ℕ)))) (G.t / (N * M : ℕ)) (N * M))ᴴ) *
          (if j = i ∧ G.left = false then imp G.A else 1) := by
  obtain ⟨h1, h2⟩ := words_wsteps D G' hg w _ (div_nonneg G.t_nonneg (Nat.cast_nonneg _))
    (fun k => ((k / M : ℕ) : ℝ) * (G.t / N)) (fun k => (k : ℝ) * (G.t / (N * M : ℕ)))
    (fun k => ((k / M : ℕ) : ℝ) * (G.t / N)) j rest i (N * M)
  rw [LLeg.wfine, List.map_cons, List.cons_append, fwdG, bwdG, h1, h2]
  have e1 : ufG D (toG j (base D G') ⟨G.last, w 0⟩ : GStep m L P J) = 1 := by
    show exp ((-(Complex.I * (0 : ℝ))) • _) = _; simp
  have e2 : ubG D (toG j (base D G') ⟨G.last, w 0⟩ : GStep m L P J) = 1 := by
    show exp ((Complex.I * (0 : ℝ)) • _) = _; simp
  rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

/-- On one leg, the propagator with moving levels and the fine steps differ by at most
    `ℓ (1 + b) t² / N + ℓ' (1 + b + L) t² / (N M)`. -/
lemma prop_sub_fine {ℓ ℓ' b : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') (hb : D.v ≤ b) {N M : ℕ}
    (hN : N ≠ 0) (hM : M ≠ 0) {G : LLeg m L} (hG : G.Good ℓ') (hG' : G.toLeg.Good ℓ)
    {U : Matrix (Occ m L) (Occ m L) ℂ} (hU : IsProp (legHL D G) G.t U) :
    ‖U - prodL (stepH D G (fun k => ((k / M : ℕ) : ℝ) * (G.t / N))
        (fun k => (k : ℝ) * (G.t / (N * M : ℕ)))) (G.t / (N * M : ℕ)) (N * M)‖ ≤
      ℓ * (1 + b) * G.t ^ 2 / N + ℓ' * (1 + (b + L)) * G.t ^ 2 / (N * M : ℕ) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h1 := hU.sub_prodE_le G.t_nonneg (fun s _ => herm_legHL D hG.1.1 s)
    (legHL_lip D hG hℓ' hb) (by positivity) (Nat.mul_ne_zero hN hM)
  rw [prodE_eq] at h1
  have h2 := prod_cfine_sub D hℓ hb hN hM hG'
  have e : prodL (fun j => legHL D G (j * (G.t / (N * M : ℕ)))) (G.t / (N * M : ℕ)) (N * M) =
      prodL (stepH D G (fun j => j * (G.t / (N * M : ℕ))) (fun j => j * (G.t / (N * M : ℕ))))
        (G.t / (N * M : ℕ)) (N * M) := rfl
  rw [e] at h1
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq
    (add_comm _ _))

/-- **Constant steps approximate every branch of the word with moving levels.** -/
lemma words_nearM {ℓ ℓE b : ℝ} (hℓ : 0 ≤ ℓ) {E : ℝ → Fin L → ℝ}
    (hE : LevLip E ℓE) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (W : ℝ → J → ℂ)
    {U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ} (i : Fin (P + 1)) :
    ∀ l : List (FLeg m P), (∀ g ∈ l, g.toLeg.Good ℓ) → PropsM D (liftF E l) U →
      (‖fwdM U (liftF E l) i‖ ≤ 1 ∧ ‖bwdM U (liftF E l) i‖ ≤ 1) ∧
      (‖fwdG D (dfineF (base D G') N M E W l) i‖ ≤ 1 ∧
        ‖bwdG D (dfineF (base D G') N M E W l) i‖ ≤ 1) ∧
      ‖fwdM U (liftF E l) i - fwdG D (dfineF (base D G') N M E W l) i‖ ≤
          (ℓ * (1 + b) / N + max ℓ ℓE * (1 + (b + L)) / (N * M : ℕ)) * durF l ^ 2 ∧
      ‖bwdM U (liftF E l) i - bwdG D (dfineF (base D G') N M E W l) i‖ ≤
          (ℓ * (1 + b) / N + max ℓ ℓE * (1 + (b + L)) / (N * M : ℕ)) * durF l ^ 2 := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have h0 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  set κ := ℓ * (1 + b) / N + max ℓ ℓE * (1 + (b + L)) / (N * M : ℕ) with hκ
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ max ℓ ℓE := le_max_of_le_left hℓ
    positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨⟨h0, h0⟩, ⟨h0, h0⟩, by simp [fwdM, fwdG, liftF, dfineF]; positivity,
      by simp [bwdM, bwdG, liftF, dfineF]; positivity⟩
  | cons g l ih =>
    intro hl hU
    have hg := hl g List.mem_cons_self
    set G : LLeg m L := ⟨g.toLeg, fun s => E (durF l + s)⟩
    have hG : G.Good (max ℓ ℓE) := liftG_good hE _ hg
    have hmem : (⟨G, g.fold⟩ : FLLeg m L P) ∈ liftF E (g :: l) := List.mem_cons_self
    have hUg := hU _ hmem
    have hH : ∀ s, (legHL D G s).IsHermitian := herm_legHL D hg.1
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      fun g hg => hU g (List.mem_cons_of_mem _ hg)
    set X := prodL (stepH D G (fun k => ((k / M : ℕ) : ℝ) * (G.t / N))
      (fun k => (k : ℝ) * (G.t / (N * M : ℕ)))) (G.t / (N * M : ℕ)) (N * M)
    have h2 : ‖U ⟨G, g.fold⟩ - X‖ ≤ κ * G.t ^ 2 := by
      refine (prop_sub_fine D hℓ (le_max_of_le_left hℓ) hb hN hM hG hg hUg).trans_eq ?_
      rw [hκ]; ring
    have h3 := hUg.norm_le G.t_nonneg fun s _ => hH s
    have h4 : ‖X‖ ≤ 1 := norm_prodL (herm_stepH D hg.1 _ _) _ _
    have h3' := (l2_opNorm_conjTranspose (U ⟨G, g.fold⟩)).trans_le h3
    have h4' := (l2_opNorm_conjTranspose X).trans_le h4
    have h2' : ‖(U ⟨G, g.fold⟩)ᴴ - Xᴴ‖ ≤ κ * G.t ^ 2 := by
      rw [← conjTranspose_sub]; exact (l2_opNorm_conjTranspose _).trans_le h2
    have hs : κ * G.t ^ 2 + κ * durF l ^ 2 ≤ κ * durF (g :: l) ^ 2 := by
      rw [durF_cons]
      show κ * g.t ^ 2 + _ ≤ _
      have := durF_nonneg l
      have := g.t_nonneg
      nlinarith [mul_nonneg hκ0 (mul_nonneg g.t_nonneg (durF_nonneg l))]
    have o1 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = true)
    have o2 := norm_op (L := L) hg.2.1 (g.fold = i ∧ g.left = false)
    have hz : ∀ Y : Matrix (Occ m L) (Occ m L) ℂ, ‖Y - Y‖ ≤ 0 := fun Y => by simp
    obtain ⟨w1, w2⟩ := words_wfine D G' (G := G) hg.1 N M (fun s => W (durF l + s)) g.fold
      (dfineF (base D G') N M E W l) i
    have ef : fwdM U (liftF E (g :: l)) i = (if g.fold = i ∧ g.left = true then imp g.A else 1) *
        (U ⟨G, g.fold⟩ * fwdM U (liftF E l) i) := rfl
    have eb : bwdM U (liftF E (g :: l)) i = (bwdM U (liftF E l) i * (U ⟨G, g.fold⟩)ᴴ) *
        (if g.fold = i ∧ g.left = false then imp g.A else 1) := rfl
    have ed : dfineF (base D G') N M E W (g :: l) = (LLeg.wfine N M (fun s => W (durF l + s)) G).map
        (toG g.fold (base D G')) ++ dfineF (base D G') N M E W l := rfl
    rw [ef, eb, ed, w1, w2]
    refine ⟨⟨mul_contr o1 (mul_contr h3 a1), mul_contr (mul_contr a2 h3') o2⟩,
      ⟨mul_contr o1 (mul_contr h4 a3), mul_contr (mul_contr a4 h4') o2⟩, ?_, ?_⟩
    · have := sub_mul_le (mul_contr h3 a1) o1 (hz _) (sub_mul_le a1 h4 h2 a5)
      linarith
    · have := sub_mul_le o2 (mul_contr a4 h4') (sub_mul_le h3' a4 a6 h2') (hz _)
      linarith

/-- **The fine steps approximate the correlator with moving levels** on `P + 1` folds. -/
lemma corrM_sub_le {β ℓ ℓE b T : ℝ} (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ)
    {E : ℝ → Fin L → ℝ} (hE : LevLip E ℓE) (hb : D.v ≤ b) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (W : ℝ → J → ℂ) {h₀ : IOp m} (hh : h₀.IsHermitian) {l : List (FLeg m P)}
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hT : durF l ≤ T)
    {U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ} (hU : PropsM D (liftF E l) U) :
    ‖corrM D β h₀ (liftF E l) U - corrG D β h₀ (dfineF (base D G') N M E W l)‖ ≤
      4 * (P + 1) * ((ℓ * (1 + b) / N + max ℓ ℓE * (1 + (b + L)) / (N * M : ℕ)) * T ^ 2) := by
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  set κ := ℓ * (1 + b) / N + max ℓ ℓE * (1 + (b + L)) / (N * M : ℕ) with hκ
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ max ℓ ℓE := le_max_of_le_left hℓ
    positivity
  have h1 : ‖(1 : Matrix (Occ m L) (Occ m L) ℂ)‖ ≤ 1 := norm_one_matrix_le
  have hH := herm_HW D hh fun _ => 1
  obtain ⟨hpos, him⟩ := partition_pos hH hβ
  have h := fun i => words_nearM D G' hℓ hE hb hN hM W (U := U) i l hl hU
  obtain ⟨a1, a2, a3⟩ := oP_near (P + 1) (fun k => bwdM U (liftF E l) k * fwdM U (liftF E l) k)
    (fun k => bwdG D (dfineF (base D G') N M E W l) k * fwdG D (dfineF (base D G') N M E W l) k)
    (fun k => mul_contr (h k).1.2 (h k).1.1) (fun k => mul_contr (h k).2.1.2 (h k).2.1.1)
    fun k => sub_mul_le (h k).1.1 (h k).2.1.2 (h k).2.2.2 (h k).2.2.1
  have hn : Near (heat (HW D h₀ fun _ => 1) β) ((P + 1 : ℕ) * (κ * durF l ^ 2 + κ * durF l ^ 2))
      (CwM U (liftF E l) * heat (HW D h₀ fun _ => 1) β)
      (CwG D (dfineF (base D G') N M E W l) * heat (HW D h₀ fun _ => 1) β) :=
    ⟨_, 1, _, 1, by simp [CwM], by simp [CwG], a1, h1, a2, h1, a3, by simp; positivity⟩
  have h2 : ‖(heat (HW D h₀ fun _ => 1) β).trace‖ = (heat (HW D h₀ fun _ => 1) β).trace.re := by
    rw [him, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  rw [corrM, corrG, ← sub_div, norm_div, h2, div_le_iff₀ hpos]
  refine (hn.trace_le hH hβ).trans ?_
  have := durF_nonneg l
  have hT2 : durF l ^ 2 ≤ T ^ 2 := by gcongr
  calc _ = 4 * (P + 1) * (κ * durF l ^ 2) * (heat (HW D h₀ fun _ => 1) β).trace.re := by
        push_cast; ring
    _ ≤ _ := by gcongr

end trotter

/-! ## Exchanging a bath with moving levels on several folds -/

lemma dfineF_cp (c : Cpl m L J) (N M : ℕ) (E : ℝ → Fin L → ℝ) (W : ℝ → J → ℂ) :
    ∀ l : List (FLeg m P), ∀ s ∈ dfineF c N M E W l, s.cp = c
  | [], _, h => by simp [dfineF] at h
  | g :: r, s, h => by
    rw [dfineF, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl
    · exact dfineF_cp c N M E W r s h

/-- **A bath with moving levels can be exchanged for auxiliary modes on `P + 1` folds.** Let the
    drive be Lipschitz with constant `ℓ` and the levels `E` Lipschitz in time, and let `U` be the
    propagators of the legs with the moving levels. If the auxiliary family `G'`, with frequencies
    `W v` frozen at the left ends of the `N` constant steps per leg, reproduces the driven kernel
    of the bath up to `η`, the auxiliary correlator equals the contour-ordered one up to
    `4 η W² + 4 (P + 1) ℓ (1 + b) T² / N`, `W = 4 m (P + 1) (T + β)`, `b ≥ v`. The bound does not
    depend on the levels. -/
theorem exchange_folds (G' : Fam J m) (D : DiscreteModel m L) {E : ℝ → Fin L → ℝ} {ℓE : ℝ}
    (hℓE : 0 ≤ ℓE) (hE : LevLip E ℓE) {β ℓ b T η : ℝ} (hβ : 0 < β) (hℓ : 0 ≤ ℓ) (hb : D.v ≤ b)
    {h₀ : IOp m} (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) {l : List (FLeg m P)}
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hT : durF l ≤ T)
    {U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ} (hU : PropsM D (liftF E l) U)
    (W : ℝ → J → ℂ) {N : ℕ} (hN : N ≠ 0) (hη : 0 ≤ η)
    (hs : η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (fzA W (l.flatMap (FLeg.refine N))) s -
        phA (fzA W (l.flatMap (FLeg.refine N))) s') u - kerB D E β α α' s s' u‖ ≤ η) :
    auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ (frz G' W (l.flatMap (FLeg.refine N))) - corrM D β h₀ (liftF E l) U‖ ≤
        4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) + 4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
  set ℓ' := max ℓ ℓE
  set r := l.flatMap (FLeg.refine N)
  set l' := l.map (·.toLeg)
  have hl' : ∀ g ∈ l', g.Good ℓ := fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg; exact hl g' hg'
  have hℓ' : 0 ≤ ℓ' := le_max_of_le_left hℓ
  have hb0 : 0 ≤ b := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans hb
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hT
  have hlT : durL l' ≤ T := hT
  have hgT : ∀ g ∈ l', g.t ≤ T := fun g hg => le_trans (List.single_le_sum (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
      (List.mem_map_of_mem (f := Leg.t) hg)) hlT
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  set C0 : ℝ := 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 + 4 * (P + 1) * (ℓ' * (1 + (b + L)) * T ^ 2)
  have hC0 : 0 ≤ C0 := by positivity
  have main : ∀ κ > 0, auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ (frz G' W r) - corrM D β h₀ (liftF E l) U‖ ≤
        4 * (η * Wd ^ 2) + 4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) + κ := by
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
        gcongr; have : 0 ≤ 4 * (P + 1) * (ℓ' * (1 + (b + L)) * T ^ 2) := by positivity
        linarith
      rw [e1] at this
      have h2 := hC.trans (min_le_right _ _)
      nlinarith
    set d := dfineF (base D G') N M E W l
    set dD := dfine N M E W l'
    have hdD : d.map (·.toD) = dD := dfineF_toD _ N M E W l
    have hd : ∀ s ∈ d, s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := fun s hs =>
      dfine_ok (N := N) (M := M) E W l' hl' s.toD (by
        show s.toD ∈ dD; rw [← hdD]; exact List.mem_map_of_mem hs)
    have hdur : durG d ≤ T := by
      show dur (d.map (·.toD)) ≤ T
      rw [hdD, dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne]; exact hlT
    have hsp := gsplit_dfineF G' (c := base D G') rfl rfl hN hMne E W l
    have hph := (phA_gsplit hsp).2
    have hc0 : DClose D β G' η' dD := by
      intro s s' hs' hss hsd α α' u hu huβ
      have hsT : s ≤ durL l' := by
        rw [dur_eq_durA (fun x => x.w), durA_dfine N M hN hMne] at hsd; exact hsd
      have w1 : phW dD s - phW dD s' = phA (fzA W r) s - phA (fzA W r) s' := by
        have e : ∀ x, phW dD x = phA (fzA W r) x := fun x => by
          have : phW dD x = phA (wA d) x := by
            rw [← hdD, phW, phase_eq_phA, List.map_map]; rfl
          rw [this, hph x, wA_frz]
        rw [e, e]
      have k1 := hK α α' s s' u hs' hss hsT hu huβ
      rw [← w1] at k1
      set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => E v p) s -
        Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)
      have hθ : ∀ p, ‖(phE dD s - phE dD s') p - θ p‖ ≤ 2 * δ * T := by
        intro p
        have hcont : Continuous fun v => (E v p : ℂ) := by
          refine Complex.continuous_ofReal.comp ?_
          refine (LipschitzWith.of_dist_le_mul (K := ℓE.toNNReal) fun v v' => ?_).continuous
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hℓE]; exact hE p v v'
        have tr := dfine_track hN hMne E W p hℓE (hE p) l' hgT
        have hsd2 : s ≤ durA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) := by
          rw [← dur_eq_durA]; exact hsd
        have a1 := phA_track hcont hδ0 _ tr s (hs'.trans hss) hsd2
        have a2 := phA_track hcont hδ0 _ tr s' hs' (hss.trans hsd2)
        rw [prim_eq] at a1 a2
        have e : (phE dD s - phE dD s') p - θ p =
            (phA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s p -
              ((Rescaled.prim (fun v => E v p) s : ℝ) : ℂ)) -
            (phA (dD.map fun x => (x.toStep, fun q => (x.e q : ℂ))) s' p -
              ((Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) := by
          simp only [phE, θ, Pi.sub_apply]
          rw [phase_eq_phA, phase_eq_phA]; push_cast; ring
        rw [e]
        refine (norm_sub_le_of_le a1 a2).trans ?_
        have : s ≤ T := hsT.trans hlT
        nlinarith
      have hr1 : ∀ p, ((phE dD s - phE dD s') p).im = 0 := fun p => by
        have a1 := phase_im (fun x p => (x.e p : ℂ)) p dD (fun x _ => by simp) s
        have a2 := phase_im (fun x p => (x.e p : ℂ)) p dD (fun x _ => by simp) s'
        simp only [Pi.sub_apply, Complex.sub_im, phE, a1, a2, sub_zero]
      have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
      have k2 := KD_phys_sub D hu huβ α α' (by positivity) hr1 hr2 hθ
      have k3 : D.v ^ 2 * (2 * δ * T) ≤ b ^ 2 * (2 * δ * T) := by gcongr
      calc _ = ‖(G'.KD β α α' (phW dD s - phW dD s') u - kerB D E β α α' s s' u) +
            ((physFam D).KD β α α' θ u - (physFam D).KD β α α' (phE dD s - phE dD s') u)‖ := by
            congr 1; simp only [kerB, θ]; abel
        _ ≤ η + b ^ 2 * (2 * δ * T) := norm_add_le_of_le k1 (k2.trans k3)
    have hc : DClose D β G' η' (d.map (·.toD)) := by rw [hdD]; exact hc0
    obtain ⟨k1, k2⟩ := folds_levels D G' H hh hβ d hd (dfineF_cp _ N M E W l) hdur hη'0 hc hsm
    rw [auxCorrG_gsplit G' hsp] at k2
    refine ⟨k1, ?_⟩
    have a3 := corrM_sub_le D G' hβ.le hℓ hE hb hN hMne W hh hl hT hU
    have hfin : 4 * (η' * Wd ^ 2) + 4 * (P + 1) * ((ℓ * (1 + b) / N + ℓ' * (1 + (b + L)) /
        (N * M : ℕ)) * T ^ 2) = 4 * (η * Wd ^ 2) + 4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) +
          C0 / (N * M : ℕ) := by
      have : C0 / (N * M : ℕ) = 8 * b ^ 2 * ℓE * T ^ 2 * Wd ^ 2 / (N * M : ℕ) +
          4 * (P + 1) * (ℓ' * (1 + (b + L)) * T ^ 2) / (N * M : ℕ) := add_div _ _ _
      rw [this, e1, hη']; ring
    have hC' := hC.trans (min_le_left _ _)
    rw [norm_sub_rev] at a3
    have t1 := norm_sub_le_norm_sub_add_norm_sub (auxCorrG G' β h₀ (frz G' W r))
      (corrG D β h₀ d) (corrM D β h₀ (liftF E l) U)
    linarith
  exact ⟨(main 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (main κ hκ).2⟩

/-! ## Continuous baths with moving levels on several folds -/

lemma mem_steps_t {g : Leg m} {τ : ℝ} {hτ : 0 ≤ τ} {s : Step m} :
    ∀ {k : ℕ}, s ∈ g.steps τ hτ k → s.t = τ
  | 0, h => by simp [Leg.steps] at h
  | k + 1, h => by
    rw [Leg.steps, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_steps_t h

/-- The steps of `N` pieces per leg are at most `T / N` long. -/
lemma refine_le {N : ℕ} {T : ℝ} {l : List (FLeg m P)} (hlT : durF l ≤ T) :
    ∀ s ∈ l.flatMap (FLeg.refine N), s.t ≤ T / N := by
  intro s hs
  have hT : 0 ≤ T := (durF_nonneg l).trans hlT
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.mp hs
  rw [FLeg.refine, Leg.refine, List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | hs
  · show (0 : ℝ) ≤ _; positivity
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    show x.t ≤ _
    rw [mem_steps_t hx]
    have : g.t ≤ T := by
      refine le_trans ?_ hlT
      rw [durF_eq]
      exact List.single_le_sum (fun x hx => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact q.t_nonneg) _
        (List.mem_map_of_mem (f := fun g : FLeg m P => g.t) hg)
    gcongr

lemma mem_fzA {I : Type*} {F : ℝ → I → ℂ} : ∀ {l : List (FStep m P)} {x : AStep m I},
    x ∈ fzA F l → ∃ v, x.2 = F v
  | [], _, h => by simp [fzA] at h
  | s :: r, x, h => by
    rw [fzA, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, rfl⟩
    · exact mem_fzA h

/-- The bath's own levels, frozen at the left ends of the steps, reproduce its driven kernel up
    to `b² 2 ℓ T² / N`. -/
lemma coarse_selfF {β : ℝ} (D : DiscreteModel m L) {E : ℝ → Fin L → ℝ} {ℓE : ℝ}
    (hℓE : 0 ≤ ℓE) (hE : LevLip E ℓE) {N : ℕ} (hN : N ≠ 0) {l : List (FLeg m P)} {T b : ℝ}
    (hlT : durF l ≤ T) (hb : D.v ≤ b) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hsl : s ≤ durF l) (hu : 0 ≤ u) (huβ : u ≤ β) (α α' : Fin m) :
    ‖(physFam D).KD β α α' (phA (fzA (fun v p => (E v p : ℂ)) (l.flatMap (FLeg.refine N))) s -
        phA (fzA (fun v p => (E v p : ℂ)) (l.flatMap (FLeg.refine N))) s') u -
        kerB D E β α α' s s' u‖ ≤ b ^ 2 * (2 * (ℓE * (T / N)) * T) := by
  have hv0 : 0 ≤ D.v := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  set r := l.flatMap (FLeg.refine N)
  set c := fzA (fun v p => (E v p : ℂ)) r
  set θ : Fin L → ℂ := fun p => ((Rescaled.prim (fun v => E v p) s -
    Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)
  have hτ0 : 0 ≤ T / N := by positivity
  have hsr : s ≤ tdur r := by rw [tdur_flat hN]; exact hsl
  have hθ : ∀ p, ‖(phA c s - phA c s') p - θ p‖ ≤ 2 * (ℓE * (T / N)) * T := by
    intro p
    have hL : ∀ v v', ‖(fun v p => (E v p : ℂ)) v p - (fun v p => (E v p : ℂ)) v' p‖ ≤
        ℓE * |v - v'| := fun v v' => by
      simp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hE p v v'
    have a1 := fzA_phase (F := fun v p => (E v p : ℂ)) (i := p) hℓE hL (refine_le hlT) hτ0
      (hs'.trans hss) hsr
    have a2 := fzA_phase (F := fun v p => (E v p : ℂ)) (i := p) hℓE hL (refine_le hlT) hτ0 hs'
      (hss.trans hsr)
    rw [prim_eq] at a1 a2
    have e : (phA c s - phA c s') p - θ p =
        (phA c s p - ((Rescaled.prim (fun v => E v p) s : ℝ) : ℂ))
        - (phA c s' p - ((Rescaled.prim (fun v => E v p) s' : ℝ) : ℂ)) := by
      simp only [θ, Pi.sub_apply]; push_cast; ring
    rw [e]
    refine (norm_sub_le_of_le a1 a2).trans ?_
    have : s ≤ T := hsl.trans hlT
    have : 0 ≤ ℓE * (T / N) := by positivity
    nlinarith
  have hre : ∀ p, ∀ x ∈ c, (x.2 p).im = 0 := fun p x hx => by
    obtain ⟨v, hv⟩ := mem_fzA hx; rw [hv]; simp
  have hr1 : ∀ p, ((phA c s - phA c s') p).im = 0 := fun p => by
    simp only [Pi.sub_apply, Complex.sub_im, phA_im p c (hre p) s, phA_im p c (hre p) s', sub_zero]
  have hr2 : ∀ p, (θ p).im = 0 := fun p => Complex.ofReal_im _
  have k := KD_phys_sub D hu huβ α α' (δ := 2 * (ℓE * (T / N)) * T)
      (by positivity) hr2 hr1 fun p => by
    rw [norm_sub_rev]; exact hθ p
  have k3 : D.v ^ 2 * (2 * (ℓE * (T / N)) * T) ≤ b ^ 2 * (2 * (ℓE * (T / N)) * T) := by gcongr
  exact k.trans k3

section continuum
open MeasureTheory
variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {ε : ℝ → ℝ → ℝ} {β : ℝ}

/-- `c` is the correlator of the continuous bath `Γ` with moving levels `ε` for the driven legs
    `l` on `P + 1` folds: the limit over discrete baths with Lipschitz levels that approximate
    the driven kernel of the contour-ordered correlators given by Schrödinger's equation. -/
def IsDrivenCorrCF (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ → ℝ → ℝ) (β T : ℝ) (h₀ : IOp m)
    (l : List (FLeg m P)) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ η > 0, ∀ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓ : ℝ), 0 ≤ ℓ →
    LevLip E ℓ → DApprox D E Γ ε β T η → ∀ U, PropsM D (liftF E l) U →
      ‖corrM D β h₀ (liftF E l) U - c‖ ≤ κ

variable {T ℓ : ℝ} {h₀ : IOp m} {l : List (FLeg m P)}

/-- **Two approximating baths have close correlators** on `P + 1` folds: `4 (η₁ + η₂) W²`,
    `W = 4 m (P + 1) (T + β)`. -/
lemma pair_closeF (hi : Integrable fun x : ℝ => Γ x) (hβ : 0 < β) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : durF l ≤ T)
    {L₁ : ℕ} {D₁ : DiscreteModel m L₁} {E₁ : ℝ → Fin L₁ → ℝ} {ℓ₁ η₁ : ℝ} (h₁ : 0 ≤ ℓ₁)
    (hE₁ : LevLip E₁ ℓ₁) (hη₁ : 0 ≤ η₁) (hη₁' : η₁ ≤ 1) (hD₁ : DApprox D₁ E₁ Γ ε β T η₁)
    {U₁ : FLLeg m L₁ P → Matrix (Occ m L₁) (Occ m L₁) ℂ} (hU₁ : PropsM D₁ (liftF E₁ l) U₁)
    {L₂ : ℕ} {D₂ : DiscreteModel m L₂} {E₂ : ℝ → Fin L₂ → ℝ} {ℓ₂ η₂ : ℝ} (h₂ : 0 ≤ ℓ₂)
    (hE₂ : LevLip E₂ ℓ₂) (hη₂ : 0 ≤ η₂) (hη₂' : η₂ ≤ 1) (hD₂ : DApprox D₂ E₂ Γ ε β T η₂)
    {U₂ : FLLeg m L₂ P → Matrix (Occ m L₂) (Occ m L₂) ℂ} (hU₂ : PropsM D₂ (liftF E₂ l) U₂)
    (hs : (η₁ + η₂) * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4) :
    ‖corrM D₁ β h₀ (liftF E₁ l) U₁ - corrM D₂ β h₀ (liftF E₂ l) U₂‖ ≤
        4 * ((η₁ + η₂) * (4 * m * (P + 1) * (T + β)) ^ 2) := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
  set b := bΓ Γ
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hb0 : 0 ≤ b := bΓ_nonneg Γ
  have hb₁ := v_leC hi hβ.le hT0 hD₁ hη₁'
  have hb₂ := v_leC hi hβ.le hT0 hD₂ hη₂'
  set C1 : ℝ := 16 * b ^ 2 * ℓ₂ * T ^ 2 * Wd ^ 2 + 8 * (P + 1) * (ℓ * (1 + b) * T ^ 2)
  have hC1 : 0 ≤ C1 := by positivity
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  have hgap : 0 < min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2) := lt_min hκ (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (C1 / min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNe : N ≠ 0 := by rintro rfl; simp at hN0
  have hC : C1 / N < min κ (1 / 4 - (η₁ + η₂) * Wd ^ 2) := by
    rw [div_lt_iff₀ hgap] at hN
    rw [div_lt_iff₀ hN0]; linarith
  set ρ : ℝ := b ^ 2 * (2 * (ℓ₂ * (T / N)) * T)
  have hρ0 : 0 ≤ ρ := by positivity
  have eρ : 8 * (ρ * Wd ^ 2) + 8 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) = C1 / N := by
    simp only [ρ, C1]; field_simp; ring
  have hρs : ρ * Wd ^ 2 ≤ C1 / N := by
    have : 0 ≤ 8 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) := by positivity
    nlinarith
  set W : ℝ → Fin L₂ → ℂ := fun v p => (E₂ v p : ℂ)
  set r := l.flatMap (FLeg.refine N)
  have k2 : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖(physFam D₂).KD β α α' (phA (fzA W r) s - phA (fzA W r) s') u -
        kerB D₂ E₂ β α α' s s' u‖ ≤ ρ :=
    fun α α' s s' u h1 h2 h3 h4 h5 => coarse_selfF D₂ h₂ hE₂ hNe hlT hb₂ h1 h2 h3 h4 h5 α α'
  have k1 : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖(physFam D₂).KD β α α' (phA (fzA W r) s - phA (fzA W r) s') u -
        kerB D₁ E₁ β α α' s s' u‖ ≤ ρ + η₂ + η₁ := by
    intro α α' s s' u h1 h2 h3 h4 h5
    have a1 := k2 α α' s s' u h1 h2 h3 h4 h5
    have a2 := hD₂ α α' s s' u h1 h2 (h3.trans hlT) h4 h5
    have a3 := hD₁ α α' s s' u h1 h2 (h3.trans hlT) h4 h5
    rw [norm_sub_rev] at a3
    calc _ = ‖((physFam D₂).KD β α α' (phA (fzA W r) s - phA (fzA W r) s') u -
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
  obtain ⟨-, e1⟩ := exchange_folds (physFam D₂) D₁ h₁ hE₁ hβ hℓ hb₁ H hh hl hlT hU₁ W hNe
    (by positivity) hs1 k1
  obtain ⟨-, e2⟩ := exchange_folds (physFam D₂) D₂ h₂ hE₂ hβ hℓ hb₂ H hh hl hlT hU₂ W hNe
    hρ0 hs2 k2
  rw [norm_sub_rev] at e1
  have := hC.le.trans (min_le_left _ _)
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        (auxCorrG (physFam D₂) β h₀ (frz (physFam D₂) W r)) _
    _ ≤ 4 * ((ρ + η₂ + η₁) * Wd ^ 2) + 4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N) +
        (4 * (ρ * Wd ^ 2) + 4 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N)) := add_le_add e1 e2
    _ = 4 * ((η₁ + η₂) * Wd ^ 2) + (8 * (ρ * Wd ^ 2) + 8 * (P + 1) * (ℓ * (1 + b) * T ^ 2 / N)) :=
        by ring
    _ ≤ _ := by rw [eρ]; linarith

lemma exists_drivenCF (hA : Approximable Γ ε β T) (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    {η : ℝ} (hη : 0 < η) : ∃ (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓE : ℝ)
      (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ), 0 ≤ ℓE ∧ LevLip E ℓE ∧
        DApprox D E Γ ε β T η ∧ PropsM D (liftF E l) U := by
  obtain ⟨L, D, E, ℓE, h1, h2, h3⟩ := hA η hη
  obtain ⟨U, hU⟩ := exists_propsM D (le_max_of_le_left hℓ) (liftF_good h2 l hl)
  exact ⟨L, D, E, ℓE, U, h1, h2, h3, hU⟩

/-- **The correlator of the continuous bath with moving levels on `P + 1` folds is unique.** -/
lemma IsDrivenCorrCF.unique (hA : Approximable Γ ε β T) (hℓ : 0 ≤ ℓ)
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) {c c' : ℂ} (h : IsDrivenCorrCF Γ ε β T h₀ l c)
    (h' : IsDrivenCorrCF Γ ε β T h₀ l c') : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨e, he, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨e', he', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, D, E, ℓE, U, h1, h2, h3, hU⟩ := exists_drivenCF hA hℓ hl (lt_min he he')
  have a1 := h L D E ℓE h1 h2 (h3.mono (min_le_left _ _)) U hU
  have a2 := h' L D E ℓE h1 h2 (h3.mono (min_le_right _ _)) U hU
  rw [norm_sub_rev] at a1
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub c (corrM D β h₀ (liftF E l) U) c']

/-- **The correlator of the continuous bath with moving levels on `P + 1` folds exists**, if
    discrete baths with Lipschitz levels approximate its driven kernel. -/
theorem exists_corrCF (hi : Integrable fun x : ℝ => Γ x) (hA : Approximable Γ ε β T)
    (hβ : 0 < β) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian) (hℓ : 0 ≤ ℓ)
    (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : durF l ≤ T) : ∃ c, IsDrivenCorrCF Γ ε β T h₀ l c := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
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
  choose Ln Dn En ℓn Un h1 h2 h3 h4 using fun n => exists_drivenCF hA hℓ hl (hep n)
  set z : ℕ → ℂ := fun n => corrM (Dn n) β h₀ (liftF (En n) l) (Un n)
  have Pz : ∀ n (L : ℕ) (D : DiscreteModel m L) (E : ℝ → Fin L → ℝ) (ℓE η : ℝ)
      (U : FLLeg m L P → Matrix (Occ m L) (Occ m L) ℂ), 0 ≤ ℓE → LevLip E ℓE → 0 ≤ η → η ≤ e0 →
      DApprox D E Γ ε β T η → PropsM D (liftF E l) U →
      ‖corrM D β h₀ (liftF E l) U - z n‖ ≤ 4 * ((η + e n) * Wd ^ 2) := by
    intro n L D E ℓE η U k1 k2 k3 k4 k5 k6
    refine pair_closeF hi hβ H hh hℓ hl hlT k1 k2 k3 (k4.trans he01) k5 k6 (h1 n) (h2 n)
      (hep n).le ((hee n).trans he01) (h3 n) (h4 n) ?_
    have := hee n
    nlinarith
  have hcauchy : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 8 * e0 * Wd ^ 2 * (1 / ((N : ℝ) + 1))) ?_ ?_
    · intro n k N hn hk
      rw [dist_eq_norm]
      refine (Pz k _ (Dn n) (En n) (ℓn n) (e n) (Un n) (h1 n) (h2 n) (hep n).le (hee n) (h3 n)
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
  refine ⟨e n, hep n, fun L D E ℓE k1 k2 k3 U k4 => ?_⟩
  have a1 := Pz n L D E ℓE (e n) U k1 k2 (hep n).le (hee n) k3 k4
  have a2 := (hN0 n (le_max_left _ _)).le
  rw [dist_eq_norm] at a2
  have a3 : 4 * ((e n + e n) * Wd ^ 2) ≤ κ / 2 := by
    have hn1 : (N1 : ℝ) ≤ n := by exact_mod_cast le_max_right N0 N1
    rw [div_lt_iff₀ hκ] at hN1
    have : e n * (n + 1) = e0 := by simp only [he]; field_simp
    nlinarith
  calc _ ≤ ‖corrM D β h₀ (liftF E l) U - z n‖ + ‖z n - c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ κ := by linarith

/-- **The continuous bath with moving levels can be exchanged for auxiliary modes on `P + 1`
    folds.** If the auxiliary family `G'`, with frequencies `W v` frozen at the left ends of the
    `N` constant steps per leg, reproduces the driven kernel `J(s, s', u)` of the continuous bath
    up to `η`, its correlator equals the correlator of the continuous bath up to
    `4 η W² + 4 (P + 1) ℓ (1 + b) T² / N`, `W = 4 m (P + 1) (T + β)`, where `b` depends only on
    `Γ`. -/
theorem continuum_folds (G' : Fam J m) (hi : Integrable fun x : ℝ => Γ x)
    (hA : Approximable Γ ε β T) (hβ : 0 < β) (H : pp m * h₀ = h₀ * pp m) (hh : h₀.IsHermitian)
    (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ) (hlT : durF l ≤ T) {c : ℂ}
    (hc : IsDrivenCorrCF Γ ε β T h₀ l c) (W : ℝ → J → ℂ) {N : ℕ} (hN : N ≠ 0) {η : ℝ}
    (hη : 0 ≤ η) (hs : η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4)
    (hK : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
      ‖G'.KD β α α' (phA (fzA W (l.flatMap (FLeg.refine N))) s -
        phA (fzA W (l.flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u ε s s' α α'‖ ≤ η) :
    auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ (frz G' W (l.flatMap (FLeg.refine N))) - c‖ ≤
        4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  set Wd : ℝ := 4 * m * (P + 1) * (T + β) with hWd
  set r := l.flatMap (FLeg.refine N)
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hW2 : 0 ≤ Wd ^ 2 := sq_nonneg _
  have key : ∀ κ > 0, auxValF G' β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrG G' β h₀ (frz G' W r) - c‖ ≤
        4 * (η * Wd ^ 2) + 4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) + κ := by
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
    obtain ⟨L, D, E, ℓE, U, h1, h2, h3, hU⟩ := exists_drivenCF hA hℓ hl hB0
    have hb := v_leC hi hβ.le hT0 h3 hB2
    have hK' : ∀ α α' s s' u, 0 ≤ s' → s' ≤ s → s ≤ durF l → 0 ≤ u → u ≤ β →
        ‖G'.KD β α α' (phA (fzA W r) s - phA (fzA W r) s') u -
          kerB D E β α α' s s' u‖ ≤ η + ηB := by
      intro α α' s s' u k1 k2 k3 k4 k5
      have a1 := hK α α' s s' u k1 k2 k3 k4 k5
      have a2 := h3 α α' s s' u k1 k2 (k3.trans hlT) k4 k5
      rw [norm_sub_rev] at a2
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)
    obtain ⟨k1, k2⟩ := exchange_folds G' D h1 h2 hβ hℓ hb H hh hl hlT hU W hN
      (by positivity) (by linarith) hK'
    have k3 := hce L D E ℓE h1 h2 (h3.mono hB1) U hU
    refine ⟨k1, (norm_sub_le_norm_sub_add_norm_sub _ (corrM D β h₀ (liftF E l) U) _).trans ?_⟩
    nlinarith
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun κ hκ => (key κ hκ).2⟩

end continuum

/-! ## Proposition 3(a) on several folds -/

section band
open MeasureTheory
variable {β : ℝ} {I : Type*}

lemma fzA_lin (c : I → ℂ) (W₁ W₂ : ℝ → I → ℂ) (s : ℝ) (k : I) : ∀ r : List (FStep m P),
    phA (fzA (fun v k => c k * W₁ v k + W₂ v k) r) s k =
      c k * phA (fzA W₁ r) s k + phA (fzA W₂ r) s k
  | [] => by simp [fzA, phA]
  | x :: r => by
    have ih := fzA_lin c W₁ W₂ s k r
    simp only [fzA, phA, durA_fzA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    ring

lemma fzA_idx (f : ℝ → ℂ) (s : ℝ) (k : I) : ∀ r : List (FStep m P),
    phA (fzA (fun v (_ : I) => f v) r) s k = phA (fzA (fun v (_ : Unit) => f v) r) s ()
  | [] => by simp [fzA, phA]
  | x :: r => by
    have ih := fzA_idx f s k r
    simp only [fzA, phA, durA_fzA, Pi.add_apply, Pi.smul_apply, ih]

lemma fzA_prim {f : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ v v', |f v - f v'| ≤ ℓ * |v - v'|)
    {N : ℕ} (hN' : N ≠ 0) {l : List (FLeg m P)} {T : ℝ} (hlT : durF l ≤ T) {s : ℝ} (hs : 0 ≤ s)
    (hsl : s ≤ durF l) :
    |(phA (fzA (fun v (_ : Unit) => (f v : ℂ)) (l.flatMap (FLeg.refine N))) s ()).re -
      Rescaled.prim f s| ≤ ℓ * T ^ 2 / N := by
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hL : ∀ v v', ‖(fun v (_ : Unit) => (f v : ℂ)) v () - (fun v (_ : Unit) => (f v : ℂ)) v' ()‖
      ≤ ℓ * |v - v'| := fun v v' => by
    simp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h v v'
  have a1 := fzA_phase (F := fun v (_ : Unit) => (f v : ℂ)) (i := ()) hℓ hL (refine_le hlT)
    (by positivity) hs (by rw [tdur_flat hN']; exact hsl)
  rw [prim_eq] at a1
  have a2 := Complex.abs_re_le_norm (phA (fzA (fun v (_ : Unit) => (f v : ℂ))
    (l.flatMap (FLeg.refine N))) s () - ((Rescaled.prim f s : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at a2
  refine a2.trans (a1.trans ?_)
  have : s ≤ T := hsl.trans hlT
  rw [show ℓ * T ^ 2 / N = ℓ * (T / N) * T by ring]
  gcongr

/-- **Kernel of the rule on a rescaled band**, with the rates frozen on the steps of `P + 1`
    folds. -/
lemma band_kernelF {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ F, Sectorial.Adm F → ‖(∫ x : ℝ, F x • Γ x) - ruleSum q (fun z => F z • Γ z)‖ ≤ ε)
    {C' a : ℝ} (hC' : 0 ≤ C') (hC : ∀ β u s s' R : ℝ, 0 ≤ u → u ≤ β → 1 ≤ R →
      ‖(∫ x : ℝ, (gu β u x * Complex.exp (-Complex.I * x * s)) • Γ x) -
        ∫ x : ℝ, (gu β u x * Complex.exp (-Complex.I * x * s')) • Γ x‖ ≤
          C' * (R * |s - s'| + R ^ (-a)))
    (hi : Integrable fun x : ℝ => Γ x) {α μ : ℝ → ℝ} {ℓα ℓμ : ℝ} (hα : ∀ v, 0 ≤ α v)
    (hμ0 : μ 0 = 0) (hℓα : 0 ≤ ℓα) (hℓμ : 0 ≤ ℓμ) (hαL : ∀ v v', |α v - α v'| ≤ ℓα * |v - v'|)
    (hμL : ∀ v v', |μ v - μ v'| ≤ ℓμ * |v - v'|) {N : ℕ} (hN : N ≠ 0) {l : List (FLeg m P)} {T : ℝ}
    (hlT : durF l ≤ T) {R : ℝ} (hR : 1 ≤ R) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hsl : s ≤ durF l) (hu : 0 ≤ u) (huβ : u ≤ β) (i j : Fin m) :
    ‖(bandFam Γ q (α 0)).KD β i j (phA (fzA (bandW q α μ) (l.flatMap (FLeg.refine N))) s -
        phA (fzA (bandW q α μ) (l.flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u (Rescaled.band α μ) s s' i j‖
      ≤ ε + (∫ x : ℝ, ‖Γ x‖) * (2 * (ℓμ * T ^ 2 / N)) +
        C' * (R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) := by
  set r := l.flatMap (FLeg.refine N)
  set cα := fzA (fun v (_ : Unit) => (α v : ℂ)) r
  set cμ := fzA (fun v (_ : Unit) => (μ v : ℂ)) r
  set A : ℝ := (phA cα s ()).re - (phA cα s' ()).re
  set M : ℝ := (phA cμ s ()).re - (phA cμ s' ()).re
  have hreal : ∀ (f : ℝ → ℝ) x, phA (fzA (fun v (_ : Unit) => (f v : ℂ)) r) x () =
      ((phA (fzA (fun v (_ : Unit) => (f v : ℂ)) r) x ()).re : ℂ) := fun f x =>
    Complex.ext rfl (by
      rw [Complex.ofReal_im]
      exact phA_im () _ (fun y hy => by obtain ⟨v, hv⟩ := mem_fzA hy; rw [hv]; simp) x)
  have hlin : ∀ x (k : Lex (Fin q.length × Fin m)), phA (fzA (bandW q α μ) r) x k =
      node q k * phA cα x () + phA cμ x () := fun x k => by
    have e := fzA_lin (node q) (fun v _ => (α v : ℂ)) (fun v _ => (μ v : ℂ)) x k r
    rw [fzA_idx (fun v => (α v : ℂ)), fzA_idx (fun v => (μ v : ℂ))] at e
    exact e
  have hph : (phA (fzA (bandW q α μ) r) s - phA (fzA (bandW q α μ) r) s') =
      fun (k : Lex (Fin q.length × Fin m)) => node q k * (A : ℂ) + (M : ℂ) := by
    funext k
    rw [Pi.sub_apply, hlin, hlin, hreal α s, hreal α s', hreal μ s, hreal μ s']
    simp only [A, M]; push_cast; ring
  have hA : 0 ≤ A := sub_nonneg.mpr (phA_mono () cα (fun x hx => by
    obtain ⟨v, hv⟩ := mem_fzA hx; rw [hv]; simp [hα]) hss)
  have hαc := lip_cont hαL
  have hμc := lip_cont hμL
  have hαi : ∀ r, IntervalIntegrable α volume 0 r := fun r => hαc.intervalIntegrable _ _
  have hμi : ∀ r, IntervalIntegrable μ volume 0 r := fun r => hμc.intervalIntegrable _ _
  set ΔA : ℝ := Rescaled.prim α s - Rescaled.prim α s'
  set ΔM : ℝ := Rescaled.prim μ s - Rescaled.prim μ s'
  have eA : |A - ΔA| ≤ 2 * (ℓα * T ^ 2 / N) := by
    have a1 := fzA_prim hℓα hαL hN hlT (hs'.trans hss) hsl
    have a2 := fzA_prim hℓα hαL hN hlT hs' (hss.trans hsl)
    calc |A - ΔA| = |((phA cα s ()).re - Rescaled.prim α s) -
          ((phA cα s' ()).re - Rescaled.prim α s')| := by simp only [A, ΔA]; ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have eM : |M - ΔM| ≤ 2 * (ℓμ * T ^ 2 / N) := by
    have a1 := fzA_prim hℓμ hμL hN hlT (hs'.trans hss) hsl
    have a2 := fzA_prim hℓμ hμL hN hlT hs' (hss.trans hsl)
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
  have hK : (bandFam Γ q (α 0)).KD β i j (phA (fzA (bandW q α μ) r) s -
      phA (fzA (bandW q α μ) r) s') u = (pM • ruleSum q (fun z => FN z • Γ z)) i j := by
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

/-- **Proposition 3(a) on `P + 1` folds, continuous bath with moving levels.** For a sectorial
    `Γ`, one rule `q` with `O(log² (1/ε))` nodes serves all rescaled bands `α(v) x + μ(v)` with
    `α ≥ 0` and all numbers of folds: its auxiliary modes, with the rates frozen at the left ends
    of `N` steps per leg, give the correlator `c` of the continuous bath up to
    `4 η W² + 4 (P + 1) ℓ (1 + b) T² / N`, `W = 4 m (P + 1) (T + β)`, where
    `η = ε + C' (2 ℓ_μ T² / N + R · 2 ℓ_α T² / N + R^{-a})` for any `R ≥ 1`. -/
theorem band_folds {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (G : Sectorial.IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K C' : ℝ, 0 < K ∧ 0 ≤ C' ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ q : List (ℂ × ℂ), (q.length : ℝ) ≤ K * Real.log (1 / ε) ^ 2 ∧
      ∀ (α μ : ℝ → ℝ) (ℓα ℓμ : ℝ), (∀ v, 0 ≤ α v) → μ 0 = 0 → 0 ≤ ℓα → 0 ≤ ℓμ →
      (∀ v v', |α v - α v'| ≤ ℓα * |v - v'|) → (∀ v v', |μ v - μ v'| ≤ ℓμ * |v - v'|) →
      ∀ (P : ℕ) (β T ℓ : ℝ) (h₀ : IOp m) (l : List (FLeg m P)) (c : ℂ), 0 < β →
      pp m * h₀ = h₀ * pp m → h₀.IsHermitian → 0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) →
      durF l ≤ T → IsDrivenCorrCF Γ (Rescaled.band α μ) β T h₀ l c →
      ∀ (N : ℕ) (R η : ℝ), N ≠ 0 → 1 ≤ R →
      ε + C' * (2 * (ℓμ * T ^ 2 / N) + R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a)) ≤ η →
      η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4 →
      auxValF (bandFam Γ q (α 0)) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
        ‖auxCorrG (bandFam Γ q (α 0)) β h₀
            (frz (bandFam Γ q (α 0)) (bandW q α μ) (l.flatMap (FLeg.refine N))) - c‖ ≤
          4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
            4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  have hi := Rescaled.integrable_sectorial G
  obtain ⟨K, hK, hQ⟩ := Sectorial.quadrature G
  obtain ⟨C₁, hC₁, hC⟩ := Rescaled.fam_sub_le_sectorial G
  have hI0 : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K, C₁ + ∫ x : ℝ, ‖Γ x‖, hK, by positivity, fun ε hε hε2 => ?_⟩
  obtain ⟨q, hq1, -, -, hq⟩ := hQ ε hε hε2
  refine ⟨q, hq1, fun α μ ℓα ℓμ hα hμ0 hℓα hℓμ hαL hμL P β T ℓ h₀ l c hβ H hh hℓ hl hlT hc N R
    η hN hR hη hs => ?_⟩
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hη0 : 0 ≤ η := by
    have : 0 ≤ (C₁ + ∫ x : ℝ, ‖Γ x‖) * (2 * (ℓμ * T ^ 2 / N) + R * (2 * (ℓα * T ^ 2 / N)) +
      R ^ (-a)) := by positivity
    linarith
  refine continuum_folds (bandFam Γ q (α 0)) hi
    (band_approximable hi hp hα hℓα hℓμ hαL hμL hT0) hβ H hh hℓ hl hlT hc _ hN hη0 hs ?_
  intro i j s s' u h1 h2 h3 h4 h5
  refine (band_kernelF (fun F hF => (hq F hF).2) hC₁ hC hi hα hμ0 hℓα hℓμ hαL hμL hN hlT hR
    h1 h2 h3 h4 h5 i j).trans (le_trans ?_ hη)
  have e1 : 0 ≤ 2 * (ℓμ * T ^ 2 / N) := by positivity
  have e2 : 0 ≤ R * (2 * (ℓα * T ^ 2 / N)) + R ^ (-a) := by positivity
  nlinarith

end band

/-! ## Proposition 3(c) on several folds -/

section floquet
open MeasureTheory
variable {β : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {εc : ℝ → ℂ → ℂ} {εbar : ℂ → ℂ}
  {ψ : ℝ → ℂ → ℂ} {S : Finset ℝ} {σ C r a t D : ℝ}

/-- The phase of the rate `ε_z(v)` frozen at the left ends of `N` steps per leg. -/
noncomputable def frzF (N : ℕ) (l : List (FLeg m P)) (εc : ℝ → ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  phA (fzA (fun v (_ : Unit) => εc v z) (l.flatMap (FLeg.refine N))) s ()

lemma frzF_track {z : ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ v v', ‖εc v z - εc v' z‖ ≤ ℓ * |v - v'|)
    {N : ℕ} (hN : N ≠ 0) {l : List (FLeg m P)} {T : ℝ} (hlT : durF l ≤ T) {s : ℝ} (hs : 0 ≤ s)
    (hsl : s ≤ durF l) : ‖frzF N l εc s z - ∫ v in (0 : ℝ)..s, εc v z‖ ≤ ℓ * T ^ 2 / N := by
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  refine (fzA_phase (F := fun v (_ : Unit) => εc v z) (i := ()) hℓ h (refine_le hlT)
    (by positivity) hs (by rw [tdur_flat hN]; exact hsl)).trans ?_
  have : s ≤ T := hsl.trans hlT
  rw [show ℓ * T ^ 2 / N = ℓ * (T / N) * T by ring]
  gcongr

/-- **Kernel of the rule with frozen rates on `P + 1` folds.** -/
lemma floq_kernelF (B : Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D) {q : List (ℂ × ℂ)} {ε : ℝ}
    (hq : ∀ p ∈ q, p.1 ∈ Floquet.band S σ ∧ D * |p.1.im| ≤ 1 / 2 ∧ (εbar p.1).im ≤ 0)
    (hqε : ∀ β u s s' : ℝ, 0 ≤ u → u ≤ β → 0 ≤ s' → s' ≤ s → s ≤ t →
      ‖(∫ k in (-Real.pi)..Real.pi, Floquet.kern Γ (εc 0) εbar ψ β u s s' k) -
        ruleSum q (Floquet.kern Γ (εc 0) εbar ψ β u s s')‖ ≤ ε)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0)
    (hreal : ∀ v x : ℝ, (εc v x).im = 0) {ℓv : ℝ} (hℓv : 0 ≤ ℓv)
    (hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'|)
    (hlipB : ∀ z ∈ Floquet.band S σ, ∀ v v', ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|)
    (hint : ∀ (z : ℂ) (s s' : ℝ),
      ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z)
    {N : ℕ} (hN : N ≠ 0) {l : List (FLeg m P)} {T : ℝ} (hlT : durF l ≤ T) (hTt : T ≤ t)
    (hδ : 2 * (ℓv * T ^ 2 / N) ≤ 1) {s s' u : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hsl : s ≤ durF l) (hu : 0 ≤ u) (huβ : u ≤ β) (α α' : Fin m) :
    ‖(floqFam Γ (εc 0) q).KD β α α' (phA (fzA (floqW q εc) (l.flatMap (FLeg.refine N))) s -
        phA (fzA (floqW q εc) (l.flatMap (FLeg.refine N))) s') u -
          Rescaled.drivenFam Γ β u (lev εc) s s' α α'‖ ≤
      ε + 12 * (2 * (ℓv * T ^ 2 / N)) * mass Γ q := by
  have hst : s ≤ t := (hsl.trans hlT).trans hTt
  have hph : (phA (fzA (floqW (m := m) q εc) (l.flatMap (FLeg.refine N))) s -
      phA (fzA (floqW q εc) (l.flatMap (FLeg.refine N))) s') =
      fun k => frzF N l εc s (knode q k) - frzF N l εc s' (knode q k) := by
    funext k; rw [Pi.sub_apply]
    exact congrArg₂ (· - ·) (fzA_node εc (knode q) s k _) (fzA_node εc (knode q) s' k _)
  rw [hph, floqFam_KD' (φ := fun z => frzF N l εc s z - frzF N l εc s' z), ← Matrix.sub_apply]
  refine (norm_apply_le_l2_opNorm _ α α').trans ?_
  refine rule_phase B hq hqε hsupp hreal hlipR hint hs' hss hst hu huβ hδ fun p hp => ?_
  have hL := hlipB p.1 (hq p hp).1
  have t1 := frzF_track hℓv hL hN hlT (hs'.trans hss) hsl
  have t2 := frzF_track hℓv hL hN hlT hs' (hss.trans hsl)
  rw [hint p.1 s 0] at t1
  rw [hint p.1 s' 0] at t2
  have e2 : frzF N l εc s p.1 - frzF N l εc s' p.1 -
      (Floquet.phase εbar ψ s p.1 - Floquet.phase εbar ψ s' p.1) =
      (frzF N l εc s p.1 - (Floquet.phase εbar ψ s p.1 - Floquet.phase εbar ψ 0 p.1)) -
      (frzF N l εc s' p.1 - (Floquet.phase εbar ψ s' p.1 - Floquet.phase εbar ψ 0 p.1)) := by
    ring
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **Proposition 3(c) on `P + 1` folds, continuous bath with moving levels.** Under the
    hypotheses of `floquet_moving`, one rule `q` with `K (1 + D) log² (1/ε)` complex momenta
    serves every contour of length `T ≤ t` on any number `P + 1` of folds: its auxiliary modes,
    with the rates `ε_{k_j}(v)` frozen at the left ends of `N` steps per leg, give the correlator
    `c` of the continuous bath with levels `Re ε_x(v)` up to
    `4 η W² + 4 (P + 1) ℓ (1 + b) T² / N`, `W = 4 m (P + 1) (T + β)`, for
    `η ≥ ε + 24 K log (1/ε) ℓ_v T² / N`. -/
theorem floquet_folds {S : Finset ℝ} (hπ : Real.pi ∈ S) (hπ' : -Real.pi ∈ S)
    (hS : ∀ x ∈ S, |x| ≤ Real.pi) {σ C r a : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < r) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (εc : ℝ → ℂ → ℂ) (εbar : ℂ → ℂ)
      (ψ : ℝ → ℂ → ℂ) (t D ℓx ℓv : ℝ), 0 ≤ D → 0 ≤ ℓv →
      Floquet.Band S σ C r a Γ (εc 0) εbar ψ t D →
      Integrable (fun x : ℝ => Γ x) → (∀ x : ℝ, (Γ x).PosSemidef) →
      (∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → Γ x = 0) →
      (∀ (z : ℂ) (s s' : ℝ),
        ∫ v in s'..s, εc v z = Floquet.phase εbar ψ s z - Floquet.phase εbar ψ s' z) →
      (∀ v x : ℝ, (εc v x).im = 0) →
      (∀ x y : ℝ, ∀ v ∈ Set.Icc 0 t, |(εc v x).re - (εc v y).re| ≤ ℓx * |x - y|) →
      (∀ z : ℂ, (z ∈ Floquet.band S σ ∨ z.im = 0) → ∀ v v',
        ‖εc v z - εc v' z‖ ≤ ℓv * |v - v'|) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (1 + D) * Real.log (1 / ε) ^ 2 ∧
        ∀ (P : ℕ) (β T ℓ : ℝ) (h₀ : IOp m) (l : List (FLeg m P)) (c : ℂ), 0 < β → T ≤ t →
        pp m * h₀ = h₀ * pp m → h₀.IsHermitian → 0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) →
        durF l ≤ T → IsDrivenCorrCF Γ (lev εc) β T h₀ l c →
        ∀ (N : ℕ) (η : ℝ), N ≠ 0 → 2 * (ℓv * T ^ 2 / N) ≤ 1 →
        ε + 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) ≤ η →
        η * (4 * m * (P + 1) * (T + β)) ^ 2 < 1 / 4 →
        auxValF (floqFam Γ (εc 0) q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
          ‖auxCorrG (floqFam Γ (εc 0) q) β h₀
              (frz (floqFam Γ (εc 0) q) (floqW q εc) (l.flatMap (FLeg.refine N))) - c‖ ≤
            4 * (η * (4 * m * (P + 1) * (T + β)) ^ 2) +
              4 * (P + 1) * (ℓ * (1 + bΓ Γ) * T ^ 2 / N) := by
  obtain ⟨K, hK, hQ⟩ := Floquet.quadrature_nodes
    (E := Matrix (Fin m) (Fin m) ℂ) hπ hπ' hS hσ hσ1 hC hr ha
  refine ⟨K, hK, fun Γ εc εbar ψ t D ℓx ℓv hD hℓv B hi hp hsupp hint hreal hx hlip ε hε hε2 => ?_⟩
  obtain ⟨q, hlen, hnodes, hmass, hqε⟩ := hQ Γ (εc 0) εbar ψ t D hD B ε hε hε2
  refine ⟨q, hlen, fun P β T ℓ h₀ l c hβ hTt H hh hℓ hl hlT hc N η hN hδ hη hs => ?_⟩
  have hT0 : 0 ≤ T := (durF_nonneg l).trans hlT
  have hlipR : ∀ x v v' : ℝ, |(εc v x).re - (εc v' x).re| ≤ ℓv * |v - v'| := fun x v v' => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hlip x (Or.inr (Complex.ofReal_im x)) v v')
  have hA : Approximable Γ (lev εc) β T := approximable hi hp hT0 hℓv
    (fun x y v hv => hx x y v ⟨hv.1, hv.2.trans hTt⟩) (fun x v v' => by
      refine (hlipR x v v').trans ?_
      have := mul_nonneg (mul_nonneg hℓv (abs_nonneg x)) (abs_nonneg (v - v'))
      linarith [show ℓv * (1 + |x|) * |v - v'| = ℓv * |v - v'| + ℓv * |x| * |v - v'| by ring])
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hη0 : 0 ≤ η := by
    have : 0 ≤ 24 * K * Real.log (1 / ε) * (ℓv * T ^ 2 / N) := by positivity
    linarith
  refine continuum_folds (floqFam Γ (εc 0) q) hi hA hβ H hh hℓ hl hlT hc _ hN hη0 hs ?_
  intro α α' s s' u h1 h2 h3 h4 h5
  refine (floq_kernelF B hnodes (fun β u s s' a1 a2 a3 a4 a5 => (hqε β u s s' a1 a2 a3 a4 a5).2)
    hsupp hreal hℓv hlipR (fun z hz => hlip z (Or.inl hz)) hint hN hlT hTt hδ h1 h2 h3 h4 h5
    α α').trans (le_trans ?_ hη)
  have : 0 ≤ ℓv * T ^ 2 / N := by positivity
  have := mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ) ≤ 24 * (ℓv * T ^ 2 / N))
  nlinarith

end floquet

end ImpurityComplexity.Folds
