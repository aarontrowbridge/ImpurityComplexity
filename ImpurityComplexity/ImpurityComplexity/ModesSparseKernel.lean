import ImpurityComplexity.Exchange

/-!
# Stability with the length of the contour

`mode_stability` counts the contour once for every coupling. A coupling with `d†` only meets
couplings with `d`, and each pair of points is met once. With weights `u` and `v` for the two kinds
of couplings the modes therefore change `φ` by at most `Z (exp (η W_u W_v) - 1)`
(`mode_stability_sharp`), where `W_u`, `W_v` are the lengths of the contour weighted by `u` and `v`.
`exchange_sharp` is the exchange of the bath with this bound; couplings with `D = 0` may be dropped
(`trim`).
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace Filter Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-- A segment whose couplings have a weight of each kind. -/
structure WSeg (M : Modes R κ) extends Seg M where
  u : Fin C → ℝ
  v : Fin C → ℝ
  u_nonneg : ∀ c, 0 ≤ u c
  v_nonneg : ∀ c, 0 ≤ v c

/-- The kernel from a vector `x` of weights `a`, `b` that arrives from later segments. -/
def WInto (η a b : ℝ) : (κ → ℂ) → List (WSeg M) → Prop
  | _, [] => True
  | x, s :: r => (∀ c, ∀ t ∈ Set.Icc 0 s.t,
      ‖pair (flow s.toSeg (s.σ • x) t) (s.β c)‖ ≤ η * (a * s.v c + b * s.u c)) ∧
        WInto η a b (flow s.toSeg (s.σ • x) s.t) r

/-- `η` bounds the kernel between couplings of different kinds, and the others do not meet. -/
def WKB (η : ℝ) : List (WSeg M) → Prop
  | [] => True
  | s :: r => (∀ c, ∀ t ∈ Set.Icc 0 s.t,
      (∀ c', ‖pair (flow s.toSeg (s.α c) t) (s.β c')‖ ≤ η * (s.u c * s.v c' + s.v c * s.u c')) ∧
        WInto η (s.u c) (s.v c) (flow s.toSeg (s.α c) t) r) ∧ WKB η r

/-- Length of the contour weighted by `u`. -/
noncomputable def Wu : List (WSeg M) → ℝ
  | [] => 0
  | s :: r => ((List.finRange s.C).map s.u).sum * s.t + Wu r
/-- Length of the contour weighted by `v`. -/
noncomputable def Wv : List (WSeg M) → ℝ
  | [] => 0
  | s :: r => ((List.finRange s.C).map s.v).sum * s.t + Wv r

lemma sum_map_nonneg {α : Type*} (l : List α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ (l.map f).sum := List.sum_nonneg (by
  intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact h a)

lemma Wu_nonneg : ∀ l : List (WSeg M), 0 ≤ Wu l
  | [] => le_rfl
  | s :: r => add_nonneg (mul_nonneg (sum_map_nonneg _ s.u_nonneg) s.t_nonneg) (Wu_nonneg r)
lemma Wv_nonneg : ∀ l : List (WSeg M), 0 ≤ Wv l
  | [] => le_rfl
  | s :: r => add_nonneg (mul_nonneg (sum_map_nonneg _ s.v_nonneg) s.t_nonneg) (Wv_nonneg r)

variable {η a b : ℝ}

lemma wcw_siteD (s : WSeg M) {τ : ℝ} (hτ : 0 ≤ τ) (cs : List (Fin s.C))
    (w : List (Site M × Stat)) (x : κ → ℂ)
    (hx : ∀ c, ‖pair x (s.β c)‖ ≤ η * (a * s.v c + b * s.u c)) :
    cw x (allLive (cs.map (siteD s.toSeg τ)) ++ w) ≤
      η * (τ * (a * (cs.map s.v).sum + b * (cs.map s.u).sum)) + cw x w := by
  induction cs with
  | nil => simp [allLive]
  | cons c cs ih =>
    have h1 : thr (siteD s.toSeg τ c) x = x := by funext m; simp [thr, siteD]
    have h2 : ‖pair x (siteD s.toSeg τ c).β‖ ≤ τ * (η * (a * s.v c + b * s.u c)) := by
      have : pair x (siteD s.toSeg τ c).β = τ * pair x (s.β c) := by
        have := pair_smul 1 (τ : ℂ) x (s.β c); simpa [siteD] using this
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (hx c) hτ
    have e : allLive ((c :: cs).map (siteD s.toSeg τ)) ++ w =
        (siteD s.toSeg τ c, .live) :: (allLive (cs.map (siteD s.toSeg τ)) ++ w) := rfl
    rw [e, cw]
    simp only [ite_true, h1, List.map_cons, List.sum_cons]
    linarith

lemma wcw_steps (s : WSeg M) {τ : ℝ} (hτ : 0 ≤ τ) (w : List (Site M × Stat)) (k : ℕ) :
    ∀ x : κ → ℂ, (∀ c, ∀ t ∈ Set.Icc 0 (k * τ),
      ‖pair (flow s.toSeg x t) (s.β c)‖ ≤ η * (a * s.v c + b * s.u c)) →
      cw x (allLive (steps s.toSeg τ k) ++ w) ≤
        η * (k * τ * (a * ((List.finRange s.C).map s.v).sum +
          b * ((List.finRange s.C).map s.u).sum)) + cw (flow s.toSeg x (k * τ)) w := by
  induction k with
  | zero => intro x _; simp [steps, allLive, flow_zero]
  | succ k ih =>
    intro x hx
    have hk : 0 ≤ (k : ℝ) * τ := by positivity
    have h1 : thr (siteE s.toSeg τ) x = flow s.toSeg x τ := rfl
    rw [steps, allLive_append, allLive_step, List.append_assoc, List.cons_append, cw]
    have h2 : pair (flow s.toSeg x τ) (siteE s.toSeg τ).β = 0 := pair_zero _
    simp only [ite_true, h1, h2, norm_zero, zero_add]
    have h0 := wcw_siteD (η := η) (a := a) (b := b) s hτ (List.finRange s.C)
      (allLive (steps s.toSeg τ k) ++ w) (flow s.toSeg x τ)
      fun c => hx c τ ⟨hτ, by push_cast; linarith⟩
    refine h0.trans ?_
    have h3 := ih (flow s.toSeg x τ) fun c t ht => by
      rw [flow_add]; exact hx c _ ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩
    rw [flow_add] at h3
    have h4 : τ + (k : ℝ) * τ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    rw [h4] at h3
    push_cast at h3 ⊢
    linarith

lemma wcw_sites {n : ℕ} (hn : n ≠ 0) (r : List (WSeg M)) :
    ∀ x, WInto η a b x r →
      cw x (allLive (sites n (r.map WSeg.toSeg))) ≤ η * (a * Wv r + b * Wu r) := by
  induction r with
  | nil => intro x _; simp [sites, allLive, cw, Wu, Wv]
  | cons s r ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hn' : (n : ℝ) * (s.t / n) = s.t := by field_simp
    have e : allLive (sites n ((s :: r).map WSeg.toSeg)) = (siteX s.toSeg, .live) ::
        (allLive (steps s.toSeg (s.t / n) n) ++ allLive (sites n (r.map WSeg.toSeg))) := by
      simp [sites, allLive]
    have h3 : thr (siteX s.toSeg) x = s.σ • x := by funext m; simp [thr, siteX, mul_comm]
    have h4 : pair (s.σ • x) (siteX s.toSeg).β = 0 := pair_zero _
    rw [e, cw]
    simp only [ite_true, h3, h4, norm_zero, zero_add]
    have h5 := wcw_steps (η := η) (a := a) (b := b) s
      (div_nonneg s.t_nonneg (Nat.cast_nonneg n))
      (allLive (sites n (r.map WSeg.toSeg))) n (s.σ • x) (by rw [hn']; exact h1)
    rw [hn'] at h5
    refine h5.trans ((add_le_add le_rfl (ih _ h2)).trans_eq ?_)
    rw [Wu, Wv]; ring

lemma wQ_steps (hη : 0 ≤ η) {n : ℕ} (hn : n ≠ 0) (s : WSeg M) (r : List (WSeg M))
    (h : WKB η (s :: r)) (h0 : Q (allLive (sites n (r.map WSeg.toSeg))) ≤ η * (Wu r * Wv r))
    (k : ℕ) (hk : k ≤ n) :
    Q (allLive (steps s.toSeg (s.t / n) k) ++ allLive (sites n (r.map WSeg.toSeg))) ≤
      η * ((k * (s.t / n) * ((List.finRange s.C).map s.u).sum + Wu r) *
        (k * (s.t / n) * ((List.finRange s.C).map s.v).sum + Wv r)) := by
  have hτ : 0 ≤ s.t / n := div_nonneg s.t_nonneg (Nat.cast_nonneg n)
  have hn' : (n : ℝ) * (s.t / n) = s.t := by field_simp
  set SU := ((List.finRange s.C).map s.u).sum with hSU
  set SV := ((List.finRange s.C).map s.v).sum with hSV
  have hSU0 : 0 ≤ SU := sum_map_nonneg _ s.u_nonneg
  have hSV0 : 0 ≤ SV := sum_map_nonneg _ s.v_nonneg
  induction k with
  | zero => simpa [steps, allLive] using h0
  | succ k ih =>
    have ih := ih (by omega)
    have hk1 : ((k : ℝ) + 1) * (s.t / n) ≤ s.t := by
      calc _ ≤ (n : ℝ) * (s.t / n) := by gcongr; exact_mod_cast hk
        _ = _ := hn'
    have hkτ : 0 ≤ (k : ℝ) * (s.t / n) := by positivity
    set T := allLive (steps s.toSeg (s.t / n) k) ++ allLive (sites n (r.map WSeg.toSeg)) with hT
    set τ := s.t / n with hτdef
    set U := k * τ * SU + Wu r with hU
    set V := k * τ * SV + Wv r with hV
    have hU0 : 0 ≤ U := add_nonneg (mul_nonneg hkτ hSU0) (Wu_nonneg r)
    have hV0 : 0 ≤ V := add_nonneg (mul_nonneg hkτ hSV0) (Wv_nonneg r)
    have key : ∀ cs : List (Fin s.C), Q (allLive (cs.map (siteD s.toSeg τ)) ++ T) ≤
        η * ((U + τ * (cs.map s.u).sum) * (V + τ * (cs.map s.v).sum)) := by
      intro cs
      induction cs with
      | nil => simpa [allLive] using ih
      | cons c cs ih2 =>
        have e : allLive ((c :: cs).map (siteD s.toSeg τ)) ++ T =
            (siteD s.toSeg τ c, .live) :: (allLive (cs.map (siteD s.toSeg τ)) ++ T) := rfl
        rw [e, Q]
        simp only [ite_true]
        have h1 : cw (siteD s.toSeg τ c).α (allLive (cs.map (siteD s.toSeg τ)) ++ T) ≤
            τ * (η * (s.u c * (V + τ * (cs.map s.v).sum) +
              s.v c * (U + τ * (cs.map s.u).sum))) := by
          show cw (((τ : ℝ) : ℂ) • s.α c) _ ≤ _
          rw [cw_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
          refine mul_le_mul_of_nonneg_left ?_ hτ
          have a1 := wcw_siteD (η := η) (a := s.u c) (b := s.v c) s hτ cs T (s.α c) fun c' => by
            have := (h.1 c 0 ⟨le_rfl, s.t_nonneg⟩).1 c'
            rwa [flow_zero] at this
          have a2 := wcw_steps (η := η) (a := s.u c) (b := s.v c) s hτ
            (allLive (sites n (r.map WSeg.toSeg))) k (s.α c)
            (fun c' t ht => (h.1 c t ⟨ht.1, ht.2.trans (by linarith)⟩).1 c')
          have a3 := wcw_sites hn r _ (h.1 c (k * τ) ⟨hkτ, by linarith⟩).2
          refine a1.trans ((add_le_add le_rfl (a2.trans (add_le_add le_rfl a3))).trans_eq ?_)
          rw [hU, hV]; ring
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        set A := U + τ * (cs.map s.u).sum with hA
        set B := V + τ * (cs.map s.v).sum with hB
        refine (add_le_add h1 ih2).trans ?_
        have h3 : 0 ≤ η * (τ * s.u c * (τ * s.v c)) :=
          mul_nonneg hη (mul_nonneg (mul_nonneg hτ (s.u_nonneg c)) (mul_nonneg hτ (s.v_nonneg c)))
        have e2 : η * ((U + τ * (s.u c + (cs.map s.u).sum)) *
            (V + τ * (s.v c + (cs.map s.v).sum))) =
            τ * (η * (s.u c * B + s.v c * A)) + η * (A * B) + η * (τ * s.u c * (τ * s.v c)) := by
          rw [hA, hB]; ring
        rw [e2]; linarith
    have e : allLive (steps s.toSeg τ (k + 1)) ++ allLive (sites n (r.map WSeg.toSeg)) =
        (siteE s.toSeg τ, .live) ::
          (allLive ((List.finRange s.C).map (siteD s.toSeg τ)) ++ T) := by
      rw [steps, allLive_append, allLive_step, List.append_assoc, List.cons_append]
    rw [e, Q]
    have h0 : cw (siteE s.toSeg τ).α
        (allLive ((List.finRange s.C).map (siteD s.toSeg τ)) ++ T) = 0 := cw_zero _
    simp only [ite_true, h0, zero_add]
    refine (key (List.finRange s.C)).trans (le_of_eq ?_)
    rw [← hSU, ← hSV, hU, hV]; push_cast; ring

/-- The sum of the kernel over the pairs of slices is at most `η W_u W_v`. -/
lemma wQ_sites (hη : 0 ≤ η) {n : ℕ} (hn : n ≠ 0) : ∀ l : List (WSeg M), WKB η l →
    Q (allLive (sites n (l.map WSeg.toSeg))) ≤ η * (Wu l * Wv l)
  | [], _ => by simp [sites, allLive, Q, Wu, Wv]
  | s :: r, h => by
    have ih := wQ_sites hη hn r h.2
    have hn' : (n : ℝ) * (s.t / n) = s.t := by field_simp
    have e : allLive (sites n ((s :: r).map WSeg.toSeg)) = (siteX s.toSeg, .live) ::
        (allLive (steps s.toSeg (s.t / n) n) ++ allLive (sites n (r.map WSeg.toSeg))) := by
      simp [sites, allLive]
    have h0 : cw (siteX s.toSeg).α (allLive (steps s.toSeg (s.t / n) n) ++
        allLive (sites n (r.map WSeg.toSeg))) = 0 := cw_zero _
    rw [e, Q]
    simp only [ite_true, h0, zero_add]
    refine (wQ_steps hη hn s r h ih n le_rfl).trans (le_of_eq ?_)
    rw [hn', Wu, Wv]; ring

variable [NormOneClass R]

/-- **Stability under auxiliary modes, counted by pairs of points.** If every word of the system is
    bounded by `Z` and the modes generate a kernel bounded by `η` between couplings of different
    kinds, they change `φ` by at most `Z (exp (η W_u W_v) - 1)`. -/
theorem mode_stability_sharp (hφ : Continuous M.φ) (l : List (WSeg M)) {Z : ℝ} (hZ : 0 ≤ Z)
    (hη : 0 ≤ η) (hsys : ∀ Y, SysWord (l.map WSeg.toSeg) Y → ‖M.φ Y‖ ≤ Z) (hK : WKB η l) :
    ‖M.φ (full (l.map WSeg.toSeg)) - M.φ (bareC (l.map WSeg.toSeg))‖ ≤
      Z * (Real.exp (η * (Wu l * Wv l)) - 1) := by
  have h1 := ((hφ.tendsto _).comp (tendsto_sites (l.map WSeg.toSeg))).sub_const
    (M.φ (bareC (l.map WSeg.toSeg)))
  refine le_of_tendsto h1.norm ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h2 := word_stability hZ (sites n (l.map WSeg.toSeg)) (fun w hw hd => by
    rcases dead_sites hn _ w hw hd with h0 | ⟨Y, z, h3, h4⟩
    · rw [h0, map_zero, norm_zero]; exact hZ
    · rw [h4, phi_mul_free hφ]; exact hsys Y h3) _ (allLive (sites n (l.map WSeg.toSeg)))
    (by simp [allLive, Function.comp_def]) rfl
  obtain ⟨z, hz⟩ := wprod_kill_sites hn (l.map WSeg.toSeg)
  rw [hz, phi_mul_free hφ] at h2
  refine h2.trans ?_
  gcongr
  exact wQ_sites hη hn l hK

/-! ## Dropping couplings that vanish -/

/-- The segment without the amplitudes of the couplings that are off. -/
def trim (s : Seg M) (on : Fin s.C → Bool) : Seg M :=
  { s with
    α := fun c => if on c then s.α c else 0
    β := fun c => if on c then s.β c else 0 }

lemma gen_trim (s : Seg M) {on : Fin s.C → Bool} (h : ∀ c, on c = false → s.D c = 0) :
    gen (trim s on) = gen s := by
  show s.L + free M s.z + ∑ c, s.D c * (ann M (if on c then s.α c else 0) +
    cre M (if on c then s.β c else 0)) = _
  rw [gen]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : on c = true
  · simp [hc]
  · rw [h c (by simpa using hc), zero_mul, zero_mul]

lemma Piece.of_trim {s : Seg M} {on : Fin s.C → Bool} {t : ℝ} {U : R}
    (h : Piece (trim s on) t U) : Piece s t U := by
  induction h with
  | nil => exact .nil
  | prop hτ _ ih => exact Piece.prop (s := s) hτ ih
  | ins c _ ih => exact Piece.ins (s := s) c ih

/-- `s'` is `s` without some couplings that vanish. -/
def TrimOf (s' s : Seg M) : Prop :=
  ∃ on : Fin s.C → Bool, s' = trim s on ∧ ∀ c, on c = false → s.D c = 0

lemma SysWord.of_trim {l' l : List (Seg M)} (h : List.Forall₂ TrimOf l' l) :
    ∀ {Y : R}, SysWord l' Y → SysWord l Y := by
  induction h with
  | nil => exact fun hY => hY
  | cons h _ ih =>
    obtain ⟨on, rfl, -⟩ := h
    intro Y hY
    cases hY with
    | cons hU hr => exact .cons hU.of_trim (ih hr)

lemma full_trim {l' l : List (Seg M)} (h : List.Forall₂ TrimOf l' l) :
    full l' = full l ∧ bareC l' = bareC l := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨on, rfl, hon⟩ := h
    rw [full, full, bareC, bareC, ih.1, ih.2, gen_trim _ hon]
    exact ⟨rfl, rfl⟩

lemma WInto.zero (l : List (WSeg M)) : WInto η 0 0 (0 : κ → ℂ) l := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    have e : ∀ t : ℝ, flow s.toSeg (s.σ • (0 : κ → ℂ)) t = 0 := fun t => by
      funext i; simp [flow]
    refine ⟨fun c t _ => ?_, ?_⟩
    · rw [e]; simp [pair]
    · rw [e]; exact ih

end ImpurityComplexity.ModeWords

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords
open scoped Kronecker Matrix.Norms.L2Operator

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {κ₁ : Type*} [Fintype κ₁] [LinearOrder κ₁] {κ₂ : Type*} [Fintype κ₂] [LinearOrder κ₂]
variable {U : Setup a b κ₁} [Nonempty a]

/-- **The bath can be exchanged for auxiliary modes**, with the bound of `mode_stability_sharp`. The
    segments `l'` are those of the contour `l` with weights, possibly trimmed. -/
theorem exchange_sharp (l : List (Piece' U κ₂)) (l' : List (WSeg (MA U κ₂))) {Z η : ℝ} (hZ : 0 ≤ Z)
    (hη : 0 ≤ η) (htrim : List.Forall₂ TrimOf (l'.map WSeg.toSeg) (l.map segA))
    (hsys : ∀ Y, SysWord (l.map segA) Y → ‖(MA U κ₂).φ Y‖ ≤ Z) (hK : WKB η l') :
    ‖(MS U κ₂).φ (full (l.map segS)) - (MA U κ₂).φ (bareC (l.map segA))‖ ≤
      Z * (Real.exp (η * (Wu l' * Wv l')) - 1) := by
  have h1 := mode_stability_sharp (M := MA U κ₂) (continuous_fn _ _) l' hZ hη
    (fun Y hY => hsys Y (SysWord.of_trim htrim hY)) hK
  have h2 := zero_kernel (M := MB U κ₂) (continuous_fn _ _) (l.map segB) (by
    intro s hs c
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    exact (norm_ext_le _).trans (p.norm_D c)) (kb_zero l)
  rw [(full_trim htrim).1, (full_trim htrim).2] at h1
  rw [← small_eq, ← h2, ← full_eq]
  exact h1

end ImpurityComplexity.Exchange
