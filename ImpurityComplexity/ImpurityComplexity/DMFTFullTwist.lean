import ImpurityComplexity.DMFTFullCone

/-!
# Contour-ordered traces of a driven system

`tctr w H L` is the contour-ordered thermal trace in which an insertion `A` at the parameter `t`
stands for `w(t)† A w(t)` before the evolution with the constant Hamiltonian `H`. With
`w(t) = u(x) e^{iHx}`, `x = Re z(t)`, this is the correlator of a system driven with the
propagators `u` from the thermal state of `H` (`twist_drivenOp`). The trace is bounded by the
partition function (`norm_tctr_le`), measurable in the times (`measurable_tctr`), symmetric under
exchange of nilpotent pairs (`tctr_perm`), and agrees with `ctr` for the twisted insertions if the
points are distinct (`tctr_eq`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] (C : Contour)

/-- The insertion `w(t)† A w(t)` at `t`. -/
def tw (w : ℝ → Matrix n n ℂ) (x : Ins n) : Ins n := ⟨x.t, (w x.t)ᴴ * x.op * w x.t, x.odd⟩

/-- **The contour-ordered trace of a driven system.** -/
def tctr (w : ℝ → Matrix n n ℂ) (H : Matrix n n ℂ) (l : List (Ins n)) : ℂ :=
  (-1) ^ inv l * (heat H C.β * prodH C H ((tsort l).map (tw w))).trace

variable {w : ℝ → Matrix n n ℂ} {H : Matrix n n ℂ}

/-- The twist is unitary at all points. -/
def UnitAt (w : ℝ → Matrix n n ℂ) : Prop := ∀ t, (w t)ᴴ * w t = 1 ∧ w t * (w t)ᴴ = 1

lemma norm_tw_le (hw : UnitAt w) {x : Ins n} (h : ‖x.op‖ ≤ 1) : ‖(tw w x).op‖ ≤ 1 := by
  have h1 := Sys.norm_of_unit (hw x.t).1
  have h2 : ‖(w x.t)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact Sys.norm_mul_one (Sys.norm_mul_one h2 h) h1

theorem norm_tctr_le (hH : H.IsHermitian) (hw : UnitAt w) (l : List (Ins n))
    (hl : ∀ x ∈ l, ‖x.op‖ ≤ 1) : ‖tctr C w H l‖ ≤ (heat H C.β).trace.re := by
  rw [tctr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine norm_trace_sorted_le C hH _ ?_ fun x hx => ?_
  · exact List.pairwise_map.mpr (sorted_tsort l)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact norm_tw_le hw (hl y (mem_tsort.1 hy))

/-- For distinct points the twisted trace is the trace of the twisted insertions. -/
theorem tctr_eq {l : List (Ins n)} (h : Dis l) : tctr C w H l = ctr C H (l.map (tw w)) := by
  have h1 : tsort (l.map (tw w)) = (tsort l).map (tw w) :=
    tsort_eq ((tsort_perm' l).map _) (List.pairwise_map.mpr h.sorted)
  have h2 : inv (l.map (tw w)) = inv l := by
    have h3 := inv_map_congr (tw w) (id : Ins n → Ins n) (fun _ => rfl) (fun _ => rfl) l
      (List.pairwise_map.mpr h)
    rwa [List.map_id] at h3
  rw [tctr, ctr, h1, h2]
  rfl

lemma tctr_nil : tctr C w H [] = (heat H C.β).trace := by simp [tctr, inv, tsort, prodH]

/-! ### Exchange of pairs -/

lemma tw_sq (hw : UnitAt w) {x : Ins n} (hx : x.op * x.op = 0) : (tw w x).op * (tw w x).op = 0 := by
  simp only [tw]
  calc (w x.t)ᴴ * x.op * w x.t * ((w x.t)ᴴ * x.op * w x.t)
      = (w x.t)ᴴ * x.op * (w x.t * (w x.t)ᴴ) * x.op * w x.t := by simp only [Matrix.mul_assoc]
    _ = (w x.t)ᴴ * (x.op * x.op) * w x.t := by rw [(hw x.t).2]; simp only [Matrix.mul_assoc,
        Matrix.mul_one]
    _ = 0 := by rw [hx]; simp

lemma tctr_zero_of_dup (hw : UnitAt w) {l l' : List (Ins n)} {x : Ins n}
    (hl : l.Perm (x :: x :: l')) (hx : x.op * x.op = 0) : tctr C w H l = 0 := by
  obtain ⟨L₁, L₂, e⟩ := orderedInsert_twice Ins.le x (Ins.le_refl x) (tsort l')
  have ht : tsort l = L₁ ++ x :: x :: L₂ := by
    rw [tsort_perm hl, tsort, List.insertionSort_cons, List.insertionSort_cons]
    exact e
  have h0 : ∀ Q : Matrix n n ℂ, heis H (C.z x.t) (tw w x).op * (heis H (C.z x.t) (tw w x).op * Q) =
      0 := by
    intro Q
    rw [← mul_assoc, heis_mul_heis, tw_sq hw hx]
    simp [heis]
  rw [tctr, ht]
  simp only [List.map_append, List.map_cons, prodH_append, prodH_cons]
  rw [show (tw w x).t = x.t from rfl, h0]
  simp

lemma tctr_zero_two (hw : UnitAt w) (A M N : List (Ins n)) {x : Ins n} (hx : x.op * x.op = 0) :
    tctr C w H (A ++ x :: (M ++ x :: N)) = 0 := by
  refine tctr_zero_of_dup C hw (l' := A ++ M ++ N) ?_ hx
  refine List.perm_middle.trans (List.Perm.cons x ?_)
  rw [← List.append_assoc]
  exact List.perm_middle

lemma tctr_swap (A B : List (Ins n)) {x y : Ins n} (hxy : x ≠ y) (hx : x.odd) (hy : y.odd) :
    tctr C w H (A ++ x :: y :: B) = -tctr C w H (A ++ y :: x :: B) := by
  have ht : tsort (A ++ x :: y :: B) = tsort (A ++ y :: x :: B) :=
    tsort_perm (List.Perm.append_left A (List.Perm.swap y x B))
  have h1 := inv_swap A B x y
  have h2 := cpair_add hxy hx hy
  have h3 : inv (A ++ x :: y :: B) = inv (A ++ y :: x :: B) + 1 ∨
      inv (A ++ y :: x :: B) = inv (A ++ x :: y :: B) + 1 := by
    unfold cpair at h1 h2
    split_ifs at h1 h2 <;> omega
  rw [tctr, tctr, ht]
  rcases h3 with h3 | h3 <;> rw [h3, pow_succ] <;> ring

lemma tctr_swap_blocks (hw : UnitAt w) (A B : List (Ins n)) {x₁ x₂ y₁ y₂ : Ins n}
    (ho : x₁.odd ∧ x₂.odd ∧ y₁.odd ∧ y₂.odd)
    (hn : x₁.op * x₁.op = 0 ∧ x₂.op * x₂.op = 0) :
    tctr C w H (A ++ x₁ :: x₂ :: y₁ :: y₂ :: B) = tctr C w H (A ++ y₁ :: y₂ :: x₁ :: x₂ :: B) := by
  obtain ⟨o₁, o₂, o₃, o₄⟩ := ho
  by_cases e₁ : x₁ = y₁
  · subst e₁
    rw [show A ++ x₁ :: x₂ :: x₁ :: y₂ :: B = A ++ x₁ :: ([x₂] ++ x₁ :: (y₂ :: B)) by simp,
      show A ++ x₁ :: y₂ :: x₁ :: x₂ :: B = A ++ x₁ :: ([y₂] ++ x₁ :: (x₂ :: B)) by simp,
      tctr_zero_two C hw _ _ _ hn.1, tctr_zero_two C hw _ _ _ hn.1]
  by_cases e₂ : x₁ = y₂
  · subst e₂
    rw [show A ++ x₁ :: x₂ :: y₁ :: x₁ :: B = A ++ x₁ :: ([x₂, y₁] ++ x₁ :: B) by simp,
      show A ++ y₁ :: x₁ :: x₁ :: x₂ :: B = (A ++ [y₁]) ++ x₁ :: ([] ++ x₁ :: (x₂ :: B)) by simp,
      tctr_zero_two C hw _ _ _ hn.1, tctr_zero_two C hw _ _ _ hn.1]
  by_cases e₃ : x₂ = y₁
  · subst e₃
    rw [show A ++ x₁ :: x₂ :: x₂ :: y₂ :: B = (A ++ [x₁]) ++ x₂ :: ([] ++ x₂ :: (y₂ :: B)) by simp,
      show A ++ x₂ :: y₂ :: x₁ :: x₂ :: B = A ++ x₂ :: ([y₂, x₁] ++ x₂ :: B) by simp,
      tctr_zero_two C hw _ _ _ hn.2, tctr_zero_two C hw _ _ _ hn.2]
  by_cases e₄ : x₂ = y₂
  · subst e₄
    rw [show A ++ x₁ :: x₂ :: y₁ :: x₂ :: B = (A ++ [x₁]) ++ x₂ :: ([y₁] ++ x₂ :: B) by simp,
      show A ++ y₁ :: x₂ :: x₁ :: x₂ :: B = (A ++ [y₁]) ++ x₂ :: ([x₁] ++ x₂ :: B) by simp,
      tctr_zero_two C hw _ _ _ hn.2, tctr_zero_two C hw _ _ _ hn.2]
  calc tctr C w H (A ++ x₁ :: x₂ :: y₁ :: y₂ :: B)
      = tctr C w H ((A ++ [x₁]) ++ x₂ :: y₁ :: (y₂ :: B)) := by simp
    _ = -tctr C w H ((A ++ [x₁]) ++ y₁ :: x₂ :: (y₂ :: B)) := tctr_swap C _ _ e₃ o₂ o₃
    _ = -tctr C w H (A ++ x₁ :: y₁ :: (x₂ :: y₂ :: B)) := by simp
    _ = tctr C w H (A ++ y₁ :: x₁ :: (x₂ :: y₂ :: B)) := by
      rw [tctr_swap C _ _ e₁ o₁ o₃, neg_neg]
    _ = tctr C w H ((A ++ [y₁, x₁]) ++ x₂ :: y₂ :: B) := by simp
    _ = -tctr C w H ((A ++ [y₁, x₁]) ++ y₂ :: x₂ :: B) := tctr_swap C _ _ e₄ o₂ o₄
    _ = -tctr C w H ((A ++ [y₁]) ++ x₁ :: y₂ :: (x₂ :: B)) := by simp
    _ = tctr C w H ((A ++ [y₁]) ++ y₂ :: x₁ :: (x₂ :: B)) := by
      rw [tctr_swap C _ _ e₂ o₁ o₄, neg_neg]
    _ = tctr C w H (A ++ y₁ :: y₂ :: x₁ :: x₂ :: B) := by simp

/-! ### Measurability -/

/-- **The driven trace is measurable in the times.** -/
theorem measurable_tctr {Ω : Type*} [MeasurableSpace Ω] (H : Matrix n n ℂ)
    (hw : Continuous w)
    (T : List ((Ω → ℝ) × Matrix n n ℂ × Bool)) (hT : ∀ e ∈ T, Measurable e.1) :
    Measurable fun ω => tctr C w H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) := by
  set k := T.length
  have hτ : ∀ i : Fin k, Measurable (T.get i).1 := fun i => hT _ (List.get_mem _ _)
  let F : (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool) → Ω → ℂ := fun pq ω =>
    (-1) ^ invB pq.2 (List.finRange k) * (heat H C.β *
      (((List.finRange k).insertionSort fun i j => pq.1 i j = true).map
        fun i => heis H (C.z ((T.get i).1 ω)) ((w ((T.get i).1 ω))ᴴ * (T.get i).2.1 *
          w ((T.get i).1 ω))).prod).trace
  let g : Ω → Fin k → Ins n := fun ω i => ⟨(T.get i).1 ω, (T.get i).2.1, (T.get i).2.2⟩
  let P : Ω → Fin k → Fin k → Bool := fun ω i j => decide ((g ω i).le (g ω j))
  let Q : Ω → Fin k → Fin k → Bool := fun ω i j =>
    (g ω i).odd && (g ω j).odd && !decide ((g ω i).le (g ω j))
  have e2 : ∀ ω, tctr C w H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) = F (P ω, Q ω) ω := by
    intro ω
    have e1 : T.map (fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n)) = (List.finRange k).map (g ω) := by
      conv_lhs => rw [← List.map_get_finRange T]
      rw [List.map_map]
      rfl
    rw [e1, tctr, tsort_map, inv_map, prodH, List.map_map, List.map_map,
      insertionSort_congr (r' := fun i j => P ω i j = true)
      (fun a b => by simp only [P, decide_eq_true_eq])]
    rfl
  have hle : ∀ i j, MeasurableSet {ω | (g ω i).le (g ω j)} := by
    intro i j
    simp only [Ins.le, Set.ofPred_or, Set.ofPred_and]
    exact (measurableSet_lt (hτ j) (hτ i)).union
      ((measurableSet_eq_fun (hτ j) (hτ i)).inter (MeasurableSet.const
        (embeddingToCardinal ((T.get i).2.1, (T.get i).2.2) ≤
          embeddingToCardinal ((T.get j).2.1, (T.get j).2.2))))
  have hPQ : Measurable fun ω => (P ω, Q ω) := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_)
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_)
    · refine measurable_bool ?_
      simpa [P] using hle i j
    · refine measurable_bool ?_
      simp only [Q, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [Set.ofPred_and, Set.ofPred_and]
      exact ((MeasurableSet.const ((T.get i).2.2 = true)).inter
        (MeasurableSet.const ((T.get j).2.2 = true))).inter (hle i j).compl
  have hF : ∀ pq, Measurable (F pq) := by
    intro pq
    have hz : Measurable fun ω => fun i : Fin k => (T.get i).1 ω := measurable_pi_iff.mpr hτ
    have hh := (differentiable_heat H).continuous
    have hw' : Continuous fun t => (w t)ᴴ := Continuous.matrix_conjTranspose hw
    have hop : ∀ A : Matrix n n ℂ, Continuous fun t => heis H (C.z t) ((w t)ᴴ * A * w t) := by
      intro A
      unfold heis
      exact ((hh.comp (continuous_const.mul C.cont).neg).mul
        ((hw'.mul continuous_const).mul hw)).mul (hh.comp (continuous_const.mul C.cont))
    have hc : Continuous fun v : Fin k → ℝ => (-1 : ℂ) ^ invB pq.2 (List.finRange k) *
        (heat H C.β * (((List.finRange k).insertionSort fun i j => pq.1 i j = true).map
          fun i => heis H (C.z (v i)) ((w (v i))ᴴ * (T.get i).2.1 * w (v i))).prod).trace :=
      continuous_const.mul (continuous_trace.comp (continuous_const.mul
        (continuous_list_prod _ fun i _ => (hop _).comp (continuous_apply i))))
    exact hc.measurable.comp hz
  have hU : Measurable fun x : Ω × ((Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)) =>
      F x.2 x.1 := measurable_from_prod_countable_left fun pq => hF pq
  have hfun : (fun ω => tctr C w H (T.map fun e => (⟨e.1 ω, e.2.1, e.2.2⟩ : Ins n))) =
      (fun x : Ω × ((Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)) => F x.2 x.1) ∘
        (fun ω => (ω, (P ω, Q ω))) := funext e2
  rw [hfun]
  exact hU.comp (measurable_id.prodMk hPQ)

section labels
variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

lemma measurable_tctr_fixed (H : Matrix n n ℂ) (hw : Continuous w)
    (Tl : List ((Ω → ℝ) × Matrix n n ℂ × Bool)) (hTl : ∀ e ∈ Tl, Measurable e.1)
    (A B : Fin m → Matrix n n ℂ) (r : ℕ) (c : Fin r → Fin m × Fin m) :
    Measurable fun q : Ω × (Fin r → ℝ × ℝ) =>
      tctr C w H (Tl.map (fun e => ⟨e.1 q.1, e.2.1, e.2.2⟩) ++
      (List.ofFn fun j => ((((q.2 j).1, (c j).1), ((q.2 j).2, (c j).2)) : Lab m)).flatMap
        (gblk A B)) := by
  have h := measurable_tctr (Ω := Ω × (Fin r → ℝ × ℝ)) C H hw
    (Tl.map (fun e => (fun q => e.1 q.1, e.2.1, e.2.2)) ++ (List.finRange r).flatMap fun j =>
      [(fun q => (q.2 j).1, A (c j).1, true), (fun q => (q.2 j).2, B (c j).2, true)]) (by
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨x, hx, rfl⟩ | ⟨j, rfl | rfl⟩
      · exact (hTl x hx).comp measurable_fst
      · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
      · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  refine (congrArg Measurable (funext fun q => ?_)).mp h
  congr 1
  simp only [List.map_append, List.map_map, List.ofFn_eq_map, List.flatMap_map,
    List.map_flatMap]
  rfl

lemma measurable_timesR (r : ℕ) :
    Measurable fun q : Ω × (Fin r → Lab m) => fun j => ((q.2 j).1.1, (q.2 j).2.1) :=
  measurable_pi_iff.mpr fun j => by
    have h : Measurable fun q : Ω × (Fin r → Lab m) => q.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact measurable_times.comp h

lemma measurable_chansR (r : ℕ) :
    Measurable fun q : Ω × (Fin r → Lab m) => fun j => ((q.2 j).1.2, (q.2 j).2.2) :=
  measurable_pi_iff.mpr fun j => by
    have h : Measurable fun q : Ω × (Fin r → Lab m) => q.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact measurable_chans.comp h

/-- The driven trace is jointly measurable in external times and labels. -/
theorem measurable_tctr_labels (H : Matrix n n ℂ) (hw : Continuous w)
    (Tl : List ((Ω → ℝ) × Matrix n n ℂ × Bool)) (hTl : ∀ e ∈ Tl, Measurable e.1)
    (A B : Fin m → Matrix n n ℂ) (r : ℕ) :
    Measurable fun q : Ω × (Fin r → Lab m) =>
      tctr C w H (Tl.map (fun e => ⟨e.1 q.1, e.2.1, e.2.2⟩) ++ bl (gblk A B) q.2) := by
  have hG := measurable_from_prod_countable_left
    (f := fun x : (Ω × (Fin r → ℝ × ℝ)) × (Fin r → Fin m × Fin m) =>
      tctr C w H (Tl.map (fun e => ⟨e.1 x.1.1, e.2.1, e.2.2⟩) ++
      (List.ofFn fun j => ((((x.1.2 j).1, (x.2 j).1), ((x.1.2 j).2, (x.2 j).2)) : Lab m)).flatMap
        (gblk A B)))
    (fun c => by
      have h := measurable_tctr_fixed C H hw Tl hTl A B r c
      dsimp only
      exact h)
  have h2 := (measurable_fst.prodMk (measurable_timesR (Ω := Ω) (m := m) r)).prodMk
    (measurable_chansR (Ω := Ω) (m := m) r)
  have h3 := hG.comp h2
  exact h3

/-- Without a twist the driven trace is the contour-ordered trace. -/
lemma tctr_one (H : Matrix n n ℂ) (l : List (Ins n)) : tctr C (fun _ => 1) H l = ctr C H l := by
  have h : (tsort l).map (tw fun _ => 1) = tsort l := by
    conv_rhs => rw [← List.map_id (tsort l)]
    exact List.map_congr_left fun x _ => by simp [tw]
  rw [tctr, h]
  rfl

end labels

/-! ### The interaction picture of a drive -/

lemma heat_conj (hH : H.IsHermitian) (z : ℂ) : (heat H z)ᴴ = heat H (star z) := by
  rw [heat, heat, ← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hH.eq]

/-- The twist of a drive with propagators `u` at the physical time `x`: `u(x) e^{iHx}`. -/
def drvW (H : Matrix n n ℂ) (u : ℝ → Matrix n n ℂ) (x : ℝ) : Matrix n n ℂ :=
  u x * heat H (-(I * x))

/-- **The twisted insertion is the operator of the driven system**, `e^{τH} u† A u e^{-τH}` with
    `τ = -Im z` and the propagator `u` at the time `Re z`. -/
lemma twist_drivenOp (hH : H.IsHermitian) (u : ℝ → Matrix n n ℂ) (z : ℂ) (A : Matrix n n ℂ) :
    heis H z ((drvW H u z.re)ᴴ * A * drvW H u z.re) = drivenOp H u z A := by
  have h1 : (heat H (-(I * (z.re : ℂ))))ᴴ = heat H (I * z.re) := by
    rw [heat_conj hH]
    congr 1
    rw [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [heis, drvW, conjTranspose_mul, h1, drivenOp]
  have e1 : heat H (-(I * z)) * (heat H (I * z.re) * (u z.re)ᴴ * A * (u z.re *
      heat H (-(I * z.re)))) * heat H (I * z) =
      (heat H (-(I * z)) * heat H (I * z.re)) * ((u z.re)ᴴ * A * u z.re) *
        (heat H (-(I * z.re)) * heat H (I * z)) := by simp only [Matrix.mul_assoc]
  rw [e1, ← heat_add, ← heat_add]
  have h2 : -(I * z) + I * z.re = z.im := by
    linear_combination (-I) * (Complex.re_add_im z) * (-1) - (z.im : ℂ) * I_sq
  have h3 : -(I * z.re) + I * z = -(z.im : ℂ) := by
    linear_combination (-1 : ℂ) * h2
  rw [h2, h3]

end

end ImpurityComplexity.Hyb
