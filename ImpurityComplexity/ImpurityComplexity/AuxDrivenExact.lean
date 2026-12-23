import ImpurityComplexity.AuxDrivenDyson

/-!
# The exact expansion of a driven contour with modes in its kernel

`modes_driven` is `modes_exact` for driven segments: the vacuum expectation value of the evolution
with modes is `∑_n ∫ pairings(κ)(x₁ ⋯ x_n) ⟨X; D(x₁) ⋯ D(x_n)⟩`. The system evolves by its own
ordered exponentials between the vertices, the couplings `D(x_i)` are those of the time of the
vertex, and the kernel `κ` is that of the same contour with constant generators, because the modes
are not driven.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace MeasureTheory Filter Topology Set

/-! ## The kernel depends on the modes only -/

section kernel
variable {R : Type*} [Ring R] [Algebra ℂ R] {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}
variable {ι : Type*} {k : ι → ι → ℂ}

/-- Slices with the same modes. -/
def SameModes (s s' : Site M) : Prop := s.lam = s'.lam ∧ s.α = s'.α ∧ s.β = s'.β

lemma KRow.congr {w w' : List (Site M)} (h : List.Forall₂ SameModes w w') :
    ∀ {α : κ → ℂ} {x : ι} {v : List ι}, KRow k α x w v → KRow k α x w' v := by
  induction h with
  | nil => exact fun h => h
  | cons h _ ih =>
    intro α x v hv
    cases v with
    | nil => exact hv.elim
    | cons y v =>
      have e := congrArg (fun l : κ → ℂ => fun m => α m * l m) h.1
      refine ⟨?_, ?_⟩
      · rw [← hv.1, h.2.2]; congr 2; exact e.symm
      · have h2 := ih hv.2
        have e' : thr _ α = thr _ α := e
        rwa [e'] at h2

lemma KAll.congr {w w' : List (Site M)} (h : List.Forall₂ SameModes w w') :
    ∀ {v : List ι}, KAll k w v → KAll k w' v := by
  induction h with
  | nil => exact fun h => h
  | cons h hr ih =>
    intro v hv
    cases v with
    | nil => exact hv.elim
    | cons y v =>
      refine ⟨?_, ih hv.2⟩
      rw [← h.2.1]; exact hv.1.congr hr

end kernel

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-- The slice of the free evolution of the modes. -/
lemma f_expfree (z : κ → ℂ) (τ : ℝ) (m : κ) :
    M.f m * exp ((τ : ℂ) • free M z) = Complex.exp (τ * z m) • (exp ((τ : ℂ) • free M z) * M.f m) ∧
      exp ((τ : ℂ) • free M z) * M.fd m =
        Complex.exp (τ * z m) • (M.fd m * exp ((τ : ℂ) • free M z)) := by
  let s : Seg M := ⟨0, z, 0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, 0, 1, 1, le_rfl,
    fun _ => Commute.zero_right _, fun _ => Commute.zero_left _, fun c => c.elim0,
    fun c => c.elim0, by simp, by simp⟩
  have h1 := f_prop s τ m
  have h2 := prop_fd s τ m
  have e : prop s τ = exp ((τ : ℂ) • free M z) := by
    show exp ((τ : ℂ) • (0 + free M z)) = _
    rw [zero_add]
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

namespace DSeg

/-! ## Vertices -/

/-- The operator of the coupling `c` at the time `u` of a segment. -/
noncomputable def vD (s : DSeg M) (c : ℕ) (u : ℝ) : R :=
  if h : c < s.b.C then s.D ⟨c, h⟩ (s.a + u) else 0

/-- The operator of the coupling `c` at the time `τ`. -/
noncomputable def dAt : List (DSeg M) → ℝ → ℕ → R
  | [], _, _ => 0
  | s :: r, τ, c => if τ ≤ len r then dAt r τ c else vD s c (τ - len r)

/-- Emitted and absorbed amplitudes at the time `τ`. -/
noncomputable def aAt (l : List (DSeg M)) : ℝ → ℕ → κ → ℂ := ModeWords.aAt (l.map b)
noncomputable def bAt (l : List (DSeg M)) : ℝ → ℕ → κ → ℂ := ModeWords.bAt (l.map b)
/-- What an annihilator picks up on the way through a contour. -/
noncomputable def lamB (l : List (DSeg M)) : κ → ℂ := ModeWords.lamB (l.map b)

lemma cpl_sum {N : ℕ} (s : DSeg M) (h : s.b.C ≤ N) (u : ℝ) : cpl s u =
    ∑ c ∈ Finset.range N, vD s c u * (ann M (vα s.b c) + cre M (vβ s.b c)) := by
  have h1 : cpl s u =
      ∑ c ∈ Finset.range s.b.C, vD s c u * (ann M (vα s.b c) + cre M (vβ s.b c)) := by
    rw [cpl, ← Fin.sum_univ_eq_sum_range
      (fun c => vD s c u * (ann M (vα s.b c) + cre M (vβ s.b c)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [vD, vα, vβ]
  rw [h1]
  refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun c _ hc => ?_
  have : ¬ c < s.b.C := by simpa using hc
  simp [vD, this]

lemma cplAt_sum {N : ℕ} : ∀ (l : List (DSeg M)) (τ : ℝ), (∀ s ∈ l, s.b.C ≤ N) →
    cplAt l τ = ∑ c ∈ Finset.range N, dAt l τ c * (ann M (aAt l τ c) + cre M (bAt l τ c))
  | [], τ, _ => by simp [cplAt, dAt]
  | s :: r, τ, h => by
    simp only [cplAt, dAt, aAt, bAt, List.map_cons, ModeWords.aAt, ModeWords.bAt, len_map]
    split_ifs
    · exact cplAt_sum r τ fun s hs => h s (List.mem_cons_of_mem _ hs)
    · exact cpl_sum s (h s List.mem_cons_self) _

/-! ## The value of a term as an integral -/

/-- The product of the evolution between the vertices and the couplings at the vertices. -/
noncomputable def oW : List (ℝ × ℕ) → List (DSeg M) → R
  | [], l => bareB l
  | v :: vs, l => bareB (late l v.1) * (dAt l v.1 v.2 *
      (ann M (aAt l v.1 v.2) + cre M (bAt l v.1 v.2)) * oW vs (cut l v.1))

lemma C_cut {N : ℕ} : ∀ (l : List (DSeg M)) (τ : ℝ), (∀ s ∈ l, s.b.C ≤ N) →
    ∀ s ∈ cut l τ, s.b.C ≤ N
  | [], τ, _, s, hs => by simp [cut] at hs
  | s' :: r, τ, h, s, hs => by
    rw [cut] at hs
    split_ifs at hs
    · exact C_cut r τ (fun s hs => h s (List.mem_cons_of_mem _ hs)) s hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact h s' List.mem_cons_self
      · exact h s (List.mem_cons_of_mem _ hs)

lemma phi_dyson (hφ : Continuous M.φ) {N : ℕ} : ∀ (n : ℕ) (l : List (DSeg M)),
    (∀ s ∈ l, s.b.C ≤ N) → ∀ Z : R,
      M.φ (Z * dyson M n l) = oint N n (len l) fun vs => M.φ (Z * oW vs l)
  | 0, l, _, Z => rfl
  | n + 1, l, hl, Z => by
    let ψ : R →L[ℂ] ℂ := (⟨M.φ, hφ⟩ : R →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ R Z)
    have h1 := ψ.intervalIntegral_comp_comm (vol_integrable (nice_dyson n) l)
    have h2 : M.φ (Z * dyson M (n + 1) l) = ∫ τ in (0 : ℝ)..len l, ψ (volF (dyson M n) l τ) :=
      h1.symm
    rw [h2, oint]
    have h0 := len_nonneg l
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le h0] at hτ
    show M.φ (Z * (bareB (late l τ) * (cplAt l τ * dyson M n (cut l τ)))) = _
    rw [cplAt_sum l τ hl, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 := phi_dyson hφ n (cut l τ) (C_cut l τ hl)
      (Z * (bareB (late l τ) * (dAt l τ c * (ann M (aAt l τ c) + cre M (bAt l τ c)))))
    rw [len_cut l hτ.1.le hτ.2] at h3
    simp only [oW, mul_assoc] at h3 ⊢
    exact h3

/-! ## Words of slices -/

lemma pB_eq (s : DSeg M) (u v : ℝ) :
    pB s u v = pC s u v * exp (((v - u : ℝ) : ℂ) • free M s.b.z) := by
  have h := s.e.addConst_p (free M s.b.z) (fun u => free_comm_of (s.fL u) (s.Lfd u) _)
    (s.a + u) (s.a + v)
  have e : s.a + v - (s.a + u) = v - u := by ring
  rw [e] at h
  exact h

lemma f_pB (s : DSeg M) (u v : ℝ) (m : κ) :
    M.f m * pB s u v = Complex.exp ((v - u : ℝ) * s.b.z m) • (pB s u v * M.f m) := by
  have h := (s.e.comm_p (fun u => s.fL u m) (s.a + u) (s.a + v)).eq
  rw [pB_eq, ← mul_assoc]
  show M.f m * s.e.p (s.a + u) (s.a + v) * _ = _
  rw [h, mul_assoc, (f_expfree s.b.z (v - u) m).1, mul_smul_comm, ← mul_assoc]
  rfl

lemma pB_fd (s : DSeg M) (u v : ℝ) (m : κ) :
    pB s u v * M.fd m = Complex.exp ((v - u : ℝ) * s.b.z m) • (M.fd m * pB s u v) := by
  have h := (s.e.comm_p (fun u => (s.Lfd u m).symm) (s.a + u) (s.a + v)).eq
  rw [pB_eq, mul_assoc, (f_expfree s.b.z (v - u) m).2, mul_smul_comm, ← mul_assoc]
  show _ • (s.e.p (s.a + u) (s.a + v) * M.fd m * _) = _
  rw [← h, mul_assoc]
  rfl

lemma f_bareB (m : κ) : ∀ l : List (DSeg M), M.f m * bareB l = lamB l m • (bareB l * M.f m)
  | [] => by simp [bareB, lamB, ModeWords.lamB]
  | s :: r => by
    have h1 : M.f m * (s.b.X * pB s 0 s.b.t * bareB r) =
        (M.f m * s.b.X) * pB s 0 s.b.t * bareB r := by simp only [mul_assoc]
    have h2 := f_pB s 0 s.b.t m
    rw [sub_zero] at h2
    rw [bareB, h1, s.b.fX, smul_mul_assoc, smul_mul_assoc, mul_assoc s.b.X, h2, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_assoc, mul_assoc (pB s 0 s.b.t), f_bareB m r, mul_smul_comm,
      mul_smul_comm, smul_smul]
    simp only [lamB, ModeWords.lamB, List.map_cons, mul_assoc]

lemma bareB_fd (m : κ) : ∀ l : List (DSeg M), bareB l * M.fd m = lamB l m • (M.fd m * bareB l)
  | [] => by simp [bareB, lamB, ModeWords.lamB]
  | s :: r => by
    have h2 := pB_fd s 0 s.b.t m
    rw [sub_zero] at h2
    rw [bareB, mul_assoc, bareB_fd m r, mul_smul_comm, ← mul_assoc, mul_assoc s.b.X, h2,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc s.b.X, s.b.Xfd, smul_mul_assoc, smul_mul_assoc,
      smul_smul, smul_smul]
    simp only [lamB, ModeWords.lamB, List.map_cons, mul_assoc]
    congr 1; ring

lemma f_vD (s : DSeg M) (c : ℕ) (u : ℝ) (m : κ) : M.f m * vD s c u = -(vD s c u * M.f m) := by
  unfold vD; split_ifs
  · exact s.fD _ _ _
  · simp
lemma vD_fd (s : DSeg M) (c : ℕ) (u : ℝ) (m : κ) : vD s c u * M.fd m = -(M.fd m * vD s c u) := by
  unfold vD; split_ifs
  · exact s.Dfd _ _ _
  · simp

lemma f_dAt (c : ℕ) (m : κ) : ∀ (l : List (DSeg M)) (τ : ℝ),
    M.f m * dAt l τ c = -(dAt l τ c * M.f m)
  | [], _ => by simp [dAt]
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [f_dAt c m r τ, f_vD s c _ m]
lemma dAt_fd (c : ℕ) (m : κ) : ∀ (l : List (DSeg M)) (τ : ℝ),
    dAt l τ c * M.fd m = -(M.fd m * dAt l τ c)
  | [], _ => by simp [dAt]
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [dAt_fd c m r τ, vD_fd s c _ m]

/-- The slice of a vertex. -/
noncomputable def vsite (l : List (DSeg M)) (v : ℝ × ℕ) : Site M where
  E := bareB (late l v.1)
  D := dAt l v.1 v.2
  lam := lamB (late l v.1)
  α := aAt l v.1 v.2
  β := bAt l v.1 v.2
  fE m := f_bareB m _
  Efd m := bareB_fd m _
  fD m := f_dAt _ m _ _
  Dfd m := dAt_fd _ m _ _

/-- The slices of the vertices. -/
noncomputable def vsites : List (ℝ × ℕ) → List (DSeg M) → List (Site M)
  | [], _ => []
  | v :: vs, l => vsite l v :: vsites vs (cut l v.1)

/-- The contour before the first vertex. -/
noncomputable def cutEnd : List (ℝ × ℕ) → List (DSeg M) → List (DSeg M)
  | [], l => l
  | v :: vs, l => cutEnd vs (cut l v.1)

/-- The slices have the modes of the contour with constant generators. -/
lemma vsites_same : ∀ (vs : List (ℝ × ℕ)) (l : List (DSeg M)),
    List.Forall₂ SameModes (ModeWords.vsites vs (l.map b)) (vsites vs l)
  | [], _ => .nil
  | v :: vs, l => by
    refine .cons ⟨?_, rfl, rfl⟩ ?_
    · show ModeWords.lamB (ModeWords.late (l.map b) v.1) = ModeWords.lamB ((late l v.1).map b)
      rw [map_late]
    · rw [← map_cut]; exact vsites_same vs (cut l v.1)

lemma oW_eq : ∀ (vs : List (ℝ × ℕ)) (l : List (DSeg M)),
    oW vs l = mprod ((vsites vs l).map fun s => (s, true)) * bareB (cutEnd vs l)
  | [], l => by simp [oW, vsites, cutEnd]
  | v :: vs, l => by
    rw [oW, oW_eq vs, vsites, List.map_cons, mprod_cons, cutEnd]
    simp only [mval, vsite, mul_assoc]

/-! ## The system alone -/

/-- The driven evolution of the system alone. -/
noncomputable def bareC : List (DSeg M) → R
  | [] => 1
  | s :: r => s.b.X * pC s 0 s.b.t * bareC r

/-- **The driven evolution of the system alone with the couplings `D` inserted at the vertices.** -/
noncomputable def sysW : List (ℝ × ℕ) → List (DSeg M) → R
  | [], l => bareC l
  | v :: vs, l => bareC (late l v.1) * (dAt l v.1 v.2 * sysW vs (cut l v.1))

lemma comm_vD (s : DSeg M) (z : κ → ℂ) (c : ℕ) (u : ℝ) :
    Commute (exp (free M z)) (vD s c u) := by
  unfold vD; split_ifs with h
  · refine (commute_exp ?_).symm
    refine (Commute.sum_left _ _ _ fun m _ => Commute.smul_left ?_ _).symm
    show M.fd m * M.f m * s.D ⟨c, h⟩ _ = s.D ⟨c, h⟩ _ * (M.fd m * M.f m)
    rw [mul_assoc, s.fD, mul_neg, ← mul_assoc, ← mul_assoc, s.Dfd, neg_mul]
  · exact Commute.zero_right _

lemma comm_dAt (z : κ → ℂ) (c : ℕ) : ∀ (l : List (DSeg M)) (τ : ℝ),
    Commute (exp (free M z)) (dAt l τ c)
  | [], _ => by rw [dAt]; exact Commute.zero_right _
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [comm_dAt z c r τ, comm_vD s z c _]

lemma comm_bareC (z : κ → ℂ) : ∀ l : List (DSeg M), Commute (exp (free M z)) (bareC l)
  | [] => Commute.one_right _
  | s :: r => by
    rw [bareC]
    have h1 : Commute (free M z) (pC s 0 s.b.t) :=
      s.e.comm_p (fun u => free_comm_of (s.fL u) (s.Lfd u) z) _ _
    exact ((commute_exp (free_comm_X s.b z).symm).symm.mul_right
      (commute_exp h1.symm).symm).mul_right (comm_bareC z r)

lemma bareB_free : ∀ l : List (DSeg M), ∃ z, bareB l = bareC l * exp (free M z)
  | [] => ⟨0, by simp [bareB, bareC, free]⟩
  | s :: r => by
    obtain ⟨z, hz⟩ := bareB_free r
    refine ⟨(s.b.t : ℂ) • s.b.z + z, ?_⟩
    rw [bareB, bareC, hz, pB_eq, sub_zero, free_smul, ← exp_free_mul]
    have h := (comm_bareC ((s.b.t : ℂ) • s.b.z) r).eq
    calc s.b.X * (pC s 0 s.b.t * exp (free M ((s.b.t : ℂ) • s.b.z))) *
          (bareC r * exp (free M z)) =
        s.b.X * pC s 0 s.b.t * (exp (free M ((s.b.t : ℂ) • s.b.z)) * bareC r) *
          exp (free M z) := by simp only [mul_assoc]
      _ = _ := by rw [h]; simp only [mul_assoc]

lemma closed_eq : ∀ (vs : List (ℝ × ℕ)) (l : List (DSeg M)), ∃ z,
    mprod ((vsites vs l).map fun s => (s, false)) * bareB (cutEnd vs l) =
      sysW vs l * exp (free M z)
  | [], l => by
    obtain ⟨z, hz⟩ := bareB_free l
    exact ⟨z, by simp [vsites, cutEnd, sysW, hz]⟩
  | v :: vs, l => by
    obtain ⟨z, hz⟩ := closed_eq vs (cut l v.1)
    obtain ⟨z', hz'⟩ := bareB_free (late l v.1)
    refine ⟨z' + z, ?_⟩
    have hc : ∀ (vs : List (ℝ × ℕ)) (l : List (DSeg M)),
        Commute (exp (free M z')) (sysW vs l) := by
      intro vs
      induction vs with
      | nil => intro l; exact comm_bareC z' l
      | cons v vs ih => intro l; exact (comm_bareC z' _).mul_right ((comm_dAt z' _ _ _).mul_right
          (ih _))
    rw [vsites, List.map_cons, mprod_cons, cutEnd, sysW, mul_assoc, hz]
    simp only [mval, vsite]
    rw [hz', ← exp_free_mul]
    have h1 := (comm_dAt z' v.2 l v.1).eq
    have h2 := (hc vs (cut l v.1)).eq
    calc bareC (late l v.1) * exp (free M z') * dAt l v.1 v.2 *
          (sysW vs (cut l v.1) * exp (free M z)) =
        bareC (late l v.1) * (exp (free M z') * dAt l v.1 v.2) * sysW vs (cut l v.1) *
          exp (free M z) := by simp only [mul_assoc]
      _ = bareC (late l v.1) * dAt l v.1 v.2 * (exp (free M z') * sysW vs (cut l v.1)) *
          exp (free M z) := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]

/-! ## The expansion -/

lemma ann_bareB (α : κ → ℂ) (l : List (DSeg M)) :
    ann M α * bareB l = bareB l * ann M fun m => α m * lamB l m := by
  simp only [ann, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, f_bareB, mul_smul_comm, smul_smul]

/-- The value of the word of a list of ordered vertices. -/
theorem phi_word (hφ : Continuous M.φ) (l : List (DSeg M)) (vs : List (ℝ × ℕ))
    (h : Ordered (len l) vs) :
    M.φ (oW vs l) = pairings (ker (l.map b)) vs * M.φ (sysW vs l) := by
  have hY : ∀ α Z, M.φ (Z * (ann M α * bareB (cutEnd vs l))) = 0 := by
    intro α Z
    rw [ann_bareB, ← mul_assoc, ann, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [mul_smul_comm, map_smul, M.right, smul_zero]
  have hK : KAll (ker (l.map b)) (vsites vs l) vs :=
    (vsites_top (l.map b) vs (by rwa [len_map])).congr (vsites_same vs l)
  rw [oW_eq, wick (ker (l.map b)) (vsites vs l) vs hK hY]
  obtain ⟨z, hz⟩ := closed_eq vs l
  rw [hz, phi_mul_free hφ]

variable [NormOneClass R]

/-- **The exact expansion of a driven contour.** The vacuum expectation value of the driven
    evolution with modes is `∑_n ∫_{τ₁ > ⋯ > τ_n} ∑_{c₁ ⋯ c_n} pairings(κ)(x₁ ⋯ x_n) φ(D(x₁) ⋯
    D(x_n))`, `x_i = (τ_i, c_i)`, with the driven system alone in the last factor. The kernel `κ` is
    `ker` of the contour with constant generators: it does not depend on the drive. -/
theorem modes_driven (hφ : Continuous M.φ) (l : List (DSeg M)) {N : ℕ} (hN : ∀ s ∈ l, s.b.C ≤ N) :
    HasSum (fun n => oint N n (len l) fun vs => pairings (ker (l.map b)) vs * M.φ (sysW vs l))
      (M.φ (full l)) := by
  let ψ : R →L[ℂ] ℂ := ⟨M.φ, hφ⟩
  have h1 : HasSum (fun n => M.φ (dyson M n l)) (M.φ (full l)) := (hasSum_dyson l).mapL ψ
  have h2 : (fun n => M.φ (dyson M n l)) =
      fun n => oint N n (len l) fun vs => pairings (ker (l.map b)) vs * M.φ (sysW vs l) := by
    funext n
    have h3 := phi_dyson hφ n l hN 1
    simp only [one_mul] at h3
    rw [h3]
    exact oint_congr N n (len_nonneg l) fun vs hvs => phi_word hφ l vs hvs
  rw [h2] at h1
  exact h1

/-! ## Words under a homomorphism -/

section hom
variable {R' : Type*} [NormedRing R'] [NormedAlgebra ℂ R'] [CompleteSpace R']
variable {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {M' : Modes R' κ'}

/-- The operators of `s` are the images of those of `s'`. -/
def ExtOf (ε : R' →ₐ[ℂ] R) (s : DSeg M) (s' : DSeg M') : Prop :=
  s.b.X = ε s'.b.X ∧ s.b.t = s'.b.t ∧ (∀ u v, pC s u v = ε (pC s' u v)) ∧
    ∀ c u, vD s c u = ε (vD s' c u)

variable {ε : R' →ₐ[ℂ] R}

lemma extOf_cut {l : List (DSeg M)} {l' : List (DSeg M')} (h : List.Forall₂ (ExtOf ε) l l') :
    len l = len l' ∧ ∀ τ, List.Forall₂ (ExtOf ε) (cut l τ) (cut l' τ) ∧
      List.Forall₂ (ExtOf ε) (late l τ) (late l' τ) ∧ ∀ c, dAt l τ c = ε (dAt l' τ c) := by
  induction h with
  | nil => exact ⟨rfl, fun τ => ⟨.nil, .nil, fun c => (map_zero ε).symm⟩⟩
  | @cons s s' r r' h hr ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨by rw [len, len, i1, h.2.1], fun τ => ?_⟩
    rw [cut, cut, late, late, i1]
    simp only [dAt, i1]
    split_ifs
    · exact ⟨(i2 τ).1, .cons h (i2 τ).2.1, (i2 τ).2.2⟩
    · refine ⟨.cons ⟨(map_one ε).symm, rfl, h.2.2.1, h.2.2.2⟩ hr,
        .cons ⟨h.1, ?_, fun u v => ?_, fun c u => ?_⟩ .nil, fun c => h.2.2.2 c _⟩
      · show max (s.b.t - _) 0 = max (s'.b.t - _) 0
        rw [h.2.1]
      · have := h.2.2.1 (τ - len r' + u) (τ - len r' + v)
        simp only [pC, ← add_assoc] at this
        exact this
      · have := h.2.2.2 c (τ - len r' + u)
        simp only [vD, ← add_assoc] at this
        exact this

lemma extOf_bare {l : List (DSeg M)} {l' : List (DSeg M')} (h : List.Forall₂ (ExtOf ε) l l') :
    bareC l = ε (bareC l') := by
  induction h with
  | nil => exact (map_one ε).symm
  | cons h _ ih => rw [bareC, bareC, ih, h.1, h.2.1, h.2.2.1, map_mul, map_mul]

lemma extOf_sysW : ∀ (vs : List (ℝ × ℕ)) {l : List (DSeg M)} {l' : List (DSeg M')},
    List.Forall₂ (ExtOf ε) l l' → sysW vs l = ε (sysW vs l')
  | [], _, _, h => extOf_bare h
  | v :: vs, _, _, h => by
    obtain ⟨-, h2⟩ := extOf_cut h
    rw [sysW, sysW, extOf_bare (h2 v.1).2.1, (h2 v.1).2.2, extOf_sysW vs (h2 v.1).1, map_mul,
      map_mul]

end hom

/-! ## Constant segments -/

/-- A segment with constant generators. -/
noncomputable def ofSeg (s : Seg M) : DSeg M where
  b := s
  a := 0
  L := fun _ => s.L
  D := fun c _ => s.D c
  G := max ‖s.L + free M s.z‖ ‖∑ c, s.D c * (ann M (s.α c) + cre M (s.β c))‖
  e := .const s.L
  g := .const (gen s)
  cD := fun _ => continuous_const
  fL := fun _ => s.fL
  Lfd := fun _ => s.Lfd
  fD := fun c _ => s.fD c
  Dfd := fun c _ => s.Dfd c
  bare_le := fun _ => le_max_left _ _
  cpl_le := fun _ => le_max_right _ _

/-- A driven segment whose generator and couplings do not depend on time. -/
def IsConst (s : DSeg M) (s' : Seg M) : Prop :=
  s.b.X = s'.X ∧ s.b.t = s'.t ∧ (∀ u v, pC s u v = exp (((v - u : ℝ) : ℂ) • s'.L)) ∧
    ∀ c u, vD s c u = ModeWords.vD s' c

lemma isConst_ofSeg (s : Seg M) : IsConst (ofSeg s) s := by
  refine ⟨rfl, rfl, fun u v => ?_, fun c u => rfl⟩
  have h := Evo.const_p s.L (0 + u) (0 + v)
  have e : (0 + v - (0 + u) : ℝ) = v - u := by ring
  rw [e] at h
  exact h

lemma isConst_cut {l : List (DSeg M)} {l' : List (Seg M)} (h : List.Forall₂ IsConst l l') :
    len l = ModeWords.len l' ∧ ∀ τ, List.Forall₂ IsConst (cut l τ) (ModeWords.cut l' τ) ∧
      List.Forall₂ IsConst (late l τ) (ModeWords.late l' τ) ∧
        ∀ c, dAt l τ c = ModeWords.dAt l' τ c := by
  induction h with
  | nil => exact ⟨rfl, fun τ => ⟨.nil, .nil, fun c => rfl⟩⟩
  | @cons s s' r r' h hr ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨by rw [len, ModeWords.len, i1, h.2.1], fun τ => ?_⟩
    rw [cut, ModeWords.cut, late, ModeWords.late, i1]
    simp only [dAt, ModeWords.dAt, i1]
    split_ifs
    · exact ⟨(i2 τ).1, .cons h (i2 τ).2.1, (i2 τ).2.2⟩
    · refine ⟨.cons ⟨rfl, rfl, h.2.2.1, h.2.2.2⟩ hr,
        .cons ⟨h.1, ?_, fun u v => ?_, fun c u => ?_⟩ .nil, fun c => h.2.2.2 c _⟩
      · show max (s.b.t - _) 0 = max (s'.t - _) 0
        rw [h.2.1]
      · have := h.2.2.1 (τ - ModeWords.len r' + u) (τ - ModeWords.len r' + v)
        rw [add_sub_add_left_eq_sub] at this
        simp only [pC, ← add_assoc] at this
        exact this
      · have := h.2.2.2 c (τ - ModeWords.len r' + u)
        simp only [vD, ← add_assoc] at this
        exact this

lemma isConst_bare {l : List (DSeg M)} {l' : List (Seg M)} (h : List.Forall₂ IsConst l l') :
    bareC l = ModeWords.bareC l' := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [bareC, ModeWords.bareC, ih, h.1, h.2.1, h.2.2.1, sub_zero]

/-- **For constant generators the driven word is the word of `modes_exact`.** -/
lemma isConst_sysW : ∀ (vs : List (ℝ × ℕ)) {l : List (DSeg M)} {l' : List (Seg M)},
    List.Forall₂ IsConst l l' → sysW vs l = ModeWords.sysW vs l'
  | [], _, _, h => isConst_bare h
  | v :: vs, _, _, h => by
    obtain ⟨-, h2⟩ := isConst_cut h
    rw [sysW, ModeWords.sysW, isConst_bare (h2 v.1).2.1, (h2 v.1).2.2, isConst_sysW vs (h2 v.1).1]

end DSeg

end ImpurityComplexity.ModeWords
