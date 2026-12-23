import ImpurityComplexity.AuxContinuousDyson

/-!
# The exact expansion of a contour with modes in its kernel

A vertex `(τ, c)` is the coupling `c` at the time `τ`. `oint N n T F` is the integral of `F` over
`n` vertices with ordered times `T > τ₁ > ⋯ > τ_n > 0`. `modes_exact`: the vacuum expectation value
of the evolution with modes is `∑_n ∫ pairings(κ)(x₁ ⋯ x_n) ⟨X; D(x₁) ⋯ D(x_n)⟩`, where `⟨X; ⋯⟩` is
the evolution of the system alone with the couplings `D(x_i)` inserted, and `κ` (`ker`) is the
kernel that the modes generate. Nothing is assumed about the amplitudes and frequencies of the
modes.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace MeasureTheory Filter Topology Set

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-! ## Vertices -/

/-- The operator of the coupling `c` of a segment. -/
noncomputable def vD (s : Seg M) (c : ℕ) : R := if h : c < s.C then s.D ⟨c, h⟩ else 0
/-- Its emitted amplitude. -/
noncomputable def vα (s : Seg M) (c : ℕ) : κ → ℂ := if h : c < s.C then s.α ⟨c, h⟩ else 0
/-- Its absorbed amplitude. -/
noncomputable def vβ (s : Seg M) (c : ℕ) : κ → ℂ := if h : c < s.C then s.β ⟨c, h⟩ else 0

/-- The operator of the coupling `c` at the time `τ`. -/
noncomputable def dAt : List (Seg M) → ℝ → ℕ → R
  | [], _, _ => 0
  | s :: r, τ, c => if τ ≤ len r then dAt r τ c else vD s c
/-- Its emitted amplitude. -/
noncomputable def aAt : List (Seg M) → ℝ → ℕ → κ → ℂ
  | [], _, _ => 0
  | s :: r, τ, c => if τ ≤ len r then aAt r τ c else vα s c
/-- Its absorbed amplitude. -/
noncomputable def bAt : List (Seg M) → ℝ → ℕ → κ → ℂ
  | [], _, _ => 0
  | s :: r, τ, c => if τ ≤ len r then bAt r τ c else vβ s c

lemma cpl_sum {N : ℕ} (s : Seg M) (h : s.C ≤ N) :
    cpl s = ∑ c ∈ Finset.range N, vD s c * (ann M (vα s c) + cre M (vβ s c)) := by
  have h1 : cpl s = ∑ c ∈ Finset.range s.C, vD s c * (ann M (vα s c) + cre M (vβ s c)) := by
    rw [cpl, ← Fin.sum_univ_eq_sum_range (fun c => vD s c * (ann M (vα s c) + cre M (vβ s c)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [vD, vα, vβ]
  rw [h1]
  refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun c _ hc => ?_
  have : ¬ c < s.C := by simpa using hc
  simp [vD, this]

lemma cplAt_sum {N : ℕ} : ∀ (l : List (Seg M)) (τ : ℝ), (∀ s ∈ l, s.C ≤ N) →
    cplAt l τ = ∑ c ∈ Finset.range N, dAt l τ c * (ann M (aAt l τ c) + cre M (bAt l τ c))
  | [], τ, _ => by simp [cplAt, dAt]
  | s :: r, τ, h => by
    simp only [cplAt, dAt, aAt, bAt]
    split_ifs
    · exact cplAt_sum r τ fun s hs => h s (List.mem_cons_of_mem _ hs)
    · exact cpl_sum s (h s List.mem_cons_self)

/-- The integral over `n` vertices with ordered times below `T`, summed over the couplings. -/
noncomputable def oint (N : ℕ) : ℕ → ℝ → (List (ℝ × ℕ) → ℂ) → ℂ
  | 0, _, F => F []
  | n + 1, T, F => ∫ τ in (0 : ℝ)..T, ∑ c ∈ Finset.range N, oint N n τ fun vs => F ((τ, c) :: vs)

/-- Vertices with ordered times in `(0, T]`. -/
def Ordered : ℝ → List (ℝ × ℕ) → Prop
  | _, [] => True
  | T, v :: vs => 0 < v.1 ∧ v.1 ≤ T ∧ Ordered v.1 vs

/-- The integral depends only on ordered vertices. -/
lemma oint_congr (N : ℕ) : ∀ (n : ℕ) {T : ℝ}, 0 ≤ T → ∀ {F G : List (ℝ × ℕ) → ℂ},
    (∀ vs, Ordered T vs → F vs = G vs) → oint N n T F = oint N n T G
  | 0, _, _, _, _, h => h [] trivial
  | n + 1, T, hT, F, G, h => by
    rw [oint, oint]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le hT] at hτ
    exact Finset.sum_congr rfl fun c _ => oint_congr N n hτ.1.le fun vs hvs =>
      h _ ⟨hτ.1, hτ.2, hvs⟩

/-! ## The value of a term as an integral -/

/-- The product of the evolution between the vertices and the couplings at the vertices. -/
noncomputable def oW : List (ℝ × ℕ) → List (Seg M) → R
  | [], l => bareB l
  | v :: vs, l => bareB (late l v.1) * (dAt l v.1 v.2 *
      (ann M (aAt l v.1 v.2) + cre M (bAt l v.1 v.2)) * oW vs (cut l v.1))

lemma C_cut {N : ℕ} : ∀ (l : List (Seg M)) (τ : ℝ), (∀ s ∈ l, s.C ≤ N) → ∀ s ∈ cut l τ, s.C ≤ N
  | [], τ, _, s, hs => by simp [cut] at hs
  | s' :: r, τ, h, s, hs => by
    rw [cut] at hs
    split_ifs at hs
    · exact C_cut r τ (fun s hs => h s (List.mem_cons_of_mem _ hs)) s hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact h s' List.mem_cons_self
      · exact h s (List.mem_cons_of_mem _ hs)

lemma phi_dyson (hφ : Continuous M.φ) {N : ℕ} : ∀ (n : ℕ) (l : List (Seg M)),
    (∀ s ∈ l, s.C ≤ N) → ∀ Z : R,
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

/-- What an annihilator picks up on the way through a contour. -/
noncomputable def lamB : List (Seg M) → κ → ℂ
  | [] => 1
  | s :: r => fun m => s.σ * Complex.exp (s.t * s.z m) * lamB r m

lemma f_bareB (m : κ) : ∀ l : List (Seg M), M.f m * bareB l = lamB l m • (bareB l * M.f m)
  | [] => by simp [bareB, lamB]
  | s :: r => by
    have h1 : M.f m * (s.X * prop s s.t * bareB r) = (M.f m * s.X) * prop s s.t * bareB r := by
      simp only [mul_assoc]
    rw [bareB, h1, s.fX, smul_mul_assoc, smul_mul_assoc, mul_assoc s.X, f_prop, mul_smul_comm,
      smul_mul_assoc, smul_smul, mul_assoc, mul_assoc (prop s s.t), f_bareB m r, mul_smul_comm,
      mul_smul_comm, smul_smul]
    simp only [lamB, mul_assoc]

lemma bareB_fd (m : κ) : ∀ l : List (Seg M), bareB l * M.fd m = lamB l m • (M.fd m * bareB l)
  | [] => by simp [bareB, lamB]
  | s :: r => by
    rw [bareB, mul_assoc, bareB_fd m r, mul_smul_comm, ← mul_assoc, mul_assoc s.X, prop_fd,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc s.X, s.Xfd, smul_mul_assoc, smul_mul_assoc,
      smul_smul, smul_smul]
    simp only [lamB, mul_assoc]
    congr 1; ring

lemma f_vD (s : Seg M) (c : ℕ) (m : κ) : M.f m * vD s c = -(vD s c * M.f m) := by
  unfold vD; split_ifs
  · exact s.fD _ _
  · simp
lemma vD_fd (s : Seg M) (c : ℕ) (m : κ) : vD s c * M.fd m = -(M.fd m * vD s c) := by
  unfold vD; split_ifs
  · exact s.Dfd _ _
  · simp

lemma f_dAt (c : ℕ) (m : κ) : ∀ (l : List (Seg M)) (τ : ℝ),
    M.f m * dAt l τ c = -(dAt l τ c * M.f m)
  | [], _ => by simp [dAt]
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [f_dAt c m r τ, f_vD s c m]
lemma dAt_fd (c : ℕ) (m : κ) : ∀ (l : List (Seg M)) (τ : ℝ),
    dAt l τ c * M.fd m = -(M.fd m * dAt l τ c)
  | [], _ => by simp [dAt]
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [dAt_fd c m r τ, vD_fd s c m]

/-- The slice of a vertex. -/
noncomputable def vsite (l : List (Seg M)) (v : ℝ × ℕ) : Site M where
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
noncomputable def vsites : List (ℝ × ℕ) → List (Seg M) → List (Site M)
  | [], _ => []
  | v :: vs, l => vsite l v :: vsites vs (cut l v.1)

/-- The contour before the first vertex. -/
noncomputable def cutEnd : List (ℝ × ℕ) → List (Seg M) → List (Seg M)
  | [], l => l
  | v :: vs, l => cutEnd vs (cut l v.1)

lemma oW_eq : ∀ (vs : List (ℝ × ℕ)) (l : List (Seg M)),
    oW vs l = mprod ((vsites vs l).map fun s => (s, true)) * bareB (cutEnd vs l)
  | [], l => by simp [oW, vsites, cutEnd]
  | v :: vs, l => by
    rw [oW, oW_eq vs, vsites, List.map_cons, mprod_cons, cutEnd]
    simp only [mval, vsite, mul_assoc]

/-! ## The system alone -/

/-- The evolution of the system alone with the couplings `D` inserted at the vertices. -/
noncomputable def sysW : List (ℝ × ℕ) → List (Seg M) → R
  | [], l => bareC l
  | v :: vs, l => bareC (late l v.1) * (dAt l v.1 v.2 * sysW vs (cut l v.1))

lemma comm_vD (s : Seg M) (z : κ → ℂ) (c : ℕ) : Commute (exp (free M z)) (vD s c) := by
  unfold vD; split_ifs
  · exact (commute_exp (free_comm_D s z _).symm).symm
  · exact Commute.zero_right _

lemma comm_dAt (z : κ → ℂ) (c : ℕ) : ∀ (l : List (Seg M)) (τ : ℝ),
    Commute (exp (free M z)) (dAt l τ c)
  | [], _ => by rw [dAt]; exact Commute.zero_right _
  | s :: r, τ => by rw [dAt]; split_ifs; exacts [comm_dAt z c r τ, comm_vD s z c]

lemma comm_bareC (z : κ → ℂ) : ∀ l : List (Seg M), Commute (exp (free M z)) (bareC l)
  | [] => Commute.one_right _
  | s :: r => by
    rw [bareC]
    exact (((commute_exp (free_comm_X s z).symm).symm).mul_right
      (commute_exp ((commute_exp ((free_comm_L s z).smul_right _).symm).symm))).mul_right
        (comm_bareC z r)

lemma bareB_free : ∀ l : List (Seg M), ∃ z, bareB l = bareC l * exp (free M z)
  | [] => ⟨0, by simp [bareB, bareC, free]⟩
  | s :: r => by
    obtain ⟨z, hz⟩ := bareB_free r
    refine ⟨(s.t : ℂ) • s.z + z, ?_⟩
    rw [bareB, bareC, hz, prop_eq, ← exp_free_mul]
    have h := (comm_bareC ((s.t : ℂ) • s.z) r).eq
    calc s.X * (exp ((s.t : ℂ) • s.L) * exp (free M ((s.t : ℂ) • s.z))) *
          (bareC r * exp (free M z)) =
        s.X * exp ((s.t : ℂ) • s.L) * (exp (free M ((s.t : ℂ) • s.z)) * bareC r) *
          exp (free M z) := by simp only [mul_assoc]
      _ = _ := by rw [h]; simp only [mul_assoc]

lemma closed_eq : ∀ (vs : List (ℝ × ℕ)) (l : List (Seg M)), ∃ z,
    mprod ((vsites vs l).map fun s => (s, false)) * bareB (cutEnd vs l) =
      sysW vs l * exp (free M z)
  | [], l => by
    obtain ⟨z, hz⟩ := bareB_free l
    exact ⟨z, by simp [vsites, cutEnd, sysW, hz]⟩
  | v :: vs, l => by
    obtain ⟨z, hz⟩ := closed_eq vs (cut l v.1)
    obtain ⟨z', hz'⟩ := bareB_free (late l v.1)
    refine ⟨z' + z, ?_⟩
    have hc : ∀ (vs : List (ℝ × ℕ)) (l : List (Seg M)), Commute (exp (free M z')) (sysW vs l) := by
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

/-! ## The kernel -/

/-- **The kernel that the modes generate**: the amplitude emitted at the later vertex `x`, evolved
    to the time of the earlier vertex `y`, contracted with the amplitude absorbed there. -/
noncomputable def ker (l : List (Seg M)) (x y : ℝ × ℕ) : ℂ :=
  -pair (fun m => aAt l x.1 x.2 m * lamB (late (cut l x.1) y.1) m) (bAt l y.1 y.2)

lemma cut_cut : ∀ (l : List (Seg M)) {τ τ' : ℝ}, τ' ≤ τ → cut (cut l τ) τ' = cut l τ'
  | [], _, _, _ => by simp [cut]
  | s :: r, τ, τ', h => by
    by_cases h1 : τ ≤ len r
    · have h2 : τ' ≤ len r := h.trans h1
      simp only [cut, h1, h2, ite_true]
      exact cut_cut r h
    · by_cases h2 : τ' ≤ len r
      · simp only [cut, h1, h2, ite_true, ite_false]
      · simp only [cut, h1, h2, ite_false]; rfl

lemma bAt_cut (c : ℕ) : ∀ (l : List (Seg M)) {τ τ' : ℝ}, τ' ≤ τ → bAt (cut l τ) τ' c = bAt l τ' c
  | [], _, _, _ => by simp [cut]
  | s :: r, τ, τ', h => by
    by_cases h1 : τ ≤ len r
    · have h2 : τ' ≤ len r := h.trans h1
      simp only [cut, bAt, h1, h2, ite_true]
      exact bAt_cut c r h
    · by_cases h2 : τ' ≤ len r
      · simp only [cut, bAt, h1, h2, ite_true, ite_false]
      · simp only [cut, bAt, h1, h2, ite_false]; rfl

lemma aAt_cut (c : ℕ) : ∀ (l : List (Seg M)) {τ τ' : ℝ}, τ' ≤ τ → aAt (cut l τ) τ' c = aAt l τ' c
  | [], _, _, _ => by simp [cut]
  | s :: r, τ, τ', h => by
    by_cases h1 : τ ≤ len r
    · have h2 : τ' ≤ len r := h.trans h1
      simp only [cut, aAt, h1, h2, ite_true]
      exact aAt_cut c r h
    · by_cases h2 : τ' ≤ len r
      · simp only [cut, aAt, h1, h2, ite_true, ite_false]
      · simp only [cut, aAt, h1, h2, ite_false]; rfl

/-- The way through a contour in two parts. -/
lemma lamB_late : ∀ (l : List (Seg M)) {τ τ' : ℝ}, τ' ≤ τ → τ ≤ len l → ∀ m,
    lamB (late l τ) m * lamB (late (cut l τ) τ') m = lamB (late l τ') m
  | [], _, _, _, _, m => by simp [late, cut, lamB]
  | s :: r, τ, τ', h, hl, m => by
    by_cases h1 : τ ≤ len r
    · have h2 : τ' ≤ len r := h.trans h1
      simp only [late, cut, h1, h2, ite_true, lamB]
      rw [← lamB_late r h h1 m]; ring
    · have h3 : 0 ≤ τ - len r := by linarith
      have h4 : 0 ≤ s.t - (τ - len r) := by rw [len] at hl; linarith
      by_cases h2 : τ' ≤ len r
      · simp only [late, cut, h1, h2, ite_true, ite_false, lamB]
        show s.σ * Complex.exp ((max (s.t - (τ - len r)) 0 : ℝ) * s.z m) * 1 *
          (1 * Complex.exp ((max (τ - len r) 0 : ℝ) * s.z m) * lamB (late r τ') m) = _
        rw [max_eq_left h3, max_eq_left h4]
        have : Complex.exp (s.t * s.z m) = Complex.exp (((s.t - (τ - len r) : ℝ) : ℂ) * s.z m) *
            Complex.exp (((τ - len r : ℝ) : ℂ) * s.z m) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      · have h5 : 0 ≤ s.t - (τ' - len r) := by linarith
        have h6 : 0 ≤ τ - len r - (τ' - len r) := by linarith
        simp only [late, cut, h1, h2, ite_false, lamB]
        show s.σ * Complex.exp ((max (s.t - (τ - len r)) 0 : ℝ) * s.z m) * 1 *
          (1 * Complex.exp ((max (max (τ - len r) 0 - (τ' - len r)) 0 : ℝ) * s.z m) * 1) =
            s.σ * Complex.exp ((max (s.t - (τ' - len r)) 0 : ℝ) * s.z m) * 1
        rw [max_eq_left h3, max_eq_left h4, max_eq_left h5, max_eq_left h6]
        have : Complex.exp (((s.t - (τ' - len r) : ℝ) : ℂ) * s.z m) =
            Complex.exp (((s.t - (τ - len r) : ℝ) : ℂ) * s.z m) *
              Complex.exp (((τ - len r - (τ' - len r) : ℝ) : ℂ) * s.z m) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring

lemma lamB_self (m : κ) : ∀ (l : List (Seg M)) (τ : ℝ), lamB (late (cut l τ) τ) m = 1
  | [], _ => by simp [cut, late, lamB]
  | s :: r, τ => by
    by_cases h1 : τ ≤ len r
    · simp only [cut, h1, ite_true]; exact lamB_self m r τ
    · have h3 : 0 ≤ τ - len r := by linarith
      simp only [cut, late, h1, ite_false, lamB]
      show 1 * Complex.exp ((max (max (τ - len r) 0 - (τ - len r)) 0 : ℝ) * s.z m) * 1 = 1
      rw [max_eq_left h3]; simp

/-- The contractions of one vertex with all earlier ones. -/
lemma krow (l : List (Seg M)) (x : ℝ × ℕ) (hx : x.1 ≤ len l) : ∀ (vs : List (ℝ × ℕ)) (σ : ℝ),
    0 ≤ σ → σ ≤ x.1 → Ordered σ vs →
      KRow (ker l) (fun m => aAt l x.1 x.2 m * lamB (late (cut l x.1) σ) m) x
        (vsites vs (cut l σ)) vs
  | [], _, _, _, _ => trivial
  | v :: vs, σ, h0, hσ, ⟨h1, h2, h3⟩ => by
    have hv : v.1 ≤ x.1 := h2.trans hσ
    have hlen : len (cut l x.1) = x.1 := len_cut l (h0.trans hσ) hx
    have key : thr (vsite (cut l σ) v) (fun m => aAt l x.1 x.2 m * lamB (late (cut l x.1) σ) m) =
        fun m => aAt l x.1 x.2 m * lamB (late (cut l x.1) v.1) m := by
      funext m
      show aAt l x.1 x.2 m * lamB (late (cut l x.1) σ) m * lamB (late (cut l σ) v.1) m = _
      have h4 := lamB_late (cut l x.1) h2 (hσ.trans hlen.symm.le) m
      rw [cut_cut l hσ] at h4
      rw [mul_assoc, h4]
    refine ⟨?_, ?_⟩
    · rw [key]
      show -pair _ (bAt (cut l σ) v.1 v.2) = _
      rw [bAt_cut _ l h2]; rfl
    · rw [key, cut_cut l h2]
      exact krow l x hx vs v.1 h1.le hv h3

lemma kall (l : List (Seg M)) : ∀ (vs : List (ℝ × ℕ)) (σ : ℝ), 0 ≤ σ → σ ≤ len l → Ordered σ vs →
    KAll (ker l) (vsites vs (cut l σ)) vs
  | [], _, _, _, _ => trivial
  | v :: vs, σ, h0, hσ, ⟨h1, h2, h3⟩ => by
    have hv : v.1 ≤ len l := h2.trans hσ
    have hlen : len (cut l v.1) = v.1 := len_cut l h1.le hv
    refine ⟨?_, ?_⟩
    · have e : (vsite (cut l σ) v).α =
          fun m => aAt l v.1 v.2 m * lamB (late (cut l v.1) v.1) m := by
        funext m
        show aAt (cut l σ) v.1 v.2 m = _
        rw [aAt_cut _ l h2]
        rw [lamB_self, mul_one]
      rw [e, cut_cut l h2]
      exact krow l v hv vs v.1 h1.le le_rfl h3
    · rw [cut_cut l h2]
      exact kall l vs v.1 h1.le hv h3

/-! ## The expansion -/

lemma vsites_top (l : List (Seg M)) (vs : List (ℝ × ℕ)) (h : Ordered (len l) vs) :
    KAll (ker l) (vsites vs l) vs := by
  cases vs with
  | nil => trivial
  | cons v vs =>
    obtain ⟨h1, h2, h3⟩ := h
    have e : (vsite l v).α = fun m => aAt l v.1 v.2 m * lamB (late (cut l v.1) v.1) m := by
      funext m; rw [lamB_self, mul_one]; rfl
    refine ⟨?_, kall l vs v.1 h1.le h2 h3⟩
    rw [e]
    exact krow l v h2 vs v.1 h1.le le_rfl h3

lemma ann_bareB (α : κ → ℂ) (l : List (Seg M)) :
    ann M α * bareB l = bareB l * ann M fun m => α m * lamB l m := by
  simp only [ann, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, f_bareB, mul_smul_comm, smul_smul]

/-- The value of the word of a list of ordered vertices. -/
theorem phi_word (hφ : Continuous M.φ) (l : List (Seg M)) (vs : List (ℝ × ℕ))
    (h : Ordered (len l) vs) : M.φ (oW vs l) = pairings (ker l) vs * M.φ (sysW vs l) := by
  have hY : ∀ α Z, M.φ (Z * (ann M α * bareB (cutEnd vs l))) = 0 := by
    intro α Z
    rw [ann_bareB, ← mul_assoc, ann, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [mul_smul_comm, map_smul, M.right, smul_zero]
  rw [oW_eq, wick (ker l) (vsites vs l) vs (vsites_top l vs h) hY]
  obtain ⟨z, hz⟩ := closed_eq vs l
  rw [hz, phi_mul_free hφ]

variable [NormOneClass R]

/-- **The exact expansion.** For every contour `l` with modes, of arbitrary complex amplitudes and
    frequencies, the vacuum expectation value of the evolution is `∑_n ∫_{τ₁ > ⋯ > τ_n} ∑_{c₁ ⋯ c_n}
    pairings(ker l)(x₁ ⋯ x_n) φ(D(x₁) ⋯ D(x_n))`, `x_i = (τ_i, c_i)`, with the system alone in the
    last factor. The modes enter only through the kernel `ker l`. -/
theorem modes_exact (hφ : Continuous M.φ) (l : List (Seg M)) {N : ℕ} (hN : ∀ s ∈ l, s.C ≤ N) :
    HasSum (fun n => oint N n (len l) fun vs => pairings (ker l) vs * M.φ (sysW vs l))
      (M.φ (full l)) := by
  let ψ : R →L[ℂ] ℂ := ⟨M.φ, hφ⟩
  have h1 : HasSum (fun n => M.φ (dyson M n l)) (M.φ (full l)) := (hasSum_dyson l).mapL ψ
  have h2 : (fun n => M.φ (dyson M n l)) =
      fun n => oint N n (len l) fun vs => pairings (ker l) vs * M.φ (sysW vs l) := by
    funext n
    have h3 := phi_dyson hφ n l hN 1
    simp only [one_mul] at h3
    rw [h3]
    exact oint_congr N n (len_nonneg l) fun vs hvs => phi_word hφ l vs hvs
  rw [h2] at h1
  exact h1

end ImpurityComplexity.ModeWords
