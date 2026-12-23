import ImpurityComplexity.DMFTModesBound
import ImpurityComplexity.DMFTRuntimeStep

/-!
# One step of the DMFT iteration for the kernel of given modes

`solve_step_NJ`: from the nodes `z` and scalar weights `w` of auxiliary modes alone, one program
computes the impurity Green's function at all pairs of points of the contour. The kernel of the
modes only has to be small in `L¹(C × C)`, `m NJ ≤ 1/4`. For every discrete bath with `m NJ(f) ≤
1/4`, `f` the difference of the kernels, the output is within `δ/4 + 4 m NJ(f)` of the Green's
function at the hybridization function of the bath.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Hyb Arith
open scoped Kronecker Matrix.Norms.L2Operator

universe u

variable {m : ℕ}

/-- The weights `|v_p|²` of a discrete bath. -/
noncomputable def sqW {k : ℕ} (v : Fin k → ℂ) : Fin k → ℂ := fun p => ((‖v p‖ ^ 2 : ℝ) : ℂ)
/-- The energies of a discrete bath. -/
noncomputable def reE {k : ℕ} (e : Fin k → ℝ) : Fin k → ℂ := fun p => (e p : ℂ)

lemma K_chD (h : IOp m) {k : ℕ} (e : Fin k → ℝ) (v : Fin k → ℂ) (β : ℝ) (α α' : Fin m)
    (s u : ℝ) : (physFam (chD h e v)).K β α α' s u =
      if α = α' then modeJ (reE e) (sqW v) β s u else 0 := by
  have e1 := (finProdFinEquiv (m := m) (n := k)).symm.sum_comp fun q : Fin m × Fin k =>
    (if q.1 = α then v q.2 else 0) * (starRingEnd ℂ) (if q.1 = α' then v q.2 else 0) *
      (Sectorial.gu β u (e q.2) * Complex.exp (-Complex.I * e q.2 * s))
  refine e1.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single α (fun γ _ hγ => by simp [hγ]) (by simp)]
  split_ifs with h1
  · subst h1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_true, sqW, reE]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp

lemma K_node {M : ℕ} (z w : Fin M → ℂ) (β : ℝ) (α α' : Fin m) (s u : ℝ) :
    (nodeFam z fun k => w k • (1 : Matrix (Fin m) (Fin m) ℂ)).K β α α' s u =
      if α = α' then modeJ z w β s u else 0 := by
  rw [nodeFam_K, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs
  · exact Finset.sum_congr rfl fun k _ => by ring
  · simp

lemma continuous_modeJ {M : ℕ} (z w : Fin M → ℂ) (β : ℝ) :
    Continuous fun p : ℝ × ℝ => modeJ z w β p.1 p.2 := by
  unfold modeJ Sectorial.gu
  fun_prop

lemma diffK_modes (h : IOp m) {k M : ℕ} (e : Fin k → ℝ) (v : Fin k → ℂ) (z w : Fin M → ℂ)
    (β : ℝ) : DiffK (chD h e v) (nodeFam z fun k => w k • 1) β
      fun s u => modeJ z w β s u - modeJ (reE e) (sqW v) β s u := fun α α' s u => by
  rw [K_chD, K_node]; split_ifs <;> simp

/-- **One step for given modes, against discrete baths.** There is a universal constant `K` such
    that the following holds for all `m`, `M`, `T > 0`, `β ≥ 0`, `L ≥ max(1, 2T + β)`, `δ < 1/2`,
    and all families `Ω` of instances: impurity Hamiltonians `h` with `‖h‖ ≤ B`, and `M` nodes `z`
    and scalar weights `w` with values and Fermi factors at most `Q`, whose kernel satisfies `m NJ
    ≤ 1/4`. For each arrangement of two points one program computes from `stepInputs`, for all
    instances and all pairs of points, a number `out`, in at most `2^m 4^(m (M + 1)) X^K` steps,
    and every run rounded to `2^{-b}`, `b ≤ X^K`, stays within `δ/4` of it, `X = 4 (m + 1) L (1 +
    B) Q/δ`. For every discrete bath whose kernel differs from that of the modes by `f` with `m
    NJ(f) ≤ 1/4`, `out` is within `δ/4 + 4 m NJ(f)` of the Green's function at the hybridization
    function of this bath. -/
theorem solve_step_NJ : ∃ K : ℕ, ∀ (m M : ℕ) (T β L δ Q B : ℝ) (hT : 0 < T) (hβ : 0 ≤ β), 1 ≤ L →
    2 * T + β ≤ L → 0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → ∀ (Ω : Type u)
      (h : Ω → IOp m) (hh : ∀ ω, (h ω).IsHermitian) (H : ∀ ω, pp m * h ω = h ω * pp m)
      (α₀ : Fin m) (z w : Ω → Fin M → ℂ), (∀ ω, ‖h ω‖ ≤ B) →
      NodeData₀ 0 T L Q (fun _ : Ω => β) z (fun ω k => w ω k • (1 : Matrix (Fin m) (Fin m) ℂ)) →
      (∀ ω, m * NJ T β (modeJ (z ω) (w ω) β) ≤ 1 / 4) → ∀ (a : Arr) (sw : Bool),
      ∃ (out : Ω × Pts T β a → ℂ) (n b : ℕ),
        LevelBits (stepInputs h H α₀ sw T β a z fun ω k => w ω k • 1) {out} n b (δ / 4) ∧
        (∀ x ∈ stepInputs h H α₀ sw T β a z (fun ω k => w ω k • 1), ∀ y, ‖x y‖ ≤ 2 ^ b) ∧
        (n : ℝ) ≤ 2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        (b : ℝ) ≤ (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        ∀ (y : Ω × Pts T β a) (k : ℕ) (e : Fin k → ℝ) (v : Fin k → ℂ),
          m * NJ T β (fun s u =>
            modeJ (z y.1) (w y.1) β s u - modeJ (reE e) (sqW v) β s u) ≤ 1 / 4 →
          ∀ Δ : L1C (kel hT hβ),
          ker (kel hT hβ) Δ =ᵐ[cm2 (kel hT hβ)] Hyb.bathK (kel hT hβ) e v →
          ∀ q : CT (kel hT hβ) × CT (kel hT hβ), IsPt sw y.2.1 (q.1.1, q.2.1) →
            ‖out y - (eqG hT hβ (h y.1) (hh y.1) (H y.1) α₀ Δ).1 q‖ ≤ δ / 4 + 4 * (m *
              NJ T β fun s u => modeJ (z y.1) (w y.1) β s u - modeJ (reE e) (sqW v) β s u) := by
  obtain ⟨K, hK⟩ := leg_core.{u}
  refine ⟨K, fun m M T β L δ Q B hT hβ hL hTL hδ hδ2 hQ hM hB Ω h hh H α₀ z w hhB A hs a sw => ?_⟩
  set W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ := fun ω k => w ω k • 1 with hW
  set S₀ := stepInputs h H α₀ sw T β a z W with hS₀
  have A' : NodeData₀ 0 T L Q (fun _ : Ω × Pts T β a => β) (fun x => z x.1) fun x => W x.1 :=
    ⟨fun x => A.β_nonneg x.1, fun x => A.len x.1, fun x => A.node_le x.1, fun x => A.weight_le x.1,
      fun x => A.fermi_le x.1, fun x => A.no_pole x.1⟩
  have hT0 := hT.le
  have hsF := famF_sum (a := a) h H α₀ sw (β := β) hT0
  have hsI := famI_sum (Ω := Ω) (T := T) (a := a) α₀ sw hβ
  have hFf := famF_form h H α₀ sw T β a
  have hIf := famI_form (Ω := Ω) α₀ sw T β a
  obtain ⟨hlen, hne⟩ := fam_length h H α₀ sw T β a
  have hQ0 : 0 ≤ Q * (1 + Q) := by nlinarith
  have tF : ∀ s ∈ famF h H α₀ sw T β a, ∀ x, (s x).t ≤ T := fun s hs x =>
    (List.single_le_sum (fun y hy => by
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp hy; exact (s' x).t_nonneg) _
      (List.mem_map.mpr ⟨s, hs, rfl⟩)).trans (hsF x)
  have tI : ∀ i ∈ famI α₀ sw Ω T β a, ∀ x, (i x).t ≤ β := fun i hi x =>
    (List.single_le_sum (fun y hy => by
      obtain ⟨s', _, rfl⟩ := List.mem_map.mp hy; exact (s' x).t_nonneg) _
      (List.mem_map.mpr ⟨i, hi, rfl⟩)).trans (hsI x).le
  have hin : ∀ x ∈ S₀, ∀ y, ‖x y‖ ≤ Q * (1 + Q) + B + L + 3 := by
    rintro x (hx | ⟨c, _, hc1, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) y
    · exact modeInputs_le_of_nonneg (ℓ := 0) A' hT0 hB hL hQ
        ⟨by simp, fun x => ⟨H x.1, hh x.1, hhB x.1⟩, by simp, fun _ => by simpa using hT0⟩ 0 x hx y
    · linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg (s y).t_nonneg]
      linarith [tF s hs y]
    · rw [Complex.norm_real, Real.norm_of_nonneg (i y).t_nonneg]
      linarith [tI i hi y]
  have hcon : ∀ {A₁ : IOp m}, GMat A₁ → ‖A₁‖ ≤ 1 →
      mEnt (fun _ : Ω × Pts T β a => A₁) ⊆ S₀ := by
    rintro A₁ g1 n1 _ ⟨p, rfl⟩
    exact .inr (.inl ⟨A₁ p.1 p.2, g1 _ _, (norm_apply_le_l2_opNorm A₁ _ _).trans n1, rfl⟩)
  have hl : ∀ s ∈ famF h H α₀ sw T β a, stepIn s ⊆ S₀ ∧ SameKind s := by
    intro s hs
    have ht : (fun x => ((s x).t : ℂ)) ∈ S₀ := .inr (.inr (.inl ⟨s, hs, rfl⟩))
    obtain ⟨τ, A₁, hA, l, g1, n1, rfl⟩ := hFf s hs
    refine ⟨?_, l, true, 0, fun x => ⟨rfl, rfl, rfl⟩⟩
    rintro f (hf | hf | hf | ⟨α, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hf]; exact ht
    · exact .inl (.inr (.inr (.inr (.inr (.inl hf)))))
    · exact hcon g1 n1 hf
    · exact .inr (.inl ⟨1, gauss.one_mem, by simp, rfl⟩)
  have hI : ∀ i ∈ famI α₀ sw Ω T β a, legIn i ⊆ S₀ ∧ ∃ o, ∀ x, (i x).o = o := by
    intro i hi
    have ht : (fun x => ((i x).t : ℂ)) ∈ S₀ := .inr (.inr (.inr ⟨i, hi, rfl⟩))
    obtain ⟨τ, A₁, o, hA, g1, n1, rfl⟩ := hIf i hi
    refine ⟨?_, o, fun _ => rfl⟩
    rintro f (hf | hf)
    · rw [Set.mem_singleton_iff.mp hf]; exact ht
    · exact hcon g1 n1 hf
  have nF : ∀ x, ∀ s ∈ famF h H α₀ sw T β a, (s x).h.IsHermitian ∧ ‖(s x).h‖ ≤ B ∧
      ‖(s x).A‖ ≤ 1 := by
    intro x s hs
    obtain ⟨τ, A₁, hA, l, g1, n1, rfl⟩ := hFf s hs
    exact ⟨hh x.1, hhB x.1, n1⟩
  have nI : ∀ x, ∀ i ∈ famI α₀ sw Ω T β a, ‖(i x).A‖ ≤ 1 := by
    intro x i hi
    obtain ⟨τ, A₁, o, hA, g1, n1, rfl⟩ := hIf i hi
    exact n1
  -- the distance from a discrete bath
  have hfold := fun (x : Ω × Pts T β a) (k : ℕ) (e : Fin k → ℝ) (v : Fin k → ℂ)
      (hs : m * NJ T β (fun s u => modeJ (z x.1) (w x.1) β s u - modeJ (reE e) (sqW v) β s u) ≤
        1 / 4) => folds_L1 (chD (h x.1) e v)
    (nodeFam (z x.1) (W x.1)) (H x.1) (hh x.1) hβ
    ((famI α₀ sw Ω T β a).map fun i => i x) (by rw [List.map_map]; exact hsI x)
    (by intro i hi; obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi; exact nI x i' hi')
    ((famF h H α₀ sw T β a).map fun s => s x)
    (by
      intro s hs; obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(nF x s' hs').1, (nF x s' hs').2.2⟩)
    (by rw [List.map_map]; exact hsF x) (diffK_modes (h x.1) e v (z x.1) (w x.1) β)
    ((continuous_modeJ _ _ β).sub (continuous_modeJ _ _ β)) hs
  have hzero : ∀ x : Ω × Pts T β a, m * NJ T β (fun s u => modeJ (z x.1) (w x.1) β s u -
      modeJ (reE (Fin.elim0 : Fin 0 → ℝ)) (sqW Fin.elim0) β s u) ≤ 1 / 4 := fun x => by
    have : (fun s u => modeJ (z x.1) (w x.1) β s u -
        modeJ (reE (Fin.elim0 : Fin 0 → ℝ)) (sqW Fin.elim0) β s u) =
          modeJ (z x.1) (w x.1) β := by
      funext s u; simp [modeJ]
    rw [this]; exact hs x.1
  obtain ⟨out, n, b, r1, r2, r3, r4, r5⟩ := hK m 0 M 1 T L (δ / 2) Q B hT0 hL (by linarith)
    (by linarith) hQ hM hB (Ω × Pts T β a) (fun _ => β) (fun x => z x.1) (fun x => W x.1)
    (fun x => h x.1) (famF h H α₀ sw T β a) (famI α₀ sw Ω T β a) S₀ A' (fun x => hhB x.1)
    (fun _ hx => .inl hx) hin hl hI hne hlen (fun x s hs => (nF x s hs).2) nI hsF hsI
    fun x => (hfold x 0 _ _ (hzero x)).1
  have eX : (((1 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * (m + 1) * L * (1 + B) * Q / (δ / 2) =
      4 * (m + 1) * L * (1 + B) * Q / δ := by push_cast; field_simp; ring
  rw [eX] at r3 r4
  refine ⟨out, n, b, ?_, r2, ?_, r4, fun y k e v hk Δ hΔ q hq => ?_⟩
  · have : δ / 4 = δ / 2 / 2 := by ring
    rw [this]; exact r1
  · simpa using r3
  · have f1 := r5 y
    have f2 := (hfold y k e v hk).2
    rw [famF_map, famI_map, legs_value _ _ _ _ _ _ _ hβ a y.2.2,
      green_of_pt _ _ α₀ sw hq (Arr.Ok.le y.2.2)] at f2
    rw [famF_map, famI_map] at f1
    rw [eqG_discrete hT hβ (h y.1) (hh y.1) (H y.1) α₀ e v hΔ q]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add f1 f2).trans ?_)
    linarith

end ImpurityComplexity.Folds
