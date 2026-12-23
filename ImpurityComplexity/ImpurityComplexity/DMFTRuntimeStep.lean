import ImpurityComplexity.DMFTRuntimeSolve

/-!
# Cost and accuracy of one step of the DMFT iteration

`solve_step`: from an `ε`-quadrature with `M` nodes for a discrete bath with any number of levels,
one program computes `G[Δ]` at all pairs of points of the contour, the imaginary leg included, in
`2^m 4^(m (M + 1)) X^K` steps with `X^K` bits, `X = 4 (m + 1) L (1 + B) Q/δ`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace DiscreteModel Exchange Hyb Arith
open scoped Kronecker Matrix.Norms.L2Operator

universe u

variable {m : ℕ}

section generic
variable {n : Type*} [Fintype n] [DecidableEq n] (G d : Matrix n n ℂ) (β : ℝ) (zz : ℝ → ℂ)

lemma cg_fwd {s s' : ℝ} (h : s' ≤ s) : thermalAvg G β (heis G (zz s) d * heis G (zz s') dᴴ) =
    contourGreen G β d zz s s' := by rw [contourGreen, ite_eq_left h]

lemma cg_bwd {s s' : ℝ} (h : s < s') :
    thermalAvg G β (heis G (zz s') (-dᴴ) * heis G (zz s) d) = contourGreen G β d zz s s' := by
  rw [contourGreen, ite_eq_right (not_le.mpr h)]
  simp [thermalAvg, heis, neg_div]

end generic

lemma imp_dd (L : ℕ) (α₀ : Fin m) :
    (imp (dd α₀ true) : Matrix (Occ m L) (Occ m L) ℂ) = (DiscreteModel.d α₀)ᴴ := (dH_eq α₀).symm

lemma imp_neg_dd (L : ℕ) (α₀ : Fin m) :
    (imp (-dd α₀ true) : Matrix (Occ m L) (Occ m L) ℂ) = -(DiscreteModel.d α₀)ᴴ := by
  rw [← imp_dd, imp, imp]; ext i j; simp

/-- The value of an arrangement is the contour Green's function. -/
lemma green_of_pt {L : ℕ} (D : DiscreteModel m L) (h : IOp m) (α₀ : Fin m) (sw : Bool) {T β : ℝ}
    {p q : ℝ × ℝ} (hq : IsPt sw p q) (hle : p.2 ≤ p.1) :
    thermalAvg (HW D h fun _ => 1) β
      (heis (HW D h fun _ => 1) (kz T β p.1) (imp (opX α₀ sw)) *
        heis (HW D h fun _ => 1) (kz T β p.2) (imp (opY α₀ sw))) =
      contourGreen (HW D h fun _ => 1) β (DiscreteModel.d α₀) (kz T β) q.1 q.2 := by
  cases sw
  · have hq' : q = p := by simpa [IsPt] using hq
    have e3 : opY α₀ false = dd α₀ true := rfl
    rw [hq', opX_false, e3, imp_dd, ← cg_fwd _ _ β _ hle]
    rfl
  · obtain ⟨hq', hlt⟩ : q = (p.2, p.1) ∧ p.2 < p.1 := by simpa [IsPt] using hq
    have e3 : opY α₀ true = dd α₀ false := rfl
    rw [hq', opX_true, imp_neg_dd, e3, ← cg_bwd _ _ β _ hlt]
    rfl

lemma Arr.Ok.le {T β t t' : ℝ} : ∀ {a : Arr}, a.Ok T β t t' → t' ≤ t
  | .ff, h => h.2.1
  | .bf, ⟨_, h2, h3, _⟩ => by linarith
  | .fb, ⟨_, h2, h3, _⟩ => h2.trans h3
  | .bb, h => h.2.1
  | .ir, ⟨_, h2, h3, _⟩ => h2.trans h3
  | .ii, h => h.2.1

/-- **One step of the DMFT iteration is a program.** There is a universal constant `K` such that the
    following holds for all numbers `m` of spin-orbitals and `M` of nodes, `T > 0`, `β ≥ 0`, `L ≥
    max(1, 2T + β)`, `δ < 1/2`, and all families `Ω` of instances: impurity Hamiltonians `h` with
    `‖h‖ ≤ B`, discrete baths with any numbers `k` of levels `e_p` and amplitudes `v_p`, one copy
    for each spin-orbital, and an `ε`-quadrature with `M` nodes for them, `ε = δ/(64 m² (2T + β)²)`,
    whose nodes, weights and Fermi factors are at most `Q`. For each of the twelve arrangements of
    two points on the contour one program computes, from `stepInputs`, for all instances and all
    pairs of points, a number within `δ/4` of `G[Δ]`, the Green's function of the DMFT map at the
    hybridization function `Δ` of the bath. It takes at most `2^m 4^(m (M + 1)) X^K` steps, and
    every run rounded to `2^{-b}`, `b ≤ X^K`, stays within `δ/4` of the exact one, `X = 4 (m + 1) L
    (1 + B) Q/δ`. -/
theorem solve_step : ∃ K : ℕ, ∀ (m M : ℕ) (T β L δ Q B : ℝ) (hT : 0 < T) (hβ : 0 ≤ β), 1 ≤ L →
    2 * T + β ≤ L → 0 < δ → δ < 1 / 2 → 1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → ∀ (Ω : Type u)
      (h : Ω → IOp m) (hh : ∀ ω, (h ω).IsHermitian) (H : ∀ ω, pp m * h ω = h ω * pp m)
      (α₀ : Fin m) (z : Ω → Fin M → ℂ) (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (k : Ω → ℕ)
      (e : ∀ ω, Fin (k ω) → ℝ) (v : ∀ ω, Fin (k ω) → ℂ), (∀ ω, ‖h ω‖ ≤ B) →
      NodeData₀ 0 T L Q (fun _ : Ω => β) z W →
      (∀ ω, Fam.Close (physFam (chD (h ω) (e ω) (v ω))) (nodeFam (z ω) (W ω)) β T
        (δ / (64 * m ^ 2 * (2 * T + β) ^ 2))) → ∀ (a : Arr) (sw : Bool),
      ∃ (out : Ω × Pts T β a → ℂ) (n b : ℕ),
        LevelBits (stepInputs h H α₀ sw T β a z W) {out} n b (δ / 4) ∧
        (∀ x ∈ stepInputs h H α₀ sw T β a z W, ∀ y, ‖x y‖ ≤ 2 ^ b) ∧
        (n : ℝ) ≤ 2 ^ m * 4 ^ (m * (M + 1)) * (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        (b : ℝ) ≤ (4 * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        ∀ (y : Ω × Pts T β a) (Δ : L1C (kel hT hβ)),
          ker (kel hT hβ) Δ =ᵐ[cm2 (kel hT hβ)] Hyb.bathK (kel hT hβ) (e y.1) (v y.1) →
          ∀ q : CT (kel hT hβ) × CT (kel hT hβ), IsPt sw y.2.1 (q.1.1, q.2.1) →
            ‖out y - (eqG hT hβ (h y.1) (hh y.1) (H y.1) α₀ Δ).1 q‖ ≤ δ / 4 := by
  obtain ⟨K, hK⟩ := leg_core.{u}
  refine ⟨K, fun m M T β L δ Q B hT hβ hL hTL hδ hδ2 hQ hM hB Ω h hh H α₀ z W k e v hhB A hc a
    sw => ?_⟩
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
  -- the error of the quadrature
  have hm : 0 < m := Fin.pos α₀
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : 0 < 2 * T + β := by linarith
  have hε0 : 0 ≤ δ / (64 * m ^ 2 * (2 * T + β) ^ 2) := by positivity
  have hεL : δ / (64 * m ^ 2 * (2 * T + β) ^ 2) * Lc m 0 T β ^ 2 = δ / 64 := by
    rw [Lc]; push_cast; field_simp; ring
  have hfold := fun x : Ω × Pts T β a => folds_leg (P := 0) (chD (h x.1) (e x.1) (v x.1))
    (nodeFam (z x.1) (W x.1)) (H x.1) (hh x.1) hβ
    ((famI α₀ sw Ω T β a).map fun i => i x) (by rw [List.map_map]; exact hsI x)
    (by intro i hi; obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi; exact nI x i' hi')
    ((famF h H α₀ sw T β a).map fun s => s x)
    (by
      intro s hs; obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(nF x s' hs').1, (nF x s' hs').2.2⟩)
    (by rw [List.map_map]; exact hsF x) hε0 (hc x.1) (by rw [hεL]; linarith)
  obtain ⟨out, n, b, r1, r2, r3, r4, r5⟩ := hK m 0 M 1 T L (δ / 2) Q B hT0 hL (by linarith)
    (by linarith) hQ hM hB (Ω × Pts T β a) (fun _ => β) (fun x => z x.1) (fun x => W x.1)
    (fun x => h x.1) (famF h H α₀ sw T β a) (famI α₀ sw Ω T β a) S₀ A' (fun x => hhB x.1)
    (fun _ hx => .inl hx) hin hl hI hne hlen (fun x s hs => (nF x s hs).2) nI hsF hsI
    fun x => (hfold x).1
  have eX : (((1 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * (m + 1) * L * (1 + B) * Q / (δ / 2) =
      4 * (m + 1) * L * (1 + B) * Q / δ := by push_cast; field_simp; ring
  rw [eX] at r3 r4
  refine ⟨out, n, b, ?_, r2, ?_, r4, fun y Δ hΔ q hq => ?_⟩
  · have : δ / 4 = δ / 2 / 2 := by ring
    rw [this]; exact r1
  · simpa using r3
  · have f1 := r5 y
    have f2 := (hfold y).2
    rw [hεL, famF_map, famI_map, legs_value _ _ _ _ _ _ _ hβ a y.2.2,
      green_of_pt _ _ α₀ sw hq (Arr.Ok.le y.2.2)] at f2
    rw [famF_map, famI_map] at f1
    rw [eqG_discrete hT hβ (h y.1) (hh y.1) (H y.1) α₀ (e y.1) (v y.1) hΔ q]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add f1 f2).trans ?_)
    linarith

end ImpurityComplexity.Folds
