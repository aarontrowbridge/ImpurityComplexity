import ImpurityComplexity.DMFTModesSum
import ImpurityComplexity.DMFTRuntimeKernel

/-!
# The kernel sum along one segment

`cw_part` bounds the kernel between a vector and the slices of a segment by an integral over the
segment, `Q_seg` the kernel between pairs of slices, and `exchange_Q` is the exchange of the bath
for auxiliary modes with a bound on the kernel sum in place of a bound on the kernel.
-/

namespace ImpurityComplexity.ModeWords

set_option linter.unusedSectionVars false

open NormedSpace Filter Topology MeasureTheory Set

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Modes R κ}

/-- `g` varies by at most `ε` over distances `ρ` in `[p, q]`. -/
def Mod (g : ℝ → ℝ) (p q ρ ε : ℝ) : Prop :=
  ∀ y ∈ Icc p q, ∀ y' ∈ Icc p q, |y - y'| ≤ ρ → g y ≤ g y' + ε

lemma Mod.mono {g : ℝ → ℝ} {p q p' q' ρ ρ' ε : ℝ} (h : Mod g p q ρ ε) (hp : p ≤ p') (hq : q' ≤ q)
    (hρ : ρ' ≤ ρ) : Mod g p' q' ρ' ε := fun y hy y' hy' hd =>
  h y ⟨hp.trans hy.1, hy.2.trans hq⟩ y' ⟨hp.trans hy'.1, hy'.2.trans hq⟩ (hd.trans hρ)

/-- The kernel between a vector and the first `k` steps of a segment. -/
lemma cw_part (s : Seg M) {τ : ℝ} (hτ : 0 ≤ τ) (w : List (Site M × Stat)) (x : κ → ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) {p ε : ℝ} (k : ℕ)
    (h1 : ∀ v ∈ Icc 0 (k * τ), gS s (flow s x v) = g (p + v))
    (h2 : Mod g p (p + k * τ) τ ε) :
    cw x (allLive (steps s τ k) ++ w) ≤
      (∫ y in p..p + k * τ, g y) + ε * (k * τ) + cw (flow s x (k * τ)) w := by
  rw [cw_steps_eq s hτ]
  refine add_le_add ?_ le_rfl
  have e : ∑ j ∈ Finset.range k, τ * gS s (flow s x ((j + 1) * τ)) =
      ∑ j ∈ Finset.range k, τ * g (p + ((j : ℝ) + 1) * τ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    rw [h1 _ ⟨by positivity, by gcongr⟩]
  rw [e]
  refine riemann_le hg hτ (fun j => p + ((j : ℝ) + 1) * τ) k fun j hj y hy => ?_
  have hj' : ((j : ℝ) + 1) ≤ k := by exact_mod_cast hj
  have h3 : ((j : ℝ) + 1) * τ ≤ k * τ := by gcongr
  have h4 : 0 ≤ (j : ℝ) * τ := by positivity
  have h5 : ((j : ℝ) + 1) * τ = j * τ + τ := by ring
  refine h2 _ ⟨by linarith, by linarith⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

lemma cw_eq_zero {x : κ → ℂ} (h : x = 0) (w : List (Site M × Stat)) : cw x w = 0 := by
  rw [h, cw_zero]

lemma gS_eq_zero (s : Seg M) {x : κ → ℂ} (h : x = 0) : gS s x = 0 :=
  Finset.sum_eq_zero fun c _ => by simp [h, pair]

lemma sites_cons (n : ℕ) (s : Seg M) (r : List (Seg M)) : allLive (sites n (s :: r)) =
    (siteX s, .live) :: (allLive (steps s (s.t / n) n) ++ allLive (sites n r)) := by
  simp [sites, allLive]

/-- The kernel between a vector and a segment. -/
lemma cw_seg (s : Seg M) {n : ℕ} (hn : n ≠ 0) (r : List (Seg M)) (x : κ → ℂ) {g : ℝ → ℝ}
    (hg : Continuous g) {p ε : ℝ}
    (h1 : ∀ v ∈ Icc 0 s.t, gS s (flow s (s.σ • x) v) = g (p + v))
    (h2 : Mod g p (p + s.t) (s.t / n) ε) :
    cw x (allLive (sites n (s :: r))) ≤ (∫ y in p..p + s.t, g y) + ε * s.t +
      cw (flow s (s.σ • x) s.t) (allLive (sites n r)) := by
  have hn' : (n : ℝ) * (s.t / n) = s.t := by field_simp
  have h3 : thr (siteX s) x = s.σ • x := by funext m; simp [thr, siteX, mul_comm]
  have h4 : pair (s.σ • x) (siteX s).β = 0 := pair_zero _
  rw [sites_cons, cw]
  simp only [ite_true, h3, h4, norm_zero, zero_add]
  have h5 := cw_part s (div_nonneg s.t_nonneg (Nat.cast_nonneg n)) (allLive (sites n r)) (s.σ • x)
    hg (p := p) (ε := ε) n (by rw [hn']; exact h1) (by rw [hn']; exact h2)
  rwa [hn'] at h5

/-- The kernel between pairs of slices of a segment and of the rest. -/
lemma Q_seg (s : Seg M) {n : ℕ} (hn : n ≠ 0) (r : List (Seg M)) {G : Fin s.C → ℝ → ℝ}
    (hG : ∀ c, Continuous (G c)) {p e B ζ : ℝ}
    (h1 : ∀ c, ∀ i < n, cw (s.α c) (allLive (steps s (s.t / n) i) ++ allLive (sites n r)) ≤
      G c (p + i * (s.t / n)) + e)
    (h2 : ∀ c, Mod (G c) p (p + s.t) (s.t / n) e) (hB : ∀ c, gS s (s.α c) ≤ B)
    (hζ : 2 * (s.C * e) + s.t / n * (s.C * B) ≤ ζ) :
    Q (allLive (sites n (s :: r))) ≤
      (∫ y in p..p + s.t, ∑ c, G c y) + ζ * s.t + Q (allLive (sites n r)) := by
  have hn' : (n : ℝ) * (s.t / n) = s.t := by field_simp
  have hτ : 0 ≤ s.t / n := div_nonneg s.t_nonneg (Nat.cast_nonneg n)
  have h0 : cw (siteX s).α (allLive (steps s (s.t / n) n) ++ allLive (sites n r)) = 0 := cw_zero _
  rw [sites_cons, Q]
  simp only [ite_true, h0, zero_add]
  refine (Q_steps_le s hτ (allLive (sites n r)) hB n).trans (add_le_add ?_ le_rfl)
  have h3 : ∑ i ∈ Finset.range n, s.t / n * ∑ c, cw (s.α c)
      (allLive (steps s (s.t / n) i) ++ allLive (sites n r)) ≤
        ∑ i ∈ Finset.range n, s.t / n * (∑ c, G c (p + i * (s.t / n)) + s.C * e) := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ hτ
    refine (Finset.sum_le_sum fun c _ => h1 c i (Finset.mem_range.mp hi)).trans_eq ?_
    rw [Finset.sum_add_distrib]; simp
  have h4 := riemann_le (f := fun y => ∑ c, G c y + s.C * e) (ε := s.C * e) (p := p) (by
    have := continuous_finsetSum Finset.univ fun c _ => hG c
    fun_prop) hτ (fun i => p + i * (s.t / n)) n fun j hj y hy => by
    have hj' : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
    have h3 : ((j : ℝ) + 1) * (s.t / n) ≤ s.t := by
      calc _ ≤ (n : ℝ) * (s.t / n) := by gcongr
        _ = _ := hn'
    have h4 : 0 ≤ (j : ℝ) * (s.t / n) := by positivity
    have h5 : ((j : ℝ) + 1) * (s.t / n) = j * (s.t / n) + s.t / n := by ring
    have h6 : ∑ c, G c (p + j * (s.t / n)) ≤ ∑ c, (G c y + e) := Finset.sum_le_sum fun c _ =>
      h2 c _ ⟨by linarith, by linarith⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    rw [Finset.sum_add_distrib] at h6
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    linarith
  rw [hn'] at h4
  have h5 : (∫ y in p..p + s.t, (∑ c, G c y + s.C * e)) =
      (∫ y in p..p + s.t, ∑ c, G c y) + s.C * e * s.t := by
    rw [intervalIntegral.integral_add
      ((continuous_finsetSum Finset.univ fun c _ => hG c).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h6 : (n : ℝ) * (s.t / n * (s.t / n * (s.C * B))) = s.t * (s.t / n * (s.C * B)) := by
    rw [← mul_assoc, hn']
  have h7 := mul_le_mul_of_nonneg_right hζ s.t_nonneg
  rw [h5] at h4
  rw [h6]
  linarith [h3.trans h4]

end ImpurityComplexity.ModeWords

namespace ImpurityComplexity.Exchange

set_option linter.unusedSectionVars false

open Matrix NormedSpace ModeWords Filter
open scoped Kronecker Matrix.Norms.L2Operator

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {κ₁ : Type*} [Fintype κ₁] [LinearOrder κ₁] {κ₂ : Type*} [Fintype κ₂] [LinearOrder κ₂]
variable {U : Setup a b κ₁} [Nonempty a]

/-- **The bath can be exchanged for auxiliary modes**, with a bound `I` on the sum of the difference
    of the kernels over pairs of slices. -/
theorem exchange_Q (l : List (Piece' U κ₂)) (l' : List (Seg (MA U κ₂))) {Z I : ℝ} (hZ : 0 ≤ Z)
    (htrim : List.Forall₂ TrimOf l' (l.map segA))
    (hsys : ∀ Y, SysWord (l.map segA) Y → ‖(MA U κ₂).φ Y‖ ≤ Z)
    (hQ : ∀ e > 0, ∀ᶠ n : ℕ in atTop, Q (allLive (sites n l')) ≤ I + e) :
    ‖(MS U κ₂).φ (full (l.map segS)) - (MA U κ₂).φ (bareC (l.map segA))‖ ≤
      Z * (Real.exp I - 1) := by
  have h1 := mode_stability_Q (M := MA U κ₂) (continuous_fn _ _) l' hZ
    (fun Y hY => hsys Y (SysWord.of_trim htrim hY)) hQ
  have h2 := zero_kernel (M := MB U κ₂) (continuous_fn _ _) (l.map segB) (by
    intro s hs c
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    exact (norm_ext_le _).trans (p.norm_D c)) (kb_zero l)
  rw [(full_trim htrim).1, (full_trim htrim).2] at h1
  rw [← small_eq, ← h2, ← full_eq]
  exact h1

end ImpurityComplexity.Exchange
