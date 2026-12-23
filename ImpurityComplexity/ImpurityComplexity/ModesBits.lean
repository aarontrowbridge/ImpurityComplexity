import ImpurityComplexity.ModesSparse
import ImpurityComplexity.AnalyticCost

/-!
# Theorem 1 with rounding, for both classes of densities and Lipschitz drives

The quadrature rules of Lemma 3 inserted into `prop_modes`. `theorem_one_level_bits` (sectorial) and
`theorem_one_level_bits_analytic` (analytic sectorial): one program computes the driven correlators
on `P + 1` folds up to `δ/2` in `exp(K (P + 1) log² Y) ((n + 1)(1 + B)(1 + ℓ))^K` steps, resp.
`Y^(K (P + 1) [log(2 + β) + log log Y]) ((n + 1)(1 + B)(1 + ℓ))^K`, `Y = m (2 (P + 1) T + β)/δ`, and
every run rounded to `b ≤ ((P + 1) Y (n + 1)(1 + B)(1 + ℓ))^K` bits stays within `δ/2` of the exact
run. The number of bits does not contain the dimension of the auxiliary model.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Exchange Sectorial MeasureTheory Arith Set
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m P : ℕ} {Ω : Type u}

/-- The input numbers for a rule `q`: `β`, the nodes `ω`, the entries of the weights `w Γ(ω)`, the
    Fermi factors `n(ω)`, the entries of `h₀`, and the values of the drives at the points `k t/N`.
    -/
noncomputable def ruleInputs (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (q : List (ℂ × ℂ)) (β : ℝ)
    (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)) (N : ℕ) : Set (Ω → ℂ) :=
  modeInputs (fun _ => β) (fun _ (i : Fin q.length) => (q.get i).1)
    (fun _ i => (q.get i).2 • Γ (q.get i).1) h₀ l N

lemma exists_pow_ge (c : ℝ) : ∃ j : ℕ, ∀ Y : ℝ, 2 ≤ Y → c ≤ Y ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt c one_lt_two
  exact ⟨j, fun Y hY => hj.le.trans (pow_le_pow_left₀ zero_le_two hY j)⟩

/-- The count of `prop_modes` for at most `K₁ G` nodes. -/
lemma count_exp {m P M K₀ k₂ : ℕ} {K₁ G Y Z x : ℝ} (hP1 : (1 : ℝ) ≤ P + 1) (hY1 : 1 ≤ Y)
    (hZ1 : 1 ≤ Z) (g1 : 1 ≤ 8 * G) (g2 : Real.log Y ≤ 4 * G) (q1 : (M : ℝ) ≤ K₁ * G) (hx0 : 0 ≤ x)
    (hx : x ≤ Z ^ K₀ * ((P + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀))) :
    2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) * x ≤
      Real.exp ((8 * m + 2 * m * (⌈K₁⌉₊ + 8) + 8 * K₀ + 4 * (k₂ + 2) * K₀ : ℕ) * (P + 1) * G) *
        Z ^ (8 * m + 2 * m * (⌈K₁⌉₊ + 8) + 8 * K₀ + 4 * (k₂ + 2) * K₀) := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = ((P : ℝ) + 1) * G := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by linarith
  have hGg : G ≤ g := by rw [hgdef]; exact le_mul_of_one_le_left hG0 hP1
  have hg0 : 0 ≤ g := hG0.trans hGg
  have hPg : (P : ℝ) + 1 ≤ 8 * g := by
    rw [hgdef]
    have := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ P + 1)
    linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have b1 : (2 : ℝ) ^ m ≤ Real.exp (8 * m * g) := by
    calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := by gcongr
      _ = Real.exp m := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 : ℝ) ≤ 8 * g := by linarith
        have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
        linarith
  have b2 : (4 : ℝ) ^ ((P + 1) * (m * (M + 1))) ≤ Real.exp (2 * m * (⌈K₁⌉₊ + 8) * g) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    have hM : (M : ℝ) + 1 ≤ (⌈K₁⌉₊ + 8) * G := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil K₁) hG0
      linarith
    calc (4 : ℝ) ^ ((P + 1) * (m * (M + 1))) ≤ Real.exp 2 ^ ((P + 1) * (m * (M + 1))) := by
          gcongr
      _ = Real.exp (2 * m * (P + 1) * (M + 1)) := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ Real.exp (2 * m * (P + 1) * ((⌈K₁⌉₊ + 8) * G)) := by gcongr
      _ = _ := by rw [hgdef]; ring_nf
  have b3 : ((P : ℝ) + 1) ^ K₀ ≤ Real.exp (8 * K₀ * g) := by
    calc ((P : ℝ) + 1) ^ K₀ ≤ Real.exp (8 * g) ^ K₀ := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          linarith [Real.add_one_le_exp (8 * g)]
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have b4 : Y ^ ((k₂ + 2) * K₀) ≤ Real.exp (4 * (k₂ + 2) * K₀ * g) := by
    have hlog : Real.log Y ≤ 4 * g := by linarith
    calc Y ^ ((k₂ + 2) * K₀) = Real.exp (Real.log Y) ^ ((k₂ + 2) * K₀) := by
          rw [Real.exp_log (by linarith)]
      _ ≤ Real.exp (4 * g) ^ ((k₂ + 2) * K₀) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hlog) _
      _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * m + 2 * m * (⌈K₁⌉₊ + 8) + 8 * K₀ + 4 * (k₂ + 2) * K₀ := ⟨_, rfl⟩
  rw [← hK]
  have b5 : Z ^ K₀ ≤ Z ^ K := pow_le_pow_right₀ hZ1 (by omega)
  have b6 : ((P : ℝ) + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀) ≤
      Real.exp (8 * K₀ * g) * Real.exp (4 * (k₂ + 2) * K₀ * g) :=
    mul_le_mul b3 b4 (by positivity) (Real.exp_pos _).le
  have b7 : x ≤ Z ^ K * (Real.exp (8 * K₀ * g) * Real.exp (4 * (k₂ + 2) * K₀ * g)) :=
    hx.trans (mul_le_mul b5 b6 (by positivity) (by positivity))
  refine (mul_le_mul (mul_le_mul b1 b2 (by positivity) (Real.exp_pos _).le) b7 hx0
    (by positivity)).trans (le_of_eq ?_)
  have e : (K : ℝ) * (P + 1) * G = 8 * m * g + 2 * m * (⌈K₁⌉₊ + 8) * g + (8 * K₀ * g +
      4 * (k₂ + 2) * K₀ * g) := by rw [hK, hgdef]; push_cast; ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_add]; ring

/-- **Theorem 1 with rounding from quadrature rules.** Suppose that for `β ≤ W` there are rules for
    `Γ` with error `δ/(32 W²)`, at most `K₁ G(β, W/δ)` nodes in the region where the Fermi factors
    are bounded, and nodes and weights polynomial in `W/δ`. -/
theorem bits_of_rules {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} (hm : 0 < m)
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) {G : ℝ → ℝ → ℝ}
    (hG : ∀ β Y, 0 < β → 2 ≤ Y → 1 ≤ 8 * G β Y ∧ Real.log Y ≤ 4 * G β Y) {K₁ : ℝ} {k₁ : ℕ}
    (hr : ∀ β W δ : ℝ, 0 < β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * G β (W / δ) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K₁ * G β (m * (2 * (P + 1) * T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * G β (m * (2 * (P + 1) * T + β) / δ)) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₀, hK₀⟩ := prop_modes.{u}
  obtain ⟨j, hj⟩ := exists_pow_ge (3 + ∫ x : ℝ, ‖Γ x‖)
  have hI : 0 ≤ ∫ x : ℝ, ‖Γ x‖ := integral_nonneg fun _ => norm_nonneg _
  set k₂ := j + k₁ with hk₂
  set K : ℕ := 8 * m + 2 * m * (⌈K₁⌉₊ + 8) + 8 * K₀ + 4 * (k₂ + 2) * K₀ with hK
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = 2 * ((P : ℝ) + 1) * T + β := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβL : β ≤ L := by rw [hLdef]; have : 0 ≤ 2 * ((P : ℝ) + 1) * T := by positivity
                         linarith
  have hW : 1 ≤ m * L := one_le_mul_of_one_le_of_one_le hm1 hL
  obtain ⟨q, q1, q2, q3, q4⟩ := hr β (m * L) δ hβ
    (hβL.trans (le_mul_of_one_le_left (by linarith) hm1)) hW hδ hδ2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = m * L / δ := ⟨_, rfl⟩
  rw [← hY] at q1 q2 q3 ⊢
  have hY2 : 2 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨g1, g2⟩ := hG β Y hβ hY2
  refine ⟨q, q1, fun p hp => (q3 p hp).1, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  have p1 : Y ^ k₁ ≤ Y ^ k₂ := pow_le_pow_right₀ hY1 (by omega)
  have p2 : 3 + ∫ x : ℝ, ‖Γ x‖ ≤ Y ^ k₂ := (hj Y hY2).trans (pow_le_pow_right₀ hY1 (by omega))
  have hgu : ∀ p ∈ q, ‖gu β 0 p.1‖ ≤ 2 ∧ 1 + Complex.exp (β * p.1) ≠ 0 := fun p hp =>
    ⟨AnalyticSectorial.norm_gu_le' le_rfl hβ.le (q3 p hp).2.2.2,
      AnalyticSectorial.one_add_exp_ne' hβ.le (q3 p hp).2.2.2⟩
  have A : ModeData (Ω := Ω) P T L δ (Y ^ k₂) (fun _ => β) (fun _ => Γ)
      (fun _ (i : Fin q.length) => (q.get i).1) fun _ i => (q.get i).2 • Γ (q.get i).1 :=
    { β_pos := fun _ => hβ
      len := fun _ => hLdef.symm.le
      int := fun _ => hi
      pos := fun _ => hp
      mass := fun _ => by linarith
      quad := fun _ => by
        have e : δ / (32 * (m : ℝ) ^ 2 * (2 * (P + 1) * T + β) ^ 2) = δ / (32 * (m * L) ^ 2) := by
          rw [← hLdef]; congr 1; ring
        rw [e]; exact (q4 T).node
      node_le := fun _ i => ((q3 _ (node_mem i)).2.1).trans p1
      weight_le := fun _ i => by
        rw [norm_smul]; exact ((q3 _ (node_mem i)).2.2.1).trans p1
      fermi_le := fun _ i => (hgu _ (node_mem i)).1.trans (by linarith)
      no_pole := fun _ i => (hgu _ (node_mem i)).2 }
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := hK₀ m P q.length T L δ (Y ^ k₂) B ℓ hT hL hδ hδ2
    (one_le_pow₀ hY1) (q2.trans p1) hB hℓ Ω _ _ _ _ h₀ l A H
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) := ⟨_, rfl⟩
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hZ1 : 1 ≤ Z := by
    rw [hZ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (by linarith)) (by linarith)
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hX : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ ≤
      Z * (P + 1) * Y ^ (k₂ + 2) := by
    have e : ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ =
        Z * (P + 1) * (((m : ℝ) + 1) * L / δ * Y ^ k₂) := by rw [hZ]; ring
    have h1 : ((m : ℝ) + 1) * L / δ ≤ Y ^ 2 := by
      have h2 : ((m : ℝ) + 1) * L / δ ≤ 2 * Y := by
        rw [hY, mul_div_assoc', div_le_div_iff_of_pos_right hδ]; nlinarith
      nlinarith
    have h3 : Y ^ (k₂ + 2) = Y ^ 2 * Y ^ k₂ := by rw [pow_add, mul_comm]
    rw [e, h3]
    gcongr
  have hX0 : 0 ≤ ((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ := by
    have : 0 ≤ L := by linarith
    positivity
  have hXK : (((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ) ^ K₀ ≤
      Z ^ K₀ * ((P + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀)) := by
    refine (pow_le_pow_left₀ hX0 hX K₀).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
  have hK0K : K₀ ≤ K ∧ (k₂ + 2) * K₀ ≤ K := by
    constructor
    · omega
    · rw [hK]
      have : (k₂ + 2) * K₀ ≤ 4 * (k₂ + 2) * K₀ := by nlinarith [Nat.zero_le ((k₂ + 2) * K₀)]
      omega
  have hpoly : (((l.length : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + ℓ) * Y ^ k₂ / δ) ^
      K₀ ≤ ((P + 1) * Y * Z) ^ K := by
    refine hXK.trans ?_
    rw [mul_pow, mul_pow]
    have a1 := pow_le_pow_right₀ hZ1 hK0K.1
    have a2 := pow_le_pow_right₀ hP1 hK0K.1
    have a3 := pow_le_pow_right₀ hY1 hK0K.2
    calc Z ^ K₀ * ((P + 1) ^ K₀ * Y ^ ((k₂ + 2) * K₀)) ≤ Z ^ K * ((P + 1) ^ K * Y ^ K) := by gcongr
      _ = _ := by ring
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, ?_, ?_, r6⟩
  · -- the count
    rw [← hZ]
    exact count_exp hP1 hY1 hZ1 g1 g2 q1 (pow_nonneg hX0 _) hXK
  · rw [← hZ]; exact r4.trans hpoly
  · rw [← hZ]; exact r5.trans hpoly

/-! ## Quadrature rules with polynomial data -/

section rules

variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a h₁ c₁ : ℝ}

lemma eps32 {W δ : ℝ} (hW : 1 ≤ W) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    0 < δ / (32 * W ^ 2) ∧ δ / (32 * W ^ 2) < 1 / 2 ∧ 2 ≤ W / δ ∧
      0 < Real.log (1 / (δ / (32 * W ^ 2))) ∧
        Real.log (1 / (δ / (32 * W ^ 2))) ≤ 7 * Real.log (W / δ) := by
  have hW0 : 0 < W := by linarith
  have hε : 0 < δ / (32 * W ^ 2) := by positivity
  have hε2 : δ / (32 * W ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hY : 2 ≤ W / δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨hε, hε2, hY, Real.log_pos (by rw [lt_div_iff₀ hε]; linarith), ?_⟩
  have e : (7 : ℝ) * Real.log (W / δ) = Real.log ((W / δ) ^ 7) := by rw [Real.log_pow]; norm_num
  rw [e]
  refine Real.log_le_log (by positivity) ?_
  have e1 : (32 : ℝ) ≤ (W / δ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ _ := by gcongr
  have e2 : W ^ 2 / δ ≤ (W / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff_of_pos_left (by positivity) hδ (by positivity)]
    nlinarith
  calc 1 / (δ / (32 * W ^ 2)) = 32 * (W ^ 2 / δ) := by rw [one_div_div]; ring
    _ ≤ (W / δ) ^ 5 * (W / δ) ^ 2 := by gcongr
    _ = _ := by ring

lemma log_facts {Y : ℝ} (hY : 2 ≤ Y) : 2 / 3 ≤ Real.log Y ∧ Real.log Y ≤ Y := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (show 0 < Y by linarith)]⟩
  linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hY]

lemma loglog_ge' {β Y : ℝ} (hβ : 0 < β) (hY : 2 ≤ Y) :
    1 / 4 ≤ Real.log (2 + β) + Real.log (Real.log Y) := by
  obtain ⟨h, -⟩ := log_facts hY
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.log (4 / 3) ≤ Real.log ((2 + β) * Real.log Y) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  norm_num at h1
  linarith

/-- Rules for sectorial densities. -/
lemma sectorial_rules_poly (G : IsSectorial Γ S σ C r a) : ∃ (K₁ : ℝ) (k₁ : ℕ), 0 ≤ K₁ ∧
    ∀ β W δ : ℝ, 0 < β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * Real.log (W / δ) ^ 2 ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := quadrature G
  obtain ⟨j, hj⟩ := exists_pow_ge (49 * K)
  refine ⟨49 * K, j + 2 + ⌈7 * K⌉₊, by positivity, fun β W δ _ _ hW hδ hδ2 => ?_⟩
  obtain ⟨e1, e2, hY, l1, l2⟩ := eps32 hW hδ hδ2
  obtain ⟨q, a1, a2, a3, a4⟩ := hq _ e1 e2
  set Y := W / δ
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨f1, f2⟩ := log_facts hY
  have p0 : 49 * K * Y ^ 2 ≤ Y ^ (j + 2 + ⌈7 * K⌉₊) := by
    calc 49 * K * Y ^ 2 ≤ Y ^ j * Y ^ 2 := by gcongr; exact hj Y hY
      _ = Y ^ (j + 2) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hY1 (by omega)
  have b1 : (q.length : ℝ) ≤ 49 * K * Real.log Y ^ 2 := by
    refine a1.trans ?_
    calc K * Real.log (1 / (δ / (32 * W ^ 2))) ^ 2 ≤ K * (7 * Real.log Y) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨q, b1, b1.trans (le_trans ?_ p0), fun p hp => ⟨(a2 p hp).2.1, ?_, ?_,
    .inl (dom_sub G.zero_mem G.σ_pos G.σ_le (a2 p hp).1).le⟩, fun T s u hs _ hu huβ =>
      (a4 _ (adm_kernel hu huβ hs)).2⟩
  · gcongr
  · refine (a2 p hp).2.2.trans ?_
    calc Real.exp (K * Real.log (1 / (δ / (32 * W ^ 2)))) ≤
          Real.exp ((⌈7 * K⌉₊ : ℕ) * Real.log Y) := by
          refine Real.exp_le_exp.mpr ?_
          calc K * Real.log (1 / (δ / (32 * W ^ 2))) ≤ K * (7 * Real.log Y) := by gcongr
            _ = 7 * K * Real.log Y := by ring
            _ ≤ _ := by gcongr; exact Nat.le_ceil _
      _ = Y ^ ⌈7 * K⌉₊ := by rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
      _ ≤ _ := pow_le_pow_right₀ hY1 (by omega)
  · refine (le_mass hp).trans (a3.trans (le_trans ?_ p0))
    calc K * Real.log (1 / (δ / (32 * W ^ 2))) ≤ K * (7 * Y) := by gcongr; linarith
      _ ≤ 49 * K * Y ^ 2 := by nlinarith [mul_nonneg hK.le (show 0 ≤ Y by linarith)]

/-- Rules for analytic sectorial densities. -/
lemma analytic_rules_poly (G : IsAnalyticSectorial Γ S σ h₁ C c₁) : ∃ (K₁ : ℝ) (k₁ : ℕ), 0 ≤ K₁ ∧
    ∀ β W δ : ℝ, 0 < β → β ≤ W → 1 ≤ W → 0 < δ → δ < 1 / 2 → ∃ q : List (ℂ × ℂ),
      (q.length : ℝ) ≤ K₁ * ((Real.log (2 + β) + Real.log (Real.log (W / δ))) *
        Real.log (W / δ)) ∧ (q.length : ℝ) ≤ (W / δ) ^ k₁ ∧
      (∀ p ∈ q, p.1.im < 0 ∧ ‖p.1‖ ≤ (W / δ) ^ k₁ ∧ ‖p.2‖ * ‖Γ p.1‖ ≤ (W / δ) ^ k₁ ∧
        (|p.1.im| ≤ |p.1.re| ∨ β * |p.1.im| ≤ Real.pi / 2)) ∧
      ∀ T, IsQuad Γ β T (δ / (32 * W ^ 2)) q := by
  obtain ⟨K, hK, hq⟩ := AnalyticSectorial.quadrature_reg G
  obtain ⟨j, hj⟩ := exists_pow_ge (70 * K)
  refine ⟨91 * K, j + 2, by positivity, fun β W δ hβ hβW hW hδ hδ2 => ?_⟩
  obtain ⟨e1, e2, hY, l1, l2⟩ := eps32 hW hδ hδ2
  obtain ⟨q, a1, a2, a3, -, a4⟩ := hq β _ hβ e1 e2
  have hWY : W ≤ W / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have hξ := loglog_ge' hβ hY
  set Y := W / δ
  have hY1 : 1 ≤ Y := by linarith
  obtain ⟨f1, f2⟩ := log_facts hY
  have p0 : 70 * K * Y ^ 2 ≤ Y ^ (j + 2) := by
    calc 70 * K * Y ^ 2 ≤ Y ^ j * Y ^ 2 := by gcongr; exact hj Y hY
      _ = Y ^ (j + 2) := by rw [pow_add]
  have hll : Real.log (Real.log (1 / (δ / (32 * W ^ 2)))) ≤ 2 + Real.log (Real.log Y) := by
    refine (Real.log_le_log l1 l2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h6 : Real.log 7 ≤ 2 := by
      have h7 : Real.log 7 ≤ Real.log (Real.exp 1 ^ 2) := Real.log_le_log (by norm_num) (by
        nlinarith [Real.exp_one_gt_d9])
      rwa [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at h7
    linarith
  have hlβ : Real.log (2 + β) ≤ 1 + Y := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + β by linarith)
    linarith
  have hllY : Real.log (Real.log Y) ≤ Y := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log Y by linarith)
    linarith
  have b0 : 0 ≤ Real.log (2 + β) + Real.log (Real.log (1 / (δ / (32 * W ^ 2)))) + 1 := by
    have h1 : Real.log (1 / 2) ≤ Real.log (Real.log (1 / (δ / (32 * W ^ 2)))) := by
      refine Real.log_le_log (by norm_num) ?_
      have h2 : Real.log 2 ≤ Real.log (1 / (δ / (32 * W ^ 2))) :=
        Real.log_le_log two_pos (by rw [le_div_iff₀ e1]; linarith)
      linarith [Real.log_two_gt_d9]
    have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h4 : Real.log 2 ≤ Real.log (2 + β) := Real.log_le_log two_pos (by linarith)
    linarith
  have b1 : (q.length : ℝ) ≤ 91 * K * ((Real.log (2 + β) + Real.log (Real.log Y)) *
      Real.log Y) := by
    refine a1.trans ?_
    calc _ ≤ K * (13 * (Real.log (2 + β) + Real.log (Real.log Y))) * (7 * Real.log Y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK.le) l2 l1.le (by
            have : 0 ≤ 13 * (Real.log (2 + β) + Real.log (Real.log Y)) := by linarith
            positivity)
      _ = _ := by ring
  have b2 : (q.length : ℝ) ≤ 70 * K * Y ^ 2 := by
    refine a1.trans ?_
    calc _ ≤ K * (10 * Y) * (7 * Y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK.le) (by linarith) l1.le
            (by positivity)
      _ = _ := by ring
  refine ⟨q, b1, b2.trans p0, fun p hp => ⟨(a2 p hp).2.1, ?_, ?_,
    (a2 p hp).2.2.2.imp le_of_lt le_of_lt⟩, fun T s u hs _ hu huβ => (a4 u s hu huβ hs).2⟩
  · refine (a2 p hp).2.2.1.trans (le_trans ?_ p0)
    calc K * Real.log (1 / (δ / (32 * W ^ 2))) ≤ K * (7 * Y) := by gcongr; linarith
      _ ≤ 70 * K * Y ^ 2 := by nlinarith [mul_nonneg hK.le (show 0 ≤ Y by linarith)]
  · refine (le_mass hp).trans (a3.trans (le_trans ?_ p0))
    have : (1 : ℝ) ≤ Y ^ 2 := one_le_pow₀ hY1
    nlinarith

end rules

/-! ## Theorem 1 -/

/-- **Theorem 1 with rounding, sectorial densities and Lipschitz drives.** Let `Γ` be sectorial and
    positive on the real axis, `m > 0`, `L = 2 (P + 1) T + β ≥ 1` the length of the contour and `Y =
    m L/δ`. With a constant `K` that depends only on `Γ`, one rule with `K log² Y` nodes in the
    lower half plane serves all driven legs on `P + 1` folds with total time at most `T`: for `n`
    legs with Hamiltonians of norm at most `B` and Lipschitz constant `ℓ`, one program computes the
    correlators of the continuous bath up to `δ/2` from the `ruleInputs` in at most `exp(K (P + 1)
    log² Y) ((n + 1)(1 + B)(1 + ℓ))^K` steps. Every run rounded to `2^{-b}` stays within `δ/2` of
    the exact run (`LevelBits`), with `b ≤ ((P + 1) Y (n + 1)(1 + B)(1 + ℓ))^K` bits after the point
    and values of modulus at most `2^b`. -/
theorem theorem_one_level_bits {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ} {σ C r a : ℝ}
    (hm : 0 < m) (G : IsSectorial Γ S σ C r a) (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (m * (2 * (P + 1) * T + β) / δ) ^ 2 ∧
        (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (m * (2 * (P + 1) * T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := sectorial_rules_poly G
  obtain ⟨K, hK⟩ := bits_of_rules.{u} hm (sectorial_int G) hp
    (G := fun _ Y => Real.log Y ^ 2) (fun β Y _ hY => by
      obtain ⟨f1, -⟩ := log_facts hY
      constructor <;> nlinarith) hr
  refine ⟨max K ⌈K₁⌉₊, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := hK P β T δ hβ hT hδ hδ2 hL
  have hKK : (K : ℝ) ≤ (max K ⌈K₁⌉₊ : ℕ) := by exact_mod_cast le_max_left _ _
  have hK1 : K₁ ≤ (max K ⌈K₁⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨q, q1.trans (by gcongr), q2, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := q3 Ω B ℓ h₀ l hB hℓ H
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hZ1 : 1 ≤ ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith)
  have hY1 : 1 ≤ m * (2 * (P + 1) * T + β) / δ := by
    rw [le_div_iff₀ hδ]
    have := one_le_mul_of_one_le_of_one_le hm1 hL
    linarith
  have hX1 : 1 ≤ (P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
      ((l.length + 1) * (1 + B) * (1 + ℓ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hY1) hZ1
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, r4.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)),
    r5.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)), r6⟩
  have := pow_le_pow_right₀ hZ1 (le_max_left K ⌈K₁⌉₊)
  gcongr

/-- **Theorem 1 with rounding, analytic sectorial densities and Lipschitz drives.** As
    `theorem_one_level_bits`, with `K [log(2 + β) + log log Y] log Y` nodes and at most
    `Y^(K (P + 1) [log(2 + β) + log log Y]) ((n + 1)(1 + B)(1 + ℓ))^K` steps. -/
theorem theorem_one_level_bits_analytic {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {S : Finset ℝ}
    {σ h₁ C c₁ : ℝ} (hm : 0 < m) (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 2 * (P + 1) * T + β → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * (Real.log (2 + β) +
          Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ))) *
            Real.log (m * (2 * (P + 1) * T + β) / δ) ∧ (∀ p ∈ q, p.1.im < 0) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (N : ℕ) (out : Ω → ℂ) (k b : ℕ),
            LevelBits (ruleInputs Γ q β h₀ l N) {out} k b (δ / 2) ∧
            (∀ x ∈ ruleInputs Γ q β h₀ l N, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            (k : ℝ) ≤ (m * (2 * (P + 1) * T + β) / δ) ^ ((K : ℝ) * (P + 1) * (Real.log (2 + β) +
              Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ)))) *
                ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            (b : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            (N : ℝ) ≤ ((P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
              ((l.length + 1) * (1 + B) * (1 + ℓ))) ^ K ∧
            ∀ ω, ∃ c, IsDrivenCorrF Γ β T (h₀ ω) (l.map fun g => g ω) c ∧
              ‖out ω - c‖ ≤ δ / 2 := by
  obtain ⟨K₁, k₁, hK₁, hr⟩ := analytic_rules_poly G
  have hG : ∀ β Y : ℝ, 0 < β → 2 ≤ Y →
      1 ≤ 8 * ((Real.log (2 + β) + Real.log (Real.log Y)) * Real.log Y) ∧
        Real.log Y ≤ 4 * ((Real.log (2 + β) + Real.log (Real.log Y)) * Real.log Y) := by
    intro β Y hβ hY
    obtain ⟨f1, -⟩ := log_facts hY
    have f2 := loglog_ge' hβ hY
    constructor <;> nlinarith
  obtain ⟨K, hK⟩ := bits_of_rules.{u} hm (analytic_int G) hp hG hr
  refine ⟨max K ⌈K₁⌉₊, fun P β T δ hβ hT hδ hδ2 hL => ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := hK P β T δ hβ hT hδ hδ2 hL
  have hKK : (K : ℝ) ≤ (max K ⌈K₁⌉₊ : ℕ) := by exact_mod_cast le_max_left _ _
  have hK1 : K₁ ≤ (max K ⌈K₁⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hY2 : 2 ≤ m * (2 * (P + 1) * T + β) / δ := by
    rw [le_div_iff₀ hδ]
    have := one_le_mul_of_one_le_of_one_le hm1 hL
    linarith
  obtain ⟨g1, -⟩ := hG β _ hβ hY2
  refine ⟨q, q1.trans ?_, q2, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  · rw [mul_assoc ((max K ⌈K₁⌉₊ : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_right hK1 (by linarith)
  obtain ⟨N, out, k, b, r1, r2, r3, r4, r5, r6⟩ := q3 Ω B ℓ h₀ l hB hℓ H
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hZ1 : 1 ≤ ((l.length : ℝ) + 1) * (1 + B) * (1 + ℓ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith)
  have hX1 : 1 ≤ (P + 1) * (m * (2 * (P + 1) * T + β) / δ) *
      ((l.length + 1) * (1 + B) * (1 + ℓ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      hZ1
  refine ⟨N, out, k, b, r1, r2, r3.trans ?_, r4.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)),
    r5.trans (pow_le_pow_right₀ hX1 (le_max_left _ _)), r6⟩
  have h1 := pow_le_pow_right₀ hZ1 (le_max_left K ⌈K₁⌉₊)
  rw [Real.rpow_def_of_pos (by linarith)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) h1 (by positivity) (Real.exp_pos _).le
  set g := (Real.log (2 + β) + Real.log (Real.log (m * (2 * (P + 1) * T + β) / δ))) *
    Real.log (m * (2 * (P + 1) * T + β) / δ)
  have hg0 : 0 ≤ g := by linarith
  calc (K : ℝ) * (P + 1) * g ≤ (max K ⌈K₁⌉₊ : ℕ) * (P + 1) * g := by gcongr
    _ = _ := by simp only [g]; ring

end ImpurityComplexity.Folds
