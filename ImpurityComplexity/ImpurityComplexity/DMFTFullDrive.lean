import ImpurityComplexity.DMFTFullFold

/-!
# The kicks of a continuous drive

A `Drive` of a system is a continuous family of parity-even unitaries `u(x)` with `u(0) = 1`, the
propagators from time `0` to the physical time `x` of a time-dependent Hamiltonian. `Drive.kick`
are kicks at the times `x_j` that bring the interaction propagator from its value at `x_{j-1}` to
its value at `x_j`. Their twist differs from that of the drive only by a shift of the time by at
most `T / N` (`Drive.twist_near`), so it converges as `N → ∞` (`Drive.twist_tendsto`), and with it
every correlator (`Drive.cor_tendsto`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator

variable {Cl : Closed} {k₀ : Kicks Cl} {m : ℕ}

/-- A system with other kicks. -/
def Sys.withV (S : Sys k₀ m) (k : Kicks Cl) (V : Fin k.r → Matrix S.N S.N ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hP : ∀ i, S.P * V i = V i * S.P) : Sys k m where
  N := S.N
  ft := S.ft
  de := S.de
  ne := S.ne
  H := S.H
  P := S.P
  V := V
  a := S.a
  H_herm := S.H_herm
  P_herm := S.P_herm
  P_sq := S.P_sq
  PH := S.PH
  V_unit := hV
  PV := hP
  a_norm := S.a_norm
  Pa := S.Pa

/-- **A drive**: the propagators `u(x)` from time `0` to `x` of a parity-even time-dependent
    Hamiltonian. -/
structure Drive (S : Sys k₀ m) where
  u : ℝ → Matrix S.N S.N ℂ
  u0 : u 0 = 1
  unit : ∀ x, (u x)ᴴ * u x = 1
  cont : Continuous u
  par : ∀ x, S.P * u x = u x * S.P

namespace Drive

variable {S : Sys k₀ m} (D : Drive S)

/-- The interaction-picture twist at the physical time `x`. -/
def W (x : ℝ) : Matrix S.N S.N ℂ := drvW S.H D.u x

lemma W_zero : D.W 0 = 1 := by simp [W, drvW, D.u0, heat_zero]

lemma heat_im_unit (x : ℝ) : (heat S.H (-(I * x)))ᴴ * heat S.H (-(I * x)) = 1 := by
  rw [heat_conj S.H_herm, ← heat_add, show star (-(I * (x : ℂ))) + -(I * x) = 0 by
    rw [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring, heat_zero]

lemma mul_unit {N : Type*} [Fintype N] [DecidableEq N] {X Y : Matrix N N ℂ} (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = 1) : (X * Y)ᴴ * (X * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul, hY]

lemma W_unit (x : ℝ) : (D.W x)ᴴ * D.W x = 1 := mul_unit (D.unit x) (heat_im_unit x)

lemma W_cont : Continuous D.W := by
  have h := (differentiable_heat S.H).continuous
  exact D.cont.mul (h.comp (continuous_const.mul Complex.continuous_ofReal).neg)

lemma W_par (x : ℝ) : S.P * D.W x = D.W x * S.P := by
  rw [W, drvW, ← Matrix.mul_assoc, D.par, Matrix.mul_assoc, commute_heat S.PH, Matrix.mul_assoc]

/-- The interaction propagators after `j` kicks. -/
def Up (T : ℝ) (N : ℕ) (δ : ℝ) : ℕ → Matrix S.N S.N ℂ
  | 0 => 1
  | j + 1 => heis S.H (xg T N δ j) (D.W (xg T N δ j))

/-- **The kick at `x_j`.** -/
def kick (T : ℝ) (N : ℕ) (δ : ℝ) (j : ℕ) : Matrix S.N S.N ℂ :=
  heis S.H (-(xg T N δ j : ℂ)) (D.Up T N δ (j + 1) * (D.Up T N δ j)ᴴ)

variable {T : ℝ} {N : ℕ} {δ : ℝ}

lemma Up_unit : ∀ j, (D.Up T N δ j)ᴴ * D.Up T N δ j = 1
  | 0 => by simp [Up]
  | j + 1 => heis_unit S.H_herm _ (D.W_unit _)

lemma kick_unit (j : ℕ) : (D.kick T N δ j)ᴴ * D.kick T N δ j = 1 := by
  have h : ((D.Up T N δ (j + 1)) * (D.Up T N δ j)ᴴ)ᴴ *
      ((D.Up T N δ (j + 1)) * (D.Up T N δ j)ᴴ) = 1 :=
    mul_unit (D.Up_unit _) (by rw [conjTranspose_conjTranspose]; exact unit_comm (D.Up_unit j))
  have h2 := heis_unit S.H_herm (-(xg T N δ j)) h
  rw [Complex.ofReal_neg] at h2
  exact h2

lemma P_heis1 {A : Matrix S.N S.N ℂ} (z : ℂ) (h : S.P * A = A * S.P) :
    S.P * heis S.H z A = heis S.H z A * S.P := by
  have := P_heis S.PH z (A := A) (c := 1) (by rw [one_smul]; exact h)
  rwa [one_smul] at this

lemma Up_par : ∀ j, S.P * D.Up T N δ j = D.Up T N δ j * S.P
  | 0 => by simp [Up]
  | j + 1 => P_heis1 _ (D.W_par _)

lemma UpH_par (j : ℕ) : S.P * (D.Up T N δ j)ᴴ = (D.Up T N δ j)ᴴ * S.P := by
  have h := congrArg conjTranspose (D.Up_par (T := T) (N := N) (δ := δ) j)
  rw [conjTranspose_mul, conjTranspose_mul, S.P_herm.eq] at h
  exact h.symm

lemma kick_par (j : ℕ) : S.P * D.kick T N δ j = D.kick T N δ j * S.P := by
  refine P_heis1 _ ?_
  rw [← Matrix.mul_assoc, D.Up_par, Matrix.mul_assoc, D.UpH_par, Matrix.mul_assoc]

/-! ### The twist of the kicks -/

/-- The pair `j` of kicks surrounds `t`. -/
def Act (T : ℝ) (N : ℕ) (δ t : ℝ) (j : ℕ) : Prop := xg T N δ j < t ∧ t < 2 * T - xg T N δ j

variable {β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β)

include hβ in
lemma kz_mid {t : ℝ} (h1 : t ≤ 2 * T) : kz T β t = ((kz T β t).re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, kz_im, max_eq_left (by linarith), min_eq_right hβ, neg_zero]

/-- The twist of the kicks `i, …, i+n-1` at a point inside the pair `i`. -/
lemma acc_act (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) {t : ℝ} : ∀ n i : ℕ, i + (n + 1) ≤ N →
    Act T N δ t i → ∃ l, i ≤ l ∧ l < i + (n + 1) ∧ Act T N δ t l ∧
      (l + 1 < i + (n + 1) → ¬ Act T N δ t (l + 1)) ∧
      acc (kel hT hβ).toContour S.H (jsR (trp T N δ (D.kick T N δ)) i (n + 1)) t =
        heis S.H (-((kz T β t).re : ℂ)) (D.Up T N δ (l + 1) * (D.Up T N δ i)ᴴ) := by
  intro n
  have hcj : ∀ i, i < N → Act T N δ t i →
      cj (kel hT hβ).toContour S.H (xg T N δ i) (2 * T - xg T N δ i) (D.kick T N δ i) t =
        heis S.H (-((kz T β t).re : ℂ)) (D.Up T N δ (i + 1) * (D.Up T N δ i)ᴴ) := by
    intro i hi hA
    have h0 := xg_pos hT hN hδ (T := T) i
    have hA' : xg T N δ i < t ∧ t < 2 * T - xg T N δ i := hA
    rw [cj, ite_eq_left hA', kick, heis_heis]
    congr 1
    change kz T β (xg T N δ i) - kz T β t + -(xg T N δ i : ℂ) = _
    rw [kz_fwd hβ h0.le (xg_lt_T hT hN hδ1 hi).le, kz_mid hβ (by linarith [hA.2]),
      Complex.ofReal_re]
    ring
  induction n with
  | zero =>
    intro i hi hA
    refine ⟨i, le_rfl, by omega, hA, fun h => absurd h (by omega), ?_⟩
    simp only [jsR, acc, trp, Matrix.one_mul]
    exact hcj i (by omega) hA
  | succ n ih =>
    intro i hi hA
    by_cases hB : Act T N δ t (i + 1)
    · obtain ⟨l, h1, h2, h3, h4, h5⟩ := ih (i + 1) (by omega) hB
      refine ⟨l, by omega, by omega, h3, fun h => h4 (by omega), ?_⟩
      rw [jsR, acc, h5]
      simp only [trp]
      rw [hcj i (by omega) hA, heis_mul_heis]
      congr 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (D.Up T N δ (i + 1)), D.Up_unit, Matrix.one_mul]
    · refine ⟨i, le_rfl, by omega, hA, fun _ => hB, ?_⟩
      rw [jsR, acc, acc_out]
      · simp only [trp, Matrix.one_mul]
        exact hcj i (by omega) hA
      · intro p hp h
        obtain ⟨j, hj, -, rfl⟩ := mem_jsR hp
        refine hB ?_
        rcases hj.eq_or_lt with rfl | hj
        · exact h
        · have := xg_lt (δ := δ) hT hN hj
          simp only [trp] at h
          exact ⟨this.trans h.1, by linarith [h.2]⟩

/-- **The twist of the kicks is that of the drive at a slightly earlier time**, evolved over the
    difference. -/
lemma twist_near (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℝ) : ∃ p : ℝ × ℝ,
    acc (kel hT hβ).toContour S.H (jsR (trp T N δ (D.kick T N δ)) 0 N) t =
      heis S.H p.1 (D.W p.2) ∧ |p.1| ≤ T / N ∧ |p.2 - (kz T β t).re| ≤ T / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hTN : 0 < T / N := div_pos hT hN'
  have hX : (kz T β t).re = max 0 (min t (2 * T - t)) := kz_re T β t
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h0 : xg T (M + 1) δ 0 ≤ T / (M + 1 : ℕ) := by
    unfold xg
    rw [Nat.cast_zero, zero_add]
    gcongr
    nlinarith
  by_cases hA : Act T (M + 1) δ t 0
  · obtain ⟨l, -, h2, h3, h4, h5⟩ := D.acc_act hT hβ hN hδ hδ1 M 0 (by omega) hA
    have hl0 := xg_pos hT hN hδ (T := T) l
    have hXl : (kz T β t).re = min t (2 * T - t) := by
      rw [hX]
      exact max_eq_right (le_min (by linarith [h3.1]) (by linarith [h3.2]))
    have hlt : xg T (M + 1) δ l < (kz T β t).re := by
      rw [hXl]; exact lt_min h3.1 (by linarith [h3.2])
    have hle : (kz T β t).re ≤ xg T (M + 1) δ l + T / (M + 1 : ℕ) := by
      by_cases hl : l + 1 < M + 1
      · have h6 := h4 (by omega)
        rw [← xg_succ hN, hXl]
        by_contra hc
        rw [not_le, lt_min_iff] at hc
        exact h6 ⟨hc.1, by linarith [hc.2]⟩
      · have hl' : l = M := by omega
        subst hl'
        have h7 : (kz T β t).re ≤ T := by
          rw [hXl]
          rcases le_total t T with h | h
          · exact (min_le_left _ _).trans h
          · exact (min_le_right _ _).trans (by linarith)
        have h8 : T ≤ xg T (l + 1) δ l + T / (l + 1 : ℕ) := by
          rw [← xg_succ hN]
          unfold xg
          rw [le_div_iff₀ hN']
          nlinarith
        exact h7.trans h8
    refine ⟨(xg T (M + 1) δ l - (kz T β t).re, xg T (M + 1) δ l), ?_, ?_, ?_⟩
    · rw [h5]
      simp only [Up, conjTranspose_one, Matrix.mul_one]
      rw [heis_heis]
      congr 1
      push_cast; ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · refine ⟨(0, 0), ?_, by simpa using hTN.le, ?_⟩
    · rw [acc_out, Complex.ofReal_zero, heis_zero, D.W_zero]
      intro p hp h
      obtain ⟨j, -, -, rfl⟩ := mem_jsR hp
      refine hA ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h
      · have := xg_lt (δ := δ) hT hN hj
        simp only [trp] at h
        exact ⟨this.trans h.1, by linarith [h.2]⟩
    · have h1 : (kz T β t).re ≤ T / (M + 1 : ℕ) := by
        rw [hX]
        refine max_le hTN.le ?_
        by_contra hc
        rw [not_le, lt_min_iff] at hc
        exact hA ⟨h0.trans_lt hc.1, by linarith [hc.2]⟩
      have h2 : 0 ≤ (kz T β t).re := by rw [hX]; exact le_max_left _ _
      rw [zero_sub, abs_neg, abs_of_nonneg h2]
      exact h1

/-- The twist of `J + 1` kicks with the offset `δ J`. -/
def tJ (δs : ℕ → ℝ) (J : ℕ) (t : ℝ) : Matrix S.N S.N ℂ :=
  acc (kel hT hβ).toContour S.H (jsR (trp T (J + 1) (δs J) (D.kick T (J + 1) (δs J))) 0 (J + 1)) t

/-- The twist of the drive along the contour. -/
def wd (T β : ℝ) (t : ℝ) : Matrix S.N S.N ℂ := D.W (kz T β t).re

/-- **The twists of the kicks converge to the twist of the drive.** -/
theorem twist_tendsto {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1) (t : ℝ) :
    Tendsto (fun J => D.tJ hT hβ δs J t) atTop (𝓝 (D.wd T β t)) := by
  choose p hp1 hp2 hp3 using fun J : ℕ =>
    D.twist_near hT hβ (Nat.succ_pos J) (hδs J).1 (hδs J).2 t
  have hz : Tendsto (fun J : ℕ => T / ((J + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun J => (p J).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun J => by rw [Real.norm_eq_abs]; exact hp2 J) hz
  have h2 : Tendsto (fun J => (p J).2) atTop (𝓝 (kz T β t).re) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun J => by rw [Real.norm_eq_abs]; exact hp3 J) hz)
  have hh := (differentiable_heat S.H).continuous
  have hc : Continuous fun q : ℝ × ℝ => heis S.H (q.1 : ℂ) (D.W q.2) := by
    unfold heis
    exact ((hh.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg).mul
      (D.W_cont.comp continuous_snd)).mul
        (hh.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))
  have h3 := (hc.tendsto (0, (kz T β t).re)).comp (h1.prodMk_nhds h2)
  simp only [Function.comp_def, Complex.ofReal_zero, heis_zero] at h3
  refine h3.congr fun J => ?_
  exact (hp1 J).symm

lemma acc_unit (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (t : ℝ) :
    (acc (kel hT hβ).toContour S.H (jsR (trp T N δ (D.kick T N δ)) 0 N) t)ᴴ *
      acc (kel hT hβ).toContour S.H (jsR (trp T N δ (D.kick T N δ)) 0 N) t = 1 := by
  obtain ⟨p, h, -, -⟩ := D.twist_near hT hβ hN hδ hδ1 t
  rw [h]
  exact heis_unit S.H_herm _ (D.W_unit _)

/-- The kicks of the drive on the fold, for `J + 1` times with the offset `δs J`. -/
def kJ {δs : ℕ → ℝ} (hδs : ∀ J, 0 < δs J ∧ δs J < 1) (J : ℕ) : Kicks (kel hT hβ) :=
  foldKicks hT hβ (J + 1) (δs J) (Nat.succ_pos J) (hδs J).1 (hδs J).2

end Drive

end

end ImpurityComplexity.Hyb
