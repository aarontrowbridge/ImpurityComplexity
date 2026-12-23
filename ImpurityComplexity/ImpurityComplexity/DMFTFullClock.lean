import ImpurityComplexity.DMFTFullDriven

/-!
# Driven couplings through a clock

A clock with states `0, …, N` that the kicks advance on the forward branch and set back on the
backward branch multiplies the operators of a system `A` by numbers `μ_α(j)` that depend on the
time. At large energy `E` of the states `j ≥ 1` the clock starts in the state `0`, and the Green's
function of `A` with the clock approaches `μ_α(j(σ)) μ̄_α'(j(σ')) K_A` (`clock_K`), for `β > 0`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-! ### The states of the clock -/

/-- The state `j`. -/
def ek (N j : ℕ) : Fin (N + 1) → ℂ := fun a => if a.val = j then 1 else 0

/-- The energies `0, E, …, E`. -/
def clH (N : ℕ) (E : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  diagonal fun a => if a.val = 0 then 0 else (E : ℂ)

/-- The energy of the state `j`. -/
def en (E : ℝ) (j : ℕ) : ℂ := if j = 0 then 0 else (E : ℂ)

lemma clH_herm (E : ℝ) : (clH N E).IsHermitian := by
  rw [Matrix.IsHermitian, clH, diagonal_conjTranspose]
  congr 1; funext a; simp only [Pi.star_apply]; split_ifs <;> simp

lemma heat_clH (E : ℝ) (z : ℂ) : heat (clH N E) z = diagonal fun a => exp (-(z * en E a.val)) := by
  have h : z • -clH N E = diagonal fun a : Fin (N + 1) => -(z * en E a.val) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [clH, en]
    · simp [clH, diagonal_apply_ne _ hij]
  rw [heat, h, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Complex.exp_eq_exp_ℂ]

lemma diag_ek (v : Fin (N + 1) → ℂ) (w : ℕ → ℂ) (h : ∀ a, v a = w a.val) (j : ℕ) :
    diagonal v *ᵥ ek N j = w j • ek N j := by
  funext a
  rw [mulVec_diagonal]
  simp only [ek, Pi.smul_apply, smul_eq_mul]
  split_ifs with ha
  · rw [h, ha]
  · simp

lemma heat_ek (E : ℝ) (z : ℂ) (j : ℕ) :
    heat (clH N E) z *ᵥ ek N j = exp (-(z * en E j)) • ek N j := by
  rw [heat_clH]
  exact diag_ek _ (fun j => exp (-(z * en E j))) (fun _ => rfl) j

/-- The unitary that exchanges the states `i` and `i + 1`. -/
def sw (N : ℕ) (i : Fin N) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := fun a b =>
  if a = Equiv.swap i.castSucc i.succ b then 1 else 0

lemma sw_unit (i : Fin N) : (sw N i)ᴴ * sw N i = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i.castSucc i.succ a)]
  · simp only [conjTranspose_apply, sw, ite_true, star_one, one_mul]
    simp only [(Equiv.swap i.castSucc i.succ).injective.eq_iff]
    rw [Matrix.one_apply]
  · intro c _ hc
    simp [conjTranspose_apply, sw, hc]
  · simp

lemma sw_ek {i : ℕ} (hi : i < N) : sw N ⟨i, hi⟩ *ᵥ ek N i = ek N (i + 1) := by
  funext a
  rw [mulVec, dotProduct, Finset.sum_eq_single (⟨i, by omega⟩ : Fin (N + 1))]
  · have h1 : (Equiv.swap (⟨i, hi⟩ : Fin N).castSucc (⟨i, hi⟩ : Fin N).succ) ⟨i, by omega⟩ =
        (⟨i + 1, by omega⟩ : Fin (N + 1)) := Equiv.swap_apply_left _ _
    simp only [sw, ek, h1, ite_true, mul_one, Fin.ext_iff]
  · intro b _ hb
    have : b.val ≠ i := fun h => hb (Fin.ext h)
    simp [ek, this]
  · simp

lemma sw_ek' (i : ℕ) (hi : i < N) : ext1 (sw N) i *ᵥ ek N i = ek N (i + 1) := by
  rw [ext1]
  split_ifs
  exact sw_ek hi

lemma norm_exp_real (x : ℝ) (E : ℝ) (j : ℕ) : ‖exp (-(I * x * en E j))‖ = 1 := by
  unfold en
  rw [Complex.norm_exp]
  split_ifs <;> simp

/-- A kick in the interaction picture advances the clock up to a phase. -/
lemma heis_sw (E x : ℝ) {i : ℕ} (hi : i < N) : ∃ c : ℂ, ‖c‖ = 1 ∧
    heis (clH N E) x (ext1 (sw N) i) *ᵥ ek N i = c • ek N (i + 1) := by
  refine ⟨exp (-(I * x * en E i)) * exp (-(I * ((-x : ℝ) : ℂ) * en E (i + 1))), ?_, ?_⟩
  · rw [norm_mul, norm_exp_real, norm_exp_real, one_mul]
  · rw [heis, ← mulVec_mulVec, ← mulVec_mulVec, heat_ek, mulVec_smul, mulVec_smul, sw_ek' i hi,
      heat_ek, smul_smul]
    congr 2
    push_cast; ring_nf

/-! ### The state along the contour -/

section
variable {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) {δ : ℝ}

/-- The state of the clock at the parameter `t`: the number of kick times passed. -/
def st (T : ℝ) (N : ℕ) (δ t : ℝ) : ℕ := by
  classical exact ((Finset.range N).filter fun j => Drive.Act T N δ t j).card

lemma st_eq {t : ℝ} {s : ℕ} (hs : s ≤ N) (h : ∀ j < N, Drive.Act T N δ t j ↔ j < s) :
    st T N δ t = s := by
  classical
  have : ((Finset.range N).filter fun j => Drive.Act T N δ t j) = Finset.range s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact (h j h1).mp h2
    · intro h1; exact ⟨by omega, (h j (by omega)).mpr h1⟩
  rw [st]
  convert Finset.card_range s

/-- **The twist of the kicks advances the clock** to the number of kick times passed. -/
lemma acc_clock (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E t : ℝ) : ∀ n i : ℕ, i + n ≤ N →
    ∃ (s : ℕ) (c : ℂ), i ≤ s ∧ s ≤ i + n ∧
      (∀ j, i ≤ j → j < i + n → (Drive.Act T N δ t j ↔ j < s)) ∧ ‖c‖ = 1 ∧
      acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) i n) t *ᵥ ek N i =
        c • ek N s := by
  intro n
  induction n with
  | zero =>
    intro i _
    exact ⟨i, 1, le_rfl, by omega, fun j h1 h2 => absurd h2 (by omega), by simp, by simp [jsR, acc]⟩
  | succ n ih =>
    intro i hi
    by_cases hA : Drive.Act T N δ t i
    · obtain ⟨s, c, h1, h2, h3, h4, h5⟩ := ih (i + 1) (by omega)
      have h0 := xg_pos hT hN hδ (T := T) i
      have hx : (kel hT hβ).z (xg T N δ i) - (kel hT hβ).z t =
          ((xg T N δ i - (kz T β t).re : ℝ) : ℂ) := by
        change kz T β (xg T N δ i) - kz T β t = _
        rw [kz_fwd hβ h0.le (xg_lt_T hT hN hδ1 (by omega)).le,
          Drive.kz_mid hβ (by linarith [hA.2]), Complex.ofReal_re]
        push_cast; ring
      obtain ⟨c', hc, hc'⟩ := heis_sw (N := N) E (xg T N δ i - (kz T β t).re) (i := i) (by omega)
      refine ⟨s, c' * c, by omega, by omega, fun j hj1 hj2 => ?_,
        by rw [norm_mul, hc, h4, one_mul], ?_⟩
      · rcases hj1.eq_or_lt with rfl | hj1
        · exact ⟨fun _ => by omega, fun _ => hA⟩
        · exact h3 j (by omega) (by omega)
      · have hA' : xg T N δ i < t ∧ t < 2 * T - xg T N δ i := hA
        rw [jsR, acc, ← mulVec_mulVec]
        have hcj : cj (kel hT hβ).toContour (clH N E) (trp T N δ (ext1 (sw N)) i).1
            (trp T N δ (ext1 (sw N)) i).2.1 (trp T N δ (ext1 (sw N)) i).2.2 t *ᵥ ek N i =
            c' • ek N (i + 1) := by
          simp only [trp]
          rw [cj, ite_eq_left hA', hx]
          exact hc'
        rw [hcj, mulVec_smul, h5, smul_smul]
    · refine ⟨i, 1, le_rfl, by omega, fun j hj1 hj2 => ⟨fun h => absurd ?_ hA, fun h => absurd h
        (by omega)⟩, by simp, ?_⟩
      · rcases hj1.eq_or_lt with rfl | hj1
        · exact h
        · have := xg_lt (δ := δ) hT hN hj1
          exact ⟨this.trans h.1, by linarith [h.2]⟩
      · rw [acc_out, one_mulVec, one_smul]
        intro p hp h
        obtain ⟨j, hj, -, rfl⟩ := mem_jsR hp
        refine hA ?_
        rcases hj.eq_or_lt with rfl | hj
        · exact h
        · have := xg_lt (δ := δ) hT hN hj
          simp only [trp] at h
          exact ⟨this.trans h.1, by linarith [h.2]⟩

/-- The number `μ(j)` in the state `j`. -/
def mk (N : ℕ) (μ : ℕ → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := diagonal fun a => μ a.val

lemma cj_clH_unit (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E t : ℝ) {i : ℕ} (hi : i < N) :
    (cj (kel hT hβ).toContour (clH N E) (xg T N δ i) (2 * T - xg T N δ i) (ext1 (sw N) i) t)ᴴ *
      cj (kel hT hβ).toContour (clH N E) (xg T N δ i) (2 * T - xg T N δ i) (ext1 (sw N) i) t =
        1 := by
  unfold cj
  split_ifs with hA
  · have h0 := xg_pos hT hN hδ (T := T) i
    have hx : (kel hT hβ).z (xg T N δ i) - (kel hT hβ).z t =
        ((xg T N δ i - (kz T β t).re : ℝ) : ℂ) := by
      change kz T β (xg T N δ i) - kz T β t = _
      rw [kz_fwd hβ h0.le (xg_lt_T hT hN hδ1 hi).le,
        Drive.kz_mid hβ (by linarith [hA.2]), Complex.ofReal_re]
      push_cast; ring
    rw [hx]
    exact heis_unit (clH_herm E) _ (ext1_unit N sw_unit i)
  · simp

lemma acc_clH_unit' (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E t : ℝ) : ∀ n i, i + n ≤ N →
    (acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) i n) t)ᴴ *
      acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) i n) t = 1
  | 0, i, _ => by simp [jsR, acc]
  | n + 1, i, hi => by
    rw [jsR, acc]
    exact Drive.mul_unit (acc_clH_unit' hN hδ hδ1 E t n (i + 1) (by omega))
      (cj_clH_unit hT hβ hN hδ hδ1 E t (by omega))

lemma acc_clH_unit (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E t : ℝ) :
    (acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t)ᴴ *
      acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t = 1 :=
  acc_clH_unit' hT hβ hN hδ hδ1 E t N 0 (by omega)

/-- **In the state `0` the twisted operator of the clock is the number** `μ(j(t))`. -/
lemma clock_eigen (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) (E : ℝ) (μ : ℕ → ℂ) (t : ℝ) (z : ℂ) :
    let w := acc (kel hT hβ).toContour (clH N E) (jsR (trp T N δ (ext1 (sw N))) 0 N) t
    heis (clH N E) z (wᴴ * mk N μ * w) *ᵥ ek N 0 = μ (st T N δ t) • ek N 0 := by
  intro w
  obtain ⟨s, c, -, h2, h3, h4, h5⟩ := acc_clock hT hβ hN hδ hδ1 E t N 0 (by omega)
  have hst : st T N δ t = s := st_eq (by omega) fun j hj => h3 j (by omega) (by omega)
  have hw := acc_clH_unit hT hβ hN hδ hδ1 E t
  have hc : c ≠ 0 := by intro h; rw [h, norm_zero] at h4; exact zero_ne_one h4
  have h6 : wᴴ *ᵥ ek N s = c⁻¹ • ek N 0 := by
    have h7 : wᴴ *ᵥ (w *ᵥ ek N 0) = ek N 0 := by
      rw [mulVec_mulVec]
      change (_ᴴ * _) *ᵥ ek N 0 = _
      rw [hw, one_mulVec]
    rw [show w *ᵥ ek N 0 = c • ek N s from h5, mulVec_smul] at h7
    rw [← h7, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h0 : ∀ z : ℂ, heat (clH N E) z *ᵥ ek N 0 = ek N 0 := fun z => by
    rw [heat_ek]; simp [en]
  have h8 : w *ᵥ ek N 0 = c • ek N s := h5
  have h9 : mk N μ *ᵥ ek N s = μ s • ek N s := diag_ek _ μ (fun _ => rfl) s
  rw [heis, ← mulVec_mulVec, h0, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h8, hst]
  simp only [mulVec_smul, h9, h6, h0, smul_smul]
  congr 1
  field_simp

end

end

end ImpurityComplexity.Hyb
