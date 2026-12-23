import ImpurityComplexity.JiangDepth
import ImpurityComplexity.DMFTStability
import Mathlib.Data.Pi.Interval

/-!
# Thermal recursion and the exponential moment of the capped depth

Section 6.1 and Appendix B.4 of Jiang et al. In the Gibbs state the commutator term is bounded by
an entropy term (`thermal_commutator`, Lemma 6.1), so the weighted joint occupations obey the
thermal recursion (`thermal_recursion`, Lemma 6.2). Its solution (`recursion_solution`,
Lemma B.2) bounds the exponential moment of the capped depth (`thermal_moment`, Theorem 6.3).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Gibbs state `ρ_β = e^{-βH} / Tr e^{-βH}`. -/
noncomputable def gibbs (H : Matrix n n ℂ) (β : ℝ) : Matrix n n ℂ :=
  ((heat H β).trace)⁻¹ • heat H β

lemma spectral {H : Matrix n n ℂ} (hH : H.IsHermitian) : ∃ V : Matrix n n ℂ,
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ H = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ ∧
      ∀ z : ℂ, heat H z = V * diagonal (fun i => Complex.exp (-z * hH.eigenvalues i)) * Vᴴ := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have h1 : Vᴴ * V = 1 := mul_eq_one_comm.mp h2
  have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv h2
  have hs : H = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨V, h1, h2, hs, fun z => ?_⟩
  have he : z • -H = V * diagonal (fun i => -z * hH.eigenvalues i) * V⁻¹ := by
    have hd : (diagonal fun i => -z * (hH.eigenvalues i : ℂ)) =
        (-z) • diagonal fun i => (hH.eigenvalues i : ℂ) := by
      rw [← diagonal_smul]; rfl
    rw [hinv, hd, Matrix.mul_smul, Matrix.smul_mul, ← hs, smul_neg, neg_smul]
  rw [heat, he, Matrix.exp_conj _ _ ⟨⟨V, Vᴴ, h2, h1⟩, rfl⟩, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The Boltzmann weights `p_a = e^{-βλ_a} / Σ_b e^{-βλ_b}`. -/
noncomputable def boltz {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (a : n) : ℝ :=
  Real.exp (-(β * hH.eigenvalues a)) / ∑ b, Real.exp (-(β * hH.eigenvalues b))

lemma trace_conj {V : Matrix n n ℂ} (h1 : Vᴴ * V = 1) (D : Matrix n n ℂ) :
    (V * D * Vᴴ).trace = D.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma boltz_pos [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (a : n) :
    0 < boltz hH β a :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

lemma sum_boltz [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    ∑ a, boltz hH β a = 1 := by
  simp only [boltz]
  rw [← Finset.sum_div, div_self
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']

lemma boltz_ratio {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (a b : n) :
    boltz hH β b = boltz hH β a * Real.exp (-(β * (hH.eigenvalues b - hH.eigenvalues a))) := by
  simp only [boltz]
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2; ring

lemma gibbs_spectral {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) : ∃ V : Matrix n n ℂ,
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ H = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ ∧
      gibbs H β = V * diagonal (fun a => (boltz hH β a : ℂ)) * Vᴴ := by
  obtain ⟨V, h1, h2, hs, hz⟩ := spectral hH
  refine ⟨V, h1, h2, hs, ?_⟩
  have hb : heat H β = V * diagonal (fun a => (Real.exp (-(β * hH.eigenvalues a)) : ℂ)) * Vᴴ := by
    rw [hz]; congr 2; funext a; push_cast; ring_nf
  have ht : (heat H β).trace = ((∑ b, Real.exp (-(β * hH.eigenvalues b)) : ℝ) : ℂ) := by
    rw [hb, trace_conj h1, trace_diagonal]
    push_cast; rfl
  rw [gibbs, ht, hb, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3; funext a
  simp only [boltz, Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma gibbs_eq [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    ∃ S : Matrix n n ℂ, gibbs H β = S * Sᴴ := by
  obtain ⟨V, -, -, -, hg⟩ := gibbs_spectral hH β
  refine ⟨V * diagonal (fun a => (√(boltz hH β a) : ℂ)), ?_⟩
  rw [hg, conjTranspose_mul, diagonal_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _) Vᴴ, diagonal_mul_diagonal]
  congr 3; funext a
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (boltz_pos hH β a).le]

lemma trace_gibbs [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbs H β).trace = 1 := by
  obtain ⟨V, h1, -, -, hg⟩ := gibbs_spectral hH β
  rw [hg, trace_conj h1, trace_diagonal]
  exact_mod_cast sum_boltz hH β

/-- The log-sum inequality, i.e. Jensen's inequality for `exp`. -/
lemma log_sum_le {ι : Type*} (s : Finset ι) (c t : ι → ℝ) (β : ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hX : 0 < ∑ i ∈ s, c i) :
    -(β * ∑ i ∈ s, c i * t i) ≤
      (∑ i ∈ s, c i) * Real.log ((∑ i ∈ s, c i * Real.exp (-(β * t i))) / ∑ i ∈ s, c i) := by
  set X := ∑ i ∈ s, c i
  have hw : ∀ i ∈ s, 0 ≤ c i / X := fun i hi => div_nonneg (hc i hi) hX.le
  have hw1 : ∑ i ∈ s, c i / X = 1 := by rw [← Finset.sum_div, div_self hX.ne']
  have J := convexOn_exp.map_sum_le hw hw1 (p := fun i => -(β * t i))
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at J
  have e1 : ∑ i ∈ s, c i / X * -(β * t i) = -(β * ∑ i ∈ s, c i * t i) / X := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, c i / X * Real.exp (-(β * t i)) =
      (∑ i ∈ s, c i * Real.exp (-(β * t i))) / X := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at J
  have hY := lt_of_lt_of_le (Real.exp_pos _) J
  have h := (Real.le_log_iff_exp_le hY).mpr J
  rw [div_le_iff₀ hX] at h
  linarith

/-- **Lemma 6.1 (thermal commutator estimate).** For the Gibbs state and any `A` with
    `A A† ≤ 1`, `-Re Tr (ρ A† [H, A]) ≤ (x/β) log(1/x)` with `x = Tr (ρ A† A)`. -/
theorem thermal_commutator [Nonempty n] {H A : Matrix n n ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 < β) (hA : (1 - A * Aᴴ).PosSemidef) :
    -(gibbs H β * (Aᴴ * (H * A - A * H))).trace.re ≤
      (gibbs H β * (Aᴴ * A)).trace.re / β * Real.log (1 / (gibbs H β * (Aᴴ * A)).trace.re) := by
  obtain ⟨V, h1, h2, hs, hg⟩ := gibbs_spectral hH β
  set lam := hH.eigenvalues
  set p := boltz hH β
  have htr : ∀ X : Matrix n n ℂ, (gibbs H β * X).trace = ∑ a, (p a : ℂ) * (Vᴴ * X * V) a a := by
    intro X
    have e : V * diagonal (fun a => (p a : ℂ)) * Vᴴ * X =
        V * (diagonal (fun a => (p a : ℂ)) * (Vᴴ * X)) := by simp only [Matrix.mul_assoc]
    rw [hg, e, trace_mul_comm, Matrix.mul_assoc]
    simp only [trace, Matrix.diag, diagonal_mul]
  set B := Vᴴ * A * V
  have e1 : Vᴴ * (Aᴴ * A) * V = Bᴴ * B := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, h2, Matrix.one_mul]
  have e2 : Vᴴ * (A * Aᴴ) * V = B * Bᴴ := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, h2, Matrix.one_mul]
  set Λ : Matrix n n ℂ := diagonal fun i => (lam i : ℂ)
  have k1 : Bᴴ * Λ * B = Vᴴ * Aᴴ * H * A * V := by
    rw [hs]; simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have k2 : Bᴴ * B * Λ = Vᴴ * Aᴴ * A * H * V := by
    rw [hs]; simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, h2, Matrix.one_mul, h1, Matrix.mul_one]
  have e3 : Vᴴ * (Aᴴ * (H * A - A * H)) * V = Bᴴ * (Λ * B - B * Λ) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc Bᴴ Λ B, ← Matrix.mul_assoc Bᴴ B Λ, k1, k2]
    simp only [Matrix.mul_assoc]
  have d1 : ∀ a, (Bᴴ * B) a a = ((∑ b, Complex.normSq (B b a) : ℝ) : ℂ) := by
    intro a
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    push_cast
    exact Finset.sum_congr rfl fun b _ => Complex.normSq_eq_conj_mul_self.symm
  have d2 : ∀ a, (B * Bᴴ) a a = ((∑ b, Complex.normSq (B a b) : ℝ) : ℂ) := by
    intro a
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    push_cast
    exact Finset.sum_congr rfl fun b _ => (Complex.mul_conj _)
  have d3 : ∀ a, (Bᴴ * (Λ * B - B * Λ)) a a =
      ((∑ b, Complex.normSq (B b a) * (lam b - lam a) : ℝ) : ℂ) := by
    intro a
    have hc : Λ * B - B * Λ = Matrix.of fun i j => ((lam i : ℂ) - lam j) * B i j := by
      ext i j
      simp only [Λ, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.of_apply]
      ring
    rw [hc]
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Matrix.of_apply]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; ring
  set c : n × n → ℝ := fun ab => p ab.1 * Complex.normSq (B ab.2 ab.1)
  set t : n × n → ℝ := fun ab => lam ab.2 - lam ab.1
  have hx : (gibbs H β * (Aᴴ * A)).trace.re = ∑ ab, c ab := by
    rw [htr, e1, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d1, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  have hΔ : (gibbs H β * (Aᴴ * (H * A - A * H))).trace.re = ∑ ab, c ab * t ab := by
    rw [htr, e3, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [d3, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hy : ∑ ab, c ab * Real.exp (-(β * t ab)) ≤ 1 := by
    have e : ∑ ab, c ab * Real.exp (-(β * t ab)) = ∑ a, p a * ∑ b, Complex.normSq (B a b) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c, t]
      rw [show p b = p a * Real.exp (-(β * (lam b - lam a))) from boltz_ratio hH β a b]; ring
    have hle : ∀ a, ∑ b, Complex.normSq (B a b) ≤ 1 := by
      intro a
      have hP := (hA.conjTranspose_mul_mul_same V).diag_nonneg (i := a)
      have e : Vᴴ * (1 - A * Aᴴ) * V = 1 - B * Bᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, e2]
      rw [e] at hP
      have := (Complex.nonneg_iff.mp hP).1
      rw [Matrix.sub_apply, Complex.sub_re, d2, Complex.ofReal_re, one_apply_eq,
        Complex.one_re] at this
      linarith
    rw [e]
    calc ∑ a, p a * ∑ b, Complex.normSq (B a b) ≤ ∑ a, p a * 1 :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hle a) (boltz_pos hH β a).le
      _ = 1 := by simp only [mul_one]; exact sum_boltz hH β
  have hc : ∀ ab ∈ (Finset.univ : Finset (n × n)), 0 ≤ c ab := fun ab _ =>
    mul_nonneg (boltz_pos hH β _).le (Complex.normSq_nonneg _)
  rw [hx, hΔ]
  rcases (Finset.sum_nonneg hc).eq_or_lt with h0 | hpos
  · have hz : ∀ ab ∈ (Finset.univ : Finset (n × n)), c ab = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hc).mp h0.symm
    rw [Finset.sum_eq_zero fun ab hab => by rw [hz ab hab, zero_mul], ← h0]
    simp
  · have hJ := log_sum_le Finset.univ c t β hc hpos
    have hnn : ∀ ab ∈ (Finset.univ : Finset (n × n)), 0 ≤ c ab * Real.exp (-(β * t ab)) :=
      fun ab hab => mul_nonneg (hc ab hab) (Real.exp_pos _).le
    have hY : 0 < ∑ ab, c ab * Real.exp (-(β * t ab)) := by
      refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun h => ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm
      have : ∑ ab, c ab = 0 := Finset.sum_eq_zero fun ab hab => by
        rcases mul_eq_zero.mp (hz ab hab) with h | h
        · exact h
        · exact absurd h (Real.exp_pos _).ne'
      linarith
    have hlog : Real.log ((∑ ab, c ab * Real.exp (-(β * t ab))) / ∑ ab, c ab) ≤
        Real.log (1 / ∑ ab, c ab) :=
      Real.log_le_log (div_pos hY hpos) (div_le_div_of_nonneg_right hy hpos.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]

section Solution

variable {L : ℕ}

/-- `P(s) = Π_ℓ c_ℓ^{s_ℓ} / s_ℓ!`. -/
noncomputable def pois (c : Fin (L + 1) → ℝ) (s : Fin (L + 1) → ℕ) : ℝ :=
  ∏ ℓ, c ℓ ^ s ℓ / (s ℓ).factorial

lemma pois_nonneg {c : Fin (L + 1) → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) (s : Fin (L + 1) → ℕ) :
    0 ≤ pois c s :=
  Finset.prod_nonneg fun ℓ _ => div_nonneg (pow_nonneg (hc ℓ) _) (Nat.cast_nonneg _)

lemma pois_zero (c : Fin (L + 1) → ℝ) : pois c 0 = 1 := by simp [pois]

lemma pois_sub (c : Fin (L + 1) → ℝ) (s : Fin (L + 1) → ℕ) (ℓ : Fin (L + 1)) (hs : 0 < s ℓ) :
    c ℓ * pois c (s - Pi.single ℓ 1) = s ℓ * pois c s := by
  rw [pois, pois, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ)]
  have e : ∏ k ∈ Finset.univ.erase ℓ, c k ^ (s - Pi.single ℓ 1 : Fin (L + 1) → ℕ) k /
      ((s - Pi.single ℓ 1 : Fin (L + 1) → ℕ) k).factorial =
      ∏ k ∈ Finset.univ.erase ℓ, c k ^ s k / (s k).factorial :=
    Finset.prod_congr rfl fun k hk => by
      rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), Nat.sub_zero]
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m, s ℓ = m + 1 := ⟨s ℓ - 1, by omega⟩
  have hl : (s - Pi.single ℓ 1 : Fin (L + 1) → ℕ) ℓ = m := by
    rw [Pi.sub_apply, Pi.single_eq_same]; omega
  rw [hl, hm, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Eq. (B.17).** -/
lemma sum_pois (ω c : Fin (L + 1) → ℝ) (s : Fin (L + 1) → ℕ) :
    ∑ ℓ, (if 0 < s ℓ then ω ℓ * c ℓ * pois c (s - Pi.single ℓ 1) else 0) =
      (∑ ℓ, (s ℓ : ℝ) * ω ℓ) * pois c s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs with h
  · rw [mul_assoc, pois_sub c s ℓ h]; ring
  · have : s ℓ = 0 := by omega
    simp [this]

/-- **Lemma B.2 (solution of the recursion).** If `α_q F_q ≤ Σ_{ℓ : q_ℓ > 0} ω_ℓ c_ℓ F_{q-e_ℓ} +
    α_q w_q` for `q ≠ 0` and `F_0 ≤ 1 = w_0`, then `F_q ≤ Σ_{r ≤ q} w_r P(q - r)`. -/
theorem recursion_solution (ω c : Fin (L + 1) → ℝ) (hω : ∀ ℓ, 0 < ω ℓ) (hc : ∀ ℓ, 0 ≤ c ℓ)
    (w F : (Fin (L + 1) → ℕ) → ℝ) (hw : ∀ r, 0 ≤ w r) (hw0 : w 0 = 1) (hF0 : F 0 ≤ 1)
    (hF : ∀ q, q ≠ 0 → (∑ ℓ, (q ℓ : ℝ) * ω ℓ) * F q ≤
      ∑ ℓ, (if 0 < q ℓ then ω ℓ * c ℓ * F (q - Pi.single ℓ 1) else 0) +
        (∑ ℓ, (q ℓ : ℝ) * ω ℓ) * w q) (q : Fin (L + 1) → ℕ) :
    F q ≤ ∑ r ∈ Finset.Iic q, w r * pois c (q - r) := by
  have hnn : ∀ q r, 0 ≤ w r * pois c (q - r) := fun q r => mul_nonneg (hw r) (pois_nonneg hc _)
  induction' hN : ∑ ℓ, q ℓ using Nat.strong_induction_on with N ih generalizing q
  by_cases hq : q = 0
  · subst hq
    refine hF0.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun r => w r * pois c (0 - r)) (fun r _ => hnn 0 r) (Finset.mem_Iic.mpr le_rfl)))
    have h00 : (0 : Fin (L + 1) → ℕ) - 0 = 0 := by funext k; simp
    rw [h00, hw0, pois_zero, mul_one]
  set α := ∑ ℓ, (q ℓ : ℝ) * ω ℓ with hα
  obtain ⟨ℓ0, hℓ0⟩ := Function.ne_iff.mp hq
  have hαpos : 0 < α := by
    refine lt_of_lt_of_le (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hℓ0) (hω ℓ0))
      (Finset.single_le_sum (f := fun ℓ => (q ℓ : ℝ) * ω ℓ)
        (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hω ℓ).le) (Finset.mem_univ ℓ0))
  have h2 : ∑ ℓ, (if 0 < q ℓ then ω ℓ * c ℓ * F (q - Pi.single ℓ 1) else 0) ≤
      ∑ ℓ, (if 0 < q ℓ then ω ℓ * c ℓ *
        ∑ r ∈ Finset.Iic (q - Pi.single ℓ 1), w r * pois c (q - Pi.single ℓ 1 - r) else 0) := by
    refine Finset.sum_le_sum fun ℓ _ => ?_
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left (ih _ ?_ _ rfl) (mul_nonneg (hω ℓ).le (hc ℓ))
      rw [← hN]
      refine Finset.sum_lt_sum (fun k _ => by simp only [Pi.sub_apply]; omega)
        ⟨ℓ, Finset.mem_univ _, ?_⟩
      rw [Pi.sub_apply, Pi.single_eq_same]; omega
    · exact le_rfl
  have h3 : ∑ ℓ, (if 0 < q ℓ then ω ℓ * c ℓ *
      ∑ r ∈ Finset.Iic (q - Pi.single ℓ 1), w r * pois c (q - Pi.single ℓ 1 - r) else 0) =
      ∑ r ∈ Finset.Iic q, w r * ((∑ ℓ, ((q - r) ℓ : ℝ) * ω ℓ) * pois c (q - r)) := by
    simp only [← sum_pois, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs with h
    · simp only [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      have hs : (Finset.Iic q).filter (fun r => 0 < (q - r) ℓ) =
          Finset.Iic (q - Pi.single ℓ 1) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Iic, Pi.le_def, Pi.sub_apply]
        constructor
        · rintro ⟨h1, h2⟩ k
          by_cases hk : k = ℓ
          · subst hk; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hk]; exact h1 k
        · intro h1
          refine ⟨fun k => ?_, ?_⟩
          · have := h1 k; omega
          · have := h1 ℓ; rw [Pi.single_eq_same] at this; omega
      rw [hs]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : q - r - Pi.single ℓ 1 = q - Pi.single ℓ 1 - r := by
        funext k; simp only [Pi.sub_apply]; omega
      rw [this]; ring
    · refine (Finset.sum_eq_zero fun r _ => ?_).symm
      rw [ite_eq_right (by simp only [Pi.sub_apply]; omega), mul_zero]
  have h4 : ∑ r ∈ Finset.Iic q, w r * ((∑ ℓ, ((q - r) ℓ : ℝ) * ω ℓ) * pois c (q - r)) + α * w q ≤
      α * ∑ r ∈ Finset.Iic q, w r * pois c (q - r) := by
    have e : ∀ r ∈ Finset.Iic q, w r * ((∑ ℓ, ((q - r) ℓ : ℝ) * ω ℓ) * pois c (q - r)) =
        α * (w r * pois c (q - r)) - w r * (∑ ℓ, (r ℓ : ℝ) * ω ℓ) * pois c (q - r) := by
      intro r hr
      have hle := Pi.le_def.mp (Finset.mem_Iic.mp hr)
      have : ∑ ℓ, ((q - r) ℓ : ℝ) * ω ℓ = α - ∑ ℓ, (r ℓ : ℝ) * ω ℓ := by
        rw [hα, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Pi.sub_apply, Nat.cast_sub (hle ℓ)]; ring
      rw [this]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hq' := Finset.single_le_sum (f := fun r => w r * (∑ ℓ, (r ℓ : ℝ) * ω ℓ) * pois c (q - r))
      (fun r _ => mul_nonneg (mul_nonneg (hw r) (Finset.sum_nonneg fun ℓ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hω ℓ).le)) (pois_nonneg hc _))
      (Finset.mem_Iic.mpr (le_refl q))
    have hqq : q - q = 0 := by funext k; simp
    rw [hqq, pois_zero, mul_one] at hq'
    rw [← hα] at hq'
    linarith
  have h5 := (hF q hq).trans (add_le_add (h2.trans (le_of_eq h3)) le_rfl)
  exact le_of_mul_le_mul_left (h5.trans h4) hαpos

lemma double_sum_le (w P : (Fin (L + 1) → ℕ) → ℝ) (hw : ∀ r, 0 ≤ w r) (hP : ∀ s, 0 ≤ P s)
    (Q : Fin (L + 1) → ℕ) :
    ∑ q ∈ Finset.Iic Q, ∑ r ∈ Finset.Iic q, w r * P (q - r) ≤
      (∑ r ∈ Finset.Iic Q, w r) * ∑ s ∈ Finset.Iic Q, P s := by
  rw [Finset.sum_mul, Finset.sum_comm' (t' := Finset.Iic Q)
    (s' := fun r => (Finset.Iic Q).filter (r ≤ ·))]
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw r)
    have hinj : ∀ x ∈ (Finset.Iic Q).filter (r ≤ ·), ∀ y ∈ (Finset.Iic Q).filter (r ≤ ·),
        x - r = y - r → x = y := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      funext ℓ
      have := congrFun hxy ℓ
      have := hx' ℓ
      have := hy' ℓ
      simp only [Pi.sub_apply] at *
      omega
    rw [← Finset.sum_image (f := P) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => hP s)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    have hx' := Finset.mem_Iic.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Iic.mpr fun ℓ => le_trans (Nat.sub_le _ _) (hx' ℓ)
  · intro q r
    simp only [Finset.mem_Iic, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h2.trans h1⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩⟩

lemma sum_pois_le {c : Fin (L + 1) → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) (Q : Fin (L + 1) → ℕ) :
    ∑ s ∈ Finset.Iic Q, pois c s ≤ Real.exp (∑ ℓ, c ℓ) := by
  have e : Finset.Iic Q = Fintype.piFinset fun ℓ => Finset.Iic (Q ℓ) := rfl
  rw [e]
  simp only [pois]
  rw [← Finset.prod_univ_sum (t := fun ℓ => Finset.Iic (Q ℓ))
    (f := fun ℓ k => c ℓ ^ k / (k.factorial : ℝ)), Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun ℓ _ => Finset.sum_nonneg fun k _ =>
    div_nonneg (pow_nonneg (hc ℓ) _) (Nat.cast_nonneg _)) (fun ℓ _ => ?_)
  rw [← Nat.range_succ_eq_Iic]
  exact Real.sum_le_exp_of_nonneg (hc ℓ) _

end Solution

lemma xlog_le {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x * Real.log (1 / x) ≤ t * x + Real.exp (-t - 1) := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul, mul_zero, zero_add]; positivity
  · have h1 := Real.add_one_le_exp (Real.log (1 / x) - t - 1)
    have e : Real.exp (Real.log (1 / x) - t - 1) = Real.exp (-t - 1) / x := by
      rw [show Real.log (1 / x) - t - 1 = Real.log (1 / x) + (-t - 1) by ring, Real.exp_add,
        Real.exp_log (by positivity)]
      field_simp
    rw [e, le_div_iff₀ hpos] at h1
    linarith

namespace DepthModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (M : DepthModel n ι)

lemma bathH_herm : M.bathH.IsHermitian := by
  rw [IsHermitian, bathH]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [M.E_herm.apply i j]

lemma hybH_herm : M.hybH.IsHermitian := by
  rw [IsHermitian, hybH]
  simp only [conjTranspose_sum, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose]
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

lemma H_herm : M.H.IsHermitian := (M.K_herm.add M.bathH_herm).add M.hybH_herm

lemma ξ_nonneg [Nonempty n] (ℓ : Fin (M.L + 1)) : 0 ≤ M.ξ ℓ := by
  set x := Classical.arbitrary n
  have h1 := (Complex.nonneg_iff.mp ((M.X_le ℓ).diag_nonneg (i := x))).1
  have h2 : 0 ≤ ((∑ i ∈ Finset.univ.filter (M.band · = ℓ), (M.X i)ᴴ * M.X i) x x).re := by
    rw [Matrix.sum_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (M.X i)).diag_nonneg).1
  rw [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, one_apply_eq] at h1
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re] at h1
  linarith

variable (h : ℕ → ℝ)

/-- The thermal error term `Err_q = (e^{-1}/β) e^{-βα_q/8} Σ_{I∼q} e^{2λh(I)}`, Eq. (6.7). -/
noncomputable def Err (β : ℝ) (q : Fin (M.L + 1) → ℕ) : ℝ :=
  Real.exp (-1) / β * Real.exp (-(β * M.α q / 8)) *
    ∑ I ∈ Finset.univ.filter (M.prof · = q), Real.exp (M.hI h I / 2)

lemma F_nonneg {ρ S : Matrix n n ℂ} (hρ : ρ = S * Sᴴ) (q : Fin (M.L + 1) → ℕ) : 0 ≤ M.F h ρ q :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Real.exp_pos _).le (M.occI_nonneg ρ hρ I)

lemma ωl_pos (ℓ : Fin (M.L + 1)) : 0 < M.ωl ℓ := mul_pos (pow_pos two_pos _) M.ω_pos

lemma α_nonneg (q : Fin (M.L + 1) → ℕ) : 0 ≤ M.α q :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (M.ωl_pos ℓ).le

/-- **Lemma 6.2 (thermal recursion).** -/
theorem thermal_recursion [Nonempty n] {β : ℝ} (hβ : 0 < β) (hh1 : h 1 = 0)
    (hh : ∀ d, |h (d + 1) - h d| ≤ 1) (q : Fin (M.L + 1) → ℕ) :
    M.α q * M.F h (gibbs M.H β) q ≤
      8 * ∑ ℓ, (if 0 < q ℓ then
        M.ξ ℓ / M.ωl ℓ * M.F h (gibbs M.H β) (q - Pi.single ℓ 1) else 0) + 4 * M.Err h β q := by
  set ρ := gibbs M.H β with hρdef
  obtain ⟨S, hS⟩ := gibbs_eq M.H_herm β
  have hr := M.recursion h ρ hS hh1 hh q
  set Y := ∑ ℓ, (if 0 < q ℓ then M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun ℓ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (M.ξ_nonneg ℓ) (M.ωl_pos ℓ).le) (M.F_nonneg h hS _)
    · exact le_rfl
  have hα := M.α_nonneg q
  have hF := M.F_nonneg h hS q
  have h61 : -∑ I ∈ Finset.univ.filter (M.prof · = q), Real.exp (M.hI h I / 2) * M.Δ ρ I ≤
      M.α q / 8 * M.F h ρ q + M.Err h β q := by
    rw [← Finset.sum_neg_distrib, F, Err, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    have e1 := thermal_commutator M.H_herm hβ (M.one_sub_A_AH I)
    have e2 := xlog_le (M.occI_nonneg ρ hS I) (β * M.α q / 8)
    have hx : (gibbs M.H β * ((M.A I)ᴴ * M.A I)).trace.re = M.occI ρ I := rfl
    have hΔ : (gibbs M.H β * ((M.A I)ᴴ * (M.H * M.A I - M.A I * M.H))).trace.re = M.Δ ρ I :=
      rfl
    rw [hx, hΔ] at e1
    have e4 : Real.exp (-(β * M.α q / 8) - 1) = Real.exp (-1) * Real.exp (-(β * M.α q / 8)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e4] at e2
    have e3 : -(M.Δ ρ I) ≤
        M.α q / 8 * M.occI ρ I + Real.exp (-1) / β * Real.exp (-(β * M.α q / 8)) := by
      calc -(M.Δ ρ I) ≤ M.occI ρ I / β * Real.log (1 / M.occI ρ I) := e1
        _ = (M.occI ρ I * Real.log (1 / M.occI ρ I)) / β := by ring
        _ ≤ (β * M.α q / 8 * M.occI ρ I + Real.exp (-1) * Real.exp (-(β * M.α q / 8))) / β :=
          div_le_div_of_nonneg_right e2 hβ.le
        _ = _ := by field_simp
    have hpos := (Real.exp_pos (M.hI h I / 2)).le
    nlinarith [mul_le_mul_of_nonneg_left e3 hpos]
  have hsq : √(M.α q * M.F h ρ q) * √Y ≤ M.α q * M.F h ρ q / 8 + 2 * Y := by
    have h0 := sq_nonneg (√(M.α q * M.F h ρ q) - 4 * √Y)
    have e1 := Real.sq_sqrt (mul_nonneg hα hF)
    have e2 := Real.sq_sqrt hY
    nlinarith
  linarith

/-- `η = Σ_i exp(-βω_{ℓ(i)}/8 + h_{d(i)}/2)`, Eq. (6.14). -/
noncomputable def η (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-(β * M.ωl (M.band i) / 8) + h (M.depth i) / 2)

lemma prof_le (I : Finset ι) : M.prof I ≤ fun ℓ => (Finset.univ.filter (M.band · = ℓ)).card :=
  fun _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))

lemma prof_ne_zero {I : Finset ι} (hI : I.Nonempty) : M.prof I ≠ 0 := by
  obtain ⟨i, hi⟩ := hI
  intro h0
  have h1 := congrFun h0 (M.band i)
  simp only [prof, Pi.zero_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  exact h1 hi rfl

lemma α_pos {q : Fin (M.L + 1) → ℕ} (hq : q ≠ 0) : M.ω ≤ M.α q := by
  obtain ⟨ℓ0, hℓ0⟩ := Function.ne_iff.mp hq
  have h1 : M.ω ≤ (q ℓ0 : ℝ) * M.ωl ℓ0 := by
    have : (1 : ℝ) ≤ q ℓ0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hℓ0
    have h2 : M.ω ≤ M.ωl ℓ0 := le_mul_of_one_le_left M.ω_pos.le (one_le_pow₀ (by norm_num))
    nlinarith [M.ω_pos]
  exact h1.trans (Finset.single_le_sum (f := fun ℓ => (q ℓ : ℝ) * M.ωl ℓ)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (M.ωl_pos ℓ).le) (Finset.mem_univ ℓ0))

lemma F_zero_le [Nonempty n] (β : ℝ) : M.F h (gibbs M.H β) 0 ≤ 1 := by
  have hs : Finset.univ.filter (M.prof · = 0) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h0
      by_contra hne
      exact M.prof_ne_zero (Finset.ne_empty_iff_nonempty.mp hne) h0
    · rintro rfl; funext ℓ; simp [prof]
  rw [F, hs, Finset.sum_singleton, hI, Finset.sum_empty, zero_div, Real.exp_zero, one_mul, occI,
    A_empty, conjTranspose_one, Matrix.mul_one, Matrix.mul_one, trace_gibbs M.H_herm β,
    Complex.one_re]

lemma Err_nonneg {β : ℝ} (hβ : 0 < β) (q : Fin (M.L + 1) → ℕ) : 0 ≤ M.Err h β q :=
  mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hβ.le) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma Err_div_le {β : ℝ} (hβ : 0 < β) {r : Fin (M.L + 1) → ℕ} (hr : r ≠ 0) :
    4 * M.Err h β r / M.α r ≤ 4 * Real.exp (-1) / (β * M.ω) *
      ∑ I ∈ Finset.univ.filter (M.prof · = r),
        ∏ i ∈ I, Real.exp (-(β * M.ωl (M.band i) / 8) + h (M.depth i) / 2) := by
  have hαω := M.α_pos hr
  have hα := lt_of_lt_of_le M.ω_pos hαω
  rw [Err, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun I hIr => ?_
  have hp : M.prof I = r := (Finset.mem_filter.mp hIr).2
  have e : ∏ i ∈ I, Real.exp (-(β * M.ωl (M.band i) / 8) + h (M.depth i) / 2) =
      Real.exp (-(β * M.α r / 8)) * Real.exp (M.hI h I / 2) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← hp, ← sum_ωl, DepthModel.hI, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [e]
  have hpos : 0 ≤ Real.exp (-(β * M.α r / 8)) * Real.exp (M.hI h I / 2) := by positivity
  calc 4 * (Real.exp (-1) / β * Real.exp (-(β * M.α r / 8)) * Real.exp (M.hI h I / 2)) / M.α r
      = 4 * Real.exp (-1) / (β * M.α r) *
          (Real.exp (-(β * M.α r / 8)) * Real.exp (M.hI h I / 2)) := by
        field_simp
    _ ≤ 4 * Real.exp (-1) / (β * M.ω) *
          (Real.exp (-(β * M.α r / 8)) * Real.exp (M.hI h I / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hβ M.ω_pos)
          (mul_le_mul_of_nonneg_left hαω hβ.le)

/-- **Theorem 6.3 (thermal exponential-moment bound).** For the Gibbs state and any depth weight
    with `h_1 = 0` and `|h_{d+1} - h_d| ≤ 1` (such as the capped depth `min(d - 1, τ)`),
    `Σ_I e^{h(I)/2} x_I ≤ e^{8κ} (1 + 4η e^η / (e β ω))`. -/
theorem thermal_moment [Nonempty n] {β : ℝ} (hβ : 0 < β) (hh1 : h 1 = 0)
    (hh : ∀ d, |h (d + 1) - h d| ≤ 1) :
    M.moment h (gibbs M.H β) ≤ Real.exp (8 * M.κ) *
      (1 + 4 * M.η h β * Real.exp (M.η h β) / (Real.exp 1 * β * M.ω)) := by
  set ρ := gibbs M.H β with hρdef
  obtain ⟨S, hS⟩ := gibbs_eq M.H_herm β
  set c : Fin (M.L + 1) → ℝ := fun ℓ => 8 * M.ξ ℓ / M.ωl ℓ ^ 2 with hc
  set w : (Fin (M.L + 1) → ℕ) → ℝ := fun r => if r = 0 then 1 else 4 * M.Err h β r / M.α r
    with hw
  have hc0 : ∀ ℓ, 0 ≤ c ℓ := fun ℓ =>
    div_nonneg (mul_nonneg (by norm_num) (M.ξ_nonneg ℓ)) (pow_nonneg (M.ωl_pos ℓ).le _)
  have hw0 : ∀ r, 0 ≤ w r := fun r => by
    simp only [hw]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (mul_nonneg (by norm_num) (M.Err_nonneg h hβ r)) (M.α_nonneg r)
  have hsol := recursion_solution M.ωl c M.ωl_pos hc0 w (M.F h ρ) hw0 (by simp [hw])
    (M.F_zero_le h β) (fun q hq => by
      have hr := M.thermal_recursion h hβ hh1 hh q
      have hαq := lt_of_lt_of_le M.ω_pos (M.α_pos hq)
      have e1 : 8 * ∑ ℓ, (if 0 < q ℓ then
          M.ξ ℓ / M.ωl ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0) =
          ∑ ℓ, (if 0 < q ℓ then M.ωl ℓ * c ℓ * M.F h ρ (q - Pi.single ℓ 1) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have := (M.ωl_pos ℓ).ne'
        split_ifs
        · simp only [hc]; field_simp
        · simp
      have e2 : 4 * M.Err h β q = M.α q * w q := by
        simp only [hw, ite_eq_right hq]
        field_simp
      rw [e1, e2] at hr
      exact hr)
  set Q : Fin (M.L + 1) → ℕ := fun ℓ => (Finset.univ.filter (M.band · = ℓ)).card
  have hF := M.F_nonneg h hS
  -- reduce to the box `q ≤ Q`
  have h1 : M.moment h ρ ≤ (∑ r ∈ Finset.Iic Q, w r) * ∑ s ∈ Finset.Iic Q, pois c s := by
    rw [moment_eq]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => hF q)
      (le_trans (Finset.sum_le_sum fun q _ => hsol q)
        (double_sum_le w (pois c) hw0 (pois_nonneg hc0) Q))
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Iic.mpr (M.prof_le I)
  -- the Poisson factor
  have h2 : ∑ s ∈ Finset.Iic Q, pois c s ≤ Real.exp (8 * M.κ) := by
    refine (sum_pois_le hc0 Q).trans (le_of_eq ?_)
    rw [κ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [hc]; ring
  -- the error factor
  set y : ι → ℝ := fun i => Real.exp (-(β * M.ωl (M.band i) / 8) + h (M.depth i) / 2) with hy
  have h3 : ∑ r ∈ (Finset.Iic Q).erase 0, ∑ I ∈ Finset.univ.filter (M.prof · = r),
      ∏ i ∈ I, y i ≤ Real.exp (M.η h β) - 1 := by
    have hmaps : ∀ I ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
        M.prof I ∈ (Finset.Iic Q).erase 0 := fun I hI =>
      Finset.mem_erase.mpr ⟨M.prof_ne_zero (Finset.ne_empty_iff_nonempty.mp
        (Finset.mem_erase.mp hI).1), Finset.mem_Iic.mpr (M.prof_le I)⟩
    have e1 := Finset.sum_fiberwise_of_maps_to hmaps (fun I => ∏ i ∈ I, y i)
    have e2 : ∀ r ∈ (Finset.Iic Q).erase 0,
        ((Finset.univ : Finset (Finset ι)).erase ∅).filter (M.prof · = r) =
          Finset.univ.filter (M.prof · = r) := by
      intro r hr
      ext I
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro h0
        refine ⟨fun hI => (Finset.mem_erase.mp hr).1 ?_, h0⟩
        rw [← h0, hI]; funext ℓ; simp [prof]
    rw [Finset.sum_congr rfl fun r hr => by rw [← e2 r hr], e1]
    have e3 := Finset.add_sum_erase (Finset.univ : Finset (Finset ι)) (fun I => ∏ i ∈ I, y i)
      (Finset.mem_univ ∅)
    rw [Finset.prod_empty] at e3
    have e4 : ∑ I : Finset ι, ∏ i ∈ I, y i = ∏ i, (1 + y i) := by
      rw [Finset.prod_one_add, Finset.powerset_univ]
    have e5 : ∏ i, (1 + y i) ≤ Real.exp (M.η h β) := by
      rw [η, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity)
        fun i _ => by linarith [Real.add_one_le_exp (y i)]
    linarith
  have hη : 0 ≤ M.η h β := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have h4 : ∑ r ∈ Finset.Iic Q, w r ≤
      1 + 4 * M.η h β * Real.exp (M.η h β) / (Real.exp 1 * β * M.ω) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr
      (show (0 : Fin (M.L + 1) → ℕ) ≤ Q from fun ℓ => Nat.zero_le (Q ℓ)))]
    have hw00 : w 0 = 1 := by simp [hw]
    rw [hw00]
    have hk : (0 : ℝ) ≤ 4 * Real.exp (-1) / (β * M.ω) :=
      div_nonneg (by positivity) (mul_pos hβ M.ω_pos).le
    have e1 : ∑ r ∈ (Finset.Iic Q).erase 0, w r ≤
        4 * Real.exp (-1) / (β * M.ω) * (Real.exp (M.η h β) - 1) := by
      refine le_trans (Finset.sum_le_sum fun r hr => ?_)
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 hk)
      simp only [hw, ite_eq_right (Finset.mem_erase.mp hr).1]
      exact M.Err_div_le h hβ (Finset.mem_erase.mp hr).1
    have e2 : Real.exp (M.η h β) - 1 ≤ M.η h β * Real.exp (M.η h β) := by
      have := Real.add_one_le_exp (-M.η h β)
      have e : Real.exp (-M.η h β) * Real.exp (M.η h β) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (M.η h β)]
    have e3 : 4 * Real.exp (-1) / (β * M.ω) * (M.η h β * Real.exp (M.η h β)) =
        4 * M.η h β * Real.exp (M.η h β) / (Real.exp 1 * β * M.ω) := by
      rw [Real.exp_neg]; field_simp
    have e4 := mul_le_mul_of_nonneg_left e2 hk
    linarith
  have hP0 : 0 ≤ ∑ s ∈ Finset.Iic Q, pois c s := Finset.sum_nonneg fun s _ => pois_nonneg hc0 s
  calc M.moment h ρ ≤ (∑ r ∈ Finset.Iic Q, w r) * ∑ s ∈ Finset.Iic Q, pois c s := h1
    _ ≤ (1 + 4 * M.η h β * Real.exp (M.η h β) / (Real.exp 1 * β * M.ω)) *
          Real.exp (8 * M.κ) := mul_le_mul h4 h2 hP0 (add_nonneg zero_le_one (div_nonneg
            (by positivity) (mul_pos (mul_pos (Real.exp_pos 1) hβ) M.ω_pos).le))
    _ = _ := mul_comm _ _

lemma κ_nonneg [Nonempty n] : 0 ≤ M.κ :=
  Finset.sum_nonneg fun ℓ _ => div_nonneg (M.ξ_nonneg ℓ) (pow_nonneg (M.ωl_pos ℓ).le _)

/-- The capped depth weight `h_d = min(d - 1, τ)`, Eq. (6.1). -/
noncomputable def hcap (τ : ℝ) (d : ℕ) : ℝ := min ((d : ℝ) - 1) τ

lemma hcap_one {τ : ℝ} (hτ : 0 ≤ τ) : hcap τ 1 = 0 := by
  simp [hcap, min_eq_left hτ]

lemma hcap_lip (τ : ℝ) (d : ℕ) : |hcap τ (d + 1) - hcap τ d| ≤ 1 := by
  simp only [hcap, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h1 : min ((d : ℝ) - 1) τ ≤ min (d : ℝ) τ := min_le_min_right _ (by linarith)
  have h2 : min (d : ℝ) τ ≤ min ((d : ℝ) - 1) τ + 1 := by
    rw [← min_add_add_right, sub_add_cancel]
    exact min_le_min_left _ (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- **Theorem 4.1 for the Gibbs state.** With the capped depth and
    `T ≥ 4 log(2/δ) + 2 log(e^{8κ}(1 + 4ηe^η/(eβω)))`, the Gibbs weight outside
    `𝕊 = {x : D(x) ≤ T}` is at most `δ²/4`. -/
theorem thermal_support [Nonempty n] (Φ : M.Frame) {β τ δ T : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (hT : 4 * Real.log (2 / δ) + 2 * Real.log (Real.exp (8 * M.κ) *
      (1 + 4 * M.η (hcap τ) β * Real.exp (M.η (hcap τ) β) / (Real.exp 1 * β * M.ω))) ≤ T) :
    ((1 - Φ.proj (hcap τ) T) * gibbs M.H β).trace.re ≤ δ ^ 2 / 4 := by
  obtain ⟨S, hS⟩ := gibbs_eq M.H_herm β
  have hm := M.thermal_moment (hcap τ) hβ (hcap_one hτ) (hcap_lip τ)
  have he := Φ.expD_le_moment (hcap τ) (gibbs M.H β) hS
  set B := Real.exp (8 * M.κ) *
    (1 + 4 * M.η (hcap τ) β * Real.exp (M.η (hcap τ) β) / (Real.exp 1 * β * M.ω))
  have hη : 0 ≤ M.η (hcap τ) β := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith [M.κ_nonneg]))
    (le_add_of_nonneg_right (div_nonneg (by positivity)
      (mul_pos (mul_pos (Real.exp_pos 1) hβ) M.ω_pos).le))
  have hE : 0 ≤ Φ.expD (hcap τ) (gibbs M.H β) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (diag_re_nonneg _ hS x)
  have hlog : Real.log (Φ.expD (hcap τ) (gibbs M.H β)) ≤ Real.log B := by
    rcases hE.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; exact Real.log_nonneg hB
    · exact Real.log_le_log hpos (he.trans hm)
  exact Φ.support_bound (hcap τ) (gibbs M.H β) hS hδ (by linarith)

end DepthModel

end ImpurityComplexity.Jiang
