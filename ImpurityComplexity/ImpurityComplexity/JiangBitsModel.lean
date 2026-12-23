import ImpurityComplexity.JiangBitsAssembly
import ImpurityComplexity.JiangCostFinal

/-!
# Models with `B` bits

`Inst.Bits B`: the levels and hybridizations are multiples of `2^{-B}`, and all numbers of the
instance lie between `2^{-B}` and `2^B` where this matters. Then the pivots of the Krylov basis and
of the frame and the nonzero squared couplings to the dark modes are at least `2^{-18 (B+1) Z²}` for
`Z` above the dimensions (`Inst.Bits.lower`), and the weights of the continuation are at most
`6^{N+1} 2^{B N}` (`Inst.Bits.weight_le`).
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Real Exchange Arith InnerProductSpace BD
open scoped Matrix.Norms.L2Operator

/-- **An instance with `B` bits**: `2^B ε_p` and `2^B V_αp` are integers (Gaussian integers), of
    modulus at most `4^B`; the entries of `H_imp` and `β` are at most `2^B`, and `β` and the energy
    scale `Λ` at least `2^{-B}`. -/
structure Inst.Bits (B : ℕ) {m L : ℕ} (I : Inst m L) : Prop where
  eps : ∀ p, ∃ n : ℤ, (2 : ℝ) ^ B * I.D.ε p = n
  hyb : ∀ α p, ∃ a b : ℤ, (2 : ℂ) ^ B * I.D.V α p = a + b * Complex.I
  eps_le : ∀ p, |I.D.ε p| ≤ 2 ^ B
  hyb_le : ∀ α p, ‖I.D.V α p‖ ≤ 2 ^ B
  imp_le : ∀ x y, ‖I.D.Himp x y‖ ≤ 2 ^ B
  le_β : ((2 : ℝ) ^ B)⁻¹ ≤ I.β
  β_le : I.β ≤ 2 ^ B
  le_Λ : ((2 : ℝ) ^ B)⁻¹ ≤ I.Λ

namespace Inst.Bits

variable {B m L Z : ℕ} {I : Inst m L} (h : I.Bits B)

/-- The exponent of the lower bounds. -/
def lowE (B Z : ℕ) : ℕ := (B + 1) * (18 * Z ^ 2)

lemma pow2_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

lemma gdet_le {n : ℕ} (hn : n ≤ Z) {e : ℕ} : gdet n ((2 : ℝ) ^ e) ≤ 2 ^ (Z ^ 2 + 2 * e * Z) := by
  have h1 : (n.factorial : ℝ) ≤ 2 ^ (Z ^ 2) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ ((2 : ℝ) ^ n) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (Nat.lt_two_pow_self).le) n
      _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (Z ^ 2) := pow2_le (by rw [sq]; exact Nat.mul_le_mul hn hn)
  have h2 : (((2 : ℝ) ^ e) ^ 2) ^ n ≤ 2 ^ (2 * e * Z) := by
    rw [← pow_mul, ← pow_mul]
    exact pow2_le (by nlinarith [Nat.mul_le_mul_left (2 * e) hn])
  rw [gdet, pow_add]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

include h

lemma eps_gi (p : Fin L) : ((2 ^ B : ℕ) : ℂ) * (I.D.ε p : ℂ) ∈ gi := by
  obtain ⟨n, hn⟩ := h.eps p
  have : ((2 ^ B : ℕ) : ℂ) * (I.D.ε p : ℂ) = ((2 ^ B * I.D.ε p : ℝ) : ℂ) := by push_cast; ring
  rw [this, hn]; exact_mod_cast int_gi n

/-- A power of a level times a hybridization, with common denominator `2^{B E}`. -/
lemma mono_gi {i E : ℕ} (hi : i + 1 ≤ E) (α : Fin m) (p : Fin L) :
    ((2 ^ (B * E) : ℕ) : ℂ) * ((I.D.ε p : ℂ) ^ i * I.D.V α p) ∈ gi := by
  obtain ⟨a, b, hab⟩ := h.hyb α p
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : ((2 ^ (B * (i + 1 + k)) : ℕ) : ℂ) * ((I.D.ε p : ℂ) ^ i * I.D.V α p) =
      ((2 ^ (B * k) : ℕ) : ℂ) * ((((2 ^ B : ℕ) : ℂ) * (I.D.ε p : ℂ)) ^ i *
        ((2 : ℂ) ^ B * I.D.V α p)) := by
    push_cast
    rw [mul_pow, ← pow_mul, mul_add, mul_add, pow_add, pow_add, mul_one, ]
    ring
  rw [e]
  exact gi.mul_mem (nat_gi _) (gi.mul_mem (gi.pow_mem (h.eps_gi p) i) ⟨a, b, hab⟩)

lemma mono_le {i E : ℕ} (hi : i + 1 ≤ E) (α : Fin m) (p : Fin L) :
    ‖(I.D.ε p : ℂ) ^ i * I.D.V α p‖ ≤ 2 ^ (B * E) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc |I.D.ε p| ^ i * ‖I.D.V α p‖ ≤ ((2 : ℝ) ^ B) ^ i * 2 ^ B := by
        gcongr
        exacts [h.eps_le p, h.hyb_le α p]
    _ = 2 ^ (B * (i + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ _ := pow2_le (Nat.mul_le_mul_left _ hi)

omit h in
/-- The scaled vectors are not large. -/
lemma vec_le {x : EuclideanSpace ℂ (Fin L)} (hL : L ≤ Z) (hx : ∀ p, ‖x p‖ ≤ 2 ^ (B * Z)) :
    ‖((2 ^ (B * Z) : ℕ) : ℂ) • x‖ ≤ (2 : ℝ) ^ ((B + 1) * (2 * Z)) := by
  have h1 : ‖x‖ ≤ L * 2 ^ (B * Z) := by
    have h2 : ‖x‖ ^ 2 ≤ (L * 2 ^ (B * Z)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ p, ‖x p‖ ^ 2 ≤ ∑ _p : Fin L, ((2 : ℝ) ^ (B * Z)) ^ 2 :=
            Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hx p) 2
        _ = L * (2 ^ (B * Z)) ^ 2 := by simp
        _ ≤ (L : ℝ) ^ 2 * (2 ^ (B * Z)) ^ 2 := by
            gcongr
            rcases Nat.eq_zero_or_pos L with h0 | h0
            · simp [h0]
            · have : (1 : ℝ) ≤ L := by exact_mod_cast h0
              nlinarith
        _ = _ := (mul_pow _ _ _).symm
    exact le_of_sq_le_sq h2 (by positivity)
  have h3 : (L : ℝ) ≤ 2 ^ Z := by
    calc (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow2_le hL
  rw [norm_smul, Complex.norm_natCast]
  push_cast
  calc (2 : ℝ) ^ (B * Z) * ‖x‖ ≤ 2 ^ (B * Z) * (2 ^ Z * 2 ^ (B * Z)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = 2 ^ (B * Z + (Z + B * Z)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := pow2_le (by nlinarith)

omit h in
/-- The bound of `gs_lower` in powers of two. -/
lemma gs_num (hZ : 2 ≤ Z) {n : ℕ} (hn : n ≤ Z) :
    ((2 : ℝ) ^ ((B + 1) * (6 * Z ^ 2)))⁻¹ ≤
      (gdet n ((2 : ℝ) ^ ((B + 1) * (2 * Z))) * ((2 ^ (B * Z) : ℕ) : ℝ) ^ 2)⁻¹ := by
  have h1 := one_le_gdet n (M := (2 : ℝ) ^ ((B + 1) * (2 * Z))) (one_le_pow₀ (by norm_num))
  refine inv_anti₀ (by positivity) ?_
  push_cast
  calc _ ≤ (2 : ℝ) ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z) * (2 ^ (B * Z)) ^ 2 := by
        gcongr; exact gdet_le hn
    _ = 2 ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z + B * Z * 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow2_le (by nlinarith [Nat.mul_le_mul_left (B * Z) hZ, Nat.zero_le (B * Z ^ 2)])

/-- **The pivots of the frame are not small.** -/
lemma gsv_lower (hZ : 2 ≤ Z) (hL : L + 1 ≤ Z) {M N : ℕ} (hN : N ≤ Z) (hM : M ≤ Z)
    {P : Fin M → Fin m × Fin N} (hP : LinearIndependent ℂ (I.D.kvec ∘ P)) (k : Fin M) :
    ((2 : ℝ) ^ ((B + 1) * (6 * Z ^ 2)))⁻¹ ≤ ‖I.D.gsv P k‖ ^ 2 := by
  refine (gs_num hZ hM).trans (gs_lower hP (q := 2 ^ (B * Z)) Nat.one_le_two_pow (fun k p => ?_)
    (one_le_pow₀ (by norm_num)) (fun k => vec_le (by omega) fun p => ?_) k).1
  · simp only [Function.comp_apply, kvec_apply]
    exact h.mono_gi (by have := (P k).2.2; omega) _ _
  · simp only [Function.comp_apply, kvec_apply]
    exact h.mono_le (by have := (P k).2.2; omega) _ _

lemma vec_gi (hL : L + 1 ≤ Z) (τ : KType m L) (k p : Fin L) :
    ((2 ^ (B * Z) : ℕ) : ℂ) * τ.vec I.D k p ∈ gi ∧ ‖τ.vec I.D k p‖ ≤ 2 ^ (B * Z) := by
  have h1 : (1 : ℝ) ≤ 2 ^ (B * Z) := one_le_pow₀ (by norm_num)
  have hz : ((2 ^ (B * Z) : ℕ) : ℂ) * 0 ∈ gi ∧ ‖(0 : ℂ)‖ ≤ 2 ^ (B * Z) := by
    rw [mul_zero, norm_zero]; exact ⟨gi.zero_mem, by positivity⟩
  show ((2 ^ (B * Z) : ℕ) : ℂ) * (τ.gen k).ent τ.bl I.D p ∈ gi ∧ ‖(τ.gen k).ent τ.bl I.D p‖ ≤ _
  rcases τ.gen k with ⟨b, i, α⟩ | q
  · simp only [Gen.ent]
    split_ifs
    · exact hz
    · exact ⟨h.mono_gi (by omega) _ _, h.mono_le (by omega) _ _⟩
    · exact hz
  · simp only [Gen.ent]
    split_ifs
    · rw [mul_one, norm_one]; exact ⟨nat_gi _, h1⟩
    · exact hz

/-- **The pivots of the Krylov basis are not small.** -/
lemma gsw_lower (hZ : 2 ≤ Z) (hL : L + 1 ≤ Z) {τ : KType m L} {ω : ℝ} (hτ : τ.Fits I.D ω)
    (k : Fin L) : ((2 : ℝ) ^ ((B + 1) * (6 * Z ^ 2)))⁻¹ ≤ ‖τ.gsw I.D k‖ ^ 2 :=
  (gs_num hZ (by omega)).trans (gs_lower hτ.indep (q := 2 ^ (B * Z)) Nat.one_le_two_pow
    (fun k p => (h.vec_gi hL τ k p).1) (one_le_pow₀ (by norm_num))
      (fun k => vec_le (by omega) fun p => (h.vec_gi hL τ k p).2) k).1

/-- **The nonzero couplings to the dark modes are not small.** -/
lemma rb_lower (hZ : 2 ≤ Z) (hL : L + 1 ≤ Z) {τ : DType m L} {ω : ℝ} (hτ : τ.Fits I.D ω)
    (j : Fin τ.a) (hj : τ.zr j ≠ true) : ((2 : ℝ) ^ lowE B Z)⁻¹ ≤
      ∑ k : Fin (L - τ.a), ‖bathMat I.D (τ.basis I.D) (lo τ.le j) (hi τ.a k)‖ ^ 2 := by
  set F : Fin L → ℝ := fun k => ‖⟪τ.basis I.D k, I.D.hOne (τ.basis I.D (lo τ.le j))⟫_ℂ‖ ^ 2
  have e : ∑ k ∈ Finset.univ.filter (fun k : Fin L => τ.a ≤ k), F k =
      ∑ k : Fin (L - τ.a), ‖bathMat I.D (τ.basis I.D) (lo τ.le j) (hi τ.a k)‖ ^ 2 := by
    rw [Finset.sum_filter, sum_lohi τ.le, Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (by rw [hi_val]; omega)]; rfl
    · intro i _
      rw [ite_eq_right (by rw [lo_val]; have := i.2; omega)]
  have h0 : ∑ k : Fin (L - τ.a), ‖bathMat I.D (τ.basis I.D) (lo τ.le j) (hi τ.a k)‖ ^ 2 ≠ 0 := by
    intro h0
    refine hj ((hτ.zr j).mp ?_)
    show √(∑ k : Fin (L - τ.a), ‖bathMat I.D (τ.basis I.D) (lo τ.le j) (hi τ.a k)‖ ^ 2) = 0
    rw [h0, Real.sqrt_zero]
  rw [← e] at h0 ⊢
  set M : ℝ := (2 : ℝ) ^ ((B + 1) * (2 * Z)) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  refine le_trans ?_ (coupling_lower I.D hτ.fits.indep (q := 2 ^ (B * Z)) (q₀ := 2 ^ B)
    Nat.one_le_two_pow (fun k p => (h.vec_gi hL τ.toKType k p).1) Nat.one_le_two_pow h.eps_gi hM1
    (fun k => vec_le (by omega) fun p => (h.vec_gi hL τ.toKType k p).2) (τ.basis I.D)
    (fun k => ?_) τ.a (lo τ.le j) h0)
  · have hg := one_le_gdet L hM1
    refine inv_anti₀ (by positivity) ?_
    have g1 : gdet L M ≤ 2 ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z) := gdet_le (by omega)
    push_cast
    calc _ ≤ (2 : ℝ) ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z) * (2 ^ B *
          2 ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z) * 2 ^ ((B + 1) * (2 * Z))) ^ 2 := by gcongr
      _ = 2 ^ (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z + (B + (Z ^ 2 + 2 * ((B + 1) * (2 * Z)) * Z) +
          (B + 1) * (2 * Z)) * 2) := by rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]
      _ ≤ _ := pow2_le (by
        unfold lowE
        nlinarith [Nat.mul_le_mul_left (B * Z) hZ, Nat.mul_le_mul_left Z hZ,
          Nat.mul_le_mul_left (2 * B) hZ, Nat.zero_le (B * Z ^ 2)])
  · have hb := hτ.fits.basis_apply k
    have hw : ((‖τ.gsw I.D k‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (hτ.fits.gsw_ne k)
    show τ.gsw I.D k = ((‖τ.gsw I.D k‖ : ℝ) : ℂ) • τ.basis I.D k
    rw [hb, smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- **The weights of the continuation are not large.** -/
lemma weight_le {N k : ℕ} (hk : k ≤ N) : ‖I.w N k‖ ≤ 2 ^ (B * N + 4 * N) := by
  have hpi := Real.pi_pos
  have hΛ : 0 < I.Λ := I.Λ_pos
  have hb : 0 < I.b := by unfold Inst.b; have := I.β_pos; positivity
  have h0 : 0 < I.ϑ := by unfold Inst.ϑ; positivity
  have hη : I.b * I.ϑ / Real.pi = 1 / (2 * I.Λ) := by unfold Inst.ϑ; field_simp
  have hΛb : 1 ≤ I.Λ * I.b := by
    unfold Inst.b
    rw [mul_add, mul_one_div_cancel hΛ.ne']; nlinarith [mul_nonneg hΛ.le I.β_pos.le]
  have h1 : I.ϑ ≤ Real.pi / 2 := by
    unfold Inst.ϑ
    rw [mul_assoc]
    gcongr
    linarith
  have hB1 : (1 : ℝ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
  have hg : ∀ ζ : ℂ, ‖ζ‖ = 1 / 6 → ‖strip I.b I.ϑ ζ ^ k‖ ≤ 2 ^ (B * N) := fun ζ hζ => by
    have h2 := norm_strip_le hb h0 hζ.le
    rw [hη, hζ] at h2
    have h3 : (1 : ℝ) / I.Λ ≤ 2 ^ B := by
      rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) h.le_Λ
    have h4 : ‖strip I.b I.ϑ ζ‖ ≤ 2 ^ B := by
      refine h2.trans (le_trans (le_of_eq ?_) (show 1 / I.Λ / 2 ≤ (2 : ℝ) ^ B by
        have : 0 < 1 / I.Λ := by positivity
        linarith))
      field_simp
    rw [norm_pow]
    calc ‖strip I.b I.ϑ ζ‖ ^ k ≤ ((2 : ℝ) ^ B) ^ k := pow_le_pow_left₀ (norm_nonneg _) h4 k
      _ = 2 ^ (B * k) := (pow_mul _ _ _).symm
      _ ≤ _ := pow2_le (Nat.mul_le_mul_left _ hk)
  have hp : ‖point I.b I.ϑ I.t‖ ≤ 1 := by
    have h2 := (point_spec hb h0 h1 I.t).1
    have h3 : 0 < 1 / kappa I.b I.ϑ I.t := by
      have := one_le_kappa (b := I.b) (ϑ := I.ϑ) I.t; positivity
    nlinarith [norm_nonneg (point I.b I.ϑ I.t)]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      ‖coeff n (fun ζ => strip I.b I.ϑ ζ ^ k) * point I.b I.ϑ I.t ^ n‖ ≤
        2 ^ (B * N) * 2 ^ (3 * N) := fun n hn => by
    have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
    have h2 := norm_coeff_le (differentiableOn_strip.pow k) (by norm_num) (by norm_num) hg n
    have h3 : ((1 : ℝ) / 6) ^ n = (6 ^ n)⁻¹ := by rw [one_div, inv_pow]
    have h4 : (6 : ℝ) ^ n ≤ 2 ^ (3 * N) := by
      calc (6 : ℝ) ^ n ≤ (2 ^ 3) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := (pow_mul _ _ _).symm
        _ ≤ _ := pow2_le (Nat.mul_le_mul_left _ hn')
    rw [h3, div_inv_eq_mul] at h2
    rw [norm_mul, norm_pow]
    calc _ ≤ (2 ^ (B * N) * 6 ^ n) * 1 :=
          mul_le_mul h2 (pow_le_one₀ (norm_nonneg _) hp) (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr
  have hN : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  show ‖weight I.b I.ϑ I.t N k‖ ≤ _
  rw [weight]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ N * (2 ^ (B * N) * 2 ^ (3 * N)) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

end Inst.Bits

end ImpurityComplexity.Jiang
