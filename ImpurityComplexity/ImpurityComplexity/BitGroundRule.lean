import ImpurityComplexity.GroundCost
import ImpurityComplexity.BitQuenchThree

/-!
# The data of Theorem 2 with bounds

The programs of `GramRule`, `OrbCompute` and `cost_ruleG` with bounds on all values and divisors.
At a node `z` of the rule `|Im z| < |Re z|`, so `z ∓ iE` has modulus at least `E/2` and the
multipliers are at most `(1 + 2/E)^{n₀}`. The Newton–Schulz iterates have norm at most `4^{3^j}`
when `κ ‖A‖ ≤ 1`.
-/

namespace ImpurityComplexity.Arith

variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ : ℝ} {k k' : ℕ} {a b : Ω → ℂ}

lemma BComputes.sub (ha : BComputes R μ S {a} k) (hb : BComputes R μ S {b} k')
    (h : ∀ ω, ‖a ω - b ω‖ ≤ R) : BComputes R μ S {fun ω => a ω - b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl le_rfl).bind fun _ h3 h4 =>
    .op (.sub (h3 (sub_single.mp h2)) (sub_single.mp h4)) h

lemma BComputes.add (ha : BComputes R μ S {a} k) (hb : BComputes R μ S {b} k')
    (h : ∀ ω, ‖a ω + b ω‖ ≤ R) : BComputes R μ S {fun ω => a ω + b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl le_rfl).bind fun _ h3 h4 =>
    .op (.add (h3 (sub_single.mp h2)) (sub_single.mp h4)) h

/-- Entries computed one at a time. -/
lemma bcost_ent {α β : Type*} [Fintype α] [Fintype β] {X : Ω → Matrix α β ℂ} {c : ℕ}
    (h : ∀ i j, BComputes R μ S {fun ω => X ω i j} c) :
    BComputes R μ S (mEnt X) (Fintype.card α * Fintype.card β * c) := by
  have := BComputes.range (S := S) (R := R) (μ := μ) fun p : α × β => h p.1 p.2
  rwa [Fintype.card_prod] at this

/-- A product of matrices with entries at most `x` and `y`. -/
lemma bcost_mmul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {X : Ω → Matrix α β ℂ}
    {Y : Ω → Matrix β γ ℂ} (hX : mEnt X ⊆ S) (hY : mEnt Y ⊆ S) {x y : ℝ}
    (hx : ∀ ω i j, ‖X ω i j‖ ≤ x) (hy : ∀ ω i j, ‖Y ω i j‖ ≤ y)
    (hR : Fintype.card β * (x * y) ≤ R) :
    BComputes R μ S (mEnt fun ω => X ω * Y ω)
      (Fintype.card α * Fintype.card γ * (2 * Fintype.card β + 1)) :=
  bcost_ent fun i j => bcost_dot (v := fun ω => X ω i) (w := fun ω l => Y ω l j)
    (vEnt_sub.mpr fun l => mEnt_sub.mp hX i l) (vEnt_sub.mpr fun l => mEnt_sub.mp hY l j)
    fun ω => by
      refine (Finset.sum_le_sum (g := fun _ => x * y) fun l _ => ?_).trans ?_
      · rw [norm_mul]
        exact mul_le_mul (hx ω i l) (hy ω l j) (norm_nonneg _) ((norm_nonneg _).trans (hx ω i l))
      · simpa using hR

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open Thermofield Exchange DiscreteModel Arith ComplexConjugate Sectorial
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

universe u
variable {m M n₀ : ℕ} {Ω : Type u} {S : Set (Ω → ℂ)} {Rb μ : ℝ}

/-! ## The divisors at the nodes -/

lemma norm_IE_ge {E : ℝ} (hE : 0 < E) {z : ℂ} (hz : |z.im| ≤ |z.re|) :
    E / 2 ≤ ‖z - Complex.I * E‖ ∧ E / 2 ≤ ‖z + Complex.I * E‖ := by
  have h3 : z.im ^ 2 ≤ z.re ^ 2 := sq_le_sq.mpr hz
  constructor
  · have h1 : (z - Complex.I * E).re = z.re := by simp
    have h2 : (z - Complex.I * E).im = z.im - E := by simp
    have h4 : (E / 2) ^ 2 ≤ ‖z - Complex.I * E‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
      nlinarith [sq_nonneg (2 * z.im - E)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h4
  · have h1 : (z + Complex.I * E).re = z.re := by simp
    have h2 : (z + Complex.I * E).im = z.im + E := by simp
    have h4 : (E / 2) ^ 2 ≤ ‖z + Complex.I * E‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
      nlinarith [sq_nonneg (2 * z.im + E)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h4

lemma norm_inv_le_of_ge {E : ℝ} (hE : 0 < E) {x : ℂ} (hx : E / 2 ≤ ‖x‖) :
    ‖x⁻¹‖ ≤ 1 + 2 / E := by
  rw [norm_inv]
  calc ‖x‖⁻¹ ≤ (E / 2)⁻¹ := inv_anti₀ (by positivity) hx
    _ ≤ 1 + 2 / E := by rw [inv_div]; linarith

/-- `x⁻¹ ^ j` from `x`, with bounds. -/
lemma bcost_invpow {x : Ω → ℂ} {k : ℕ} (hx : BComputes Rb μ S {x} k) (hμx : ∀ ω, μ ≤ ‖x ω‖)
    {ρ : ℝ} (hxρ : ∀ ω, ‖(x ω)⁻¹‖ ≤ ρ) (hρ : 1 ≤ ρ) (j : ℕ) (hR : ρ ^ (j + 1) ≤ Rb) :
    BComputes Rb μ S {fun ω => (x ω)⁻¹ ^ j} (k + (2 + (1 + j * 1))) := by
  have hpow : ∀ i ≤ j + 1, ρ ^ i ≤ Rb := fun i hi => (pow_le_pow_right₀ hρ hi).trans hR
  have hρR : ρ ≤ Rb := by simpa using hpow 1 (by omega)
  have h1R : ‖((1 : ℚ) : ℂ)‖ ≤ Rb := by simpa using hρ.trans hρR
  refine hx.bind fun S₁ _ h1 => ?_
  have c1 : BComputes Rb μ S₁ {fun ω => (x ω)⁻¹} 2 := by
    refine (bcost_rat (S := S₁) (μ := μ) 1 h1R).bind (k' := 1) fun S₂ h2 h3 => ?_
    have := BComputes.op (R := Rb) (BOp.div (sub_single.mp h3) (h2 (sub_single.mp h1)) hμx)
      fun ω => by simpa [one_div] using (hxρ ω).trans hρR
    simpa only [Rat.cast_one, one_div] using this
  refine c1.bind fun S₂ _ h2 => (bcost_rat (S := S₂) (μ := μ) 1 h1R).bind fun S₃ h3 h4 => ?_
  refine BComputes.loop (T := fun i => {fun ω => (x ω)⁻¹ ^ i}) j (by simpa using h4)
    fun i hi S' h5 h6 => ?_
  show BComputes Rb μ S' {fun ω => (x ω)⁻¹ ^ (i + 1)} 1
  simp only [pow_succ]
  refine .op (.mul (sub_single.mp h6) (h5 (h3 (sub_single.mp h2)))) fun ω => ?_
  rw [norm_mul, norm_pow]
  calc ‖(x ω)⁻¹‖ ^ i * ‖(x ω)⁻¹‖ ≤ ρ ^ i * ρ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hxρ ω) i) (hxρ ω) (norm_nonneg _)
          (by positivity)
    _ = ρ ^ (i + 1) := (pow_succ ρ i).symm
    _ ≤ Rb := hpow _ (by omega)

lemma bcost_IE {E : ℝ} (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 ≤ E) (hR1 : 1 ≤ Rb)
    (hER : E ≤ Rb) : BComputes Rb μ S {fun _ : Ω => Complex.I * (E : ℂ)} 2 :=
  (bcost_gauss (S := S) (μ := μ) I_mem_gauss (by simpa using hR1)).mul
    (BComputes.of_subset (sub_single.mpr hE) 0) fun _ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hE0]
      exact hER

/-- The multiplier `gφ` at a point of the cone, with bounds. -/
lemma bcost_gφ {E : ℝ} (hE0 : 0 < E) (hE : (fun _ => (E : ℂ)) ∈ S) {z : ℂ}
    (hz : (fun _ => z) ∈ S) (hzc : |z.im| ≤ |z.re|) {Rn : ℝ} (hzR : ‖z‖ ≤ Rn)
    (hRE : Rn + E ≤ Rb) (hμ : μ ≤ E / 2) (hB : (1 + 2 / E) ^ (n₀ + 1) ≤ Rb)
    (c : Fin (Nch m n₀)) : BComputes Rb μ S {fun _ => gφ E c z} (n₀ + 6) := by
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hR1 : 1 ≤ Rb := (one_le_pow₀ hρ).trans hB
  have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
  have hx := (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr hz) 0).sub
    (bcost_IE hE hE0.le hR1 (by linarith [norm_nonneg z])) fun _ =>
      (_root_.norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
        linarith)
  have hge := (norm_IE_ge hE0 hzc).1
  have := bcost_invpow hx (fun _ => hμ.trans hge) (fun _ => norm_inv_le_of_ge hE0 hge) hρ
    (chp c).2.val ((pow_le_pow_right₀ hρ (by omega)).trans hB)
  exact this.le (by omega)

/-- The multiplier `gφ'` at a point of the cone, with bounds. -/
lemma bcost_gφ' {E : ℝ} (hE0 : 0 < E) (hE : (fun _ => (E : ℂ)) ∈ S) {z : ℂ}
    (hz : (fun _ => z) ∈ S) (hzc : |z.im| ≤ |z.re|) {Rn : ℝ} (hzR : ‖z‖ ≤ Rn)
    (hRE : Rn + E ≤ Rb) (hμ : μ ≤ E / 2) (hB : (1 + 2 / E) ^ (n₀ + 1) ≤ Rb)
    (c : Fin (Nch m n₀)) : BComputes Rb μ S {fun _ => gφ' E c z} (n₀ + 6) := by
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hR1 : 1 ≤ Rb := (one_le_pow₀ hρ).trans hB
  have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
  have hx := (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr hz) 0).add
    (bcost_IE hE hE0.le hR1 (by linarith [norm_nonneg z])) fun _ =>
      (norm_add_le _ _).trans (by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
        linarith)
  have hge := (norm_IE_ge hE0 hzc).2
  have := bcost_invpow hx (fun _ => hμ.trans hge) (fun _ => norm_inv_le_of_ge hE0 hge) hρ
    (chp c).2.val ((pow_le_pow_right₀ hρ (by omega)).trans hB)
  exact this.le (by omega)

lemma norm_gφ_le {E : ℝ} (hE0 : 0 < E) {z : ℂ} (hzc : |z.im| ≤ |z.re|) (c : Fin (Nch m n₀)) :
    ‖gφ E c z‖ ≤ (1 + 2 / E) ^ n₀ ∧ ‖gφ' E c z‖ ≤ (1 + 2 / E) ^ n₀ := by
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
  constructor
  · rw [gφ, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_inv_le_of_ge hE0 (norm_IE_ge hE0 hzc).1) _).trans (pow_le_pow_right₀ hρ hj)
  · rw [gφ', norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_inv_le_of_ge hE0 (norm_IE_ge hE0 hzc).2) _).trans (pow_le_pow_right₀ hρ hj)

/-! ## Overlaps and energies by the rule -/

/-- A weight with values at most `φ` at the points of the cone of modulus at most `Rn`, computed
    there in `cF` operations. -/
def BCostFn (Rb μ Rn φ : ℝ) (S : Set (Ω → ℂ)) (F : ℂ → ℂ) (cF : ℕ) : Prop :=
  (∀ z : ℂ, |z.im| ≤ z.re → ‖z‖ ≤ Rn → ‖F z‖ ≤ φ) ∧
    ∀ S', S ⊆ S' → ∀ z : ℂ, (fun _ => z) ∈ S' → |z.im| ≤ z.re → ‖z‖ ≤ Rn →
      BComputes Rb μ S' {fun _ => F z} cF

lemma bcostFn_one {Rn : ℝ} (h1 : 1 ≤ Rb) : BCostFn Rb μ Rn 1 S (fun _ => 1) 1 :=
  ⟨fun _ _ _ => by simp,
    fun S' _ _ _ _ _ => by simpa using bcost_rat (S := S') (μ := μ) 1 (by simpa using h1)⟩

lemma bcostFn_wR {Rn : ℝ} (hRn : 0 ≤ Rn) (R : ℕ) (hR : 1 ≤ R) (hμ1 : μ ≤ 1)
    (hb : ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ Rb) : BCostFn Rb μ Rn R S (wR R) 6 := by
  refine ⟨fun z hzc _ => norm_wR_le (by positivity) hzc, fun S' _ z hz hzc hzR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
  have hz0 : ‖z‖ ≤ Rn + 1 := by linarith
  have hb1 : (R : ℝ) ^ 2 + Rn ^ 2 ≤ Rb := by nlinarith
  have hb2 : (R : ℝ) ^ 2 * Rn ≤ Rb := by nlinarith
  have hK : BComputes Rb μ S' {fun _ => ((R : ℝ) : ℂ) ^ 2} 1 := by
    have := bcost_rat (S := S') (R := Rb) (μ := μ) ((R : ℚ) ^ 2) (by
      rw [show (((R : ℚ) ^ 2 : ℚ) : ℂ) = ((R : ℝ) : ℂ) ^ 2 by push_cast; ring]
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith)
    simpa using this
  have hnum := hK.mul (BComputes.of_subset (sub_single.mpr hz) 0) fun _ => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hzR (by positivity)).trans hb2
  have hzz := (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr hz) 0).mul
    (BComputes.of_subset (sub_single.mpr hz) 0) fun _ => by
      rw [norm_mul]
      exact (mul_le_mul hzR hzR (norm_nonneg _) hRn).trans (by nlinarith)
  have hden := hK.add hzz fun _ => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul hzR hzR (norm_nonneg _) hRn]
  have hge : (R : ℝ) ^ 2 ≤ ‖((R : ℝ) : ℂ) ^ 2 + z * z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have h3 : z.im * z.im ≤ z.re * z.re := by
      have := abs_le.mp hzc
      nlinarith [abs_nonneg z.im]
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hw : ‖wR R z‖ ≤ R := norm_wR_le (by positivity) hzc
  refine (hnum.bind fun S₁ h1 h2 => (hden.mono h1 subset_rfl le_rfl le_rfl).bind
    fun S₂ h3 h4 => BComputes.op (BOp.div (h3 (sub_single.mp h2)) (sub_single.mp h4)
      fun _ => hμ1.trans (hR2.trans hge)) fun _ => ?_).mono subset_rfl ?_ (by norm_num) le_rfl
  · show ‖((R : ℝ) : ℂ) ^ 2 * z / (((R : ℝ) : ℂ) ^ 2 + z * z)‖ ≤ Rb
    have e : ((R : ℝ) : ℂ) ^ 2 * z / (((R : ℝ) : ℂ) ^ 2 + z * z) = wR R z := by
      rw [wR, sq z]
    rw [e]; nlinarith
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    simp only [Set.mem_singleton_iff]
    funext _; rw [wR, sq z]

lemma cone_mul {e : ℝ} (he : e = 1 ∨ e = -1) {z : ℂ} (hzc : |z.im| < |z.re|) (h : 0 < e * z.re) :
    |((e : ℂ) * z).im| ≤ ((e : ℂ) * z).re ∧ ‖(e : ℂ) * z‖ = ‖z‖ := by
  have hn : ‖(e : ℂ) * z‖ = ‖z‖ := by rcases he with rfl | rfl <;> simp
  refine ⟨?_, hn⟩
  rcases he with rfl | rfl
  · simp only [Complex.ofReal_one, one_mul] at h ⊢
    rw [abs_of_pos h] at hzc; exact hzc.le
  · have h1 : z.re < 0 := by linarith
    rw [abs_of_neg h1] at hzc
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, Complex.neg_im,
      Complex.neg_re, abs_neg]
    linarith

/-- One term of the rule, with bounds. -/
lemma bcost_node {E : ℝ} (hE0 : 0 < E) (hE : (fun _ => (E : ℂ)) ∈ S) {F : ℂ → ℂ} {cF : ℕ}
    {Rn φ W : ℝ} (hF : BCostFn Rb μ Rn φ S F cF) {e : ℝ} (he : e = 1 ∨ e = -1)
    (c c' : Fin (Nch m n₀)) {z w γ : ℂ} (hz : (fun _ => z) ∈ S) (hw : (fun _ => w) ∈ S)
    (hγ : (fun _ => γ) ∈ S) (hzc : |z.im| < |z.re|) (hzR : ‖z‖ ≤ Rn) (hwW : ‖w‖ ≤ W)
    (hγW : ‖γ‖ ≤ W) (hRE : Rn + E ≤ Rb) (hμ : μ ≤ E / 2) (hφ : 0 ≤ φ)
    (hB : (φ + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1) ≤ Rb) :
    BComputes Rb μ S {fun _ => w * (half e (fun z => F z * gφ E c z) (gφ' E c') 0 z * γ)}
      (cF + 2 * n₀ + 20) := by
  set B := (1 + 2 / E) ^ n₀ with hBdef
  set B' := (1 + 2 / E) ^ (n₀ + 1) with hB'def
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hB1 : 1 ≤ B := one_le_pow₀ hρ
  have hBB : B ≤ B' := pow_le_pow_right₀ hρ (by omega)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans hwW
  have hB'1 : 1 ≤ B' := hB1.trans hBB
  have hBsq : B' ≤ B' ^ 2 := by nlinarith
  have hbig : ∀ y, 0 ≤ y → y ≤ (φ + 1) * B' ^ 2 * (W * W + 1) → y ≤ Rb := fun y _ hy =>
    hy.trans hB
  have hR1 : 1 ≤ Rb := hbig 1 zero_le_one (by
    have : 1 ≤ (φ + 1) * B' ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith)
    nlinarith)
  have hB'R : B' ≤ Rb := hbig _ (by positivity) (by
    have : B' ≤ (φ + 1) * B' ^ 2 := by nlinarith
    nlinarith)
  unfold half
  split_ifs with h
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    obtain ⟨hcone, hn⟩ := cone_mul he hzc h
    set y := (e : ℂ) * z with hy
    have hyR : ‖y‖ ≤ Rn := (le_of_eq hn).trans hzR
    have hRn : Rn ≤ Rb := by linarith
    have hu : BComputes Rb μ S {fun _ => y} 2 := by
      rcases he with rfl | rfl
      · simpa [hy] using (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr hz) 2)
      · simpa [hy] using (BComputes.of_subset (R := Rb) (μ := μ) (sub_single.mpr hz) 0).neg hR1
          fun _ => hzR.trans hRn
    have hyc : |y.im| ≤ |y.re| := hcone.trans (le_abs_self _)
    obtain ⟨g1, g2⟩ := norm_gφ_le (n₀ := n₀) hE0 hyc c
    obtain ⟨-, g3⟩ := norm_gφ_le (n₀ := n₀) hE0 hyc c'
    refine (hu.bind (k' := cF + 2 * n₀ + 18) fun S' h1 h2 => ?_).le (by omega)
    have hu' := sub_single.mp h2
    have cF1 := hF.2 S' h1 y hu' hcone hyR
    have hF1 := hF.1 y hcone hyR
    have e1 : ‖F y * gφ E c y‖ ≤ φ * B := by
      rw [norm_mul]; exact mul_le_mul hF1 g1 (norm_nonneg _) hφ
    have e2 : ‖F y * gφ E c y * gφ' E c' y‖ ≤ φ * B * B := by
      rw [norm_mul]; exact mul_le_mul e1 g3 (norm_nonneg _) (by positivity)
    have e3 : ‖F y * gφ E c y * gφ' E c' y * γ‖ ≤ φ * B * B * W := by
      rw [norm_mul]; exact mul_le_mul e2 hγW (norm_nonneg _) (by positivity)
    have e4 : ‖w * (F y * gφ E c y * gφ' E c' y * γ)‖ ≤ W * (φ * B * B * W) := by
      rw [norm_mul]; exact mul_le_mul hwW e3 (norm_nonneg _) hW0
    have hBB2 : B * B ≤ B' ^ 2 := by nlinarith
    have hPB : φ * B * B ≤ (φ + 1) * B' ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) hBB2 (by positivity) (by positivity)
    have hWW : W ≤ W * W + 1 := by nlinarith [sq_nonneg (W - 1)]
    have hW1 : (1 : ℝ) ≤ W * W + 1 := by nlinarith
    have hφBB : φ * B * B ≤ (φ + 1) * B' ^ 2 * (W * W + 1) :=
      hPB.trans (le_mul_of_one_le_right (by positivity) hW1)
    have hφB : φ * B ≤ (φ + 1) * B' ^ 2 * (W * W + 1) :=
      (le_mul_of_one_le_right (by positivity) hB1).trans hφBB
    have hφBBW : φ * B * B * W ≤ (φ + 1) * B' ^ 2 * (W * W + 1) :=
      mul_le_mul hPB hWW hW0 (by positivity)
    have hfin : W * (φ * B * B * W) ≤ (φ + 1) * B' ^ 2 * (W * W + 1) := by
      have : W * (φ * B * B * W) = (φ * B * B) * (W * W) := by ring
      rw [this]
      exact mul_le_mul hPB (by linarith) (by positivity) (by positivity)
    have k1 := (((cF1.mul (bcost_gφ hE0 (h1 hE) hu' hyc hyR hRE hμ hB'R c) fun _ =>
      e1.trans (hbig _ (by positivity) hφB)).mul (bcost_gφ' hE0 (h1 hE) hu' hyc hyR hRE hμ hB'R c')
        fun _ => e2.trans (hbig _ (by positivity) hφBB)).mul
          (BComputes.of_subset (sub_single.mpr (h1 hγ)) 0) fun _ =>
            e3.trans (hbig _ (by positivity) hφBBW))
    exact ((BComputes.of_subset (sub_single.mpr (h1 hw)) 0).mul k1 fun _ =>
      e4.trans (hbig _ (by positivity) hfin)).le (by omega)
  · simpa using (bcost_zero (S := S) (μ := μ) (by linarith)).le (by omega)

lemma norm_node_le {E : ℝ} (hE0 : 0 < E) {F : ℂ → ℂ} {Rn φ W : ℝ}
    (hF : ∀ z : ℂ, |z.im| ≤ z.re → ‖z‖ ≤ Rn → ‖F z‖ ≤ φ) (hφ : 0 ≤ φ) {e : ℝ}
    (he : e = 1 ∨ e = -1) (c c' : Fin (Nch m n₀)) {z w γ : ℂ} (hzc : |z.im| < |z.re|)
    (hzR : ‖z‖ ≤ Rn) (hwW : ‖w‖ ≤ W) (hγW : ‖γ‖ ≤ W) :
    ‖w * (half e (fun z => F z * gφ E c z) (gφ' E c') 0 z * γ)‖ ≤
      W * (φ * (1 + 2 / E) ^ n₀ * (1 + 2 / E) ^ n₀ * W) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans hwW
  unfold half
  split_ifs with h
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    obtain ⟨hcone, hn⟩ := cone_mul he hzc h
    have hyc : |((e : ℂ) * z).im| ≤ |((e : ℂ) * z).re| := hcone.trans (le_abs_self _)
    obtain ⟨g1, -⟩ := norm_gφ_le (n₀ := n₀) hE0 hyc c
    obtain ⟨-, g3⟩ := norm_gφ_le (n₀ := n₀) hE0 hyc c'
    have hF1 := hF _ hcone ((le_of_eq hn).trans hzR)
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    refine mul_le_mul hwW (mul_le_mul (mul_le_mul (mul_le_mul hF1 g1 (norm_nonneg _) hφ) g3
      (norm_nonneg _) (by positivity)) hγW (norm_nonneg _) (by positivity)) (by positivity) hW0
  · simp only [zero_mul, mul_zero, norm_zero]; positivity

section rule
variable {Sx : Finset ℝ} {σ Rn W : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {q : List (ℂ × ℂ)}
  {E : ℝ}

lemma bcost_momQ_ent (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes Sx σ Rn q)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) {F : ℂ → ℂ} {cF : ℕ}
    {φ : ℝ}
    (hF : BCostFn Rb μ Rn φ S F cF) (hφ : 0 ≤ φ) (hRE : Rn + E ≤ Rb) (hμ : μ ≤ E / 2)
    (hB : (q.length + 1) * ((φ + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb)
    (c c' : Fin (Nch m n₀)) :
    BComputes Rb μ S {fun _ => momQ F Γ q E n₀ c c'} (q.length * (cF + 2 * n₀ + 21) + 2) := by
  set B := (1 + 2 / E) ^ n₀ with hBdef
  set B' := (1 + 2 / E) ^ (n₀ + 1) with hB'def
  set P := (φ + 1) * B' ^ 2 * (W * W + 1) with hP
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hB1 : 1 ≤ B := one_le_pow₀ hρ
  have hBB : B ≤ B' := pow_le_pow_right₀ hρ (by omega)
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (by nlinarith [mul_self_nonneg W])
  have hL : (0 : ℝ) ≤ q.length := Nat.cast_nonneg _
  have hPR : P ≤ Rb := (le_mul_of_one_le_left hP0 (by linarith)).trans hB
  have hz : ∀ i : Fin q.length, (fun _ : Ω => (q.get i).1) ∈ S :=
    fun i => hS ⟨_, List.get_mem _ _, .inl rfl⟩
  have hw : ∀ i : Fin q.length, (fun _ : Ω => (q.get i).2) ∈ S :=
    fun i => hS ⟨_, List.get_mem _ _, .inr (.inl rfl)⟩
  have hγ : ∀ (i : Fin q.length) α α', (fun _ : Ω => Γ (q.get i).1 α α') ∈ S :=
    fun i α α' => hS ⟨_, List.get_mem _ _, .inr (.inr ⟨α, α', rfl⟩)⟩
  have hzc : ∀ i : Fin q.length, |(q.get i).1.im| < |(q.get i).1.re| :=
    fun i => dom_sub h0 hσ hσ1 (hq _ (List.get_mem _ _)).1
  have hzR : ∀ i : Fin q.length, ‖(q.get i).1‖ ≤ Rn := fun i => (hq _ (List.get_mem _ _)).2.2
  have hWi : ∀ i : Fin q.length, ‖(q.get i).2‖ ≤ W := fun i => (hW _ (List.get_mem _ _)).1
  have hΓi : ∀ (i : Fin q.length) α α', ‖Γ (q.get i).1 α α'‖ ≤ W :=
    fun i => (hW _ (List.get_mem _ _)).2
  have hterm : ∀ (e : ℝ), (e = 1 ∨ e = -1) → ∀ (d d' : Fin (Nch m n₀)) (α α' : Fin m)
      (i : Fin q.length), ‖(q.get i).2 * (half e (fun z => F z * gφ E d z) (gφ' E d') 0
        (q.get i).1 * Γ (q.get i).1 α α')‖ ≤ P := by
    intro e he d d' α α' i
    refine (norm_node_le hE0 hF.1 hφ he d d' (hzc i) (hzR i) (hWi i) (hΓi i α α')).trans ?_
    have hBB2 : B * B ≤ B' ^ 2 := by nlinarith
    have hPB : φ * B * B ≤ (φ + 1) * B' ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) hBB2 (by positivity) (by positivity)
    have : W * (φ * B * B * W) = (φ * B * B) * (W * W) := by ring
    rw [this]
    exact mul_le_mul hPB (by linarith) (by positivity) (by positivity)
  have hsum : ∀ (e : ℝ), (e = 1 ∨ e = -1) → ∀ (d d' : Fin (Nch m n₀)) (α α' : Fin m),
      BComputes Rb μ S (singleton fun _ : Ω => ruleSum q
        (fun z => half e (fun z => F z * gφ E d z) (gφ' E d') 0 z • Γ z) α α')
        (q.length * (cF + 2 * n₀ + 21) + 1) ∧
      ‖ruleSum q (fun z => half e (fun z => F z * gφ E d z) (gφ' E d') 0 z • Γ z) α α'‖ ≤ Rb := by
    intro e he d d' α α'
    have hs : ∑ i : Fin q.length, ‖(q.get i).2 * (half e (fun z => F z * gφ E d z) (gφ' E d') 0
        (q.get i).1 * Γ (q.get i).1 α α')‖ ≤ Rb := by
      refine (Finset.sum_le_sum fun i _ => hterm e he d d' α α' i).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    have := bcost_sum (S := S) (R := Rb) (μ := μ) Finset.univ (fun i _ =>
      bcost_node hE0 hE hF he d d' (hz i) (hw i) (hγ i α α') (hzc i) (hzR i) (hWi i) (hΓi i α α')
        hRE hμ hφ (hPR.trans' le_rfl)) fun _ => hs
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [ruleSum_apply]
    exact ⟨this, (norm_sum_le _ _).trans hs⟩
  unfold momQ
  split_ifs
  · exact (hsum 1 (.inl rfl) c c' _ _).1.le (by omega)
  · obtain ⟨h1, h2⟩ := hsum (-1) (.inr rfl) c' c (gch c).2 (gch c').2
    have := h1.star fun _ => h2
    simp only [Complex.star_def] at this
    exact this
  · exact (bcost_zero (S := S) (μ := μ) (hPR.trans' hP0)).le (by omega)

/-- **The matrix elements by the rule with bounds.** -/
theorem bcost_momQ (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes Sx σ Rn q)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) {F : ℂ → ℂ} {cF : ℕ}
    {φ : ℝ}
    (hF : BCostFn Rb μ Rn φ S F cF) (hφ : 0 ≤ φ) (hRE : Rn + E ≤ Rb) (hμ : μ ≤ E / 2)
    (hB : (q.length + 1) * ((φ + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb) :
    BComputes Rb μ S (mEnt fun _ : Ω => momQ F Γ q E n₀)
      (Nch m n₀ * Nch m n₀ * (q.length * (cF + 2 * n₀ + 21) + 2)) := by
  have := bcost_ent (X := fun _ : Ω => momQ F Γ q E n₀) fun c c' =>
    bcost_momQ_ent hS hE hE0 h0 hσ hσ1 hq hW hW0 hF hφ hRE hμ hB c c'
  simpa using this

/-- The overlaps by the rule with bounds. -/
theorem bcost_ruleGram (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes Sx σ Rn q)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2)
    (hB : (q.length + 1) * ((1 + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb) :
    BComputes Rb μ S (mEnt fun _ : Ω => ruleGram Γ q E n₀)
      (Nch m n₀ * Nch m n₀ * (q.length * (2 * n₀ + 22) + 2)) := by
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have h1 : (1 : ℝ) ≤ Rb := by
    have a1 : (1 : ℝ) ≤ ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ hρ)
    have a2 : (1 : ℝ) ≤ (1 + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) a1)
        (by nlinarith [mul_self_nonneg W])
    have : (0 : ℝ) ≤ q.length := Nat.cast_nonneg _
    exact a2.trans ((le_mul_of_one_le_left (by linarith) (by linarith)).trans hB)
  exact (bcost_momQ hS hE hE0 h0 hσ hσ1 hq hW hW0 (bcostFn_one h1) zero_le_one hRE hμ hB).le
    (by ring_nf; omega)

/-- The energies by the rule with bounds. -/
theorem bcost_ruleEmom (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes Sx σ Rn q)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2) (hμ1 : μ ≤ 1) (R : ℕ) (hR : 1 ≤ R) (hRn : 0 ≤ Rn)
    (hb : ((R : ℝ) ^ 2 + 1) * (Rn + 1) ^ 2 ≤ Rb)
    (hB : (q.length + 1) * ((R + 1) * ((1 + 2 / E) ^ (n₀ + 1)) ^ 2 * (W * W + 1)) ≤ Rb) :
    BComputes Rb μ S (mEnt fun _ : Ω => ruleEmom Γ q E n₀ R)
      (Nch m n₀ * Nch m n₀ * (q.length * (2 * n₀ + 27) + 2)) :=
  (bcost_momQ hS hE hE0 h0 hσ hσ1 hq hW hW0 (bcostFn_wR hRn R hR hμ1 hb) (Nat.cast_nonneg _) hRE hμ
    hB).le (by ring_nf; omega)

/-- **The modes of the rule with multipliers, with bounds.** `cost_ruleG` with values at most
    `Rb` and divisors `z ∓ iE` of modulus at least `E/2`. -/
theorem bcost_ruleG (hS : bathIn Ω Γ q ⊆ S) (hE : (fun _ => (E : ℂ)) ∈ S) (hE0 : 0 < E)
    (h0 : (0 : ℝ) ∈ Sx) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : GoodNodes Sx σ Rn q) (hRn : 0 ≤ Rn)
    (hW : ∀ p ∈ q, ‖p.2‖ ≤ W ∧ ∀ α α', ‖Γ p.1 α α'‖ ≤ W) (hW0 : 0 ≤ W) (hRE : Rn + E ≤ Rb)
    (hμ : μ ≤ E / 2) (hB : (W * W + 1) * (1 + 2 / E) ^ (n₀ + 1) ≤ Rb) :
    BComputes Rb μ S (famEnt fun _ : Ω => ruleG Γ q E n₀)
      (2 + (q.length * m * 3 + (Nch m n₀ * (q.length * m) * (n₀ + 12) +
        Nch m n₀ * (q.length * m) * (n₀ + 12)))) := by
  have hD : Fintype.card (Lex (Fin q.length × Fin m)) = q.length * m := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hρ : (1 : ℝ) ≤ 1 + 2 / E := by have : 0 < 2 / E := by positivity
                                      linarith
  have hB1 : 1 ≤ (1 + 2 / E) ^ (n₀ + 1) := one_le_pow₀ hρ
  have hBR : (1 + 2 / E) ^ (n₀ + 1) ≤ Rb :=
    (le_mul_of_one_le_left (by positivity) (by nlinarith [mul_self_nonneg W])).trans hB
  have hR1 : 1 ≤ Rb := hB1.trans hBR
  have hpow : ∀ j ≤ n₀, (1 + 2 / E) ^ j ≤ Rb := fun j hj =>
    (pow_le_pow_right₀ hρ (by omega)).trans hBR
  have hnIE : ‖Complex.I * (E : ℂ)‖ = E := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
  have c0 := bcost_IE (μ := μ) hE hE0.le hR1 (by linarith)
  refine c0.bind fun S₁ h1 h2 => ?_
  have hy : (fun _ : Ω => Complex.I * (E : ℂ)) ∈ S₁ := sub_single.mp h2
  have node : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).1) ∈ S₁ :=
    fun j => h1 (hS ⟨_, List.get_mem _ _, .inl rfl⟩)
  have wt : ∀ j : Lex (Fin q.length × Fin m), (fun _ : Ω => (q.get (ofLex j).1).2) ∈ S₁ :=
    fun j => h1 (hS ⟨_, List.get_mem _ _, .inr (.inl rfl)⟩)
  have gv : ∀ (j : Lex (Fin q.length × Fin m)) α β,
      (fun _ : Ω => Γ (q.get (ofLex j).1).1 α β) ∈ S₁ :=
    fun j α β => h1 (hS ⟨_, List.get_mem _ _, .inr (.inr ⟨α, β, rfl⟩)⟩)
  have hzc : ∀ j : Lex (Fin q.length × Fin m),
      |(q.get (ofLex j).1).1.im| < |(q.get (ofLex j).1).1.re| :=
    fun j => dom_sub h0 hσ hσ1 (hq _ (List.get_mem _ _)).1
  have hzR : ∀ j : Lex (Fin q.length × Fin m), ‖(q.get (ofLex j).1).1‖ ≤ Rn :=
    fun j => (hq _ (List.get_mem _ _)).2.2
  have hge : ∀ j : Lex (Fin q.length × Fin m),
      E / 2 ≤ ‖(q.get (ofLex j).1).1 - Complex.I * E‖ ∧
        E / 2 ≤ ‖(q.get (ofLex j).1).1 + Complex.I * E‖ := fun j => norm_IE_ge hE0 (hzc j).le
  have hsub : ∀ j : Lex (Fin q.length × Fin m),
      ‖(q.get (ofLex j).1).1 - Complex.I * E‖ ≤ Rb := fun j =>
    (_root_.norm_sub_le _ _).trans (by rw [hnIE]; linarith [hzR j])
  have hsub' : ∀ j : Lex (Fin q.length × Fin m),
      ‖Complex.I * E - (q.get (ofLex j).1).1‖ ≤ Rb := fun j => by
    rw [norm_sub_rev]; exact hsub j
  have hadd : ∀ j : Lex (Fin q.length × Fin m),
      ‖(q.get (ofLex j).1).1 + Complex.I * E‖ ≤ Rb := fun j =>
    (norm_add_le _ _).trans (by rw [hnIE]; linarith [hzR j])
  have inv : ∀ {x : ℂ} {k : ℕ}, BComputes Rb μ S₁ {fun _ : Ω => x} k → E / 2 ≤ ‖x‖ →
      ∀ j : ℕ, j ≤ n₀ → BComputes Rb μ S₁ {fun _ : Ω => x⁻¹ ^ j} (k + (n₀ + 3)) :=
    fun hx hx2 j hj => (bcost_invpow hx (fun _ => hμ.trans hx2)
      (fun _ => norm_inv_le_of_ge hE0 hx2) hρ j ((pow_le_pow_right₀ hρ (by omega)).trans hBR)).le
        (by omega)
  have ninv : ∀ {x : ℂ}, E / 2 ≤ ‖x‖ → ∀ j : ℕ, j ≤ n₀ → ‖x⁻¹ ^ j‖ ≤ Rb := fun hx2 j hj => by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le_of_ge hE0 hx2) j).trans (hpow j hj)
  have cw : ∀ j : Lex (Fin q.length × Fin m),
      BComputes Rb μ S₁ {fun _ : Ω => (ruleG Γ q E n₀).w j} 3 := by
    intro j
    have hn : ‖(q.get (ofLex j).1).1‖ ≤ Rb := (hzR j).trans (by linarith)
    show BComputes Rb μ S₁ {fun _ => qw (q.get (ofLex j).1).1} 3
    unfold qw
    split_ifs
    · exact BComputes.of_subset (sub_single.mpr (node j)) 3
    · exact ((BComputes.of_subset (sub_single.mpr (node j)) 0).star fun _ => hn).neg hR1
        fun _ => by rw [norm_star]; exact hn
  have ca : ∀ p : Fin (Nch m n₀) × Lex (Fin q.length × Fin m),
      BComputes Rb μ S₁ {fun _ : Ω => (ruleG Γ q E n₀).a p.1 p.2} (n₀ + 12) := by
    rintro ⟨c, j⟩
    have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
    show BComputes Rb μ S₁ {(fun _ => if (gch c).2 = (ofLex j).2 then
      qmul (gch c).1 (gφ E c) (gφ' E c) (q.get (ofLex j).1).1 else 0)} _
    unfold qmul gφ gφ'
    split_ifs with h3 h4 h5 h6
    · exact (inv (BComputes.op (.sub (node j) hy) fun _ => hsub j) (hge j).1 _ hj).le
        (by omega)
    · exact (bcost_zero (by linarith)).le (by omega)
    · have e : -(q.get (ofLex j).1).1 + Complex.I * E =
          Complex.I * E - (q.get (ofLex j).1).1 := by ring
      rw [e]
      have hg2 : E / 2 ≤ ‖Complex.I * E - (q.get (ofLex j).1).1‖ := by
        rw [norm_sub_rev]; exact (hge j).1
      exact ((inv (BComputes.op (.sub hy (node j)) fun _ => hsub' j) hg2 _ hj).star
        fun _ => ninv hg2 _ hj).le (by omega)
    · exact (bcost_zero (by linarith)).le (by omega)
    · exact (bcost_zero (by linarith)).le (by omega)
  have cb : ∀ p : Fin (Nch m n₀) × Lex (Fin q.length × Fin m),
      BComputes Rb μ S₁ {fun _ : Ω => (ruleG Γ q E n₀).b p.1 p.2} (n₀ + 12) := by
    rintro ⟨c, j⟩
    have hj : (chp c).2.val ≤ n₀ := Nat.lt_succ_iff.mp (chp c).2.isLt
    set pj := q.get (ofLex j).1 with hpj
    have hp := hW pj (List.get_mem _ _)
    have hx : ‖pj.2 * Γ pj.1 (ofLex j).2 (gch c).2‖ ≤ W * W := by
      rw [norm_mul]; exact mul_le_mul hp.1 (hp.2 _ _) (norm_nonneg _) hW0
    have hWR : W * W ≤ Rb :=
      (le_mul_of_one_le_right (mul_self_nonneg W) hB1).trans ((mul_le_mul_of_nonneg_right
        (by linarith) (by positivity)).trans hB)
    have hq1 : ‖qconj (gch c).1 (pj.2 * Γ pj.1 (ofLex j).2 (gch c).2)‖ ≤ W * W := by
      unfold qconj; split_ifs
      · exact hx
      · rw [Complex.norm_conj]; exact hx
    have hq2 : ‖qmul (gch c).1 (gφ' E c) (gφ E c) pj.1‖ ≤ (1 + 2 / E) ^ n₀ :=
      qmul_le (mult_gφ hE0 hE0 c).symm (by positivity) (hzc j) _
    show BComputes Rb μ S₁ {(fun _ => qconj (gch c).1 (pj.2 * Γ pj.1 (ofLex j).2 (gch c).2) *
      qmul (gch c).1 (gφ' E c) (gφ E c) pj.1)} _
    have p1 : BComputes Rb μ S₁ {(fun _ : Ω => qconj (gch c).1 (pj.2 *
        Γ pj.1 (ofLex j).2 (gch c).2))} 2 := by
      have := BComputes.op (R := Rb) (BOp.mul (μ := μ) (wt j) (gv j (ofLex j).2 (gch c).2))
        fun _ => hx.trans hWR
      unfold qconj; split_ifs
      · exact this.le (by omega)
      · exact this.star fun _ => hx.trans hWR
    have p2 : BComputes Rb μ S₁ {(fun _ : Ω => qmul (gch c).1 (gφ' E c) (gφ E c) pj.1)}
        (n₀ + 9) := by
      unfold qmul gφ gφ'
      split_ifs with h4 h5 h6
      · exact (inv (BComputes.op (.add (node j) hy) fun _ => hadd j) (hge j).2 _ hj).le
          (by omega)
      · exact (bcost_zero (by linarith)).le (by omega)
      · have e : -pj.1 - Complex.I * E = -(pj.1 + Complex.I * E) := by ring
        rw [e]
        have hg2 : E / 2 ≤ ‖-(pj.1 + Complex.I * E)‖ := by rw [norm_neg]; exact (hge j).2
        exact ((inv ((BComputes.op (.add (node j) hy) fun _ => hadd j).neg hR1
          fun _ => hadd j) hg2 _ hj).star fun _ => ninv hg2 _ hj).le (by omega)
      · exact (bcost_zero (by linarith)).le (by omega)
    refine (p1.mul p2 fun _ => ?_).le (by omega)
    rw [norm_mul]
    refine (mul_le_mul hq1 hq2 (norm_nonneg _) (mul_self_nonneg W)).trans ?_
    refine le_trans ?_ hB
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ hρ (by omega)) (by positivity)
      (by positivity)
  have := (BComputes.range cw).union ((BComputes.range ca).union (BComputes.range cb))
  rw [Fintype.card_prod, Fintype.card_fin, hD] at this
  exact this

/-- The Hermitian part with bounds. -/
lemma bcost_hermM {N : ℕ} {X : Ω → Matrix (Fin N) (Fin N) ℂ} (hS : mEnt X ⊆ S) {γ : ℝ}
    (hX : ∀ ω i j, ‖X ω i j‖ ≤ γ) (hR1 : 1 ≤ Rb) (hγ : 2 * γ ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => herm (X ω)) (N * N * 4) := by
  have h12 : ‖((((1 / 2 : ℚ) : ℝ) : ℂ))‖ ≤ 1 / 2 := by norm_num
  have := bcost_ent (S := S) (R := Rb) (μ := μ) (X := fun ω => herm (X ω)) (c := 4) fun i j => by
    have e : (fun ω => herm (X ω) i j) = fun ω =>
        (fun _ => (((1 / 2 : ℚ) : ℝ) : ℂ)) ω * (X ω i j + star (X ω j i)) := by
      funext ω
      simp only [herm, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, Complex.real_smul]
      push_cast; ring
    have hs : ∀ ω, ‖X ω i j + star (X ω j i)‖ ≤ 2 * γ := fun ω =>
      (norm_add_le _ _).trans (by rw [norm_star]; linarith [hX ω i j, hX ω j i])
    rw [e]
    exact ((bcost_gauss (rat_gauss _) (h12.trans (by linarith))).mul
      ((BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hS _ _)) 0).add
        ((BComputes.of_subset (sub_single.mpr (mEnt_sub.mp hS _ _)) 0).star
          fun ω => (hX ω j i).trans (by linarith [norm_nonneg (X ω j i), hX ω j i]))
            fun ω => (hs ω).trans hγ) fun ω => by
        rw [norm_mul]
        nlinarith [hs ω, norm_nonneg (X ω i j + star (X ω j i)), h12, norm_nonneg
          ((((1 / 2 : ℚ) : ℝ) : ℂ))]).le (by norm_num)
  rwa [Fintype.card_fin] at this

end rule

/-! ## Newton–Schulz with bounds -/

section ns
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_rsmul (c : ℝ) (X : Matrix n n ℂ) : ‖c • X‖ = |c| * ‖X‖ := by
  have e : c • X = (c : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- The Newton–Schulz iterates grow at most like `4^{3^j}` if `κ ‖A‖ ≤ 1`. -/
lemma norm_nsIter_le {A : Matrix n n ℂ} {κ : ℝ} (hκ : 0 ≤ κ) (hA : κ * ‖A‖ ≤ 1) (j : ℕ) :
    ‖nsIter A κ j‖ ≤ 4 ^ 3 ^ j := by
  induction j with
  | zero => simp only [nsIter, pow_zero, pow_one]; exact norm_one_matrix_le.trans (by norm_num)
  | succ j ih =>
    set Q : ℝ := 4 ^ 3 ^ j with hQdef
    have hQ : 4 ≤ Q := le_self_pow₀ (by norm_num) (by positivity)
    simp only [nsIter]
    set Y := nsIter A κ j
    have a1 : ‖A * (Y * Y)‖ ≤ ‖A‖ * (‖Y‖ * ‖Y‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    have a2 : |κ| * ‖A * (Y * Y)‖ ≤ Q ^ 2 := by
      rw [abs_of_nonneg hκ]
      calc κ * ‖A * (Y * Y)‖ ≤ κ * (‖A‖ * (‖Y‖ * ‖Y‖)) := mul_le_mul_of_nonneg_left a1 hκ
        _ = (κ * ‖A‖) * (‖Y‖ * ‖Y‖) := by ring
        _ ≤ 1 * (Q * Q) := mul_le_mul hA (mul_le_mul ih ih (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
        _ = Q ^ 2 := by ring
    have a3 : |(3 : ℝ)| * ‖(1 : Matrix n n ℂ)‖ ≤ 3 := by
      rw [abs_of_pos (by norm_num)]; nlinarith [norm_one_matrix_le (n := n)]
    have h1 : ‖(3 : ℝ) • (1 : Matrix n n ℂ) - κ • (A * (Y * Y))‖ ≤ 3 + Q ^ 2 := by
      refine (_root_.norm_sub_le _ _).trans ?_
      rw [norm_rsmul, norm_rsmul]
      linarith
    rw [norm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc 1 / 2 * ‖Y * ((3 : ℝ) • 1 - κ • (A * (Y * Y)))‖ ≤ 1 / 2 * (Q * (3 + Q ^ 2)) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
      _ ≤ Q ^ 3 := by nlinarith
      _ = 4 ^ 3 ^ (j + 1) := by rw [hQdef, pow_succ 3 j, pow_mul]

end ns

/-- One step of Newton–Schulz with bounds. -/
lemma bcost_nsStep {A Y : Ω → Matrix (Fin M) (Fin M) ℂ} (κ : ℚ) (hA : mEnt A ⊆ S)
    (hY : mEnt Y ⊆ S) {a Q : ℝ} (ha : 0 ≤ a) (hAa : ∀ ω, ‖A ω‖ ≤ a) (hYQ : ∀ ω, ‖Y ω‖ ≤ Q)
    (hκ0 : (0 : ℝ) ≤ κ) (hκ1 : (κ : ℝ) ≤ 1) (hκa : (κ : ℝ) * a ≤ 1) (hQ : 4 ≤ Q)
    (hR : 2 * (M + 1) * (a + 1) * Q ^ 3 ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => (1 / 2 : ℝ) • (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) •
      (A ω * (Y ω * Y ω))))) (6 * M ^ 3 + 9 * M ^ 2) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set P : ℝ := (M + 1) * (a + 1) with hP
  have hMP : (M : ℝ) ≤ P := by nlinarith
  have hMaP : (M : ℝ) * a ≤ P := by nlinarith
  have hP1 : 1 ≤ P := by nlinarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQ23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  have h3Q : 3 + Q ^ 2 ≤ 2 * Q ^ 2 := by nlinarith
  have hK : 2 * P * Q ^ 3 ≤ Rb := by rw [hP]; linarith
  have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1
  have k1 : (M : ℝ) * (Q * Q) ≤ Rb := by
    have : (M : ℝ) * (Q * Q) ≤ P * Q ^ 3 := by
      rw [← sq]; exact mul_le_mul hMP hQ23 (by positivity) (by positivity)
    nlinarith
  have k2 : (M : ℝ) * (a * (Q * Q)) ≤ Rb := by
    have : (M : ℝ) * (a * (Q * Q)) ≤ P * Q ^ 3 := by
      rw [← mul_assoc, ← sq]; exact mul_le_mul hMaP hQ23 (by positivity) (by positivity)
    nlinarith
  have k3 : 3 + Q ^ 2 ≤ Rb := by nlinarith
  have k4 : (M : ℝ) * (Q * (3 + Q ^ 2)) ≤ Rb := by
    have : Q * (3 + Q ^ 2) ≤ 2 * Q ^ 3 := by nlinarith
    have : (M : ℝ) * (Q * (3 + Q ^ 2)) ≤ P * (2 * Q ^ 3) :=
      mul_le_mul hMP this (by positivity) (by positivity)
    nlinarith
  have k5 : 1 / 2 * (Q * (3 + Q ^ 2)) ≤ Rb := by nlinarith
  have hR1 : 1 ≤ Rb := by nlinarith
  have eY : ∀ ω i j, ‖Y ω i j‖ ≤ Q := fun ω i j => entry_le (hYQ ω) i j
  have eA : ∀ ω i j, ‖A ω i j‖ ≤ a := fun ω i j => entry_le (hAa ω) i j
  have nYY : ∀ ω, ‖Y ω * Y ω‖ ≤ Q * Q := fun ω =>
    (norm_mul_le _ _).trans (mul_le_mul (hYQ ω) (hYQ ω) (norm_nonneg _) (by positivity))
  have nAYY : ∀ ω, (κ : ℝ) * ‖A ω * (Y ω * Y ω)‖ ≤ Q ^ 2 := fun ω => by
    calc (κ : ℝ) * ‖A ω * (Y ω * Y ω)‖ ≤ κ * (a * (Q * Q)) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
            (mul_le_mul (hAa ω) (nYY ω) (norm_nonneg _) ha)) hκ0
      _ = (κ * a) * (Q * Q) := by ring
      _ ≤ 1 * (Q * Q) := mul_le_mul_of_nonneg_right hκa (by positivity)
      _ = Q ^ 2 := by ring
  have nX : ∀ ω, ‖(3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) - (κ : ℝ) • (A ω * (Y ω * Y ω))‖ ≤
      3 + Q ^ 2 := fun ω => by
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [norm_rsmul, norm_rsmul, abs_of_nonneg hκ0, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [norm_one_matrix_le (n := Fin M), nAYY ω]
  have nYX : ∀ ω, ‖Y ω * ((3 : ℝ) • 1 - (κ : ℝ) • (A ω * (Y ω * Y ω)))‖ ≤ Q * (3 + Q ^ 2) :=
    fun ω => (norm_mul_le _ _).trans (mul_le_mul (hYQ ω) (nX ω) (norm_nonneg _) (by positivity))
  refine ((bcost_mmul hY hY eY eY (by simpa using k1)).bind fun S₁ s1 g1 =>
    (bcost_mmul (hA.trans s1) g1 eA (fun ω i j => entry_le (nYY ω) i j)
      (by simpa using k2)).bind fun S₂ s2 g2 =>
    (bcost_ent (X := fun ω => (3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (κ : ℝ) • (A ω * (Y ω * Y ω))) (c := 4) fun i j => ?_).bind fun S₃ s3 g3 =>
    (bcost_mmul ((hY.trans s1).trans (s2.trans s3)) g3 eY (fun ω i j => entry_le (nX ω) i j)
      (by simpa using k4)).bind fun S₄ s4 g4 => bcost_ent (c := 2) fun i j => ?_).le ?_
  · have e : (fun ω => ((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        (κ : ℝ) • (A ω * (Y ω * Y ω))) i j) =
        fun ω => (fun _ => ((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) i j) ω -
          (fun _ => (((κ : ℝ) : ℂ))) ω * (A ω * (Y ω * Y ω)) i j := by
      funext ω; simp [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    have h3' : ‖(3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 3 := by
      rw [norm_rsmul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [norm_one_matrix_le (n := Fin M)]
    have h3 : ‖((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) i j‖ ≤ 3 := entry_le h3' i j
    have hκn : ‖(((κ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hκ0]; exact hκ1
    have hm : ∀ ω, ‖((κ : ℝ) : ℂ) * (A ω * (Y ω * Y ω)) i j‖ ≤ Q ^ 2 := fun ω => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0]
      exact (mul_le_mul_of_nonneg_left (norm_apply_le_l2_opNorm (A ω * (Y ω * Y ω)) i j)
        hκ0).trans (nAYY ω)
    rw [e]
    have g3 : ((3 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) i j ∈ gauss := by
      rw [Matrix.smul_apply, Complex.real_smul]
      exact gauss.mul_mem ⟨3, 0, by push_cast; ring⟩ (one_gauss i j)
    refine (bcost_gauss g3 (h3.trans (by linarith))).sub ((bcost_gauss (rat_gauss κ)
      (hκn.trans hR1)).mul (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp g2 i j)) 0)
        fun ω => (hm ω).trans (by nlinarith)) fun ω => ?_
    exact (_root_.norm_sub_le _ _).trans (by linarith [hm ω])
  · have e : (fun ω => ((1 / 2 : ℝ) • (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) •
        (A ω * (Y ω * Y ω))))) i j) =
        fun ω => (fun _ => (((1 / 2 : ℚ) : ℝ) : ℂ)) ω *
          (Y ω * ((3 : ℝ) • 1 - (κ : ℝ) • (A ω * (Y ω * Y ω)))) i j := by
      funext ω; rw [Matrix.smul_apply, Complex.real_smul]; push_cast; ring
    rw [e]
    have h12 : ‖((((1 / 2 : ℚ) : ℝ) : ℂ))‖ = 1 / 2 := by norm_num
    exact ((bcost_gauss (rat_gauss _) (by rw [h12]; linarith)).mul
      (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp g4 i j)) 0) fun ω => by
        rw [norm_mul, h12]
        exact (mul_le_mul_of_nonneg_left (entry_le (nYX ω) i j) (by norm_num)).trans k5).le
          (by norm_num)
  · simp only [Fintype.card_fin]; ring_nf; omega

/-- **The rows by Newton–Schulz with bounds.** If the entries of `Gt` are at most `γ` and the
    Hermitian part of `Gt_II` has norm at most `r²`, all values are at most
    `2γ + 2 (M + 1)(r² + 1) 4^{3^k}`. -/
theorem bcost_nsRows {N : ℕ} (p : Fin M → Fin N) (hMN : M ≤ N) (r k : ℕ) (hr : 1 ≤ r)
    {Gt : Ω → Matrix (Fin N) (Fin N) ℂ} (hS : mEnt Gt ⊆ S) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hG : ∀ ω c c', ‖Gt ω c c'‖ ≤ γ) (hA : ∀ ω, ‖herm ((Gt ω).submatrix p p)‖ ≤ (r : ℝ) ^ 2)
    (hR : 2 * γ + 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ k ≤ Rb) :
    BComputes Rb μ S (mEnt fun ω => nsRows p r k (Gt ω)) ((k + 2) * (8 * (N + 1) ^ 3)) := by
  set A : Ω → Matrix (Fin M) (Fin M) ℂ := fun ω => herm ((Gt ω).submatrix p p) with hAdef
  set κ : ℚ := (r : ℚ)⁻¹ ^ 2 with hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hκe : (κ : ℝ) = ((r : ℝ)⁻¹) ^ 2 := by rw [hκ]; push_cast; ring
  have hκ0 : (0 : ℝ) ≤ κ := by rw [hκe]; positivity
  have hκr : (κ : ℝ) * (r : ℝ) ^ 2 = 1 := by
    rw [hκe, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hκ1 : (κ : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hQk : (4 : ℝ) ≤ 4 ^ 3 ^ k := le_self_pow₀ (by norm_num) (by positivity)
  have hbig : 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ k ≤ Rb - 2 * γ := by linarith
  have hT1 : (4 : ℝ) ^ 3 ^ k ≤ 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ k := by
    have : (1 : ℝ) ≤ 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) := by nlinarith
    nlinarith
  have hMQ : (M : ℝ) * (4 ^ 3 ^ k * 1) ≤ 2 * (M + 1) * ((r : ℝ) ^ 2 + 1) * 4 ^ 3 ^ k := by
    have : (0 : ℝ) ≤ 4 ^ 3 ^ k := by positivity
    nlinarith
  have hγR : 2 * γ ≤ Rb := by linarith
  have hR1 : 1 ≤ Rb := by linarith
  have hAn : ∀ ω, (κ : ℝ) * ‖A ω‖ ≤ 1 := fun ω => by
    calc (κ : ℝ) * ‖A ω‖ ≤ κ * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (hA ω) hκ0
      _ = 1 := hκr
  have hY : ∀ ω j, ‖nsIter (A ω) (κ : ℝ) j‖ ≤ 4 ^ 3 ^ j := fun ω j =>
    norm_nsIter_le hκ0 (hAn ω) j
  have e : (fun ω => nsRows p r k (Gt ω)) =
      fun ω => (((r : ℚ)⁻¹ : ℚ) : ℝ) • nsIter (A ω) (κ : ℝ) k * sel p := by
    funext ω; simp only [nsRows, hAdef, hκ]; push_cast; rfl
  rw [e]
  have hrn : ‖((((r : ℚ)⁻¹ : ℚ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; push_cast
    rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hr1
  have hZ : ∀ ω i j, ‖((((r : ℚ)⁻¹ : ℚ) : ℝ) • nsIter (A ω) (κ : ℝ) k) i j‖ ≤ 4 ^ 3 ^ k :=
    fun ω i j => by
      rw [Matrix.smul_apply, Complex.real_smul, norm_mul]
      exact (mul_le_mul hrn (entry_le (hY ω k) i j) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
  have hsel : ∀ (i : Fin M) (j : Fin N), ‖sel p i j‖ ≤ 1 := fun i j => by
    unfold sel; split_ifs <;> simp
  set T : ℕ → Set (Ω → ℂ) := fun j => mEnt fun ω => nsIter (A ω) (κ : ℝ) j with hT
  refine ((bcost_hermM (X := fun ω => (Gt ω).submatrix p p)
    (mEnt_sub.mpr fun i j => mEnt_sub.mp hS (p i) (p j)) (fun ω i j => hG ω (p i) (p j)) hR1
      hγR).bind fun S₁ s1 g1 =>
    (bcost_ent (X := fun _ : Ω => (1 : Matrix (Fin M) (Fin M) ℂ)) (c := 1) fun i j =>
      bcost_gauss (one_gauss i j) ((entry_le norm_one_matrix_le i j).trans hR1)).bind
    fun S₂ s2 g2 =>
    (BComputes.loop (T := T) k g2 fun j hj S₃ s3 g3 =>
      bcost_nsStep κ ((g1.trans s2).trans s3) g3 (by positivity) hA (fun ω => hY ω j) hκ0 hκ1
        (le_of_eq hκr) (le_self_pow₀ (by norm_num) (by positivity)) (by
          rw [← pow_mul, ← pow_succ]
          refine le_trans ?_ (hbig.trans (by linarith))
          gcongr
          · norm_num
          · omega)).bind fun S₄ s4 g4 =>
    (bcost_ent (c := 2) fun i j => ?_).bind fun S₅ s5 g5 =>
    (bcost_ent (X := fun _ : Ω => sel p) (c := 1) fun i j => bcost_gauss ?_
      ((hsel i j).trans hR1)).bind fun S₆ s6 g6 =>
    bcost_mmul (g5.trans s6) g6 hZ (fun _ => hsel) (by
      simp only [Fintype.card_fin]; linarith)).le ?_
  · have e : (fun ω => ((((r : ℚ)⁻¹ : ℚ) : ℝ) • nsIter (A ω) (κ : ℝ) k) i j) =
        fun ω => (fun _ => ((((r : ℚ)⁻¹ : ℚ) : ℝ) : ℂ)) ω * nsIter (A ω) (κ : ℝ) k i j := by
      funext ω; rw [Matrix.smul_apply, Complex.real_smul]
    rw [e]
    refine (bcost_gauss (rat_gauss _) (hrn.trans hR1)).mul
      (BComputes.of_subset (sub_single.mpr (mEnt_sub.mp g4 i j)) 0) fun ω => ?_
    have := hZ ω i j
    rw [Matrix.smul_apply, Complex.real_smul] at this
    exact this.trans (by linarith)
  · unfold sel; split_ifs
    exacts [gauss.one_mem, gauss.zero_mem]
  · simp only [Fintype.card_fin]
    have h1 : 6 * M ^ 3 + 9 * M ^ 2 ≤ 8 * (N + 1) ^ 3 := by
      have : M ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hMN 2
      have : M ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hMN 3
      have e : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
      omega
    have h2 : k * (6 * M ^ 3 + 9 * M ^ 2) ≤ k * (8 * (N + 1) ^ 3) := Nat.mul_le_mul_left k h1
    have h3 : M * M * 4 + M * M * 1 + M * M * 2 + M * N * 1 + M * N * (2 * M + 1) ≤
        16 * (N + 1) ^ 3 := by
      have : M * M ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : M * N ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : M * N * M ≤ (N + 1) * (N + 1) * (N + 1) := Nat.mul_le_mul this (by omega)
      have e3 : (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by ring
      have : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    have e : (k + 2) * (8 * (N + 1) ^ 3) = k * (8 * (N + 1) ^ 3) + 16 * (N + 1) ^ 3 := by ring
    rw [e]
    nlinarith

end ImpurityComplexity.Quench
