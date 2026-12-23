import ImpurityComplexity.JiangBitsCore
import ImpurityComplexity.JiangCostFull

/-!
# Size of the linear algebra programs

The programs of `FreeFermionCost` in the calculus `SC`: products (`sc_mmul`), Taylor polynomials and
powers of matrices (`sc_expT`), and determinants by Bird's algorithm (`sc_det`), for matrices whose
dimensions are at most a power of `Z`. The iterates of the loops are bounded by the largest entry.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]
  {c c' e : ℕ}

section vectors
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Entries computed one at a time. -/
lemma sc_ent (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e) {X : Ω → Matrix α β ℂ}
    (h : ∀ i j, SC Z μ S {fun ω => X ω i j} c) : SC Z μ S (mEnt X) (2 * e + c) :=
  SC.range (f := fun (p : α × β) ω => X ω p.1 p.2)
    (by rw [Fintype.card_prod]; exact mul_size hα hβ (by omega)) fun p => h p.1 p.2

lemma sc_vent (hα : Fintype.card α ≤ Z ^ e) {v : Ω → α → ℂ}
    (h : ∀ i, SC Z μ S {fun ω => v ω i} c) : SC Z μ S (vEnt v) (e + c) := SC.range hα h

/-- A scalar product. -/
lemma sc_dot (hα : Fintype.card α ≤ Z ^ e) {v w : Ω → α → ℂ} (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S) :
    SC Z μ S {fun ω => v ω ⬝ᵥ w ω} (2 * e + 3) :=
  (sc_sum Finset.univ (f := fun i ω => v ω i * w ω i) (by rwa [Finset.card_univ])
    fun i _ => sc_mul (vEnt_sub.mp hv i) (vEnt_sub.mp hw i)).le (by omega)

/-- A matrix-vector product. -/
lemma sc_mulVec (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e)
    {A : Ω → Matrix α β ℂ} {w : Ω → β → ℂ} (hA : mEnt A ⊆ S) (hw : vEnt w ⊆ S) :
    SC Z μ S (vEnt fun ω => A ω *ᵥ w ω) (3 * e + 3) :=
  (sc_vent hα fun i => sc_dot hβ (v := fun ω => A ω i)
    (vEnt_sub.mpr fun j => mEnt_sub.mp hA i j) hw).le (by omega)

/-- A product of matrices. -/
lemma sc_mmul (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e)
    (hγ : Fintype.card γ ≤ Z ^ e) {X : Ω → Matrix α β ℂ} {Y : Ω → Matrix β γ ℂ}
    (hX : mEnt X ⊆ S) (hY : mEnt Y ⊆ S) : SC Z μ S (mEnt fun ω => X ω * Y ω) (4 * e + 3) :=
  (sc_ent hα hγ fun i j => sc_dot hβ (v := fun ω => X ω i) (w := fun ω k => Y ω k j)
    (vEnt_sub.mpr fun k => mEnt_sub.mp hX i k) (vEnt_sub.mpr fun k => mEnt_sub.mp hY k j)).le
      (by omega)

lemma sc_smulM (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e) {x : Ω → ℂ}
    {X : Ω → Matrix α β ℂ} (hx : x ∈ S) (hX : mEnt X ⊆ S) :
    SC Z μ S (mEnt fun ω => x ω • X ω) (2 * e + 1) :=
  sc_ent hα hβ fun i j => by simpa using sc_mul hx (mEnt_sub.mp hX i j)

lemma sc_maddM (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e)
    {X Y : Ω → Matrix α β ℂ} (hX : mEnt X ⊆ S) (hY : mEnt Y ⊆ S) :
    SC Z μ S (mEnt fun ω => X ω + Y ω) (2 * e + 1) :=
  sc_ent hα hβ fun i j => by simpa using sc_add (mEnt_sub.mp hX i j) (mEnt_sub.mp hY i j)

/-- A constant matrix with entries in `ℚ + iℚ` of modulus at most `1`. -/
lemma sc_const (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e) {G : Matrix α β ℂ}
    (hG : GMat G) (h1 : ∀ i j, ‖G i j‖ ≤ 1) : SC Z μ S (mEnt fun _ => G) (2 * e) :=
  sc_ent (X := fun _ => G) (c := 0) hα hβ fun i j =>
    sc_gauss (hG i j) ((h1 i j).trans one_le_two)

lemma sc_oneM [DecidableEq α] (hα : Fintype.card α ≤ Z ^ e) :
    SC Z μ S (mEnt fun _ : Ω => (1 : Matrix α α ℂ)) (2 * e) :=
  sc_const hα hα one_mem_gauss' norm_one_apply_le

lemma sc_zeroM (hα : Fintype.card α ≤ Z ^ e) (hβ : Fintype.card β ≤ Z ^ e) :
    SC Z μ S (mEnt fun _ : Ω => (0 : Matrix α β ℂ)) (2 * e) :=
  sc_const hα hβ (fun _ _ => gauss.zero_mem) fun _ _ => by simp

/-- **A combination of constant matrices** with computed coefficients. -/
lemma sc_lincomb {ν : Type*} [Fintype ν] (hα : Fintype.card α ≤ Z ^ e)
    (hβ : Fintype.card β ≤ Z ^ e) (hν : Fintype.card ν ≤ Z ^ e) {x : ν → Ω → ℂ}
    (hx : ∀ a, SC Z μ S {x a} c) {R : ν → Matrix α β ℂ} (hR : ∀ a, GMat (R a))
    (h1 : ∀ a i j, ‖R a i j‖ ≤ 1) :
    SC Z μ S (mEnt fun ω => ∑ a, x a ω • R a) (5 * e + c + 6) := by
  refine ((SC.range hν hx).bind (c' := 4 * e + 5) fun S' _ h => ?_).le (by omega)
  refine (sc_ent hα hβ (c := 2 * e + 5) fun i j => ?_).le (by omega)
  have h3 := sc_sum (S := S') (c := 3) (μ := μ) Finset.univ (f := fun a ω => x a ω * R a i j)
    (by rwa [Finset.card_univ]) fun a _ =>
      ((SC.mem (h ⟨a, rfl⟩)).mul (sc_gauss (hR a i j) ((h1 a i j).trans (by norm_num)))).le
        (by omega)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact h3.le (by omega)

end vectors

/-! ## Taylor polynomials and powers -/

/-- The entries of a power of a matrix. -/
lemma pow_ent_le {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {X : ℝ}
    (hY : ∀ i j, ‖Y i j‖ ≤ X) (r : ℕ) : ∀ i j, ‖(Y ^ r) i j‖ ≤ (Fintype.card n * X) ^ r := by
  induction r with
  | zero => intro i j; simpa using norm_one_apply_le i j
  | succ r ih =>
    intro i j
    have hX : 0 ≤ X := (norm_nonneg _).trans (hY i j)
    rw [pow_succ, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖(Y ^ r) i k * Y k j‖ ≤ ∑ _k : n, (Fintype.card n * X) ^ r * X :=
          Finset.sum_le_sum fun k _ => by
            rw [norm_mul]; exact mul_le_mul (ih i k) (hY k j) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma nat_mul_le {X : ℝ} (hX : 2 ≤ X) (n : ℕ) : (n : ℝ) * X ≤ X ^ (n + 1) := by
  rw [pow_succ]; exact mul_le_mul_of_nonneg_right (nat_le_pow hX le_rfl) (by linarith)

/-- The entries of the terms and partial sums of a Taylor polynomial. -/
lemma tay_ent_le {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} {X : ℝ} (hX : 2 ≤ X)
    (hY : ∀ i j, ‖Y i j‖ ≤ X) (r : ℕ) (i j : Fin n) :
    ‖(((r.factorial : ℂ))⁻¹ • Y ^ r) i j‖ ≤ X ^ ((n + 1) * r) ∧
      ‖tay r Y i j‖ ≤ X ^ ((n + 2) * r) := by
  have h1 : ∀ r, ‖(((r.factorial : ℂ))⁻¹ • Y ^ r) i j‖ ≤ X ^ ((n + 1) * r) := fun r => by
    rw [Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
    have hf : ((r.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr r.factorial_ne_zero)
    have h2 := pow_ent_le hY r i j
    rw [Fintype.card_fin] at h2
    calc _ ≤ 1 * (n * X) ^ r := mul_le_mul hf h2 (norm_nonneg _) zero_le_one
      _ ≤ (X ^ (n + 1)) ^ r := by
          rw [one_mul]; exact pow_le_pow_left₀ (by positivity) (nat_mul_le hX n) r
      _ = _ := (pow_mul _ _ _).symm
  refine ⟨h1 r, ?_⟩
  rw [tay, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q ∈ Finset.range r, X ^ ((n + 1) * r) := Finset.sum_le_sum fun q hq =>
        (h1 q).trans (pow_le_pow_right₀ (by linarith)
          (Nat.mul_le_mul_left _ (Finset.mem_range.mp hq).le))
    _ = r * X ^ ((n + 1) * r) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ X ^ r * X ^ ((n + 1) * r) := by gcongr; exact nat_le_pow hX le_rfl
    _ = _ := by rw [← pow_add]; congr 1; ring

lemma two_size (Z : ℕ) [hZ : Fact (2 ≤ Z)] : 2 ≤ Z ^ 1 := by rw [pow_one]; exact hZ.out

/-- A Taylor polynomial of a matrix. -/
lemma sc_tayM {n : ℕ} (hn : n ≤ Z ^ e) {Y : Ω → Matrix (Fin n) (Fin n) ℂ} (hY : mEnt Y ⊆ S)
    {R : ℕ} (hR : R ≤ Z ^ e) : SC Z μ S (mEnt fun ω => tay R (Y ω)) (15 * e + 20) := by
  have hn' : Fintype.card (Fin n) ≤ Z ^ e := by simpa using hn
  let P : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun r ω => ((r.factorial : ℂ))⁻¹ • Y ω ^ r
  let V : ℕ → Set (Ω → ℂ) := fun r => mEnt (P r) ∪ mEnt fun ω => tay r (Y ω)
  have hP : ∀ r ω, P (r + 1) ω = (((1 / (r + 1) : ℚ) : ℂ)) • (Y ω * P r ω) := by
    intro r ω
    simp only [P, mul_smul_comm, smul_smul, pow_succ', Nat.factorial_succ]
    congr 1; push_cast; rw [mul_inv]; ring
  have h0 : SC Z μ S (V 0) (4 * e + 1) := by
    refine ((sc_oneM hn').union (sc_zeroM hn' hn')).mono subset_rfl ?_ (by omega)
    refine Set.union_subset_union (le_of_eq ?_) (le_of_eq ?_)
    · simp [P]
    · simp [tay]
  have hstep : ∀ r, ∀ S', S ⊆ S' → V r ⊆ S' → SC Z μ S' (V (r + 1)) (8 * e + 9) := by
    intro r S' hS hV
    have g1 : mEnt (P r) ⊆ S' := fun x hx => hV (.inl hx)
    have g2 : mEnt (fun ω => tay r (Y ω)) ⊆ S' := fun x hx => hV (.inr hx)
    have hq : ‖(((1 / (r + 1) : ℚ)) : ℂ)‖ ≤ 2 := by
      push_cast
      rw [norm_div, norm_one, show (r : ℂ) + 1 = ((r + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, div_le_iff₀ (by positivity)]
      push_cast; nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
    refine ((sc_mmul hn' hn' hn' (hY.trans hS) g1).bind fun S₁ s1 t1 =>
      (sc_rat (S := S₁) (1 / (r + 1) : ℚ) hq).bind fun S₂ s2 t2 =>
      (sc_smulM hn' hn' (sub_single.mp t2) (t1.trans s2)).union
      (sc_maddM hn' hn' (g2.trans (s1.trans s2)) (g1.trans (s1.trans s2)))).mono
        subset_rfl ?_ (by omega)
    intro x hx
    rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, by simp only [hP]⟩
    · exact Or.inr ⟨p, by simp only [tay, Finset.sum_range_succ]; rfl⟩
  refine (h0.bind (c' := e + (2 * e + 2) + (8 * e + 9)) fun S' s1 g1 =>
    (SC.loop (T := V) (n := R) (b := 2 * e + 2) hR g1 (fun j hj X hX _ hS t ht ω => ?_)
      fun j _ S'' s2 g2 => hstep j S'' (s1.trans s2) g2).sub subset_rfl
        fun x hx => Or.inr hx).le (by omega)
  have hYX : ∀ i j, ‖Y ω i j‖ ≤ X := fun i j => hS _ (s1 (mEnt_sub.mp hY i j)) ω
  have hX1 : 1 ≤ X := by linarith
  have hsize : (n + 2) * j ≤ Z ^ (2 * e + 2) :=
    mul_size (add_size hn (two_size Z) (d := e + 2) (by omega) (by omega)) (hj.le.trans hR)
      (by omega)
  have hp := pow_le_pow_right₀ hX1 hsize
  have hp' := pow_le_pow_right₀ hX1 ((Nat.mul_le_mul_right j (Nat.le_succ (n + 1))).trans hsize)
  rcases ht with ⟨⟨i, k⟩, rfl⟩ | ⟨⟨i, k⟩, rfl⟩
  · exact (tay_ent_le hX hYX j i k).1.trans hp'
  · exact (tay_ent_le hX hYX j i k).2.trans hp

/-- A power of a matrix. -/
lemma sc_powM {n : ℕ} (hn : n ≤ Z ^ e) {P : Ω → Matrix (Fin n) (Fin n) ℂ} (hP : mEnt P ⊆ S)
    {k : ℕ} (hk : k ≤ Z ^ e) : SC Z μ S (mEnt fun ω => P ω ^ k) (10 * e + 10) := by
  have hn' : Fintype.card (Fin n) ≤ Z ^ e := by simpa using hn
  refine ((sc_oneM hn').bind (c' := e + (2 * e + 2) + (4 * e + 3)) fun S' s1 g1 =>
    SC.loop (T := fun j => mEnt fun ω => P ω ^ j) (b := 2 * e + 2) hk (by simpa using g1)
      (fun j hj X hX _ hS t ht ω => ?_) fun j _ S'' s2 g2 => ?_).le (by omega)
  · have hPX : ∀ i j, ‖P ω i j‖ ≤ X := fun i j => hS _ (s1 (mEnt_sub.mp hP i j)) ω
    obtain ⟨⟨i, l⟩, rfl⟩ := ht
    have h2 := pow_ent_le hPX j i l
    rw [Fintype.card_fin] at h2
    refine h2.trans ((pow_le_pow_left₀ (by positivity) (nat_mul_le hX n) j).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (mul_size (add_size hn (one_le_pow_size Z 0)
      (d := e + 2) (by omega) (by omega)) (hj.le.trans hk) (by omega))
  · have := sc_mmul (μ := μ) hn' hn' hn' (hP.trans (s1.trans s2)) g2
    simpa only [← pow_succ'] using this

/-- The Taylor approximation of `e^{c h}`. -/
lemma sc_expT {n : ℕ} (hn : n ≤ Z ^ e) {x : Ω → ℂ} {h : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hx : x ∈ S) (hh : mEnt h ⊆ S) {N R : ℕ} (hN : N ≤ Z ^ e) (hR : R ≤ Z ^ e) :
    SC Z μ S (mEnt fun ω => expT N R (x ω) (h ω)) (27 * e + 36) := by
  have hn' : Fintype.card (Fin n) ≤ Z ^ e := by simpa using hn
  have e1 : (fun ω => tay R ((((1 / N : ℚ) : ℂ) * x ω) • h ω)) =
      fun ω => tay R ((N : ℂ)⁻¹ • (x ω • h ω)) := by
    funext ω; rw [smul_smul]; push_cast; rw [one_div]
  have hq : ‖(((1 / N : ℚ)) : ℂ)‖ ≤ 2 := by
    push_cast
    rw [norm_div, norm_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · simp
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h0
      rw [div_le_iff₀ (by linarith)]; linarith
  exact ((sc_rat (S := S) (1 / N : ℚ) hq).bind fun S₁ s1 t1 =>
    (sc_mul (sub_single.mp t1) (s1 hx)).bind fun S₂ s2 t2 =>
    (sc_smulM hn' hn' (sub_single.mp t2) (hh.trans (s1.trans s2))).bind fun S₃ s3 t3 =>
    (sc_tayM hn t3 hR).bind fun S₄ s4 t4 => sc_powM hn (e1 ▸ t4) hN).le (by omega)

/-! ## Determinants -/

open BirdDet in
lemma sc_birdStep {n : ℕ} (hn : n ≤ Z ^ e) {A F : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : mEnt A ⊆ S) (hF : mEnt F ⊆ S) :
    SC Z μ S (mEnt fun ω => Spec.stepEntry (A ω) (F ω)) (6 * e + 12) := by
  have hn' : Fintype.card (Fin n) ≤ Z ^ e := by simpa using hn
  refine (sc_ent hn' hn' (c := 4 * e + 12) fun i j => ?_).le (by omega)
  have e1 : (fun ω => Spec.stepEntry (A ω) (F ω) i j) = fun ω =>
      (∑ k ∈ Finset.Ioi i, F ω i k * A ω k j) - (∑ k ∈ Finset.Ioi i, F ω k k) * A ω i j := by
    funext ω; simp [Spec.stepEntry_eq]; ring
  rw [e1]
  have hc : (Finset.Ioi i).card ≤ Z ^ e := (Finset.card_le_univ _).trans hn'
  exact ((sc_sum (Finset.Ioi i) (f := fun k ω => F ω i k * A ω k j) hc
    fun k _ => sc_mul (mEnt_sub.mp hF i k) (mEnt_sub.mp hA k j)).sub'
      ((sc_sum' (Finset.Ioi i) (f := fun k ω => F ω k k) hc fun k _ => mEnt_sub.mp hF k k).mul
        (SC.mem (mEnt_sub.mp hA i j)))).le (by omega)

lemma bird_ent_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {X : ℝ} (hX : 2 ≤ X)
    (hA : ∀ i j, ‖A i j‖ ≤ X) (t : ℕ) : ∀ i j,
      ‖(BirdDet.Spec.stepEntry A)^[t] A i j‖ ≤ X ^ ((n + 2) * t + 1) := by
  induction t with
  | zero => intro i j; simpa using hA i j
  | succ t ih =>
    intro i j
    have hX0 : 0 ≤ X := by linarith
    set F := (BirdDet.Spec.stepEntry A)^[t] A
    set M := X ^ ((n + 2) * t + 1)
    have hM : 0 ≤ M := by positivity
    have e1 : BirdDet.Spec.stepEntry A F i j =
        (∑ k ∈ Finset.Ioi i, F i k * A k j) - (∑ k ∈ Finset.Ioi i, F k k) * A i j := by
      simp [BirdDet.Spec.stepEntry_eq]; ring
    have hc : ((Finset.Ioi i).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have h1 : ‖∑ k ∈ Finset.Ioi i, F i k * A k j‖ ≤ n * (M * X) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
        (b := ∑ _k ∈ Finset.Ioi i, M * X) ?_)
      · rw [norm_mul]; exact mul_le_mul (ih i k) (hA k j) (norm_nonneg _) hM
      · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    have h2 : ‖∑ k ∈ Finset.Ioi i, F k k‖ ≤ n * M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ih k k).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    rw [Function.iterate_succ_apply', e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ n * (M * X) + n * M * X := add_le_add h1
          (mul_le_mul h2 (hA i j) (norm_nonneg _) (by positivity))
      _ = 2 * (n * X) * M := by ring
      _ ≤ X * X ^ (n + 1) * M := by gcongr; exact nat_mul_le hX n
      _ = X ^ ((n + 2) * (t + 1) + 1) := by simp only [M]; rw [← pow_succ', ← pow_add]; ring_nf

/-- **Size of a determinant**, by Bird's division-free algorithm. -/
theorem sc_det {n : ℕ} (hn : n ≤ Z ^ e) {A : Ω → Matrix (Fin n) (Fin n) ℂ} (hA : mEnt A ⊆ S) :
    SC Z μ S {fun ω => (A ω).det} (9 * e + 24) := by
  cases n with
  | zero => simpa using (sc_one (S := S) (Z := Z) (μ := μ)).le (Nat.zero_le (9 * e + 24))
  | succ k =>
    have e1 : (fun ω => (A ω).det) = fun ω =>
        (-1 : ℂ) ^ k * (BirdDet.Spec.stepEntry (A ω))^[k] (A ω) 0 0 := by
      funext ω; exact det_eq_bird (A ω)
    rw [e1]
    have h1 : SC Z μ S (mEnt fun ω => (BirdDet.Spec.stepEntry (A ω))^[k] (A ω))
        (e + (2 * e + 3) + (6 * e + 12)) := by
      refine SC.loop (T := fun j => mEnt fun ω => (BirdDet.Spec.stepEntry (A ω))^[j] (A ω))
        (b := 2 * e + 3) ((Nat.le_succ k).trans hn) (by simpa using hA)
        (fun j hj X hX _ hS t ht ω => ?_) fun j _ S' s1 g1 => ?_
      · obtain ⟨⟨i, l⟩, rfl⟩ := ht
        refine (bird_ent_le hX (fun i j => hS _ (mEnt_sub.mp hA i j) ω) j i l).trans ?_
        exact pow_le_pow_right₀ (by linarith) (add_size (mul_size (add_size hn (two_size Z)
          (d := e + 2) (by omega) (by omega)) (show j ≤ Z ^ e by omega) (d := 2 * e + 2) (by omega))
            (one_le_pow_size Z 0) (by omega) (by omega))
      · simp only [Function.iterate_succ_apply']
        exact sc_birdStep hn (hA.trans s1) g1
    have hg : (-1 : ℂ) ^ k ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) k
    exact ((sc_gauss (S := S) hg (by simp)).mul (h1.sub subset_rfl
      (sub_single.mpr (mEnt_sub.mp subset_rfl 0 0)))).le (by omega)

end ImpurityComplexity.Arith
