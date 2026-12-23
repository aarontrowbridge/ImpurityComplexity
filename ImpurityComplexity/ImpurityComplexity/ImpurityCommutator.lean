import ImpurityComplexity.NestedCommutator
import ImpurityComplexity.ExpLemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Nested commutators of a quantum impurity Hamiltonian

`nested_commutator_bound` takes the effect of one commutator as a hypothesis. Here it is derived for
`H = H_imp + ∑_α (d_α† a(V_α) + a(V_α)† d_α) + K` with a free fermionic bath, which gives
`‖ad_H^n A‖ ≤ n! Λ^n` with `Λ = max (Λ_imp + 4v) (E + v)`, independent of the number of bath modes.
-/

namespace ImpurityComplexity

section WeightedLemmas

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {S : ℕ → Set E} {k : ℕ}

lemma Weighted.zero : Weighted S k 0 0 := ⟨[], by simp, by simp, by simp⟩

lemma Weighted.mono {k' : ℕ} {c c' : ℝ} {x : E} (h : Weighted S k c x) (hk : k ≤ k') (hc : c ≤ c') :
    Weighted S k' c' x := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, fun p hp => (h1 p hp).imp fun j hj => ⟨hj.1.trans hk, hj.2⟩, h2.trans hc, h3⟩

lemma Weighted.add {c c' : ℝ} {x y : E} (hx : Weighted S k c x) (hy : Weighted S k c' y) :
    Weighted S k (c + c') (x + y) := by
  obtain ⟨l, h1, h2, rfl⟩ := hx
  obtain ⟨m, g1, g2, rfl⟩ := hy
  refine ⟨l ++ m, ?_, by simpa using add_le_add h2 g2, by simp⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (h1 p) (g1 p)

lemma Weighted.sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {x : ι → E}
    (h : ∀ i ∈ s, Weighted S k (c i) (x i)) : Weighted S k (∑ i ∈ s, c i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Weighted.zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Weighted.of_smul {j : ℕ} (hj : j ≤ k) {z : ℂ} {c : ℝ} {x : E} (hx : x ∈ S j) (hz : ‖z‖ ≤ c) :
    Weighted S k c (z • x) :=
  ⟨[(z, x)], by intro p hp; rw [List.mem_singleton.mp hp]; exact ⟨j, hj, hx⟩, by simpa, by simp⟩

end WeightedLemmas

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A quantum impurity model: a free fermionic bath with annihilators `a x`, a unital algebra `imp`
    of impurity operators, and a parity `par` that makes bath and impurity operators graded-commute.
    `K` generates the free bath evolution with one-particle Hamiltonian `h`. -/
structure ImpurityModel (A V ι : Type*) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- bath annihilation operators -/
  a : V →ₗ[ℂ] A
  car : ∀ x y, a x * a y = -(a y * a x)
  car_star : ∀ x y, star (a x) * a y + a y * star (a x) = (inner ℂ x y : ℂ) • (1 : A)
  /-- impurity operators and their parity automorphism -/
  imp : Subalgebra ℂ A
  par : A →ₐ[ℂ] A
  par_mem : ∀ {O}, O ∈ imp → par O ∈ imp
  par_norm : ∀ O, ‖par O‖ ≤ ‖O‖
  graded : ∀ x, ∀ O ∈ imp, a x * O = par O * a x
  graded_star : ∀ x, ∀ O ∈ imp, star (a x) * O = par O * star (a x)
  /-- impurity modes -/
  d : ι → A
  d_mem : ∀ α, d α ∈ imp
  d_star_mem : ∀ α, star (d α) ∈ imp
  d_norm : ∀ α, ‖d α‖ ≤ 1
  d_odd : ∀ α, par (d α) = -d α
  d_star_odd : ∀ α, par (star (d α)) = -star (d α)
  /-- impurity Hamiltonian -/
  Himp : A
  Himp_mem : Himp ∈ imp
  Himp_even : par Himp = Himp
  /-- hybridization vectors -/
  hyb : ι → V
  /-- bath Hamiltonian -/
  K : A
  h : V →ₗ[ℂ] V
  K_imp : ∀ O ∈ imp, K * O = O * K
  K_a : ∀ x, K * a x - a x * K = -a (h x)
  K_a_star : ∀ x, K * star (a x) - star (a x) * K = star (a (h x))

namespace ImpurityModel

variable {ι : Type*} [Fintype ι] (M : ImpurityModel A V ι)

/-- The coupling of channel `α`. -/
def coupling (α : ι) : A := star (M.d α) * M.a (M.hyb α) + star (M.a (M.hyb α)) * M.d α

/-- The full Hamiltonian. -/
def H : A := M.Himp + ∑ α, M.coupling α + M.K

/-- `ad_X`. -/
noncomputable def adj (X : A) : A →ₗ[ℂ] A := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

omit [StarRing A] [CStarRing A] [StarModule ℂ A] in
lemma adj_apply (X y : A) : adj X y = X * y - y * X := rfl

omit [StarRing A] [CStarRing A] [StarModule ℂ A] in
lemma adj_mul (X y z : A) : adj X (y * z) = adj X y * z + y * adj X z := by
  simp only [adj_apply]; noncomm_ring

include M in
omit [StarModule ℂ A] [Fintype ι] in
/-- Bath modes have norm at most that of their one-particle vector. -/
lemma norm_a_le (x : V) : ‖M.a x‖ ≤ ‖x‖ := by
  set b := M.a x
  have hbb : b * b = 0 := by
    have h := M.car x x
    have h2 : (2 : ℂ) • (b * b) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp [b]
    simpa using h2
  have h1 : star b * b * (star b * b) = ((‖x‖ ^ 2 : ℝ) : ℂ) • (star b * b) := by
    have h := M.car_star x x
    have h3 : b * star b = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star b * b := by
      rw [eq_sub_iff_add_eq, add_comm, h, inner_self_eq_norm_sq_to_K]; norm_cast
    calc star b * b * (star b * b) = star b * (b * star b) * b := by noncomm_ring
      _ = _ := by
        rw [h3, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
        rw [show star b * (star b * b) * b = star b * star b * (b * b) by noncomm_ring, hbb]
        simp
  have h2 : ‖star b * b * (star b * b)‖ = ‖star b * b‖ * ‖star b * b‖ := by
    have : star (star b * b) = star b * b := by simp
    nth_rewrite 1 [← this]; exact CStarRing.norm_star_mul_self
  have h4 : ‖star b * b‖ = ‖b‖ * ‖b‖ := CStarRing.norm_star_mul_self
  have h5 : ‖star b * b‖ * ‖star b * b‖ = ‖x‖ ^ 2 * ‖star b * b‖ := by
    rw [← h2, h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases (norm_nonneg b).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · have h6 : 0 < ‖star b * b‖ := by rw [h4]; positivity
    have h7 : ‖b‖ * ‖b‖ = ‖x‖ ^ 2 := by rw [← h4]; exact mul_right_cancel₀ h6.ne' h5
    nlinarith [norm_nonneg x]

/-- `b` is a bath annihilator or creator with one-particle norm at most `c`. -/
def Mode (c : ℝ) (b : A) : Prop := ∃ x, ‖x‖ ≤ c ∧ (b = M.a x ∨ b = star (M.a x))

/-- Monomials `O b₁ ⋯ b_k`. -/
def S (k : ℕ) : Set A :=
  {y | ∃ O ∈ M.imp, ‖O‖ ≤ 1 ∧ ∃ bs : List A, bs.length = k ∧ (∀ b ∈ bs, M.Mode 1 b) ∧ y = O * bs.prod}

omit [StarModule ℂ A] [Fintype ι] in
lemma Mode.norm_le {b : A} {c : ℝ} (h : M.Mode c b) : ‖b‖ ≤ c := by
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact (M.norm_a_le x).trans hx
  · rw [norm_star]; exact (M.norm_a_le x).trans hx

omit [CStarRing A] [Fintype ι] in
/-- A mode is a multiple of a normalized mode. -/
lemma Mode.normalize {b : A} {c : ℝ} (h : M.Mode c b) :
    ∃ (r : ℝ) (b' : A), 0 ≤ r ∧ r ≤ c ∧ M.Mode 1 b' ∧ b = (r : ℂ) • b' := by
  obtain ⟨x, hx, hb⟩ := h
  have hx' : x = ((‖x‖ : ℝ) : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x) := by
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]; simp
  have hn : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]; exact inv_mul_le_one
  rcases hb with rfl | rfl
  · refine ⟨‖x‖, M.a (((‖x‖⁻¹ : ℝ) : ℂ) • x), norm_nonneg _, hx, ⟨_, hn, Or.inl rfl⟩, ?_⟩
    rw [← map_smul, ← hx']
  · refine ⟨‖x‖, star (M.a (((‖x‖⁻¹ : ℝ) : ℂ) • x)), norm_nonneg _, hx, ⟨_, hn, Or.inr rfl⟩, ?_⟩
    conv_lhs => rw [hx', map_smul, star_smul]
    simp

omit [StarModule ℂ A] [Fintype ι] in
lemma norm_S_le [Nontrivial A] {k : ℕ} {y : A} (hy : y ∈ M.S k) : ‖y‖ ≤ 1 := by
  obtain ⟨O, _, hO, bs, hlen, hbs, rfl⟩ := hy
  have : ‖bs.prod‖ ≤ 1 := by
    clear hO hlen
    induction bs with
    | nil => simp [CStarRing.norm_one]
    | cons b bs ih =>
      rw [List.prod_cons]
      exact (norm_mul_le _ _).trans (mul_le_one_real (Mode.norm_le M (hbs b (by simp))) (norm_nonneg _)
        (ih fun c hc => hbs c (by simp [hc])))
  exact (norm_mul_le _ _).trans (mul_le_one_real hO (norm_nonneg _) this)

omit [StarRing A] [CStarRing A] [StarModule ℂ A] in
private lemma scale (O : A) : ∃ O' : A, (∃ r : ℝ, O' = (r : ℂ) • O) ∧ ‖O'‖ ≤ 1 ∧
    O = ((‖O‖ : ℝ) : ℂ) • O' := by
  refine ⟨((‖O‖⁻¹ : ℝ) : ℂ) • O, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]; exact inv_mul_le_one
  · rcases eq_or_ne O 0 with rfl | h0
    · simp
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]; simp

omit [CStarRing A] [StarModule ℂ A] [Fintype ι] in
/-- An impurity operator times normalized modes. -/
lemma weighted_mono {O : A} (hO : O ∈ M.imp) {bs : List A} (hbs : ∀ b ∈ bs, M.Mode 1 b) {k : ℕ}
    (hk : bs.length ≤ k) {c : ℝ} (hc : ‖O‖ ≤ c) : Weighted M.S k c (O * bs.prod) := by
  obtain ⟨O', ⟨r, hr⟩, h1, h2⟩ := scale O
  have : O * bs.prod = ((‖O‖ : ℝ) : ℂ) • (O' * bs.prod) := by
    conv_lhs => rw [h2, smul_mul_assoc]
  rw [this]
  exact Weighted.of_smul hk ⟨O', by rw [hr]; exact M.imp.smul_mem hO _, h1, bs, rfl, hbs, rfl⟩
    (by simpa using hc)

omit [CStarRing A] [Fintype ι] in
/-- An impurity operator times modes, one of which is not normalized. -/
lemma weighted_mode {O : A} (hO : O ∈ M.imp) {pre bs : List A} (hpre : ∀ b ∈ pre, M.Mode 1 b)
    (hbs : ∀ b ∈ bs, M.Mode 1 b) {b : A} {e : ℝ} (hb : M.Mode e b) {k : ℕ}
    (hk : pre.length + bs.length + 1 ≤ k) {c : ℝ} (hc : ‖O‖ ≤ c) :
    Weighted M.S k (c * e) (O * pre.prod * b * bs.prod) := by
  obtain ⟨r, b', h0, hr, hb', rfl⟩ := Mode.normalize M hb
  have e1 : O * pre.prod * ((r : ℂ) • b') * bs.prod = ((r : ℂ) • O) * (pre ++ b' :: bs).prod := by
    simp [mul_assoc]
  rw [e1]
  refine weighted_mono M (M.imp.smul_mem hO _) ?_ (by simp; omega) ?_
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hpre q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hb'
      · exact hbs q hq
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0, mul_comm]
    exact mul_le_mul hc hr h0 ((norm_nonneg _).trans hc)

omit [CStarRing A] [StarModule ℂ A] [Fintype ι] in
/-- Leibniz rule: if `ad_X` maps every mode at every position to weight `e`, it maps `O b₁ ⋯ b_k`
    to weight `k e`, apart from the action on `O`. -/
lemma leibniz {X O : A} {e : ℝ} {k : ℕ}
    (h : ∀ (pre : List A) (b : A) (bs : List A), (∀ q ∈ pre, M.Mode 1 q) → M.Mode 1 b → (∀ q ∈ bs, M.Mode 1 q) →
      pre.length + bs.length + 1 ≤ k → Weighted M.S k e (O * pre.prod * adj X b * bs.prod)) :
    ∀ (bs pre : List A), (∀ q ∈ pre, M.Mode 1 q) → (∀ q ∈ bs, M.Mode 1 q) →
      pre.length + bs.length ≤ k → Weighted M.S k (bs.length * e) (O * pre.prod * adj X bs.prod) := by
  intro bs
  induction bs with
  | nil => intro pre _ _ _; simpa [adj_apply] using Weighted.zero
  | cons b bs ih =>
    intro pre hpre hbs hk
    have hb := hbs b (by simp)
    have hbs' : ∀ q ∈ bs, M.Mode 1 q := fun q hq => hbs q (by simp [hq])
    have h1 := h pre b bs hpre hb hbs' (by simp at hk; omega)
    have h2 := ih (pre ++ [b]) (by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hpre q hq
      · rw [List.mem_singleton.mp hq]; exact hb) hbs' (by simp at hk ⊢; omega)
    have e1 : O * pre.prod * adj X (b :: bs).prod =
        O * pre.prod * adj X b * bs.prod + O * (pre ++ [b]).prod * adj X bs.prod := by
      rw [List.prod_cons, adj_mul]; simp only [List.prod_append, List.prod_singleton]; noncomm_ring
    rw [e1]
    exact (h1.add h2).mono le_rfl (by push_cast [List.length_cons]; linarith)

omit [CStarRing A] [StarModule ℂ A] [Fintype ι] in
lemma mode_graded {c : ℝ} {b : A} (hb : M.Mode c b) {O : A} (hO : O ∈ M.imp) :
    b * O = M.par O * b := by
  obtain ⟨x, _, rfl | rfl⟩ := hb
  exacts [M.graded x O hO, M.graded_star x O hO]

omit [CStarRing A] [StarModule ℂ A] [Fintype ι] in
/-- An odd impurity operator can be moved through modes at the price of a sign. -/
lemma odd_through {q : A} (hq : q ∈ M.imp) (hodd : M.par q = -q) :
    ∀ pre : List A, (∀ b ∈ pre, M.Mode 1 b) → ∃ s : ℂ, ‖s‖ = 1 ∧ pre.prod * q = s • (q * pre.prod) := by
  intro pre
  induction pre with
  | nil => intro _; exact ⟨1, by simp, by simp⟩
  | cons b pre ih =>
    intro h
    obtain ⟨s, hs, e⟩ := ih fun c hc => h c (by simp [hc])
    refine ⟨-s, by rwa [norm_neg], ?_⟩
    have hb := mode_graded M (h b (by simp)) hq
    rw [hodd] at hb
    rw [List.prod_cons, mul_assoc, e, mul_smul_comm, ← mul_assoc, hb]
    simp [mul_assoc]

omit [StarModule ℂ A] [Fintype ι] in
/-- The coupling turns a mode into a multiple of an odd impurity operator. -/
lemma adj_coupling_mode (α : ι) {b : A} (hb : M.Mode 1 b) :
    ∃ (s : ℂ) (q : A), ‖s‖ ≤ ‖M.hyb α‖ ∧ q ∈ M.imp ∧ ‖q‖ ≤ 1 ∧ M.par q = -q ∧
      adj (M.coupling α) b = s • q := by
  have hflip : ∀ x, M.d α * M.a x = -(M.a x * M.d α) := fun x => by
    rw [M.graded x _ (M.d_mem α), M.d_odd]; simp
  have hflip' : ∀ x, M.a x * star (M.d α) = -(star (M.d α) * M.a x) := fun x => by
    rw [M.graded x _ (M.d_star_mem α), M.d_star_odd]; simp
  have hflips : ∀ x, M.d α * star (M.a x) = -(star (M.a x) * M.d α) := fun x => by
    rw [M.graded_star x _ (M.d_mem α), M.d_odd]; simp
  have hflips' : ∀ x, star (M.a x) * star (M.d α) = -(star (M.d α) * star (M.a x)) := fun x => by
    rw [M.graded_star x _ (M.d_star_mem α), M.d_star_odd]; simp
  set W := M.hyb α
  obtain ⟨x, hx, rfl | rfl⟩ := hb
  · refine ⟨-(inner ℂ W x : ℂ), M.d α, ?_, M.d_mem α, M.d_norm α, M.d_odd α, ?_⟩
    · rw [norm_neg]
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    · have e : adj (M.coupling α) (M.a x) = star (M.d α) * (M.a W * M.a x)
          + star (M.a W) * (M.d α * M.a x) - (M.a x * star (M.d α)) * M.a W
          - M.a x * star (M.a W) * M.d α := by
        simp only [adj_apply, coupling]; noncomm_ring
      have e2 : star (M.d α) * (M.a W * M.a x) + star (M.a W) * -(M.a x * M.d α)
          - -(star (M.d α) * M.a x) * M.a W - M.a x * star (M.a W) * M.d α
          = star (M.d α) * (M.a W * M.a x + M.a x * M.a W)
            - (star (M.a W) * M.a x + M.a x * star (M.a W)) * M.d α := by noncomm_ring
      rw [e, hflip, hflip', e2, M.car_star, M.car W x]
      simp
  · refine ⟨(inner ℂ x W : ℂ), star (M.d α), ?_, M.d_star_mem α, by rw [norm_star]; exact M.d_norm α,
      M.d_star_odd α, ?_⟩
    · refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · have hcc : star (M.a W) * star (M.a x) = -(star (M.a x) * star (M.a W)) := by
        rw [← star_mul, M.car x W, star_neg, star_mul]
      have e : adj (M.coupling α) (star (M.a x)) = star (M.d α) * (M.a W * star (M.a x))
          + star (M.a W) * (M.d α * star (M.a x)) - (star (M.a x) * star (M.d α)) * M.a W
          - star (M.a x) * star (M.a W) * M.d α := by
        simp only [adj_apply, coupling]; noncomm_ring
      have e2 : star (M.d α) * (M.a W * star (M.a x)) + star (M.a W) * -(star (M.a x) * M.d α)
          - -(star (M.d α) * star (M.a x)) * M.a W - star (M.a x) * star (M.a W) * M.d α
          = star (M.d α) * (star (M.a x) * M.a W + M.a W * star (M.a x))
            - (star (M.a W) * star (M.a x) + star (M.a x) * star (M.a W)) * M.d α := by noncomm_ring
      rw [e, hflips, hflips', e2, M.car_star, hcc]
      simp

omit [Fintype ι] in
/-- One commutator with the coupling of channel `α`. -/
lemma weighted_coupling (α : ι) {O : A} (hO : O ∈ M.imp) (hO1 : ‖O‖ ≤ 1) {bs : List A}
    (hbs : ∀ b ∈ bs, M.Mode 1 b) :
    Weighted M.S (bs.length + 1) ((4 + bs.length) * ‖M.hyb α‖)
      (adj (M.coupling α) (O * bs.prod)) := by
  set W := M.hyb α
  have hd := M.d_norm α
  have hds : ‖star (M.d α)‖ ≤ 1 := by rwa [norm_star]
  have hP : ‖M.par O‖ ≤ 1 := (M.par_norm O).trans hO1
  have hPm := M.par_mem hO
  have two : ∀ {x y z w : A}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖x * y - z * w‖ ≤ 2 := by
    intro x y z w hx hy hz hw
    have h1 := (norm_mul_le x y).trans (mul_le_one_real hx (norm_nonneg _) hy)
    have h2 := (norm_mul_le z w).trans (mul_le_one_real hz (norm_nonneg _) hw)
    linarith [norm_sub_le (x * y) (z * w)]
  -- action on the impurity operator: one new bath mode
  have e1 : adj (M.coupling α) O = (star (M.d α) * M.par O - O * star (M.d α)) * M.a W
      + (O * M.d α - M.d α * M.par O) * star (M.a W) := by
    have h1 : M.a W * O = M.par O * M.a W := M.graded W O hO
    have h2 : star (M.a W) * M.d α = -(M.d α * star (M.a W)) := by
      rw [M.graded_star W _ (M.d_mem α), M.d_odd]; simp
    have h3 : star (M.a W) * O = M.par O * star (M.a W) := M.graded_star W O hO
    calc adj (M.coupling α) O = star (M.d α) * (M.a W * O) + star (M.a W) * M.d α * O
          - O * star (M.d α) * M.a W - O * (star (M.a W) * M.d α) := by
          simp only [adj_apply, coupling]; noncomm_ring
      _ = star (M.d α) * (M.par O * M.a W) - M.d α * (star (M.a W) * O)
          - O * star (M.d α) * M.a W + O * (M.d α * star (M.a W)) := by
          rw [h1, h2]; noncomm_ring
      _ = _ := by rw [h3]; noncomm_ring
  have w1 : Weighted M.S (bs.length + 1) (2 * ‖W‖ + 2 * ‖W‖) (adj (M.coupling α) O * bs.prod) := by
    rw [e1, add_mul]
    refine Weighted.add ?_ ?_
    · simpa using weighted_mode M (pre := []) (k := bs.length + 1)
        (M.imp.sub_mem (M.imp.mul_mem (M.d_star_mem α) hPm) (M.imp.mul_mem hO (M.d_star_mem α)))
        (by simp) hbs ⟨W, le_rfl, Or.inl rfl⟩ (by simp) (two hds hP hO1 hds)
    · simpa using weighted_mode M (pre := []) (k := bs.length + 1)
        (M.imp.sub_mem (M.imp.mul_mem hO (M.d_mem α)) (M.imp.mul_mem (M.d_mem α) hPm))
        (by simp) hbs ⟨W, le_rfl, Or.inr rfl⟩ (by simp) (two hO1 hd hd hP)
  -- action on the modes: each is replaced by an impurity operator
  have w2 : Weighted M.S (bs.length + 1) (bs.length * ‖W‖) (O * adj (M.coupling α) bs.prod) := by
    have := leibniz M (X := M.coupling α) (O := O) (e := ‖W‖) (k := bs.length + 1) (by
      intro pre b bs' hpre hb hbs' hk
      obtain ⟨s, q, hs, hq, hq1, hodd, e⟩ := adj_coupling_mode M α hb
      obtain ⟨t, ht, e'⟩ := odd_through M hq hodd pre hpre
      have e2 : O * pre.prod * adj (M.coupling α) b * bs'.prod
          = ((s * t) • (O * q)) * (pre ++ bs').prod := by
        rw [e, List.prod_append]
        calc O * pre.prod * (s • q) * bs'.prod = s • (O * (pre.prod * q) * bs'.prod) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = _ := by
              rw [e']; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, smul_smul]
      rw [e2]
      refine weighted_mono M (M.imp.smul_mem (M.imp.mul_mem hO hq) _) ?_ (by simp; omega) ?_
      · intro c hc
        exact (List.mem_append.mp hc).elim (hpre c) (hbs' c)
      · rw [norm_smul, norm_mul, ht, mul_one]
        exact (mul_le_mul hs ((norm_mul_le _ _).trans (mul_le_one_real hO1 (norm_nonneg _) hq1))
          (norm_nonneg _) (norm_nonneg _)).trans (by simp [W]))
      bs [] (by simp) hbs (by simp)
    simpa using this
  rw [adj_mul]
  exact (w1.add w2).mono le_rfl (by linarith)

/-- **One commutator.** With `0 ≤ H_imp ≤ Λ_imp` (stated as `‖H_imp - Λ_imp/2‖ ≤ Λ_imp/2`) and
    one-particle bath energies at most `E`, `ad_H` raises the weight of `O b₁ ⋯ b_k` by at most
    `(k + 1) Λ`. -/
theorem weighted_adj_H {Λi E : ℝ} (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : A)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E) (k : ℕ) (y : A) (hy : y ∈ M.S k) :
    Weighted M.S (k + 1)
      ((k + 1) * max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖)) (adj M.H y) := by
  obtain ⟨O, hO, hO1, bs, rfl, hbs, rfl⟩ := hy
  set v := ∑ α, ‖M.hyb α‖
  -- impurity Hamiltonian
  have hcomm : M.Himp * bs.prod = bs.prod * M.Himp := by
    refine (Commute.list_prod_right bs M.Himp fun b hb => ?_).eq
    have := mode_graded M (hbs b hb) M.Himp_mem
    rw [M.Himp_even] at this
    exact this.symm
  have w1 : Weighted M.S (bs.length + 1) Λi (adj M.Himp (O * bs.prod)) := by
    have e : adj M.Himp (O * bs.prod) = (M.Himp * O - O * M.Himp) * bs.prod := by
      rw [adj_apply, sub_mul, mul_assoc O bs.prod, ← hcomm]; noncomm_ring
    rw [e]
    refine weighted_mono M (M.imp.sub_mem (M.imp.mul_mem M.Himp_mem hO)
      (M.imp.mul_mem hO M.Himp_mem)) hbs (by simp) ?_
    set G := M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : A) with hG
    have e2 : M.Himp * O - O * M.Himp = G * O - O * G := by
      rw [hG, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
    rw [e2]
    have h1 := (norm_mul_le G O).trans (mul_le_of_le_one_right (norm_nonneg _) hO1)
    have h2 := (norm_mul_le O G).trans (mul_le_of_le_one_left (norm_nonneg _) hO1)
    linarith [norm_sub_le (G * O) (O * G)]
  -- hybridization
  have w2 : Weighted M.S (bs.length + 1) ((4 + bs.length) * v)
      (∑ α, adj (M.coupling α) (O * bs.prod)) := by
    have := Weighted.sum Finset.univ fun α _ => weighted_coupling M α hO hO1 hbs
    rwa [← Finset.mul_sum] at this
  -- bath
  have w3 : Weighted M.S (bs.length + 1) (bs.length * E) (adj M.K (O * bs.prod)) := by
    have h0 : adj M.K O = 0 := by rw [adj_apply, M.K_imp O hO, sub_self]
    rw [adj_mul, h0, zero_mul, zero_add]
    have := leibniz M (X := M.K) (O := O) (e := E) (k := bs.length + 1) (by
      intro pre b bs' hpre hb hbs' hk
      have hb' : M.Mode E (adj M.K b) := by
        obtain ⟨x, hx, rfl | rfl⟩ := hb
        · exact ⟨-M.h x, by rw [norm_neg]; exact (hE x).trans (mul_le_of_le_one_right hE0 hx),
            Or.inl (by rw [adj_apply, M.K_a, map_neg])⟩
        · exact ⟨M.h x, (hE x).trans (mul_le_of_le_one_right hE0 hx),
            Or.inr (by rw [adj_apply, M.K_a_star])⟩
      simpa using weighted_mode M hO hpre hbs' hb' hk hO1) bs [] (by simp) hbs (by simp)
    simpa using this
  have e : adj M.H (O * bs.prod) = adj M.Himp (O * bs.prod)
      + ∑ α, adj (M.coupling α) (O * bs.prod) + adj M.K (O * bs.prod) := by
    simp only [adj_apply, H, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib]
    abel
  rw [e]
  refine ((w1.add w2).add w3).mono le_rfl ?_
  have h1 := le_max_left (Λi + 4 * v) (E + v)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (Λi + 4 * v) (E + v))
    (Nat.cast_nonneg (α := ℝ) bs.length)
  linarith

/-- **Nested commutators in an impurity model.** `‖ad_H^n O‖ ≤ n! Λ^n` for every impurity
    contraction `O`, with `Λ = max (Λ_imp + 4v) (E + v)` independent of the bath size. -/
theorem nested_commutator_le [Nontrivial A] {Λi E : ℝ}
    (hHi : ‖M.Himp - ((Λi / 2 : ℝ) : ℂ) • (1 : A)‖ ≤ Λi / 2)
    (hE : ∀ x, ‖M.h x‖ ≤ E * ‖x‖) (hE0 : 0 ≤ E) {O : A} (hO : O ∈ M.imp) (hO1 : ‖O‖ ≤ 1) (n : ℕ) :
    ‖(adj M.H ^ n) O‖ ≤
      n.factorial * max (Λi + 4 * ∑ α, ‖M.hyb α‖) (E + ∑ α, ‖M.hyb α‖) ^ n :=
  nested_commutator_bound (S := M.S)
    ((add_nonneg hE0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _))
    (adj M.H) (fun _ _ h => norm_S_le M h) (weighted_adj_H M hHi hE hE0)
    ⟨O, hO, hO1, [], rfl, by simp, by simp⟩ n

end ImpurityModel

end ImpurityComplexity
