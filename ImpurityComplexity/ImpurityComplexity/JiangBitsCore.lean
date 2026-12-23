import ImpurityComplexity.ArithmeticSqrt
import ImpurityComplexity.BitCost

/-!
# Rounded programs with square roots, and a calculus for their size

`BitComputesRt S T k b ε`: as `BitComputes`, for programs with square roots. A rounded square root
is that of the real part of the computed operand, whose exact value is at least `μ`. `SC Z μ S T c`:
a program with at most `Z ^ c` steps computes `T` from `S`, its divisors and the arguments of its
roots are at least `μ`, and if the inputs have modulus at most `X`, `X ≥ 2` and `X ≥ 1/μ`, its
values have modulus at most `X ^ (Z ^ c)`. The exponents add up when programs are composed
(`SC.bind`), so the values of a program need no separate bounds, except in loops (`SC.loop`).
`SC.bits`: the number of bits is at most `Z ^ (2 c + 2)` times the logarithm of `X`, up to a
constant.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

variable {Ω : Type*} {S S' T U : Set (Ω → ℂ)} {μ : ℝ}

/-! ## Programs with square roots -/

/-- One step whose divisor, or argument of a square root, is at least `μ`. -/
inductive BOpRt (μ : ℝ) (S : Set (Ω → ℂ)) : (Ω → ℂ) → Prop
  | arith {z : Ω → ℂ} : BOp μ S z → BOpRt μ S z
  | sqrt {x : Ω → ℝ} : (fun ω => (x ω : ℂ)) ∈ S → (∀ ω, μ ≤ x ω) →
      BOpRt μ S fun ω => ((√(x ω) : ℝ) : ℂ)

/-- A program whose divisors and arguments of square roots are at least `μ`. -/
def BRunsRt (μ : ℝ) : Set (Ω → ℂ) → List (Ω → ℂ) → Prop
  | _, [] => True
  | S, z :: l => BOpRt μ S z ∧ BRunsRt μ (insert z S) l

lemma BOpRt.mono (h : S ⊆ S') {z : Ω → ℂ} (hz : BOpRt μ S z) : BOpRt μ S' z := by
  cases hz with
  | arith hz => exact .arith (hz.mono h)
  | sqrt hx h0 => exact .sqrt (h hx) h0

lemma BRunsRt.mono : ∀ {l : List (Ω → ℂ)} {S S' : Set (Ω → ℂ)}, S ⊆ S' → BRunsRt μ S l →
    BRunsRt μ S' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨h1.mono h, h2.mono (Set.insert_subset_insert h)⟩

lemma BRunsRt.append : ∀ {l l' : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, BRunsRt μ S l →
    BRunsRt μ (S ∪ {z | z ∈ l}) l' → BRunsRt μ S (l ++ l')
  | [], _, _, _, h' => by simpa using h'
  | z :: l, l', S, ⟨h1, h2⟩, h' => ⟨h1, h2.append (h'.mono (by
      intro x hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))⟩

lemma BRunsRt.runs (hμ : 0 < μ) : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, BRunsRt μ S l →
    RunsRt S l
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨by
      cases h1 with
      | arith h => exact .arith (h.op hμ)
      | sqrt hx h0 => exact .sqrt hx fun ω => hμ.le.trans (h0 ω), h2.runs hμ⟩

/-! ## Rounded runs -/

/-- One rounded step; the rounded square root is that of the real part of the computed operand. -/
inductive ROpRt (ρ μ : ℝ) (P : Set (Pair Ω)) : Pair Ω → Prop
  | arith {p : Pair Ω} : ROp ρ μ P p → ROpRt ρ μ P p
  | sqrt {x : Ω → ℝ} {x' y : Ω → ℂ} : (fun ω => (x ω : ℂ), x') ∈ P → (∀ ω, μ ≤ x ω) →
      (∀ ω, ‖y ω - ((√(x' ω).re : ℝ) : ℂ)‖ ≤ ρ) → ROpRt ρ μ P (fun ω => ((√(x ω) : ℝ) : ℂ), y)

/-- A rounded run from the rounded inputs `P`. -/
def RRunsRt (ρ μ : ℝ) : Set (Pair Ω) → List (Pair Ω) → Prop
  | _, [] => True
  | P, p :: L => ROpRt ρ μ P p ∧ RRunsRt ρ μ (insert p P) L

lemma abs_sqrt_sub_le {x y μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hx : μ ≤ x) :
    |√y - √x| ≤ |y - x| / μ := by
  have hx0 : 0 < x := hμ.trans_le hx
  have hsx : μ ≤ √x := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hx); nlinarith
  rw [le_div_iff₀ hμ]
  rcases le_total 0 y with hy | hy
  · have e : y - x = (√y - √x) * (√y + √x) := by
      ring_nf; rw [Real.sq_sqrt hy, Real.sq_sqrt hx0.le]
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √y + √x)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg y]) (abs_nonneg _)
  · rw [Real.sqrt_eq_zero_of_nonpos hy, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    have h1 : √x * √x = x := Real.mul_self_sqrt hx0.le
    nlinarith [Real.sqrt_nonneg x]

section err
variable {ρ e R : ℝ} {P : Set (Pair Ω)}

lemma ROpRt.err {p : Pair Ω} (h : ROpRt ρ μ P p) (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ μ / 2) (hP : ∀ a ∈ P, ∀ ω, ‖a.1 ω‖ ≤ R ∧ ‖a.2 ω - a.1 ω‖ ≤ e)
    (ω : Ω) : ‖p.2 ω - p.1 ω‖ ≤ ρ + 4 * R / μ ^ 2 * e := by
  cases h with
  | arith h => exact h.err hR hμ hμ1 he0 he hP ω
  | @sqrt x x' y hx h0 hy =>
    have h1 := (hP _ hx ω).2
    have h2 : |(x' ω).re - x ω| ≤ e := by
      have := (Complex.abs_re_le_norm (x' ω - (x ω : ℂ))).trans h1
      simpa using this
    have h3 : ‖((√(x' ω).re : ℝ) : ℂ) - ((√(x ω) : ℝ) : ℂ)‖ ≤ 4 * R / μ ^ 2 * e := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_sqrt_sub_le hμ hμ1 (h0 ω)).trans ?_
      have h4 : |(x' ω).re - x ω| / μ ≤ e / μ := by gcongr
      refine h4.trans ?_
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ he0
      rw [inv_le_iff_one_le_mul₀ hμ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    show ‖y ω - _‖ ≤ _
    have := norm_add_le (y ω - ((√(x' ω).re : ℝ) : ℂ))
      (((√(x' ω).re : ℝ) : ℂ) - ((√(x ω) : ℝ) : ℂ))
    rw [sub_add_sub_cancel] at this
    linarith [hy ω]

/-- **Error of a rounded run with square roots**, as `RRuns.err`. -/
theorem RRunsRt.err (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) :
    ∀ {L : List (Pair Ω)} {P : Set (Pair Ω)} {e : ℝ}, RRunsRt ρ μ P L → ρ ≤ e →
      (∀ a ∈ P, ∀ ω, ‖a.1 ω‖ ≤ R ∧ ‖a.2 ω - a.1 ω‖ ≤ e) → (∀ a ∈ L, ∀ ω, ‖a.1 ω‖ ≤ R) →
      e * (5 * R / μ ^ 2) ^ L.length ≤ μ / 2 →
      ∀ a ∈ L, ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ e * (5 * R / μ ^ 2) ^ L.length
  | [], _, _, _, _, _, _, _ => by simp
  | p :: L, P, e, ⟨h1, h2⟩, hρe, hP, hL, hsmall => by
    have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
    set G := 5 * R / μ ^ 2 with hG
    have hG1 : 5 ≤ G := by rw [hG, le_div_iff₀ (by positivity)]; nlinarith
    have he0 : 0 ≤ e := hρ.trans hρe
    have hpow : 1 ≤ G ^ L.length := one_le_pow₀ (by linarith)
    rw [List.length_cons, pow_succ'] at hsmall ⊢
    have he : e ≤ μ / 2 := by
      refine le_trans ?_ hsmall
      calc e = e * 1 * 1 := by ring
        _ ≤ e * G * G ^ L.length := by gcongr; linarith
        _ = _ := by ring
    have hp : ∀ ω, ‖p.2 ω - p.1 ω‖ ≤ e * G := fun ω => by
      refine (h1.err hR hμ hμ1 he0 he hP ω).trans ?_
      have h3 : e ≤ R / μ ^ 2 * e :=
        le_mul_of_one_le_left he0 (by rw [le_div_iff₀ (by positivity)]; nlinarith)
      have : G * e = 4 * R / μ ^ 2 * e + R / μ ^ 2 * e := by rw [hG]; ring
      nlinarith
    have hP' : ∀ a ∈ insert p P, ∀ ω, ‖a.1 ω‖ ≤ R ∧ ‖a.2 ω - a.1 ω‖ ≤ e * G := by
      intro a ha ω
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact ⟨hL a List.mem_cons_self ω, hp ω⟩
      · exact ⟨(hP a ha ω).1, (hP a ha ω).2.trans (by nlinarith)⟩
    have ih := RRunsRt.err hR hμ hμ1 hρ h2 (by nlinarith) hP'
      (fun a ha => hL a (List.mem_cons_of_mem _ ha)) (by rw [mul_assoc]; exact hsmall)
    intro a ha ω
    rcases List.mem_cons.mp ha with rfl | ha
    · refine (hp ω).trans ?_
      calc e * G = e * G * 1 := by ring
        _ ≤ e * G * G ^ L.length := by gcongr
        _ = _ := by ring
    · exact (ih a ha ω).trans (le_of_eq (by ring))

end err

/-- Every rounding rule `r` with error at most `ρ` gives a rounded run, from any rounded inputs. -/
theorem BRunsRt.exists_rruns {ρ : ℝ} (r : ℂ → ℂ) (hr : ∀ x, ‖r x - x‖ ≤ ρ) :
    ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)} {P : Set (Pair Ω)}, BRunsRt μ S l →
      (∀ a ∈ S, ∃ y, (a, y) ∈ P) → ∃ L : List (Pair Ω), L.map Prod.fst = l ∧ RRunsRt ρ μ P L ∧
        ∀ a ∈ L, ∃ x : Ω → ℂ, a.2 = fun ω => r (x ω)
  | [], _, _, _, _ => ⟨[], rfl, trivial, by simp⟩
  | z :: l, S, P, ⟨h1, h2⟩, hc => by
    obtain ⟨x, hx⟩ : ∃ x : Ω → ℂ, ROpRt ρ μ P (z, fun ω => r (x ω)) := by
      cases h1 with
      | arith h =>
        obtain ⟨x, hx⟩ := h.exists_rop r hr hc
        exact ⟨x, .arith hx⟩
      | sqrt hx h0 =>
        obtain ⟨x', hx'⟩ := hc _ hx
        exact ⟨fun ω => ((√(x' ω).re : ℝ) : ℂ), .sqrt hx' h0 fun _ => hr _⟩
    obtain ⟨L, e1, e2, e3⟩ := BRunsRt.exists_rruns r hr
      (P := insert (z, fun ω => r (x ω)) P) h2 (by
        intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact ⟨_, Set.mem_insert _ _⟩
        · obtain ⟨y', hy'⟩ := hc a ha
          exact ⟨y', Set.mem_insert_of_mem _ hy'⟩)
    refine ⟨(z, fun ω => r (x ω)) :: L, by rw [List.map_cons, e1], ⟨hx, e2⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [⟨x, rfl⟩, e3 a ha]

/-- Every run of `l` with rounding `ρ`, from inputs in `S` known up to `ρ`, computes every value of
    `l` up to `ε`. -/
def StableRt (μ ρ ε : ℝ) (S : Set (Ω → ℂ)) (l : List (Ω → ℂ)) : Prop :=
  ∀ (P : Set (Pair Ω)) (L : List (Pair Ω)), (∀ a ∈ P, a.1 ∈ S ∧ ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ ρ) →
    L.map Prod.fst = l → RRunsRt ρ μ P L → ∀ a ∈ L, ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ ε

/-- **Bit cost with square roots**: one program with at most `k` steps, arithmetic operations and
    square roots, computes `T` from `S`. Its values have modulus at most `2^b`, its divisors and the
    arguments of its roots are at least some `μ > 0`, and every run with rounding to `2^{-b}`, by
    any rule, from inputs rounded to `2^{-b}`, computes each of its values up to `ε`. -/
def BitComputesRt (S T : Set (Ω → ℂ)) (k b : ℕ) (ε : ℝ) : Prop :=
  ∃ μ > 0, ∃ l : List (Ω → ℂ), l.length ≤ k ∧ BRunsRt μ S l ∧ T ⊆ S ∪ {z | z ∈ l} ∧
    (∀ z ∈ l, ∀ ω, ‖z ω‖ ≤ 2 ^ b) ∧ StableRt μ ((2 : ℝ)⁻¹ ^ b) ε S l

/-- The number of steps of `BitComputesRt` is an operation count. -/
theorem BitComputesRt.computes {k b : ℕ} {ε : ℝ} (h : BitComputesRt S T k b ε) :
    ComputesRt S T k := by
  obtain ⟨μ, hμ, l, h1, h2, h3, -⟩ := h
  exact ⟨l, h1, h2.runs hμ, h3⟩

/-! ## Growth of the values -/

/-- A program with at most `k` steps computes `T` from `S`, and inputs of modulus at most `X` give
    values of modulus at most `X ^ g`. -/
def SR (μ : ℝ) (S T : Set (Ω → ℂ)) (k g : ℕ) : Prop :=
  ∃ l : List (Ω → ℂ), l.length ≤ k ∧ BRunsRt μ S l ∧ T ⊆ S ∪ {z | z ∈ l} ∧
    ∀ X : ℝ, 2 ≤ X → μ⁻¹ ≤ X → (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) → ∀ z ∈ l, ∀ ω, ‖z ω‖ ≤ X ^ g

namespace SR

variable {k k' g g' : ℕ}

lemma mono (h : SR μ S T k g) (hS : S ⊆ S') (hT : U ⊆ T) (hk : k ≤ k') (hg : g ≤ g') :
    SR μ S' U k' g' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1.trans hk, h2.mono hS, hT.trans (h3.trans (Set.union_subset_union_left _ hS)),
    fun X hX hX' hb z hz ω => (h4 X hX hX' (fun s hs => hb s (hS hs)) z hz ω).trans
      (pow_le_pow_right₀ (by linarith) hg)⟩

lemma of_subset (h : T ⊆ S) (k g : ℕ) : SR μ S T k g :=
  ⟨[], Nat.zero_le _, trivial, h.trans Set.subset_union_left, by simp⟩

lemma bind (h : SR μ S T k g) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (h' : ∀ S', S ⊆ S' → T ⊆ S' → SR μ S' U k' g') : SR μ S U (k + k') (g * g') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h' (S ∪ {z | z ∈ l}) Set.subset_union_left h3
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append h2', h3'.trans ?_,
    fun X hX hX' hb z hz ω => ?_⟩
  · intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hx ⊢
    tauto
  · have hX1 : 1 ≤ X := by linarith
    have hXg : X ≤ X ^ g := le_self_pow₀ hX1 (by omega)
    rcases List.mem_append.mp hz with hz | hz
    · exact (h4 X hX hX' hb z hz ω).trans (pow_le_pow_right₀ hX1 (Nat.le_mul_of_pos_right _ hg'))
    · rw [pow_mul]
      refine h4' (X ^ g) (hX.trans hXg) (hX'.trans hXg) (fun s hs ω => ?_) z hz ω
      rcases hs with hs | hs
      exacts [(hb s hs ω).trans hXg, h4 X hX hX' hb s hs ω]

lemma union (h : SR μ S T k g) (h' : SR μ S U k' g) : SR μ S (T ∪ U) (k + k') g := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega,
    h2.append (h2'.mono Set.subset_union_left), ?_, fun X hX hX' hb z hz ω => ?_⟩
  · intro x hx
    have := @h3 x; have := @h3' x
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at *
    tauto
  · rcases List.mem_append.mp hz with hz | hz
    exacts [h4 X hX hX' hb z hz ω, h4' X hX hX' hb z hz ω]

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ s, SR μ S (T a) k g) : SR μ S (⋃ a ∈ s, T a) (s.card * k) g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp) _ _
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A loop: `T j` is known after `j` rounds; `T j` is bounded by `X ^ b`. -/
lemma loop {T : ℕ → Set (Ω → ℂ)} {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (h0 : T 0 ⊆ S)
    (hB : ∀ j < n, ∀ X : ℝ, 2 ≤ X → μ⁻¹ ≤ X → (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) → ∀ t ∈ T j, ∀ ω,
      ‖t ω‖ ≤ X ^ b)
    (h : ∀ j < n, SR μ (S ∪ T j) (T (j + 1)) k g) : SR μ S (T n) (n * k) (b * g) := by
  induction n with
  | zero => exact of_subset h0 _ _
  | succ n ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih (fun j hj => hB j (by omega)) fun j hj => h j (by omega)
    obtain ⟨l', h1', h2', h3', h4'⟩ := h n (by omega)
    have hsub : S ∪ T n ⊆ S ∪ {z | z ∈ l} := Set.union_subset Set.subset_union_left h3
    refine ⟨l ++ l', by rw [List.length_append, Nat.succ_mul]; omega, h2.append (h2'.mono hsub),
      h3'.trans ?_, fun X hX hX' hS z hz ω => ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · rcases hsub hx with hx | hx
        exacts [.inl hx, .inr (List.mem_append_left _ hx)]
      · exact .inr (List.mem_append_right _ hx)
    · rcases List.mem_append.mp hz with hz | hz
      · exact h4 X hX hX' hS z hz ω
      · have hXb : X ≤ X ^ b := le_self_pow₀ (by linarith) (by omega)
        rw [pow_mul]
        refine h4' (X ^ b) (hX.trans hXb) (hX'.trans hXb) (fun s hs ω => ?_) z hz ω
        rcases hs with hs | hs
        exacts [(hS s hs ω).trans hXb, hB n (by omega) X hX hX' hS s hs ω]

end SR

/-! ## Sizes as powers of one number -/

/-- **Size of a program**: at most `Z ^ c` steps, and values of modulus at most `X ^ (Z ^ c)` for
    inputs of modulus at most `X`. -/
def SC (Z : ℕ) (μ : ℝ) (S T : Set (Ω → ℂ)) (c : ℕ) : Prop := SR μ S T (Z ^ c) (Z ^ c)

section size

variable {Z : ℕ} [hZ : Fact (2 ≤ Z)] [hμ : Fact (0 < μ)] {c c' e : ℕ}

lemma one_le_pow_size (Z : ℕ) [hZ : Fact (2 ≤ Z)] (c : ℕ) : 1 ≤ Z ^ c :=
  Nat.one_le_pow _ _ (by have := hZ.out; omega)

lemma pow_size_mono (Z : ℕ) [hZ : Fact (2 ≤ Z)] (h : c ≤ c') : Z ^ c ≤ Z ^ c' :=
  Nat.pow_le_pow_right (by have := hZ.out; omega) h

/-- A sum of two sizes. -/
lemma add_size {Z : ℕ} [hZ : Fact (2 ≤ Z)] {a b c c' d : ℕ} (ha : a ≤ Z ^ c) (hb : b ≤ Z ^ c')
    (h1 : c + 1 ≤ d) (h2 : c' + 1 ≤ d) : a + b ≤ Z ^ d := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h3 := pow_size_mono Z (show c ≤ d by omega)
  have h4 := pow_size_mono Z (show c' ≤ d by omega)
  have h5 := hZ.out
  rw [pow_succ]
  nlinarith

/-- A product of two sizes. -/
lemma mul_size {Z : ℕ} [hZ : Fact (2 ≤ Z)] {a b c c' d : ℕ} (ha : a ≤ Z ^ c) (hb : b ≤ Z ^ c')
    (h : c + c' ≤ d) : a * b ≤ Z ^ d :=
  (Nat.mul_le_mul ha hb).trans (by rw [← pow_add]; exact pow_size_mono Z h)

lemma num_size (Z : ℕ) [hZ : Fact (2 ≤ Z)] (n : ℕ) : n ≤ Z ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hZ.out n)

lemma size_one {n : ℕ} (h : n ≤ Z) : n ≤ Z ^ 1 := by rwa [pow_one]

/-- A natural number in powers of `X`. -/
lemma nat_le_pow {X : ℝ} (hX : 2 ≤ X) {n k : ℕ} (h : n ≤ k) : (n : ℝ) ≤ X ^ k := by
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    _ ≤ X ^ n := pow_le_pow_left₀ (by norm_num) hX n
    _ ≤ X ^ k := pow_le_pow_right₀ (by linarith) h

namespace SC

lemma mono (h : SC Z μ S T c) (hS : S ⊆ S') (hT : U ⊆ T) (hc : c ≤ c') : SC Z μ S' U c' :=
  SR.mono h hS hT (pow_size_mono Z hc) (pow_size_mono Z hc)

lemma le (h : SC Z μ S T c) (hc : c ≤ c') : SC Z μ S T c' := h.mono subset_rfl subset_rfl hc

lemma sub (h : SC Z μ S T c) (hS : S ⊆ S') (hT : U ⊆ T) : SC Z μ S' U c := h.mono hS hT le_rfl

lemma of_subset (h : T ⊆ S) (c : ℕ) : SC Z μ S T c := SR.of_subset h _ _

lemma mem {a : Ω → ℂ} (h : a ∈ S) : SC Z μ S {a} 0 := of_subset (sub_single.mpr h) 0

/-- Two programs in sequence. The second one uses the results of the first. -/
lemma bind (h : SC Z μ S T c) (h' : ∀ S', S ⊆ S' → T ⊆ S' → SC Z μ S' U c') :
    SC Z μ S U (c + c' + 1) :=
  SR.mono (SR.bind h (one_le_pow_size Z c) (one_le_pow_size Z c') h') subset_rfl subset_rfl
    (add_size le_rfl le_rfl (by omega) (by omega)) (mul_size le_rfl le_rfl (by omega))

lemma union (h : SC Z μ S T c) (h' : SC Z μ S U c') : SC Z μ S (T ∪ U) (c + c' + 1) :=
  SR.mono (SR.union (h.le (c' := c + c') (by omega)) (h'.le (c' := c + c') (by omega)))
    subset_rfl subset_rfl (add_size le_rfl le_rfl (by omega) (by omega))
    (pow_size_mono Z (by omega))

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)} (hs : s.card ≤ Z ^ e)
    (h : ∀ a ∈ s, SC Z μ S (T a) c) : SC Z μ S (⋃ a ∈ s, T a) (e + c) :=
  SR.mono (SR.biUnion s h) subset_rfl subset_rfl (mul_size hs le_rfl le_rfl)
    (pow_size_mono Z (by omega))

lemma iUnion {α : Type*} [Fintype α] {T : α → Set (Ω → ℂ)} (hs : Fintype.card α ≤ Z ^ e)
    (h : ∀ a, SC Z μ S (T a) c) : SC Z μ S (⋃ a, T a) (e + c) := by
  have := biUnion (S := S) Finset.univ hs fun a _ => h a
  simpa using this

/-- A family of numbers. -/
lemma range {α : Type*} [Fintype α] {f : α → Ω → ℂ} (hs : Fintype.card α ≤ Z ^ e)
    (h : ∀ a, SC Z μ S {f a} c) : SC Z μ S (Set.range f) (e + c) := by
  refine (iUnion hs h).sub subset_rfl ?_
  rintro _ ⟨a, rfl⟩
  exact Set.mem_iUnion.mpr ⟨a, rfl⟩

/-- A loop: `T j` is known after `j` rounds, and bounded by `X ^ (Z ^ b)` if the inputs are bounded
    by `X`. -/
lemma loop {T : ℕ → Set (Ω → ℂ)} {n b : ℕ} (hn : n ≤ Z ^ e) (h0 : T 0 ⊆ S)
    (hB : ∀ j < n, ∀ X : ℝ, 2 ≤ X → μ⁻¹ ≤ X → (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) → ∀ t ∈ T j, ∀ ω,
      ‖t ω‖ ≤ X ^ (Z ^ b))
    (h : ∀ j < n, ∀ S', S ⊆ S' → T j ⊆ S' → SC Z μ S' (T (j + 1)) c) :
    SC Z μ S (T n) (e + b + c) :=
  SR.mono (SR.loop (one_le_pow_size Z b) n h0 hB fun j hj => h j hj _ Set.subset_union_left
    Set.subset_union_right) subset_rfl subset_rfl (mul_size hn le_rfl (by omega))
      (mul_size le_rfl le_rfl (by omega))

/-- One step. -/
lemma op {z : Ω → ℂ} (h : BOpRt μ S z) (hz : ∀ X : ℝ, 2 ≤ X → μ⁻¹ ≤ X →
    (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) → ∀ ω, ‖z ω‖ ≤ X ^ (Z ^ c)) : SC Z μ S {z} c :=
  ⟨[z], one_le_pow_size Z c, ⟨h, trivial⟩, by simp, fun X hX hX' hS w hw ω => by
    rw [List.mem_singleton.mp hw]; exact hz X hX hX' hS ω⟩

end SC

/-! ## Numbers -/

variable {a b : Ω → ℂ}

lemma sq_le_pow_size {X : ℝ} (hX : 2 ≤ X) : X ^ 2 ≤ X ^ (Z ^ 1) :=
  pow_le_pow_right₀ (by linarith) (by rw [pow_one]; exact hZ.out)

lemma sc_add (ha : a ∈ S) (hb : b ∈ S) : SC Z μ S {fun ω => a ω + b ω} 1 :=
  .op (.arith (.add ha hb)) fun X hX _ hS ω => by
    refine (norm_add_le _ _).trans (le_trans ?_ (sq_le_pow_size hX))
    nlinarith [hS a ha ω, hS b hb ω]

lemma sc_sub (ha : a ∈ S) (hb : b ∈ S) : SC Z μ S {fun ω => a ω - b ω} 1 :=
  .op (.arith (.sub ha hb)) fun X hX _ hS ω => by
    refine (norm_sub_le _ _).trans (le_trans ?_ (sq_le_pow_size hX))
    nlinarith [hS a ha ω, hS b hb ω]

lemma sc_mul (ha : a ∈ S) (hb : b ∈ S) : SC Z μ S {fun ω => a ω * b ω} 1 :=
  .op (.arith (.mul ha hb)) fun X hX _ hS ω => by
    rw [norm_mul]
    refine le_trans ?_ (sq_le_pow_size hX)
    rw [sq]
    exact mul_le_mul (hS a ha ω) (hS b hb ω) (norm_nonneg _) (by linarith)

lemma sc_div (ha : a ∈ S) (hb : b ∈ S) (h0 : ∀ ω, μ ≤ ‖b ω‖) :
    SC Z μ S {fun ω => a ω / b ω} 1 :=
  .op (.arith (.div ha hb h0)) fun X hX hX' hS ω => by
    rw [norm_div, div_eq_mul_inv]
    refine le_trans ?_ (sq_le_pow_size hX)
    rw [sq]
    exact mul_le_mul (hS a ha ω) ((inv_anti₀ hμ.out (h0 ω)).trans hX') (by positivity)
      (by linarith)

lemma sc_conj (ha : a ∈ S) : SC Z μ S {fun ω => star (a ω)} 0 :=
  .op (.arith (.conj ha)) fun X _ _ hS ω => by rw [norm_star]; simpa using hS a ha ω

lemma sc_sqrt {x : Ω → ℝ} (hx : (fun ω => (x ω : ℂ)) ∈ S) (h0 : ∀ ω, μ ≤ x ω) :
    SC Z μ S {fun ω => ((√(x ω) : ℝ) : ℂ)} 0 :=
  .op (.sqrt hx h0) fun X hX _ hS ω => by
    have h1 := hS _ hx ω
    rw [Complex.norm_real, Real.norm_of_nonneg (hμ.out.le.trans (h0 ω))] at h1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_zero, pow_one]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- A constant in `ℚ + iℚ`. -/
lemma sc_gauss' {z : ℂ} (h : z ∈ gauss) (hz : ‖z‖ ≤ 2 ^ Z ^ c) : SC Z μ S {fun _ => z} c := by
  obtain ⟨p, q, rfl⟩ := h
  exact .op (.arith (.const p q)) fun X hX _ _ _ =>
    hz.trans (pow_le_pow_left₀ (by norm_num) hX _)

lemma sc_gauss {z : ℂ} (h : z ∈ gauss) (hz : ‖z‖ ≤ 2) : SC Z μ S {fun _ => z} 0 :=
  sc_gauss' h (by simpa using hz)

lemma sc_zero : SC Z μ S {fun _ => (0 : ℂ)} 0 := sc_gauss gauss.zero_mem (by simp)
lemma sc_one : SC Z μ S {fun _ => (1 : ℂ)} 0 := sc_gauss gauss.one_mem (by simp)

lemma sc_rat (p : ℚ) (h : ‖(p : ℂ)‖ ≤ 2) : SC Z μ S {fun _ => (p : ℂ)} 0 :=
  sc_gauss ⟨p, 0, by simp⟩ h

lemma SC.mul (ha : SC Z μ S {a} c) (hb : SC Z μ S {b} c') :
    SC Z μ S {fun ω => a ω * b ω} (c + c' + 3) :=
  ((ha.union hb).bind fun _ _ h => sc_mul (h (.inl rfl)) (h (.inr rfl))).le (by omega)

lemma SC.add (ha : SC Z μ S {a} c) (hb : SC Z μ S {b} c') :
    SC Z μ S {fun ω => a ω + b ω} (c + c' + 3) :=
  ((ha.union hb).bind fun _ _ h => sc_add (h (.inl rfl)) (h (.inr rfl))).le (by omega)

lemma SC.sub' (ha : SC Z μ S {a} c) (hb : SC Z μ S {b} c') :
    SC Z μ S {fun ω => a ω - b ω} (c + c' + 3) :=
  ((ha.union hb).bind fun _ _ h => sc_sub (h (.inl rfl)) (h (.inr rfl))).le (by omega)

lemma SC.star (ha : SC Z μ S {a} c) : SC Z μ S {fun ω => star (a ω)} (c + 1) :=
  (ha.bind fun _ _ h => sc_conj (sub_single.mp h)).le (by omega)

lemma SC.neg (ha : SC Z μ S {a} c) : SC Z μ S {fun ω => -a ω} (c + 3) := by
  have := (sc_gauss (S := S) (Z := Z) (μ := μ) (gauss.neg_mem gauss.one_mem) (by simp)).mul ha
  simp only [neg_mul, one_mul] at this
  exact this.le (by omega)

/-- A sum of known numbers. -/
lemma sc_sum' {α : Type*} (s : Finset α) {f : α → Ω → ℂ} (hs : s.card ≤ Z ^ e)
    (h : ∀ a ∈ s, f a ∈ S) : SC Z μ S {fun ω => ∑ a ∈ s, f a ω} (e + 1) := by
  classical
  have key : ∀ t : Finset α, t ⊆ s → SR μ S {fun ω => ∑ a ∈ t, f a ω}
      (t.card + 1) (s.card + 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      refine ⟨[fun _ => 0], le_rfl, ⟨.arith (by simpa using BOp.const (μ := μ) (S := S) 0 0),
        trivial⟩, by simp, fun X hX _ _ z hz ω => ?_⟩
      rw [List.mem_singleton.mp hz, norm_zero]
      positivity
    | insert a t ha ih =>
      intro hts
      obtain ⟨l, h1, h2, h3, h4⟩ := ih ((Finset.subset_insert _ _).trans hts)
      have hfa := h a (hts (Finset.mem_insert_self a t))
      have hm := sub_single.mp h3
      refine ⟨l ++ [fun ω => ∑ b ∈ insert a t, f b ω], by
        rw [List.length_append, Finset.card_insert_of_notMem ha]; simpa using h1, h2.append
          ⟨?_, trivial⟩, ?_, fun X hX hX' hS z hz ω => ?_⟩
      · simp only [Finset.sum_insert ha]
        exact .arith (.add (.inl hfa) hm)
      · exact sub_single.mpr (.inr (by simp))
      · rcases List.mem_append.mp hz with hz | hz
        · exact h4 X hX hX' hS z hz ω
        · rw [List.mem_singleton.mp hz]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ b ∈ insert a t, ‖f b ω‖ ≤ ∑ _b ∈ insert a t, X :=
                Finset.sum_le_sum fun b hb => hS _ (h b (hts hb)) ω
            _ = (insert a t).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ X ^ s.card * X := by
                gcongr; exact nat_le_pow hX (Finset.card_le_card hts)
            _ = X ^ (s.card + 1) := (pow_succ _ _).symm
  have h1 : s.card + 1 ≤ Z ^ (e + 1) := add_size hs (one_le_pow_size Z 0) le_rfl (by omega)
  exact (key s subset_rfl).mono subset_rfl subset_rfl h1 h1

/-- A sum of computed numbers. -/
lemma sc_sum {α : Type*} (s : Finset α) {f : α → Ω → ℂ} (hs : s.card ≤ Z ^ e)
    (h : ∀ a ∈ s, SC Z μ S {f a} c) : SC Z μ S {fun ω => ∑ a ∈ s, f a ω} (c + 2 * e + 2) :=
  ((SC.biUnion s hs h).bind fun _ _ g => sc_sum' s hs fun _ ha => g (Set.mem_biUnion ha rfl)).le
    (by omega)

/-- A product of known numbers. -/
lemma sc_prod' {α : Type*} (s : Finset α) {f : α → Ω → ℂ} (hs : s.card ≤ Z ^ e)
    (h : ∀ a ∈ s, f a ∈ S) : SC Z μ S {fun ω => ∏ a ∈ s, f a ω} (e + 1) := by
  classical
  have key : ∀ t : Finset α, t ⊆ s → SR μ S {fun ω => ∏ a ∈ t, f a ω}
      (t.card + 1) (s.card + 1) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      refine ⟨[fun _ => 1], le_rfl, ⟨.arith (by simpa using BOp.const (μ := μ) (S := S) 1 0),
        trivial⟩, by simp, fun X hX _ _ z hz ω => ?_⟩
      rw [List.mem_singleton.mp hz, norm_one]
      exact one_le_pow₀ (by linarith)
    | insert a t ha ih =>
      intro hts
      obtain ⟨l, h1, h2, h3, h4⟩ := ih ((Finset.subset_insert _ _).trans hts)
      have hfa := h a (hts (Finset.mem_insert_self a t))
      have hm := sub_single.mp h3
      refine ⟨l ++ [fun ω => ∏ b ∈ insert a t, f b ω], by
        rw [List.length_append, Finset.card_insert_of_notMem ha]; simpa using h1, h2.append
          ⟨?_, trivial⟩, ?_, fun X hX hX' hS z hz ω => ?_⟩
      · simp only [Finset.prod_insert ha]
        exact .arith (.mul (.inl hfa) hm)
      · exact sub_single.mpr (.inr (by simp))
      · rcases List.mem_append.mp hz with hz | hz
        · exact h4 X hX hX' hS z hz ω
        · rw [List.mem_singleton.mp hz, norm_prod]
          calc ∏ b ∈ insert a t, ‖f b ω‖ ≤ ∏ _b ∈ insert a t, X :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => hS _ (h b (hts hb)) ω
            _ = X ^ (insert a t).card := by rw [Finset.prod_const]
            _ ≤ X ^ (s.card + 1) :=
                pow_le_pow_right₀ (by linarith) ((Finset.card_le_card hts).trans (by omega))
  have h1 : s.card + 1 ≤ Z ^ (e + 1) := add_size hs (one_le_pow_size Z 0) le_rfl (by omega)
  exact (key s subset_rfl).mono subset_rfl subset_rfl h1 h1

lemma sc_prod {α : Type*} (s : Finset α) {f : α → Ω → ℂ} (hs : s.card ≤ Z ^ e)
    (h : ∀ a ∈ s, SC Z μ S {f a} c) : SC Z μ S {fun ω => ∏ a ∈ s, f a ω} (c + 2 * e + 2) :=
  ((SC.biUnion s hs h).bind fun _ _ g => sc_prod' s hs fun _ ha => g (Set.mem_biUnion ha rfl)).le
    (by omega)

end size

/-! ## Bits -/

/-- **The number of bits of a program of bounded size.** If the inputs have modulus at most `X`,
    with `X ≥ 2`, `X ≥ 1/μ` and `X ≥ 1/ε`, then `b ≤ 40 Z ^ (2 c) log X + 1` bits after the point
    suffice for the error `ε`. -/
theorem SC.bits {Z : ℕ} [hZ : Fact (2 ≤ Z)] {c : ℕ} {X ε : ℝ} (h : SC Z μ S T c) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hX : 2 ≤ X) (hX' : μ⁻¹ ≤ X) (hS : ∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ X) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεX : 1 / ε ≤ X) : ∃ b : ℕ, BitComputesRt S T (Z ^ c) b ε ∧
      (∀ s ∈ S, ∀ ω, ‖s ω‖ ≤ 2 ^ b) ∧ (b : ℝ) ≤ 40 * (Z : ℝ) ^ (2 * c) * Real.log X + 1 := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have hX1 : 1 ≤ X := by linarith
  set g := Z ^ c with hg
  have hg1 : 1 ≤ g := one_le_pow_size Z c
  set R := X ^ g with hR
  have hXR : X ≤ R := le_self_pow₀ hX1 (by omega)
  have hR1 : 1 ≤ R := hX1.trans hXR
  obtain ⟨b1, b2⟩ := bits_spec g hR1 hμ hμ1 hε hε1
  have b2 := b2 (by omega)
  set b := Arith.bits g R μ ε
  set ρ := (2 : ℝ)⁻¹ ^ b with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hG : 1 ≤ 5 * R / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hl := h4 X hX hX' hS
  refine ⟨b, ⟨μ, hμ, l, h1, h2, h3, fun z hz ω => (hl z hz ω).trans b2,
    fun P L hP hL hrun => ?_⟩, fun s hs ω => (hS s hs ω).trans (hXR.trans b2), ?_⟩
  · have hlen : L.length ≤ g := by rw [← List.length_map (f := Prod.fst), hL]; exact h1
    have hsm : ρ * (5 * R / μ ^ 2) ^ L.length ≤ μ * ε / 2 := le_trans (by gcongr) b1
    have := RRunsRt.err hR1 hμ hμ1 hρ0 hrun le_rfl (fun a ha ω =>
      ⟨(hS a.1 (hP a ha).1 ω).trans hXR, (hP a ha).2 ω⟩)
      (fun a ha ω => hl a.1 (hL ▸ List.mem_map_of_mem ha) ω) (hsm.trans (by nlinarith))
    exact fun a ha ω => (this a ha ω).trans (hsm.trans (by nlinarith))
  · have hlX : 1 / 2 ≤ Real.log X := by
      have h5 := Real.log_two_gt_d9
      have := Real.log_le_log (by norm_num) hX
      linarith
    have k1 : Real.log (5 * R / μ ^ 2) ≤ (g + 5) * Real.log X := by
      have : 5 * R / μ ^ 2 ≤ X ^ (g + 5) := by
        have h5 : (5 : ℝ) ≤ X ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hX 3]
        calc 5 * R / μ ^ 2 = 5 * R * μ⁻¹ ^ 2 := by rw [inv_pow]; rfl
          _ ≤ X ^ 3 * R * X ^ 2 := by gcongr
          _ = X ^ (g + 5) := by rw [hR]; ring
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_pow]; push_cast; rfl
    have k2 : Real.log (2 / (μ * ε)) ≤ 3 * Real.log X := by
      have : 2 / (μ * ε) ≤ X ^ 3 := by
        calc 2 / (μ * ε) = 2 * μ⁻¹ * (1 / ε) := by field_simp
          _ ≤ X * X * X := by gcongr
          _ = X ^ 3 := by ring
      refine (Real.log_le_log (by positivity) this).trans ?_
      rw [Real.log_pow]; push_cast; rfl
    refine (bits_le g hR1 hμ hμ1 hε hε1).trans ?_
    have e : (Z : ℝ) ^ (2 * c) = (g : ℝ) ^ 2 := by rw [hg]; push_cast; ring
    rw [e]
    have hg1' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    have k3 : (g : ℝ) * Real.log (5 * R / μ ^ 2) ≤ g * ((g + 5) * Real.log X) := by gcongr
    have hgl : (0 : ℝ) ≤ g * Real.log X := mul_nonneg (by linarith) (by linarith)
    have k4 : (g : ℝ) * ((g + 5) * Real.log X) ≤ 6 * (g : ℝ) ^ 2 * Real.log X := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hg1') hgl]
    have k5 : Real.log X ≤ (g : ℝ) ^ 2 * Real.log X :=
      le_mul_of_one_le_left (by linarith) (one_le_pow₀ hg1')
    linarith

end ImpurityComplexity.Arith
