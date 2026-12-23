import ImpurityComplexity.BitEvolution

/-!
# Programs with levels

In `BitCost` the number of bits is proportional to the length of the program. Here every number of a
program carries a level, and a step may use only numbers of a lower level. `DComputes R μ S T k d`:
at most `k` steps on at most `d` levels compute `T` from `S`, with values of modulus at most `R` and
divisors of modulus at least `μ`. A rounded run respects the levels too, and its error grows by the
factor `5R/μ²` for each level, not for each step (`LRRuns.err`). So `O(d log(R/μ) + log(1/ε))` bits
after the point give the error `ε` (`DComputes.levelBits`). `dcost_tree`: a sum of `2^D` numbers
takes `D` levels.
-/

namespace ImpurityComplexity.Arith

open Matrix

variable {Ω : Type*}

/-- A number of a program and its level. -/
abbrev LVal (Ω : Type*) := (Ω → ℂ) × ℕ

/-- One step on level `n`, from numbers on lower levels; a divisor has modulus at least `μ`. -/
inductive LOp (μ : ℝ) (S : Set (LVal Ω)) : LVal Ω → Prop
  | const (p q : ℚ) (n : ℕ) : LOp μ S (fun _ => p + q * Complex.I, n)
  | add {a b : LVal Ω} {n : ℕ} : a ∈ S → b ∈ S → a.2 < n → b.2 < n →
      LOp μ S (fun ω => a.1 ω + b.1 ω, n)
  | sub {a b : LVal Ω} {n : ℕ} : a ∈ S → b ∈ S → a.2 < n → b.2 < n →
      LOp μ S (fun ω => a.1 ω - b.1 ω, n)
  | mul {a b : LVal Ω} {n : ℕ} : a ∈ S → b ∈ S → a.2 < n → b.2 < n →
      LOp μ S (fun ω => a.1 ω * b.1 ω, n)
  | div {a b : LVal Ω} {n : ℕ} : a ∈ S → b ∈ S → a.2 < n → b.2 < n → (∀ ω, μ ≤ ‖b.1 ω‖) →
      LOp μ S (fun ω => a.1 ω / b.1 ω, n)
  | conj {a : LVal Ω} {n : ℕ} : a ∈ S → a.2 < n → LOp μ S (fun ω => star (a.1 ω), n)

/-- `l` is a program with levels from the known numbers `S`. -/
def LRuns (μ : ℝ) : Set (LVal Ω) → List (LVal Ω) → Prop
  | _, [] => True
  | S, z :: l => LOp μ S z ∧ LRuns μ (insert z S) l

/-- The input numbers have level `0`. -/
def in0 (S : Set (Ω → ℂ)) : Set (LVal Ω) := {a | a.1 ∈ S ∧ a.2 = 0}

/-- **Cost with levels**: a program with at most `k` steps on at most `d` levels computes `T` from
    `S`; its values have modulus at most `R` and its divisors modulus at least `μ`. -/
def DComputes (R μ : ℝ) (S T : Set (Ω → ℂ)) (k d : ℕ) : Prop :=
  ∃ l : List (LVal Ω), l.length ≤ k ∧ LRuns μ (in0 S) l ∧ (∀ t ∈ T, t ∈ S ∨ ∃ n, (t, n) ∈ l) ∧
    ∀ z ∈ l, z.2 ≤ d ∧ ∀ ω, ‖z.1 ω‖ ≤ R

variable {S S' T U : Set (Ω → ℂ)} {k k' d d' : ℕ} {R R' μ : ℝ}

section shift
variable {A A' : Set (LVal Ω)}

lemma LOp.shift {e : ℕ} (h : ∀ a ∈ A, ∃ b ∈ A', b.1 = a.1 ∧ b.2 ≤ a.2 + e) {z : LVal Ω}
    (hz : LOp μ A z) : LOp μ A' (z.1, z.2 + e) := by
  cases hz with
  | const p q n => exact .const p q _
  | @add a b n ha hb h1 h2 =>
    obtain ⟨a', a1, a2, a3⟩ := h a ha; obtain ⟨b', b1, b2, b3⟩ := h b hb
    have := LOp.add (μ := μ) (n := n + e) a1 b1 (by omega) (by omega)
    rwa [a2, b2] at this
  | @sub a b n ha hb h1 h2 =>
    obtain ⟨a', a1, a2, a3⟩ := h a ha; obtain ⟨b', b1, b2, b3⟩ := h b hb
    have := LOp.sub (μ := μ) (n := n + e) a1 b1 (by omega) (by omega)
    rwa [a2, b2] at this
  | @mul a b n ha hb h1 h2 =>
    obtain ⟨a', a1, a2, a3⟩ := h a ha; obtain ⟨b', b1, b2, b3⟩ := h b hb
    have := LOp.mul (μ := μ) (n := n + e) a1 b1 (by omega) (by omega)
    rwa [a2, b2] at this
  | @div a b n ha hb h1 h2 h0 =>
    obtain ⟨a', a1, a2, a3⟩ := h a ha; obtain ⟨b', b1, b2, b3⟩ := h b hb
    have := LOp.div (μ := μ) (n := n + e) a1 b1 (by omega) (by omega) (by rw [b2]; exact h0)
    rwa [a2, b2] at this
  | @conj a n ha h1 =>
    obtain ⟨a', a1, a2, a3⟩ := h a ha
    have := LOp.conj (μ := μ) (n := n + e) a1 (by omega)
    rwa [a2] at this

lemma LRuns.shift {e : ℕ} : ∀ {l : List (LVal Ω)} {A A' : Set (LVal Ω)},
    (∀ a ∈ A, ∃ b ∈ A', b.1 = a.1 ∧ b.2 ≤ a.2 + e) → LRuns μ A l →
      LRuns μ A' (l.map fun z => (z.1, z.2 + e))
  | [], _, _, _, _ => trivial
  | z :: l, A, A', h, ⟨h1, h2⟩ => by
    refine ⟨h1.shift h, h2.shift fun a ha => ?_⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ⟨_, Set.mem_insert _ _, rfl, le_rfl⟩
    · obtain ⟨b, b1, b2⟩ := h a ha
      exact ⟨b, Set.mem_insert_of_mem _ b1, b2⟩

lemma map_shift_zero (l : List (LVal Ω)) : (l.map fun z => (z.1, z.2 + 0)) = l := by
  simp

lemma LRuns.mono {l : List (LVal Ω)} (h : A ⊆ A') (hl : LRuns μ A l) : LRuns μ A' l := by
  have := hl.shift (e := 0) fun a ha => ⟨a, h ha, rfl, le_rfl⟩
  rwa [map_shift_zero] at this

lemma LRuns.append : ∀ {l l' : List (LVal Ω)} {A : Set (LVal Ω)}, LRuns μ A l →
    LRuns μ (A ∪ {z | z ∈ l}) l' → LRuns μ A (l ++ l')
  | [], _, _, _, h' => by simpa using h'
  | z :: l, l', A, ⟨h1, h2⟩, h' => ⟨h1, h2.append (h'.mono (by
      intro x hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))⟩

lemma in0_mono (h : S ⊆ S') : in0 S ⊆ in0 S' := fun _ ha => ⟨h ha.1, ha.2⟩

end shift

namespace DComputes

lemma mono (h : DComputes R μ S T k d) (hS : S ⊆ S') (hT : U ⊆ T) (hk : k ≤ k') (hd : d ≤ d')
    (hR : R ≤ R') : DComputes R' μ S' U k' d' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1.trans hk, h2.mono (in0_mono hS), fun t ht => (h3 t (hT ht)).imp (fun h => hS h) id,
    fun z hz => ⟨(h4 z hz).1.trans hd, fun ω => ((h4 z hz).2 ω).trans hR⟩⟩

lemma le (h : DComputes R μ S T k d) (hk : k ≤ k') (hd : d ≤ d') : DComputes R μ S T k' d' :=
  h.mono subset_rfl subset_rfl hk hd le_rfl

lemma sub (h : DComputes R μ S T k d) (hS : S ⊆ S') (hT : U ⊆ T) : DComputes R μ S' U k d :=
  h.mono hS hT le_rfl le_rfl le_rfl

lemma of_subset (h : T ⊆ S) (k d : ℕ) : DComputes R μ S T k d :=
  ⟨[], Nat.zero_le _, trivial, fun _ ht => .inl (h ht), by simp⟩

/-- One step from known numbers. -/
lemma op {z : LVal Ω} (h : LOp μ (in0 S) z) (hz : ∀ ω, ‖z.1 ω‖ ≤ R) :
    DComputes R μ S {z.1} 1 z.2 :=
  ⟨[z], le_rfl, ⟨h, trivial⟩, fun t ht => .inr ⟨z.2, by rw [Set.mem_singleton_iff.mp ht]; simp⟩,
    by simpa using hz⟩

/-- Two programs in sequence. The second one uses the results of the first. -/
lemma bind (h : DComputes R μ S T k d)
    (h' : ∀ S', S ⊆ S' → T ⊆ S' → DComputes R μ S' U k' d') :
    DComputes R μ S U (k + k') (d + d') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h' (S ∪ {z | ∃ n, (z, n) ∈ l}) Set.subset_union_left
    fun t ht => h3 t ht
  refine ⟨l ++ l'.map fun z => (z.1, z.2 + d), by rw [List.length_append, List.length_map]; omega,
    h2.append (h2'.shift ?_), fun t ht => ?_, fun z hz => ?_⟩
  · rintro a ⟨ha | ⟨n, hn⟩, ha0⟩
    · exact ⟨(a.1, 0), .inl ⟨ha, rfl⟩, rfl, by omega⟩
    · exact ⟨(a.1, n), .inr hn, rfl, by have := (h4 _ hn).1; simp only at this; omega⟩
  · rcases h3' t ht with (h | ⟨n, hn⟩) | ⟨n, hn⟩
    · exact .inl h
    · exact .inr ⟨n, List.mem_append_left _ hn⟩
    · exact .inr ⟨n + d, List.mem_append_right _ (List.mem_map.mpr ⟨_, hn, rfl⟩)⟩
  · rcases List.mem_append.mp hz with hz | hz
    · exact ⟨(h4 z hz).1.trans (by omega), (h4 z hz).2⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact ⟨by have := (h4' y hy).1; simp only; omega, (h4' y hy).2⟩

/-- Two programs side by side. -/
lemma union (h : DComputes R μ S T k d) (h' : DComputes R μ S U k' d) :
    DComputes R μ S (T ∪ U) (k + k') d := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append (h2'.mono Set.subset_union_left),
    ?_, fun z hz => ?_⟩
  · rintro t (ht | ht)
    · exact (h3 t ht).imp id fun ⟨n, hn⟩ => ⟨n, List.mem_append_left _ hn⟩
    · exact (h3' t ht).imp id fun ⟨n, hn⟩ => ⟨n, List.mem_append_right _ hn⟩
  · rcases List.mem_append.mp hz with hz | hz
    exacts [h4 z hz, h4' z hz]

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ s, DComputes R μ S (T a) k d) :
    DComputes R μ S (⋃ a ∈ s, T a) (s.card * k) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp) _ _
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma list {α : Type*} (l : List α) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ l, DComputes R μ S (T a) k d) :
    DComputes R μ S {z | ∃ a ∈ l, z ∈ T a} (l.length * k) d := by
  induction l with
  | nil => exact of_subset (by simp) _ _
  | cons a l ih =>
    have := (h a List.mem_cons_self).union (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    refine this.mono subset_rfl ?_ (by rw [List.length_cons, Nat.succ_mul, add_comm]) le_rfl le_rfl
    rintro z ⟨b, hb, hz⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl hz
    · exact .inr ⟨b, hb, hz⟩

/-- A family of numbers. -/
lemma range {α : Type*} [Fintype α] {f : α → Ω → ℂ} (h : ∀ a, DComputes R μ S {f a} k d) :
    DComputes R μ S (Set.range f) (Fintype.card α * k) d := by
  refine (biUnion Finset.univ fun a _ => h a).mono subset_rfl ?_ le_rfl le_rfl le_rfl
  rintro _ ⟨a, rfl⟩
  simp

/-- A loop: `T j` is known after `j` rounds. -/
lemma loop {T : ℕ → Set (Ω → ℂ)} (n : ℕ) (h0 : T 0 ⊆ S)
    (h : ∀ j < n, ∀ S', S ⊆ S' → T j ⊆ S' → DComputes R μ S' (T (j + 1)) k d) :
    DComputes R μ S (T n) (n * k) (n * d) := by
  induction n with
  | zero => exact of_subset h0 _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (ih fun j hj => h j (by omega)).bind (h n (by omega))

end DComputes

/-! ## Forgetting the levels -/

lemma LOp.bop {A : Set (LVal Ω)} (h : ∀ a ∈ A, a.1 ∈ S) {z : LVal Ω} (hz : LOp μ A z) :
    BOp μ S z.1 := by
  cases hz with
  | const p q n => exact .const p q
  | add ha hb _ _ => exact .add (h _ ha) (h _ hb)
  | sub ha hb _ _ => exact .sub (h _ ha) (h _ hb)
  | mul ha hb _ _ => exact .mul (h _ ha) (h _ hb)
  | div ha hb _ _ h0 => exact .div (h _ ha) (h _ hb) h0
  | conj ha _ => exact .conj (h _ ha)

lemma LRuns.bruns : ∀ {l : List (LVal Ω)} {A : Set (LVal Ω)} {S : Set (Ω → ℂ)},
    (∀ a ∈ A, a.1 ∈ S) → LRuns μ A l → BRuns μ S (l.map Prod.fst)
  | [], _, _, _, _ => trivial
  | z :: l, A, S, h, ⟨h1, h2⟩ => ⟨h1.bop h, h2.bruns (by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (h a ha)])⟩

/-- A program with levels is a program of `BitCost`. -/
theorem DComputes.bcomputes (h : DComputes R μ S T k d) : BComputes R μ S T k := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l.map Prod.fst, by rwa [List.length_map], h2.bruns (A := in0 S) (S := S) fun _ ha => ha.1,
    fun t ht => ?_, fun z hz => ?_⟩
  · exact (h3 t ht).imp id fun ⟨n, hn⟩ => List.mem_map.mpr ⟨_, hn, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact (h4 y hy).2

/-- A program with levels is a program of `ArithmeticCost`. -/
theorem DComputes.computes (h : DComputes R μ S T k d) (hμ : 0 < μ) : Computes S T k :=
  h.bcomputes.computes hμ

/-! ## Rounded runs -/

/-- An exact value, its level and a computed value. -/
abbrev LPair (Ω : Type*) := Pair Ω × ℕ

/-- One rounded step on level `n`: the operands have lower levels, and the computed value differs by
    at most `ρ` from the operation applied to the computed operands. -/
inductive LROp (ρ μ : ℝ) (P : Set (LPair Ω)) : LPair Ω → Prop
  | const (p q : ℚ) (n : ℕ) {y : Ω → ℂ} : (∀ ω, ‖y ω - (p + q * Complex.I)‖ ≤ ρ) →
      LROp ρ μ P ((fun _ => p + q * Complex.I, y), n)
  | add {a b : LPair Ω} {n : ℕ} {y : Ω → ℂ} : a ∈ P → b ∈ P → a.2 < n → b.2 < n →
      (∀ ω, ‖y ω - (a.1.2 ω + b.1.2 ω)‖ ≤ ρ) → LROp ρ μ P ((fun ω => a.1.1 ω + b.1.1 ω, y), n)
  | sub {a b : LPair Ω} {n : ℕ} {y : Ω → ℂ} : a ∈ P → b ∈ P → a.2 < n → b.2 < n →
      (∀ ω, ‖y ω - (a.1.2 ω - b.1.2 ω)‖ ≤ ρ) → LROp ρ μ P ((fun ω => a.1.1 ω - b.1.1 ω, y), n)
  | mul {a b : LPair Ω} {n : ℕ} {y : Ω → ℂ} : a ∈ P → b ∈ P → a.2 < n → b.2 < n →
      (∀ ω, ‖y ω - a.1.2 ω * b.1.2 ω‖ ≤ ρ) → LROp ρ μ P ((fun ω => a.1.1 ω * b.1.1 ω, y), n)
  | div {a b : LPair Ω} {n : ℕ} {y : Ω → ℂ} : a ∈ P → b ∈ P → a.2 < n → b.2 < n →
      (∀ ω, μ ≤ ‖b.1.1 ω‖) → (∀ ω, ‖y ω - a.1.2 ω / b.1.2 ω‖ ≤ ρ) →
      LROp ρ μ P ((fun ω => a.1.1 ω / b.1.1 ω, y), n)
  | conj {a : LPair Ω} {n : ℕ} {y : Ω → ℂ} : a ∈ P → a.2 < n →
      (∀ ω, ‖y ω - star (a.1.2 ω)‖ ≤ ρ) → LROp ρ μ P ((fun ω => star (a.1.1 ω), y), n)

/-- A rounded run from the rounded inputs `P`. -/
def LRRuns (ρ μ : ℝ) : Set (LPair Ω) → List (LPair Ω) → Prop
  | _, [] => True
  | P, p :: L => LROp ρ μ P p ∧ LRRuns ρ μ (insert p P) L

section err
variable {ρ e : ℝ} {P : Set (LPair Ω)}

lemma LROp.rop {p : LPair Ω} (h : LROp ρ μ P p) :
    ROp ρ μ {a | ∃ n < p.2, (a, n) ∈ P} p.1 := by
  cases h with
  | const p q n hy => exact .const p q hy
  | add ha hb h1 h2 hy => exact .add ⟨_, h1, ha⟩ ⟨_, h2, hb⟩ hy
  | sub ha hb h1 h2 hy => exact .sub ⟨_, h1, ha⟩ ⟨_, h2, hb⟩ hy
  | mul ha hb h1 h2 hy => exact .mul ⟨_, h1, ha⟩ ⟨_, h2, hb⟩ hy
  | div ha hb h1 h2 h0 hy => exact .div ⟨_, h1, ha⟩ ⟨_, h2, hb⟩ h0 hy
  | conj ha h1 hy => exact .conj ⟨_, h1, ha⟩ hy

/-- **Error of a rounded run with levels.** If the exact values have modulus at most `R ≥ 1`, the
    inputs are known up to `e ≥ ρ`, and `e (5R/μ²)^D ≤ μ/2` for the number `D` of levels, a value on
    level `n` is computed up to `e (5R/μ²)^n`. -/
theorem LRRuns.err (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) (hρe : ρ ≤ e) {D : ℕ}
    (hsmall : e * (5 * R / μ ^ 2) ^ D ≤ μ / 2) : ∀ {L : List (LPair Ω)} {P : Set (LPair Ω)},
      LRRuns ρ μ P L →
      (∀ a ∈ P, ∀ ω, ‖a.1.1 ω‖ ≤ R ∧ ‖a.1.2 ω - a.1.1 ω‖ ≤ e * (5 * R / μ ^ 2) ^ a.2) →
      (∀ a ∈ L, a.2 ≤ D ∧ ∀ ω, ‖a.1.1 ω‖ ≤ R) →
      ∀ a ∈ L, ∀ ω, ‖a.1.2 ω - a.1.1 ω‖ ≤ e * (5 * R / μ ^ 2) ^ a.2
  | [], _, _, _, _ => by simp
  | p :: L, P, ⟨h1, h2⟩, hP, hL => by
    have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
    set G := 5 * R / μ ^ 2 with hG
    have hG1 : 5 ≤ G := by rw [hG, le_div_iff₀ (by positivity)]; nlinarith
    have he0 : 0 ≤ e := hρ.trans hρe
    obtain ⟨hpD, hpR⟩ := hL p List.mem_cons_self
    have hp : ∀ ω, ‖p.1.2 ω - p.1.1 ω‖ ≤ e * G ^ p.2 := fun ω => by
      rcases Nat.eq_zero_or_pos p.2 with h0 | h0
      · have h3 := h1.rop.err (e := 0) hR hμ hμ1 le_rfl (by positivity) (by
          rintro a ⟨n, hn, -⟩; omega) ω
        rw [h0, pow_zero, mul_one]
        linarith
      · obtain ⟨j, hj⟩ : ∃ j, p.2 = j + 1 := ⟨p.2 - 1, by omega⟩
        have hjD : e * G ^ j ≤ μ / 2 := by
          refine le_trans ?_ hsmall
          gcongr
          · linarith
          · omega
        have h3 := h1.rop.err (e := e * G ^ j) hR hμ hμ1 (by positivity) hjD (by
          rintro a ⟨n, hn, ha⟩ ω
          refine ⟨(hP _ ha ω).1, (hP _ ha ω).2.trans ?_⟩
          simp only
          gcongr
          · linarith
          · omega) ω
        refine h3.trans ?_
        have h4 : (1 : ℝ) ≤ G ^ j := one_le_pow₀ (by linarith)
        have h5 : e * 1 ≤ R / μ ^ 2 * (e * G ^ j) := by
          have h6 : 1 ≤ R / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
          have : e * 1 ≤ e * G ^ j := by gcongr
          exact this.trans (le_mul_of_one_le_left (by positivity) h6)
        have h7 : e * G ^ p.2 = 4 * R / μ ^ 2 * (e * G ^ j) + R / μ ^ 2 * (e * G ^ j) := by
          rw [hj, pow_succ, hG]; ring
        rw [h7]; linarith
    have ih := LRRuns.err hR hμ hμ1 hρ hρe hsmall h2 (by
      intro a ha ω
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact ⟨hpR ω, hp ω⟩
      · exact hP a ha ω) fun a ha => hL a (List.mem_cons_of_mem _ ha)
    intro a ha ω
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [hp ω, ih a ha ω]

end err

/-! ## Rounded runs exist -/

lemma LOp.exists_rop {ρ : ℝ} (r : ℂ → ℂ) (hr : ∀ x, ‖r x - x‖ ≤ ρ) {A : Set (LVal Ω)}
    {P : Set (LPair Ω)} {z : LVal Ω} (h : LOp μ A z) (hc : ∀ a ∈ A, ∃ y, ((a.1, y), a.2) ∈ P) :
    ∃ x : Ω → ℂ, LROp ρ μ P ((z.1, fun ω => r (x ω)), z.2) := by
  cases h with
  | const p q n => exact ⟨fun _ => p + q * Complex.I, .const p q n fun _ => hr _⟩
  | @add a b n ha hb h1 h2 =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω + b' ω, LROp.add (a := ((a.1, a'), a.2)) (b := ((b.1, b'), b.2)) ha' hb'
      h1 h2 fun _ => hr _⟩
  | @sub a b n ha hb h1 h2 =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω - b' ω, LROp.sub (a := ((a.1, a'), a.2)) (b := ((b.1, b'), b.2)) ha' hb'
      h1 h2 fun _ => hr _⟩
  | @mul a b n ha hb h1 h2 =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω * b' ω, LROp.mul (a := ((a.1, a'), a.2)) (b := ((b.1, b'), b.2)) ha' hb'
      h1 h2 fun _ => hr _⟩
  | @div a b n ha hb h1 h2 h0 =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω / b' ω, LROp.div (a := ((a.1, a'), a.2)) (b := ((b.1, b'), b.2)) ha' hb'
      h1 h2 h0 fun _ => hr _⟩
  | @conj a n ha h1 =>
    obtain ⟨a', ha'⟩ := hc _ ha
    exact ⟨fun ω => star (a' ω), LROp.conj (a := ((a.1, a'), a.2)) ha' h1 fun _ => hr _⟩

/-- Every rounding rule `r` with error at most `ρ` gives a rounded run, from any rounded inputs. -/
theorem LRuns.exists_rruns {ρ : ℝ} (r : ℂ → ℂ) (hr : ∀ x, ‖r x - x‖ ≤ ρ) :
    ∀ {l : List (LVal Ω)} {A : Set (LVal Ω)} {P : Set (LPair Ω)}, LRuns μ A l →
      (∀ a ∈ A, ∃ y, ((a.1, y), a.2) ∈ P) → ∃ L : List (LPair Ω),
        L.map (fun a => (a.1.1, a.2)) = l ∧ LRRuns ρ μ P L ∧
          ∀ a ∈ L, ∃ x : Ω → ℂ, a.1.2 = fun ω => r (x ω)
  | [], _, _, _, _ => ⟨[], rfl, trivial, by simp⟩
  | z :: l, A, P, ⟨h1, h2⟩, hc => by
    obtain ⟨x, hx⟩ := h1.exists_rop r hr hc
    obtain ⟨L, e1, e2, e3⟩ := LRuns.exists_rruns r hr
      (P := insert ((z.1, fun ω => r (x ω)), z.2) P) h2 (by
        intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact ⟨_, Set.mem_insert _ _⟩
        · obtain ⟨y', hy'⟩ := hc a ha
          exact ⟨y', Set.mem_insert_of_mem _ hy'⟩)
    refine ⟨((z.1, fun ω => r (x ω)), z.2) :: L, by rw [List.map_cons, e1], ⟨hx, e2⟩,
      fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [⟨x, rfl⟩, e3 a ha]

/-! ## Bits -/

/-- Every run of `l` with rounding `ρ` that respects the levels, from inputs in `S` known up to `ρ`,
    computes every value of `l` up to `ε`. -/
def LStable (μ ρ ε : ℝ) (S : Set (Ω → ℂ)) (l : List (LVal Ω)) : Prop :=
  ∀ (P : Set (LPair Ω)) (L : List (LPair Ω)),
    (∀ a ∈ P, a.1.1 ∈ S ∧ ∀ ω, ‖a.1.2 ω - a.1.1 ω‖ ≤ ρ) → L.map (fun a => (a.1.1, a.2)) = l →
      LRRuns ρ μ P L → ∀ a ∈ L, ∀ ω, ‖a.1.2 ω - a.1.1 ω‖ ≤ ε

/-- **Bit cost with levels**: one program with at most `k` steps computes `T` from `S`. Its values
    have modulus at most `2^b`, its divisors modulus at least some `μ > 0`, and every run with
    rounding to `2^{-b}` from inputs rounded to `2^{-b}`, by any rule, computes each of its values
    up to `ε`. -/
def LevelBits (S T : Set (Ω → ℂ)) (k b : ℕ) (ε : ℝ) : Prop :=
  ∃ μ > 0, ∃ l : List (LVal Ω), l.length ≤ k ∧ LRuns μ (in0 S) l ∧
    (∀ t ∈ T, t ∈ S ∨ ∃ n, (t, n) ∈ l) ∧ (∀ z ∈ l, ∀ ω, ‖z.1 ω‖ ≤ 2 ^ b) ∧
      LStable μ ((2 : ℝ)⁻¹ ^ b) ε S l

/-- The number of steps of `LevelBits` is an arithmetic cost. -/
theorem LevelBits.computes {b : ℕ} {ε : ℝ} (h : LevelBits S T k b ε) : Computes S T k := by
  obtain ⟨μ, hμ, l, h1, h2, h3, -⟩ := h
  refine ⟨l.map Prod.fst, by rwa [List.length_map],
    (h2.bruns (A := in0 S) (S := S) fun _ ha => ha.1).runs hμ,
    fun t ht => ?_⟩
  exact (h3 t ht).imp id fun ⟨n, hn⟩ => List.mem_map.mpr ⟨_, hn, rfl⟩

/-- **The number of bits is proportional to the number of levels.** If the inputs have modulus at
    most `R ≥ 1`, then `bits d R μ ε = O(d log(R/μ) + log(1/ε))` bits after the point suffice. -/
theorem DComputes.levelBits {ε : ℝ} (h : DComputes R μ S T k d) (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R)
    (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : d ≠ 0) :
    LevelBits S T k (bits d R μ ε) ε := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := bits_spec d hR hμ hμ1 hε hε1
  set ρ := (2 : ℝ)⁻¹ ^ bits d R μ ε with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hG : 1 ≤ 5 * R / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨μ, hμ, l, h1, h2, h3, fun z hz ω => ((h4 z hz).2 ω).trans (b2 hd),
    fun P L hP hL hrun => ?_⟩
  have hsm : ρ * (5 * R / μ ^ 2) ^ d ≤ μ / 2 := b1.trans (by nlinarith)
  have hl : ∀ a ∈ L, a.2 ≤ d ∧ ∀ ω, ‖a.1.1 ω‖ ≤ R := fun a ha =>
    h4 (a.1.1, a.2) (hL ▸ List.mem_map_of_mem (f := fun a : LPair Ω => (a.1.1, a.2)) ha)
  have := LRRuns.err hR hμ hμ1 hρ0 le_rfl hsm hrun (fun a ha ω => ⟨hS a.1.1 (hP a ha).1 ω,
    ((hP a ha).2 ω).trans (le_mul_of_one_le_right hρ0 (one_le_pow₀ hG))⟩) hl
  intro a ha ω
  refine (this a ha ω).trans (le_trans ?_ (b1.trans (by nlinarith)))
  gcongr
  exact (hl a ha).1

/-! ## Numbers -/

section numbers
variable {a b : Ω → ℂ}

lemma dcost_gauss {z : ℂ} (h : z ∈ gauss) (hz : ‖z‖ ≤ R) : DComputes R μ S {fun _ => z} 1 0 := by
  obtain ⟨p, q, rfl⟩ := h
  exact .op (z := (fun _ => _, 0)) (.const p q 0) fun _ => hz

lemma dcost_rat (p : ℚ) (h : ‖(p : ℂ)‖ ≤ R) : DComputes R μ S {fun _ => (p : ℂ)} 1 0 :=
  dcost_gauss ⟨p, 0, by simp⟩ h

lemma dcost_zero (h : 0 ≤ R) : DComputes R μ S {fun _ => (0 : ℂ)} 1 0 :=
  dcost_gauss gauss.zero_mem (by simpa using h)

lemma mem_in0 (ha : a ∈ S) : (a, 0) ∈ in0 S := ⟨ha, rfl⟩

lemma dcost_mul (ha : a ∈ S) (hb : b ∈ S) (h : ∀ ω, ‖a ω * b ω‖ ≤ R) :
    DComputes R μ S {fun ω => a ω * b ω} 1 1 :=
  .op (z := (_, 1)) (.mul (mem_in0 ha) (mem_in0 hb) one_pos one_pos) h

lemma dcost_add (ha : a ∈ S) (hb : b ∈ S) (h : ∀ ω, ‖a ω + b ω‖ ≤ R) :
    DComputes R μ S {fun ω => a ω + b ω} 1 1 :=
  .op (z := (_, 1)) (.add (mem_in0 ha) (mem_in0 hb) one_pos one_pos) h

lemma dcost_sub (ha : a ∈ S) (hb : b ∈ S) (h : ∀ ω, ‖a ω - b ω‖ ≤ R) :
    DComputes R μ S {fun ω => a ω - b ω} 1 1 :=
  .op (z := (_, 1)) (.sub (mem_in0 ha) (mem_in0 hb) one_pos one_pos) h

lemma dcost_div (ha : a ∈ S) (hb : b ∈ S) (h0 : ∀ ω, μ ≤ ‖b ω‖) (h : ∀ ω, ‖a ω / b ω‖ ≤ R) :
    DComputes R μ S {fun ω => a ω / b ω} 1 1 :=
  .op (z := (fun ω => a ω / b ω, 1)) (LOp.div (a := (a, 0)) (b := (b, 0)) (mem_in0 ha) (mem_in0 hb)
    one_pos one_pos h0) h

lemma dcost_conj (ha : a ∈ S) (h : ∀ ω, ‖a ω‖ ≤ R) :
    DComputes R μ S {fun ω => star (a ω)} 1 1 :=
  .op (z := (_, 1)) (.conj (mem_in0 ha) one_pos) fun ω => by rw [norm_star]; exact h ω

lemma dmem (h : a ∈ S) : DComputes R μ S {a} 0 0 := .of_subset (sub_single.mpr h) _ _

lemma DComputes.mul (ha : DComputes R μ S {a} k d) (hb : DComputes R μ S {b} k' d)
    (h : ∀ ω, ‖a ω * b ω‖ ≤ R) : DComputes R μ S {fun ω => a ω * b ω} (k + k' + 1) (d + 1) :=
  (ha.union hb).bind fun _ _ h2 => dcost_mul (h2 (.inl rfl)) (h2 (.inr rfl)) h

lemma DComputes.star (ha : DComputes R μ S {a} k d) (h : ∀ ω, ‖a ω‖ ≤ R) :
    DComputes R μ S {fun ω => star (a ω)} (k + 1) (d + 1) :=
  ha.bind fun _ _ h' => dcost_conj (sub_single.mp h') h

lemma DComputes.neg (ha : DComputes R μ S {a} k d) (h1 : 1 ≤ R) (h : ∀ ω, ‖a ω‖ ≤ R) :
    DComputes R μ S {fun ω => -a ω} (k + 2) (d + 1) := by
  have := ((dcost_gauss (S := S) (μ := μ) (gauss.neg_mem gauss.one_mem)
    (by simpa using h1)).le (k' := 1) (d' := d) le_rfl (Nat.zero_le _)).mul ha
      fun ω => by simpa using h ω
  simp only [neg_mul, one_mul] at this
  exact this.le (by omega) le_rfl

/-- **A sum as a tree.** At most `2^D` known numbers are added on `D` levels. The sum of their
    moduli bounds all partial sums. -/
lemma dcost_tree {α : Type*} {f : α → Ω → ℂ} (D : ℕ) : ∀ s : Finset α, s.Nonempty →
    s.card ≤ 2 ^ D → (∀ a ∈ s, f a ∈ S) → (∀ ω, ∑ a ∈ s, ‖f a ω‖ ≤ R) →
      DComputes R μ S {fun ω => ∑ a ∈ s, f a ω} (s.card - 1) D := by
  classical
  have one : ∀ (D : ℕ) (s : Finset α), s.card = 1 → (∀ a ∈ s, f a ∈ S) →
      DComputes R μ S {fun ω => ∑ a ∈ s, f a ω} (s.card - 1) D := by
    intro D s hs hf
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    simp only [Finset.sum_singleton]
    exact .of_subset (sub_single.mpr (hf a (Finset.mem_singleton_self a))) _ _
  induction D with
  | zero =>
    intro s hs hD hf _
    exact one _ s (le_antisymm (by simpa using hD) hs.card_pos) hf
  | succ D ih =>
    intro s hs hD hf hR
    rcases Nat.lt_or_ge s.card 2 with h2 | h2
    · exact one _ s (le_antisymm (by omega) hs.card_pos) hf
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    have hu : (s \ t).card = s.card - s.card / 2 := by rw [Finset.card_sdiff_of_subset hts, ht]
    have hp : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
    have hsum : ∀ ω, ∑ a ∈ s, f a ω = ∑ a ∈ t, f a ω + ∑ a ∈ s \ t, f a ω := fun ω => by
      rw [add_comm]; exact (Finset.sum_sdiff hts).symm
    have hsum' : ∀ ω, ∑ a ∈ s, ‖f a ω‖ = ∑ a ∈ t, ‖f a ω‖ + ∑ a ∈ s \ t, ‖f a ω‖ := fun ω => by
      rw [add_comm]; exact (Finset.sum_sdiff hts).symm
    have n1 : ∀ (u : Finset α) ω, 0 ≤ ∑ a ∈ u, ‖f a ω‖ := fun u ω =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 := ih t (Finset.card_pos.mp (by omega)) (by omega) (fun a ha => hf a (hts ha))
      fun ω => by have := hR ω; rw [hsum'] at this; linarith [n1 (s \ t) ω]
    have h4 := ih (s \ t) (Finset.card_pos.mp (by omega)) (by omega)
      (fun a ha => hf a (Finset.sdiff_subset ha))
      fun ω => by have := hR ω; rw [hsum'] at this; linarith [n1 t ω]
    have h5 : DComputes R μ S {fun ω => ∑ a ∈ s, f a ω}
        ((t.card - 1) + ((s \ t).card - 1) + 1) (D + 1) := by
      simp only [hsum]
      refine (h3.union h4).bind fun S' _ h5 => dcost_add (h5 (.inl rfl)) (h5 (.inr rfl))
        fun ω => ?_
      refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
      rw [← hsum']; exact hR ω
    exact h5.le (by omega) le_rfl

/-- A sum of at most `2^D` known numbers, possibly none. -/
lemma dcost_tree' {α : Type*} {f : α → Ω → ℂ} (D : ℕ) (s : Finset α) (hD : s.card ≤ 2 ^ D)
    (hf : ∀ a ∈ s, f a ∈ S) (hR0 : 0 ≤ R) (hR : ∀ ω, ∑ a ∈ s, ‖f a ω‖ ≤ R) :
    DComputes R μ S {fun ω => ∑ a ∈ s, f a ω} (s.card + 1) D := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty]
    exact (dcost_zero hR0).le (by omega) (Nat.zero_le _)
  · exact (dcost_tree D s hs hD hf hR).le (by omega) le_rfl

/-- A scalar product of vectors with at most `2^D` components. -/
lemma dcost_dot {ι : Type*} [Fintype ι] {v w : Ω → ι → ℂ} {D : ℕ} (hD : Fintype.card ι ≤ 2 ^ D)
    (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S) (hR0 : 0 ≤ R) (hR : ∀ ω, ∑ i, ‖v ω i * w ω i‖ ≤ R) :
    DComputes R μ S {fun ω => v ω ⬝ᵥ w ω} (2 * Fintype.card ι + 1) (1 + D) := by
  have h1 : ∀ i, DComputes R μ S {fun ω => v ω i * w ω i} 1 1 := fun i =>
    dcost_mul (vEnt_sub.mp hv i) (vEnt_sub.mp hw i) fun ω =>
      (Finset.single_le_sum (fun j _ => norm_nonneg (v ω j * w ω j)) (Finset.mem_univ i)).trans
        (hR ω)
  refine ((DComputes.range h1).bind fun S' _ h => dcost_tree' (f := fun i ω => v ω i * w ω i) D
    Finset.univ (by rwa [Finset.card_univ]) (fun i _ => h ⟨i, rfl⟩) hR0 hR).le
      (by rw [Finset.card_univ]; omega) le_rfl

end numbers

end ImpurityComplexity.Arith
