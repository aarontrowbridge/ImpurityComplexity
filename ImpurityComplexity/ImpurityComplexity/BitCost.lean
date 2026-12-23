import ImpurityComplexity.TaylorEvolution
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bit complexity: programs with rounding

`BComputes R μ S T k`: a program with at most `k` steps computes `T` from `S`, its values have
modulus at most `R` and its divisors modulus at least `μ`. A rounded run (`RRuns`) computes each
step up to `ρ` from the rounded values before it, from inputs known up to `ρ`; it covers every
fixed-point rounding rule. `RRuns.err`: every rounded value is within `ρ (5R/μ²)^k` of the exact
one while this is at most `μ/2`. `BComputes.bits`: `b = O(k log(R/μ) + log(1/ε))` bits after the
point give the error `ε`, and the values have modulus at most `2^b`.
-/

namespace ImpurityComplexity.Arith

open Matrix

variable {Ω : Type*} {S S' T U : Set (Ω → ℂ)} {k k' : ℕ} {R R' μ : ℝ}

/-- One step whose divisor has modulus at least `μ`. -/
inductive BOp (μ : ℝ) (S : Set (Ω → ℂ)) : (Ω → ℂ) → Prop
  | const (p q : ℚ) : BOp μ S fun _ => p + q * Complex.I
  | add {a b : Ω → ℂ} : a ∈ S → b ∈ S → BOp μ S fun ω => a ω + b ω
  | sub {a b : Ω → ℂ} : a ∈ S → b ∈ S → BOp μ S fun ω => a ω - b ω
  | mul {a b : Ω → ℂ} : a ∈ S → b ∈ S → BOp μ S fun ω => a ω * b ω
  | div {a b : Ω → ℂ} : a ∈ S → b ∈ S → (∀ ω, μ ≤ ‖b ω‖) → BOp μ S fun ω => a ω / b ω
  | conj {a : Ω → ℂ} : a ∈ S → BOp μ S fun ω => star (a ω)

/-- A program whose divisors have modulus at least `μ`. -/
def BRuns (μ : ℝ) : Set (Ω → ℂ) → List (Ω → ℂ) → Prop
  | _, [] => True
  | S, z :: l => BOp μ S z ∧ BRuns μ (insert z S) l

/-- **Bounded cost**: a program with at most `k` steps computes `T` from `S`; its values have
    modulus at most `R` and its divisors modulus at least `μ`, for all instances. -/
def BComputes (R μ : ℝ) (S T : Set (Ω → ℂ)) (k : ℕ) : Prop :=
  ∃ l : List (Ω → ℂ), l.length ≤ k ∧ BRuns μ S l ∧ T ⊆ S ∪ {z | z ∈ l} ∧
    ∀ z ∈ l, ∀ ω, ‖z ω‖ ≤ R

lemma BOp.mono (h : S ⊆ S') {z : Ω → ℂ} (hz : BOp μ S z) : BOp μ S' z := by
  cases hz with
  | const p q => exact .const p q
  | add ha hb => exact .add (h ha) (h hb)
  | sub ha hb => exact .sub (h ha) (h hb)
  | mul ha hb => exact .mul (h ha) (h hb)
  | div ha hb h0 => exact .div (h ha) (h hb) h0
  | conj ha => exact .conj (h ha)

lemma BOp.op (hμ : 0 < μ) {z : Ω → ℂ} (hz : BOp μ S z) : Op S z := by
  cases hz with
  | const p q => exact .const p q
  | add ha hb => exact .add ha hb
  | sub ha hb => exact .sub ha hb
  | mul ha hb => exact .mul ha hb
  | div ha hb h0 => exact .div ha hb fun ω => norm_pos_iff.mp (hμ.trans_le (h0 ω))
  | conj ha => exact .conj ha

lemma BRuns.mono : ∀ {l : List (Ω → ℂ)} {S S' : Set (Ω → ℂ)}, S ⊆ S' → BRuns μ S l →
    BRuns μ S' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨h1.mono h, h2.mono (Set.insert_subset_insert h)⟩

lemma BRuns.append : ∀ {l l' : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, BRuns μ S l →
    BRuns μ (S ∪ {z | z ∈ l}) l' → BRuns μ S (l ++ l')
  | [], _, _, _, h' => by simpa using h'
  | z :: l, l', S, ⟨h1, h2⟩, h' => ⟨h1, h2.append (h'.mono (by
      intro x hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))⟩

lemma BRuns.runs (hμ : 0 < μ) : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, BRuns μ S l → Runs S l
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨h1.op hμ, h2.runs hμ⟩

namespace BComputes

lemma mono (h : BComputes R μ S T k) (hS : S ⊆ S') (hT : U ⊆ T) (hk : k ≤ k') (hR : R ≤ R') :
    BComputes R' μ S' U k' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1.trans hk, h2.mono hS, hT.trans (h3.trans (Set.union_subset_union_left _ hS)),
    fun z hz ω => (h4 z hz ω).trans hR⟩

lemma le (h : BComputes R μ S T k) (hk : k ≤ k') : BComputes R μ S T k' :=
  h.mono subset_rfl subset_rfl hk le_rfl

lemma of_subset (h : T ⊆ S) (k : ℕ) : BComputes R μ S T k :=
  ⟨[], Nat.zero_le _, trivial, h.trans Set.subset_union_left, by simp⟩

lemma op {z : Ω → ℂ} (h : BOp μ S z) (hz : ∀ ω, ‖z ω‖ ≤ R) : BComputes R μ S {z} 1 :=
  ⟨[z], le_rfl, ⟨h, trivial⟩, by simp, by simpa using hz⟩

/-- Forgetting the bounds. -/
lemma computes (h : BComputes R μ S T k) (hμ : 0 < μ) : Computes S T k := by
  obtain ⟨l, h1, h2, h3, -⟩ := h
  exact ⟨l, h1, h2.runs hμ, h3⟩

lemma bind (h : BComputes R μ S T k) (h' : ∀ S', S ⊆ S' → T ⊆ S' → BComputes R μ S' U k') :
    BComputes R μ S U (k + k') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h' (S ∪ {z | z ∈ l}) Set.subset_union_left h3
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append h2', h3'.trans ?_, fun z hz => ?_⟩
  · intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hx ⊢
    tauto
  · rcases List.mem_append.mp hz with hz | hz
    exacts [h4 z hz, h4' z hz]

lemma union (h : BComputes R μ S T k) (h' : BComputes R μ S U k') :
    BComputes R μ S (T ∪ U) (k + k') := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨l', h1', h2', h3', h4'⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega,
    h2.append (h2'.mono Set.subset_union_left), ?_, fun z hz => ?_⟩
  · intro x hx
    have := @h3 x; have := @h3' x
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at *
    tauto
  · rcases List.mem_append.mp hz with hz | hz
    exacts [h4 z hz, h4' z hz]

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ s, BComputes R μ S (T a) k) : BComputes R μ S (⋃ a ∈ s, T a) (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp) _
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma list {α : Type*} (l : List α) {T : α → Set (Ω → ℂ)} (h : ∀ a ∈ l, BComputes R μ S (T a) k) :
    BComputes R μ S {z | ∃ a ∈ l, z ∈ T a} (l.length * k) := by
  induction l with
  | nil => exact of_subset (by simp) _
  | cons a l ih =>
    have := (h a List.mem_cons_self).union (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    refine this.mono subset_rfl ?_ (by rw [List.length_cons, Nat.succ_mul, add_comm]) le_rfl
    rintro z ⟨b, hb, hz⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl hz
    · exact .inr ⟨b, hb, hz⟩

lemma range {α : Type*} [Fintype α] {f : α → Ω → ℂ} (h : ∀ a, BComputes R μ S {f a} k) :
    BComputes R μ S (Set.range f) (Fintype.card α * k) := by
  refine (biUnion Finset.univ fun a _ => h a).mono subset_rfl ?_ le_rfl le_rfl
  rintro _ ⟨a, rfl⟩
  simp

lemma iUnion {α : Type*} [Fintype α] {T : α → Set (Ω → ℂ)} (h : ∀ a, BComputes R μ S (T a) k) :
    BComputes R μ S (⋃ a, T a) (Fintype.card α * k) :=
  (biUnion Finset.univ fun a _ => h a).mono subset_rfl (fun x hx => by simpa using hx) le_rfl le_rfl

lemma loop {T : ℕ → Set (Ω → ℂ)} (n : ℕ) (h0 : T 0 ⊆ S)
    (h : ∀ j < n, ∀ S', S ⊆ S' → T j ⊆ S' → BComputes R μ S' (T (j + 1)) k) :
    BComputes R μ S (T n) (n * k) := by
  induction n with
  | zero => exact of_subset h0 _
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun j hj => h j (by omega)).bind (h n (by omega))

end BComputes

/-! ## Rounded runs -/

/-- An exact value and a computed value. -/
abbrev Pair (Ω : Type*) := (Ω → ℂ) × (Ω → ℂ)

/-- One rounded step: the computed value differs by at most `ρ` from the operation applied to the
    computed values of the operands. The exact divisor has modulus at least `μ`. -/
inductive ROp (ρ μ : ℝ) (P : Set (Pair Ω)) : Pair Ω → Prop
  | const (p q : ℚ) {y : Ω → ℂ} : (∀ ω, ‖y ω - (p + q * Complex.I)‖ ≤ ρ) →
      ROp ρ μ P (fun _ => p + q * Complex.I, y)
  | add {a b : Pair Ω} {y : Ω → ℂ} : a ∈ P → b ∈ P → (∀ ω, ‖y ω - (a.2 ω + b.2 ω)‖ ≤ ρ) →
      ROp ρ μ P (fun ω => a.1 ω + b.1 ω, y)
  | sub {a b : Pair Ω} {y : Ω → ℂ} : a ∈ P → b ∈ P → (∀ ω, ‖y ω - (a.2 ω - b.2 ω)‖ ≤ ρ) →
      ROp ρ μ P (fun ω => a.1 ω - b.1 ω, y)
  | mul {a b : Pair Ω} {y : Ω → ℂ} : a ∈ P → b ∈ P → (∀ ω, ‖y ω - a.2 ω * b.2 ω‖ ≤ ρ) →
      ROp ρ μ P (fun ω => a.1 ω * b.1 ω, y)
  | div {a b : Pair Ω} {y : Ω → ℂ} : a ∈ P → b ∈ P → (∀ ω, μ ≤ ‖b.1 ω‖) →
      (∀ ω, ‖y ω - a.2 ω / b.2 ω‖ ≤ ρ) → ROp ρ μ P (fun ω => a.1 ω / b.1 ω, y)
  | conj {a : Pair Ω} {y : Ω → ℂ} : a ∈ P → (∀ ω, ‖y ω - star (a.2 ω)‖ ≤ ρ) →
      ROp ρ μ P (fun ω => star (a.1 ω), y)

/-- A rounded run from the rounded inputs `P`: the first components form the program, the second
    ones are the computed values. -/
def RRuns (ρ μ : ℝ) : Set (Pair Ω) → List (Pair Ω) → Prop
  | _, [] => True
  | P, p :: L => ROp ρ μ P p ∧ RRuns ρ μ (insert p P) L

section err
variable {ρ e : ℝ} {P : Set (Pair Ω)}

lemma err_mul {a b a' b' : ℂ} {R e : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (ha' : ‖a' - a‖ ≤ e)
    (hb' : ‖b' - b‖ ≤ e) (he : e ≤ 1) : ‖a' * b' - a * b‖ ≤ (2 * R + 1) * e := by
  have e1 : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  have h1 : ‖b'‖ ≤ R + 1 := by
    have := norm_le_norm_add_norm_sub' b' b
    have : ‖b' - b‖ ≤ 1 := hb'.trans he
    rw [norm_sub_rev] at *; linarith
  have h0 : 0 ≤ e := (norm_nonneg _).trans ha'
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul ha' h1 (norm_nonneg _) h0
  have := mul_le_mul ha hb' (norm_nonneg _) hR
  nlinarith

lemma err_div {a b a' b' : ℂ} {R μ e : ℝ} (ha : ‖a‖ ≤ R) (hb : μ ≤ ‖b‖) (hb1 : ‖b‖ ≤ R)
    (ha' : ‖a' - a‖ ≤ e) (hb' : ‖b' - b‖ ≤ e) (hμ : 0 < μ) (he : e ≤ μ / 2) :
    ‖a' / b' - a / b‖ ≤ 4 * R / μ ^ 2 * e := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans ha'
  have hb2 : μ / 2 ≤ ‖b'‖ := by
    have := norm_le_norm_add_norm_sub' b b'
    rw [norm_sub_rev] at this; linarith
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hμ.trans_le hb)
  have hb0' : b' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb2)
  have e1 : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b' * b) := by field_simp; ring
  have h1 : ‖(a' - a) * b - a * (b' - b)‖ ≤ 2 * R * e := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul ha' hb1 (norm_nonneg _) h0
    have := mul_le_mul ha hb' (norm_nonneg _) ((norm_nonneg _).trans ha)
    nlinarith
  have h2 : μ / 2 * μ ≤ ‖b' * b‖ := by
    rw [norm_mul]; exact mul_le_mul hb2 hb hμ.le (norm_nonneg _)
  rw [e1, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  calc _ ≤ 2 * R * e := h1
    _ = 4 * R / μ ^ 2 * e * (μ / 2 * μ) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The error of one rounded step. -/
lemma ROp.err {p : Pair Ω} (h : ROp ρ μ P p) (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ μ / 2) (hP : ∀ a ∈ P, ∀ ω, ‖a.1 ω‖ ≤ R ∧ ‖a.2 ω - a.1 ω‖ ≤ e)
    (ω : Ω) : ‖p.2 ω - p.1 ω‖ ≤ ρ + 4 * R / μ ^ 2 * e := by
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hG : 4 ≤ 4 * R / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hG3 : 3 * R ≤ 4 * R / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have he1 : e ≤ 1 := by linarith
  have hsplit : ∀ y x u : ℂ, ‖y - x‖ ≤ ‖y - u‖ + ‖u - x‖ := fun y x u => by
    have := norm_add_le (y - u) (u - x); rwa [sub_add_sub_cancel] at this
  cases h with
  | const p q hy =>
    have := hy ω
    have : 0 ≤ 4 * R / μ ^ 2 * e := by positivity
    show ‖_ - _‖ ≤ _
    linarith
  | add ha hb hy =>
    show ‖_ - (_ + _)‖ ≤ _
    refine (hsplit _ _ _).trans (add_le_add (hy ω) ?_)
    have e1 : ∀ x y z w : ℂ, x + y - (z + w) = (x - z) + (y - w) := fun _ _ _ _ => by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    nlinarith [(hP _ ha ω).2, (hP _ hb ω).2]
  | sub ha hb hy =>
    show ‖_ - (_ - _)‖ ≤ _
    refine (hsplit _ _ _).trans (add_le_add (hy ω) ?_)
    have e1 : ∀ x y z w : ℂ, x - y - (z - w) = (x - z) - (y - w) := fun _ _ _ _ => by ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [(hP _ ha ω).2, (hP _ hb ω).2]
  | mul ha hb hy =>
    show ‖_ - _ * _‖ ≤ _
    refine (hsplit _ _ _).trans (add_le_add (hy ω) ?_)
    refine (err_mul (hP _ ha ω).1 (hP _ hb ω).1 (hP _ ha ω).2 (hP _ hb ω).2 he1).trans ?_
    nlinarith
  | div ha hb hb0 hy =>
    show ‖_ - _ / _‖ ≤ _
    exact (hsplit _ _ _).trans (add_le_add (hy ω) (err_div (hP _ ha ω).1 (hb0 ω) (hP _ hb ω).1
      (hP _ ha ω).2 (hP _ hb ω).2 hμ he))
  | conj ha hy =>
    show ‖_ - star _‖ ≤ _
    refine (hsplit _ _ _).trans (add_le_add (hy ω) ?_)
    rw [← star_sub, norm_star]
    nlinarith [(hP _ ha ω).2]

/-- **Error of a rounded run.** If the exact values have modulus at most `R ≥ 1`, the inputs are
    known up to `e ≥ ρ` and `e (5R/μ²)^k ≤ μ/2` for the length `k`, every computed value is within
    `e (5R/μ²)^k` of the exact one. -/
theorem RRuns.err (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) :
    ∀ {L : List (Pair Ω)} {P : Set (Pair Ω)} {e : ℝ}, RRuns ρ μ P L → ρ ≤ e →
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
    have ih := RRuns.err hR hμ hμ1 hρ h2 (by nlinarith) hP'
      (fun a ha => hL a (List.mem_cons_of_mem _ ha)) (by rw [mul_assoc]; exact hsmall)
    intro a ha ω
    rcases List.mem_cons.mp ha with rfl | ha
    · refine (hp ω).trans ?_
      calc e * G = e * G * 1 := by ring
        _ ≤ e * G * G ^ L.length := by gcongr
        _ = _ := by ring
    · exact (ih a ha ω).trans (le_of_eq (by ring))

end err

/-! ## Existence of rounded runs -/

lemma BOp.exists_rop {ρ : ℝ} (r : ℂ → ℂ) (hr : ∀ x, ‖r x - x‖ ≤ ρ) {P : Set (Pair Ω)}
    {z : Ω → ℂ} (h : BOp μ S z) (hc : ∀ a ∈ S, ∃ y, (a, y) ∈ P) :
    ∃ x : Ω → ℂ, ROp ρ μ P (z, fun ω => r (x ω)) := by
  cases h with
  | const p q => exact ⟨fun _ => p + q * Complex.I, .const p q fun _ => hr _⟩
  | @add a b ha hb =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω + b' ω, ROp.add (a := (a, a')) (b := (b, b')) ha' hb' fun _ => hr _⟩
  | @sub a b ha hb =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω - b' ω, ROp.sub (a := (a, a')) (b := (b, b')) ha' hb' fun _ => hr _⟩
  | @mul a b ha hb =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω * b' ω, ROp.mul (a := (a, a')) (b := (b, b')) ha' hb' fun _ => hr _⟩
  | @div a b ha hb h0 =>
    obtain ⟨a', ha'⟩ := hc _ ha; obtain ⟨b', hb'⟩ := hc _ hb
    exact ⟨fun ω => a' ω / b' ω, ROp.div (a := (a, a')) (b := (b, b')) ha' hb' h0 fun _ => hr _⟩
  | @conj a ha =>
    obtain ⟨a', ha'⟩ := hc _ ha
    exact ⟨fun ω => star (a' ω), ROp.conj (a := (a, a')) ha' fun _ => hr _⟩

/-- Every rounding rule `r` with error at most `ρ` gives a rounded run, from any rounded inputs. -/
theorem BRuns.exists_rruns {ρ : ℝ} (r : ℂ → ℂ) (hr : ∀ x, ‖r x - x‖ ≤ ρ) :
    ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)} {P : Set (Pair Ω)}, BRuns μ S l →
      (∀ a ∈ S, ∃ y, (a, y) ∈ P) → ∃ L : List (Pair Ω), L.map Prod.fst = l ∧ RRuns ρ μ P L ∧
        ∀ a ∈ L, ∃ x : Ω → ℂ, a.2 = fun ω => r (x ω)
  | [], _, _, _, _ => ⟨[], rfl, trivial, by simp⟩
  | z :: l, S, P, ⟨h1, h2⟩, hc => by
    obtain ⟨x, hx⟩ := h1.exists_rop r hr hc
    obtain ⟨L, e1, e2, e3⟩ := BRuns.exists_rruns r hr (P := insert (z, fun ω => r (x ω)) P) h2 (by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact ⟨_, Set.mem_insert _ _⟩
      · obtain ⟨y', hy'⟩ := hc a ha
        exact ⟨y', Set.mem_insert_of_mem _ hy'⟩)
    refine ⟨(z, fun ω => r (x ω)) :: L, by rw [List.map_cons, e1], ⟨hx, e2⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [⟨x, rfl⟩, e3 a ha]

/-- Rounding to the grid `2^{-b} (ℤ + iℤ)`. -/
noncomputable def grid (b : ℕ) (x : ℂ) : ℂ :=
  ⟨round (x.re * 2 ^ b) / 2 ^ b, round (x.im * 2 ^ b) / 2 ^ b⟩

lemma norm_grid_sub (b : ℕ) (x : ℂ) : ‖grid b x - x‖ ≤ (2 : ℝ)⁻¹ ^ b := by
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have h3 := abs_sub_round (x.re * 2 ^ b)
  have h4 := abs_sub_round (x.im * 2 ^ b)
  have e1 : (grid b x - x).re = -((x.re * 2 ^ b - round (x.re * 2 ^ b)) / 2 ^ b) := by
    simp only [grid, Complex.sub_re]; field_simp; ring
  have e2 : (grid b x - x).im = -((x.im * 2 ^ b - round (x.im * 2 ^ b)) / 2 ^ b) := by
    simp only [grid, Complex.sub_im]; field_simp; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [e1, e2, abs_neg, abs_neg, abs_div, abs_div, abs_of_pos h2, inv_pow, ← add_div,
    div_le_iff₀ h2, inv_mul_cancel₀ h2.ne']
  linarith

lemma grid_mem (b : ℕ) (x : ℂ) :
    ∃ p q : ℤ, (grid b x).re = p / 2 ^ b ∧ (grid b x).im = q / 2 ^ b := ⟨_, _, rfl, rfl⟩

/-! ## Bits -/

/-- Every run of `l` with rounding `ρ`, from inputs in `S` known up to `ρ`, computes every value of
    `l` up to `ε`. -/
def Stable (μ ρ ε : ℝ) (S : Set (Ω → ℂ)) (l : List (Ω → ℂ)) : Prop :=
  ∀ (P : Set (Pair Ω)) (L : List (Pair Ω)), (∀ a ∈ P, a.1 ∈ S ∧ ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ ρ) →
    L.map Prod.fst = l → RRuns ρ μ P L → ∀ a ∈ L, ∀ ω, ‖a.2 ω - a.1 ω‖ ≤ ε

/-- **Bit cost**: one program with at most `k` steps computes `T` from `S`. Its values have modulus
    at most `2^b`, its divisors modulus at least some `μ > 0`, and every run with rounding to
    `2^{-b}` from inputs rounded to `2^{-b}` computes each of its values up to `ε`. -/
def BitComputes (S T : Set (Ω → ℂ)) (k b : ℕ) (ε : ℝ) : Prop :=
  ∃ μ > 0, ∃ l : List (Ω → ℂ), l.length ≤ k ∧ BRuns μ S l ∧ T ⊆ S ∪ {z | z ∈ l} ∧
    (∀ z ∈ l, ∀ ω, ‖z ω‖ ≤ 2 ^ b) ∧ Stable μ ((2 : ℝ)⁻¹ ^ b) ε S l

/-- Bits after the point for `k` steps, values up to `R`, divisors from `μ`, and the error `ε`. -/
noncomputable def bits (k : ℕ) (R μ ε : ℝ) : ℕ :=
  ⌈2 * (k * Real.log (5 * R / μ ^ 2) + Real.log (2 / (μ * ε)))⌉₊

lemma bits_le (k : ℕ) {R μ ε : ℝ} (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : (bits k R μ ε : ℝ) ≤ 2 * (k * Real.log (5 * R / μ ^ 2) +
      Real.log (2 / (μ * ε))) + 1 := by
  have h1 : 0 ≤ Real.log (5 * R / μ ^ 2) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have h2 : 0 ≤ Real.log (2 / (μ * ε)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma bits_spec (k : ℕ) {R μ ε : ℝ} (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : (2 : ℝ)⁻¹ ^ bits k R μ ε * (5 * R / μ ^ 2) ^ k ≤ μ * ε / 2 ∧
      (k ≠ 0 → R ≤ 2 ^ bits k R μ ε) := by
  set G := 5 * R / μ ^ 2 with hG
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hG1 : 5 ≤ G := by rw [hG, le_div_iff₀ (by positivity)]; nlinarith
  have hl1 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2 / (μ * ε)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  set A := k * Real.log G + Real.log (2 / (μ * ε)) with hA
  have hb : 2 * A ≤ bits k R μ ε := Nat.le_ceil _
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ)); norm_num at this ⊢; linarith
  have h2b : Real.exp A ≤ 2 ^ bits k R μ ε := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.mpr ?_
    have hA0 : 0 ≤ A := by positivity
    nlinarith
  have heA : Real.exp A = G ^ k * (2 / (μ * ε)) := by
    rw [hA, Real.exp_add, Real.exp_log (by positivity), Real.exp_natCast_mul,
      Real.exp_log (by linarith)]
  have hGk : 0 < G ^ k := by positivity
  have h2 : 2 ≤ 2 / (μ * ε) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hpos : (0 : ℝ) < 2 ^ bits k R μ ε := by positivity
  refine ⟨?_, fun hk => ?_⟩
  · rw [inv_pow, inv_mul_le_iff₀ hpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2b (by positivity))
    rw [heA]
    field_simp
    exact le_rfl
  · refine le_trans ?_ (heA ▸ h2b)
    have : G ≤ G ^ k := le_self_pow₀ (by linarith) hk
    have : R ≤ G := by rw [hG, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith

/-- **Bounded cost gives bit cost.** If the inputs have modulus at most `R ≥ 1`, then
    `bits k R μ ε = O(k log(R/μ) + log(1/ε))` bits after the point suffice for the error `ε`. -/
theorem BComputes.bitComputes {ε : ℝ} (h : BComputes R μ S T k) (hS : ∀ a ∈ S, ∀ ω, ‖a ω‖ ≤ R)
    (hR : 1 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    BitComputes S T k (bits k R μ ε) ε := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := bits_spec k hR hμ hμ1 hε hε1
  set ρ := (2 : ℝ)⁻¹ ^ bits k R μ ε with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hG : 1 ≤ 5 * R / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨μ, hμ, l, h1, h2, h3, fun z hz ω => ?_, fun P L hP hL hrun => ?_⟩
  · have : k ≠ 0 := by
      have := List.length_pos_of_mem hz; omega
    exact (h4 z hz ω).trans (b2 this)
  · have hlen : L.length ≤ k := by rw [← List.length_map (f := Prod.fst), hL]; exact h1
    have hsm : ρ * (5 * R / μ ^ 2) ^ L.length ≤ μ * ε / 2 :=
      le_trans (by gcongr) b1
    have := RRuns.err hR hμ hμ1 hρ0 hrun le_rfl (fun a ha ω => ⟨hS a.1 (hP a ha).1 ω,
      (hP a ha).2 ω⟩) (fun a ha ω => h4 a.1 (hL ▸ List.mem_map_of_mem ha) ω)
      (hsm.trans (by nlinarith))
    intro a ha ω
    exact (this a ha ω).trans (hsm.trans (by nlinarith))


/-! ## Numbers -/

section numbers
variable {a b : Ω → ℂ}

lemma bcost_const (p q : ℚ) (h : ‖(p : ℂ) + q * Complex.I‖ ≤ R) :
    BComputes R μ S {fun _ => (p : ℂ) + q * Complex.I} 1 := .op (.const p q) fun _ => h

lemma bcost_gauss {z : ℂ} (h : z ∈ gauss) (hz : ‖z‖ ≤ R) : BComputes R μ S {fun _ => z} 1 := by
  obtain ⟨p, q, rfl⟩ := h
  exact bcost_const p q hz

lemma bcost_rat (p : ℚ) (h : ‖(p : ℂ)‖ ≤ R) : BComputes R μ S {fun _ => (p : ℂ)} 1 :=
  bcost_gauss ⟨p, 0, by simp⟩ h

lemma bcost_zero (h : 0 ≤ R) : BComputes R μ S {fun _ => (0 : ℂ)} 1 :=
  bcost_gauss gauss.zero_mem (by simpa using h)

lemma bcost_mul (ha : a ∈ S) (hb : b ∈ S) (h : ∀ ω, ‖a ω * b ω‖ ≤ R) :
    BComputes R μ S {fun ω => a ω * b ω} 1 := .op (.mul ha hb) h

lemma bcost_add (ha : a ∈ S) (hb : b ∈ S) (h : ∀ ω, ‖a ω + b ω‖ ≤ R) :
    BComputes R μ S {fun ω => a ω + b ω} 1 := .op (.add ha hb) h

lemma BComputes.mul (ha : BComputes R μ S {a} k) (hb : BComputes R μ S {b} k')
    (h : ∀ ω, ‖a ω * b ω‖ ≤ R) : BComputes R μ S {fun ω => a ω * b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl le_rfl).bind fun _ h3 h4 =>
    bcost_mul (h3 (sub_single.mp h2)) (sub_single.mp h4) h

lemma BComputes.star (ha : BComputes R μ S {a} k) (h : ∀ ω, ‖a ω‖ ≤ R) :
    BComputes R μ S {fun ω => star (a ω)} (k + 1) :=
  ha.bind fun _ _ h' => .op (.conj (sub_single.mp h')) fun ω => by rw [norm_star]; exact h ω

lemma BComputes.neg (ha : BComputes R μ S {a} k) (h1 : 1 ≤ R) (h : ∀ ω, ‖a ω‖ ≤ R) :
    BComputes R μ S {fun ω => -a ω} (k + 2) := by
  have := (bcost_gauss (S := S) (μ := μ) (gauss.neg_mem gauss.one_mem)
    (by simpa using h1)).mul ha fun ω => by simpa using h ω
  simp only [neg_mul, one_mul] at this
  exact this.le (by omega)

/-- A sum of computed terms. The sum of their moduli bounds all partial sums. -/
lemma bcost_sum {α : Type*} (s : Finset α) {f : α → Ω → ℂ}
    (h : ∀ a ∈ s, BComputes R μ S {f a} k) (hR : ∀ ω, ∑ a ∈ s, ‖f a ω‖ ≤ R) :
    BComputes R μ S {fun ω => ∑ a ∈ s, f a ω} (s.card * (k + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun ω => ∑ a ∈ (∅ : Finset α), f a ω) =
        fun _ => ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I := by funext; simp
    rw [e]
    exact (BComputes.op (.const 0 0) fun ω => by simpa using hR ω).le (by simp)
  | insert a s ha ih =>
    have hs : ∀ ω, ∑ b ∈ s, ‖f b ω‖ ≤ R := fun ω => by
      have := hR ω; rw [Finset.sum_insert ha] at this; linarith [norm_nonneg (f a ω)]
    have hR' := hR
    simp only [Finset.sum_insert ha] at hR' ⊢
    rw [Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self a s)).bind (k' := s.card * (k + 1) + 1 + 1)
      fun S' h1 h2 => ?_).le (by rw [Nat.succ_mul]; omega)
    exact ((ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) hs).mono h1 subset_rfl le_rfl
      le_rfl).bind fun S'' h3 h4 => bcost_add (h3 (sub_single.mp h2)) (sub_single.mp h4)
        fun ω => (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans (hR' ω))

end numbers

/-! ## Vectors and matrices -/

section vectors
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A scalar product. -/
lemma bcost_dot {v w : Ω → ι → ℂ} (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S)
    (hR : ∀ ω, ∑ i, ‖v ω i * w ω i‖ ≤ R) :
    BComputes R μ S {fun ω => v ω ⬝ᵥ w ω} (2 * Fintype.card ι + 1) :=
  (bcost_sum Finset.univ (fun i _ => bcost_mul (vEnt_sub.mp hv i) (vEnt_sub.mp hw i) fun ω =>
    (Finset.single_le_sum (fun j _ => norm_nonneg (v ω j * w ω j)) (Finset.mem_univ i)).trans
      (hR ω)) hR).le (by rw [Finset.card_univ]; omega)

/-- A matrix-vector product. -/
lemma bcost_mulVec {A : Ω → Matrix κ ι ℂ} {w : Ω → ι → ℂ} (hA : mEnt A ⊆ S) (hw : vEnt w ⊆ S)
    (hR : ∀ ω i, ∑ j, ‖A ω i j * w ω j‖ ≤ R) :
    BComputes R μ S (vEnt fun ω => A ω *ᵥ w ω) (Fintype.card κ * (2 * Fintype.card ι + 1)) :=
  .range fun i => bcost_dot (v := fun ω => A ω i) (vEnt_sub.mpr fun j => mEnt_sub.mp hA i j) hw
    fun ω => hR ω i

/-- A multiple of a vector. -/
lemma bcost_smul {c : Ω → ℂ} {w : Ω → ι → ℂ} (hc : c ∈ S) (hw : vEnt w ⊆ S)
    (hR : ∀ ω i, ‖c ω * w ω i‖ ≤ R) :
    BComputes R μ S (vEnt fun ω => c ω • w ω) (Fintype.card ι) :=
  (BComputes.range fun i => bcost_mul hc (vEnt_sub.mp hw i) fun ω => hR ω i).le (by omega)

/-- A sum of vectors. -/
lemma bcost_vadd {v w : Ω → ι → ℂ} (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S)
    (hR : ∀ ω i, ‖v ω i + w ω i‖ ≤ R) :
    BComputes R μ S (vEnt fun ω => v ω + w ω) (Fintype.card ι) :=
  (BComputes.range fun i => bcost_add (vEnt_sub.mp hv i) (vEnt_sub.mp hw i) fun ω => hR ω i).le
    (by omega)

/-- A linear combination of constant matrices with computed coefficients `|x_a| ≤ c` and entries
    of the constants `≤ q`. -/
lemma bcost_lincomb {α : Type*} [Fintype α] {x : α → Ω → ℂ} (hx : ∀ a, BComputes R μ S {x a} k)
    {Q : α → Matrix κ ι ℂ} (hQ : ∀ a, GMat (Q a)) {c q : ℝ} (hxc : ∀ a ω, ‖x a ω‖ ≤ c)
    (hQq : ∀ a i j, ‖Q a i j‖ ≤ q) (hq : q ≤ R) (hR : Fintype.card α * (c * q) ≤ R) :
    BComputes R μ S (mEnt fun ω => ∑ a, x a ω • Q a)
      (Fintype.card α * k + Fintype.card κ * Fintype.card ι * (3 * Fintype.card α + 1)) := by
  refine (BComputes.range hx).bind fun S' _ h => ?_
  have hb : ∀ a ω (p : κ × ι), ‖x a ω * Q a p.1 p.2‖ ≤ c * q := fun a ω p => by
    rw [norm_mul]
    exact mul_le_mul (hxc a ω) (hQq a p.1 p.2) (norm_nonneg _) ((norm_nonneg _).trans (hxc a ω))
  have hsum : ∀ ω (p : κ × ι), ∑ a, ‖x a ω * Q a p.1 p.2‖ ≤ R := fun ω p =>
    (Finset.sum_le_sum fun a _ => hb a ω p).trans (by simpa using hR)
  have : ∀ p : κ × ι, BComputes R μ S' {fun ω => (∑ a, x a ω • Q a) p.1 p.2}
      (3 * Fintype.card α + 1) := by
    intro p
    have h2 : ∀ a ∈ Finset.univ, BComputes R μ S' {fun ω => x a ω * Q a p.1 p.2} 2 := fun a _ =>
      ((BComputes.of_subset (sub_single.mpr (h ⟨a, rfl⟩)) 0).mul
        (bcost_gauss (hQ a p.1 p.2) (hQq a p.1 p.2 |>.trans hq)) fun ω =>
          (Finset.single_le_sum (f := fun a => ‖x a ω * Q a p.1 p.2‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ a)).trans (hsum ω p)).le (by omega)
    have h3 := bcost_sum Finset.univ h2 fun ω => hsum ω p
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact h3.le (by rw [Finset.card_univ]; omega)
  have h4 := BComputes.range this
  rwa [Fintype.card_prod] at h4

/-- A sum of matrices. -/
lemma bcost_madd {A B : Ω → Matrix κ ι ℂ} (hA : BComputes R μ S (mEnt A) k)
    (hB : BComputes R μ S (mEnt B) k') (hR : ∀ ω i j, ‖A ω i j + B ω i j‖ ≤ R) :
    BComputes R μ S (mEnt fun ω => A ω + B ω) (k + (k' + Fintype.card κ * Fintype.card ι)) := by
  refine hA.bind fun S₁ h1 h2 => (hB.mono h1 subset_rfl le_rfl le_rfl).bind fun S₂ h3 h4 => ?_
  have := BComputes.range (S := S₂) (R := R) (μ := μ) fun p : κ × ι =>
    bcost_add (h3 (mEnt_sub.mp h2 p.1 p.2)) (mEnt_sub.mp h4 p.1 p.2) fun ω => hR ω p.1 p.2
  rw [Fintype.card_prod, mul_one] at this
  exact this

/-- A linear image of a matrix with entries `≤ c`, if the map has constant coefficients `≤ q`. -/
lemma bcost_linear {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : Matrix m n ℂ →ₗ[ℂ] Matrix κ ι ℂ) (hφ : ∀ i j, GMat (φ (Matrix.single i j 1)))
    {A : Ω → Matrix m n ℂ} (hA : mEnt A ⊆ S) {c q : ℝ} (hAc : ∀ ω i j, ‖A ω i j‖ ≤ c)
    (hφq : ∀ p r i j, ‖φ (Matrix.single p r 1) i j‖ ≤ q) (hq : q ≤ R)
    (hR : Fintype.card m * Fintype.card n * (c * q) ≤ R) : BComputes R μ S (mEnt fun ω => φ (A ω))
      (Fintype.card κ * Fintype.card ι * (3 * (Fintype.card m * Fintype.card n) + 1)) := by
  have e : ∀ B : Matrix m n ℂ, φ B = ∑ p : m × n, B p.1 p.2 • φ (Matrix.single p.1 p.2 1) := by
    intro B
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have := bcost_lincomb (S := S) (R := R) (μ := μ) (k := 0)
    (x := fun (p : m × n) ω => A ω p.1 p.2) (Q := fun p => φ (Matrix.single p.1 p.2 1))
    (fun p => .of_subset (sub_single.mpr (mEnt_sub.mp hA p.1 p.2)) 0) (fun p => hφ p.1 p.2)
    (fun p ω => hAc ω p.1 p.2) (fun p i j => hφq p.1 p.2 i j) hq
    (by rw [Fintype.card_prod]; push_cast; exact hR)
  rw [Fintype.card_prod, mul_zero, zero_add] at this
  rw [funext fun ω => e (A ω)]
  exact this

end vectors

end ImpurityComplexity.Arith
