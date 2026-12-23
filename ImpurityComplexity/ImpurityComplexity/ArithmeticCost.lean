import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-!
# Counting arithmetic operations

The model is a straight-line program over `ℂ` with exact arithmetic. It is written before the inputs
are known: a number of the program is a function on the set `Ω` of all problem instances, and each step
applies the same operation for every instance. (For a single instance the question would be empty, since
an approximation of the answer is itself a constant.) `Computes S T k`: from the numbers `S` a program
with at most `k` steps obtains all numbers `T`.

`cost_evoT`: the product of `J` stages `X (∑_{r<R} (tG/n)^r / r!)^n` is applied to a vector of dimension
`N` in `2 J (n (R + 2) + 1) (N + 1)²` steps.
-/

namespace ImpurityComplexity.Arith

open Matrix

variable {Ω : Type*} {S S' T U : Set (Ω → ℂ)} {k k' : ℕ}

/-- One step: a constant of `ℚ + iℚ`, or a sum, difference, product, quotient or complex conjugate of
    known numbers. A divisor must not vanish for any instance. -/
inductive Op (S : Set (Ω → ℂ)) : (Ω → ℂ) → Prop
  | const (p q : ℚ) : Op S fun _ => p + q * Complex.I
  | add {a b : Ω → ℂ} : a ∈ S → b ∈ S → Op S fun ω => a ω + b ω
  | sub {a b : Ω → ℂ} : a ∈ S → b ∈ S → Op S fun ω => a ω - b ω
  | mul {a b : Ω → ℂ} : a ∈ S → b ∈ S → Op S fun ω => a ω * b ω
  | div {a b : Ω → ℂ} : a ∈ S → b ∈ S → (∀ ω, b ω ≠ 0) → Op S fun ω => a ω / b ω
  | conj {a : Ω → ℂ} : a ∈ S → Op S fun ω => star (a ω)

/-- `l` is a program with inputs `S`: each entry is one step from `S` and the entries before it. -/
def Runs : Set (Ω → ℂ) → List (Ω → ℂ) → Prop
  | _, [] => True
  | S, z :: l => Op S z ∧ Runs (insert z S) l

/-- **Arithmetic cost**: a program with at most `k` steps computes all of `T` from `S`. -/
def Computes (S T : Set (Ω → ℂ)) (k : ℕ) : Prop :=
  ∃ l : List (Ω → ℂ), l.length ≤ k ∧ Runs S l ∧ T ⊆ S ∪ {z | z ∈ l}

lemma Op.mono (h : S ⊆ S') {z : Ω → ℂ} (hz : Op S z) : Op S' z := by
  cases hz with
  | const p q => exact .const p q
  | add ha hb => exact .add (h ha) (h hb)
  | sub ha hb => exact .sub (h ha) (h hb)
  | mul ha hb => exact .mul (h ha) (h hb)
  | div ha hb h0 => exact .div (h ha) (h hb) h0
  | conj ha => exact .conj (h ha)

lemma Runs.mono : ∀ {l : List (Ω → ℂ)} {S S' : Set (Ω → ℂ)}, S ⊆ S' → Runs S l → Runs S' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨h1.mono h, h2.mono (Set.insert_subset_insert h)⟩

lemma Runs.append : ∀ {l l' : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, Runs S l → Runs (S ∪ {z | z ∈ l}) l' →
    Runs S (l ++ l')
  | [], _, _, _, h' => by simpa using h'
  | z :: l, l', S, ⟨h1, h2⟩, h' => ⟨h1, h2.append (h'.mono (by
      intro x hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))⟩

namespace Computes

lemma mono (h : Computes S T k) (hS : S ⊆ S') (hT : U ⊆ T) (hk : k ≤ k') : Computes S' U k' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hk, h2.mono hS, hT.trans (h3.trans (Set.union_subset_union_left _ hS))⟩

lemma le (h : Computes S T k) (hk : k ≤ k') : Computes S T k' := h.mono subset_rfl subset_rfl hk

lemma of_subset (h : T ⊆ S) (k : ℕ) : Computes S T k :=
  ⟨[], Nat.zero_le _, trivial, h.trans Set.subset_union_left⟩

lemma op {z : Ω → ℂ} (h : Op S z) : Computes S {z} 1 :=
  ⟨[z], le_rfl, ⟨h, trivial⟩, by simp⟩

/-- Two programs in sequence. The second one uses the results of the first. -/
lemma bind (h : Computes S T k) (h' : ∀ S', S ⊆ S' → T ⊆ S' → Computes S' U k') :
    Computes S U (k + k') := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h' (S ∪ {z | z ∈ l}) Set.subset_union_left h3
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append h2', h3'.trans ?_⟩
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hx ⊢
  tauto

lemma union (h : Computes S T k) (h' : Computes S U k') : Computes S (T ∪ U) (k + k') := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append (h2'.mono Set.subset_union_left), ?_⟩
  intro x hx
  have := @h3 x; have := @h3' x
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at *
  tauto

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)} (h : ∀ a ∈ s, Computes S (T a) k) :
    Computes S (⋃ a ∈ s, T a) (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp) _
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma list {α : Type*} (l : List α) {T : α → Set (Ω → ℂ)} (h : ∀ a ∈ l, Computes S (T a) k) :
    Computes S {z | ∃ a ∈ l, z ∈ T a} (l.length * k) := by
  induction l with
  | nil => exact of_subset (by simp) _
  | cons a l ih =>
    have := (h a List.mem_cons_self).union (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    refine this.mono subset_rfl ?_ (by rw [List.length_cons, Nat.succ_mul, add_comm])
    rintro z ⟨b, hb, hz⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl hz
    · exact .inr ⟨b, hb, hz⟩

/-- A family of numbers. -/
lemma range {α : Type*} [Fintype α] {f : α → Ω → ℂ} (h : ∀ a, Computes S {f a} k) :
    Computes S (Set.range f) (Fintype.card α * k) := by
  refine (biUnion Finset.univ fun a _ => h a).mono subset_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  simp

/-- A loop: `T j` is known after `j` rounds. -/
lemma loop {T : ℕ → Set (Ω → ℂ)} (n : ℕ) (h0 : T 0 ⊆ S)
    (h : ∀ j < n, ∀ S', S ⊆ S' → T j ⊆ S' → Computes S' (T (j + 1)) k) : Computes S (T n) (n * k) := by
  induction n with
  | zero => exact of_subset h0 _
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun j hj => h j (by omega)).bind (h n (by omega))

end Computes

/-! ## Numbers -/

variable {a b : Ω → ℂ}

lemma cost_const (p q : ℚ) : Computes S {fun _ => (p : ℂ) + q * Complex.I} 1 := .op (.const p q)
lemma cost_rat (p : ℚ) : Computes S {fun _ => (p : ℂ)} 1 := by simpa using cost_const (S := S) p 0
lemma cost_zero : Computes S {fun _ => (0 : ℂ)} 1 := by simpa using cost_rat (S := S) 0
lemma cost_mul (ha : a ∈ S) (hb : b ∈ S) : Computes S {fun ω => a ω * b ω} 1 := .op (.mul ha hb)
lemma cost_add (ha : a ∈ S) (hb : b ∈ S) : Computes S {fun ω => a ω + b ω} 1 := .op (.add ha hb)

lemma sub_single {z : Ω → ℂ} : ({z} : Set (Ω → ℂ)) ⊆ S ↔ z ∈ S := Set.singleton_subset_iff

/-- A sum of computed terms. -/
lemma cost_sum {α : Type*} (s : Finset α) {f : α → Ω → ℂ} (h : ∀ a ∈ s, Computes S {f a} k) :
    Computes S {fun ω => ∑ a ∈ s, f a ω} (s.card * (k + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cost_zero (S := S)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self a s)).bind (k' := s.card * (k + 1) + 1 + 1)
      fun S' h1 h2 => ?_).le (by rw [Nat.succ_mul]; omega)
    exact ((ih fun b hb => h b (Finset.mem_insert_of_mem hb)).mono h1 subset_rfl le_rfl).bind
      fun S'' h3 h4 => cost_add (h3 (sub_single.mp h2)) (sub_single.mp h4)

/-! ## Vectors and matrices -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The entries of a vector. -/
def vEnt (v : Ω → ι → ℂ) : Set (Ω → ℂ) := Set.range fun i ω => v ω i
/-- The entries of a matrix. -/
def mEnt (A : Ω → Matrix ι κ ℂ) : Set (Ω → ℂ) := Set.range fun (p : ι × κ) ω => A ω p.1 p.2

omit [Fintype ι] in
lemma vEnt_sub {v : Ω → ι → ℂ} : vEnt v ⊆ S ↔ ∀ i, (fun ω => v ω i) ∈ S := Set.range_subset_iff
omit [Fintype ι] [Fintype κ] in
lemma mEnt_sub {A : Ω → Matrix ι κ ℂ} : mEnt A ⊆ S ↔ ∀ i j, (fun ω => A ω i j) ∈ S := by
  rw [mEnt, Set.range_subset_iff, Prod.forall]

/-- A scalar product. -/
lemma cost_dot {v w : Ω → ι → ℂ} (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S) :
    Computes S {fun ω => v ω ⬝ᵥ w ω} (2 * Fintype.card ι + 1) :=
  (cost_sum Finset.univ fun i _ => cost_mul (vEnt_sub.mp hv i) (vEnt_sub.mp hw i)).le
    (by rw [Finset.card_univ]; omega)

/-- A matrix-vector product. -/
lemma cost_mulVec {A : Ω → Matrix κ ι ℂ} {w : Ω → ι → ℂ} (hA : mEnt A ⊆ S) (hw : vEnt w ⊆ S) :
    Computes S (vEnt fun ω => A ω *ᵥ w ω) (Fintype.card κ * (2 * Fintype.card ι + 1)) :=
  .range fun i => cost_dot (v := fun ω => A ω i) (vEnt_sub.mpr fun j => mEnt_sub.mp hA i j) hw

/-- A multiple of a vector. -/
lemma cost_smul {c : Ω → ℂ} {w : Ω → ι → ℂ} (hc : c ∈ S) (hw : vEnt w ⊆ S) :
    Computes S (vEnt fun ω => c ω • w ω) (Fintype.card ι) :=
  (Computes.range fun i => cost_mul hc (vEnt_sub.mp hw i)).le (by omega)

/-- A sum of vectors. -/
lemma cost_vadd {v w : Ω → ι → ℂ} (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S) :
    Computes S (vEnt fun ω => v ω + w ω) (Fintype.card ι) :=
  (Computes.range fun i => cost_add (vEnt_sub.mp hv i) (vEnt_sub.mp hw i)).le (by omega)

/-! ## Matrices with constant coefficients -/

/-- The constants `ℚ + iℚ`. -/
def gauss : Subring ℂ where
  carrier := {z | ∃ p q : ℚ, z = p + q * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by rintro _ ⟨p, q, rfl⟩; exact ⟨-p, -q, by push_cast; ring⟩
  add_mem' := by rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    refine ⟨p * p' - q * q', p * q' + q * p', ?_⟩
    push_cast
    linear_combination (q * q' : ℂ) * Complex.I_mul_I

lemma I_mem_gauss : Complex.I ∈ gauss := ⟨0, 1, by simp⟩

lemma star_mem_gauss {z : ℂ} (h : z ∈ gauss) : star z ∈ gauss := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p, -q, by simp⟩

/-- A matrix with entries in `ℚ + iℚ`. -/
def GMat {m n : Type*} (M : Matrix m n ℂ) : Prop := ∀ i j, M i j ∈ gauss

lemma cost_gauss {z : ℂ} (h : z ∈ gauss) : Computes S {fun _ => z} 1 := by
  obtain ⟨p, q, rfl⟩ := h
  exact cost_const p q

lemma Computes.mul (ha : Computes S {a} k) (hb : Computes S {b} k') :
    Computes S {fun ω => a ω * b ω} (k + (k' + 1)) :=
  ha.bind fun _ h1 h2 => (hb.mono h1 subset_rfl le_rfl).bind fun _ h3 h4 =>
    cost_mul (h3 (sub_single.mp h2)) (sub_single.mp h4)

lemma Computes.star (ha : Computes S {a} k) : Computes S {fun ω => star (a ω)} (k + 1) :=
  ha.bind fun _ _ h => .op (.conj (sub_single.mp h))

lemma Computes.neg (ha : Computes S {a} k) : Computes S {fun ω => -a ω} (k + 2) := by
  have := (cost_gauss (S := S) (gauss.neg_mem gauss.one_mem)).mul ha
  simp only [neg_mul, one_mul] at this
  exact this.le (by omega)

/-- A linear combination of constant matrices with computed coefficients. -/
lemma cost_lincomb {α : Type*} [Fintype α] {x : α → Ω → ℂ} (hx : ∀ a, Computes S {x a} k)
    {R : α → Matrix κ ι ℂ} (hR : ∀ a, GMat (R a)) :
    Computes S (mEnt fun ω => ∑ a, x a ω • R a)
      (Fintype.card α * k + Fintype.card κ * Fintype.card ι * (3 * Fintype.card α + 1)) := by
  refine (Computes.range hx).bind fun S' _ h => ?_
  have : ∀ p : κ × ι, Computes S' {fun ω => (∑ a, x a ω • R a) p.1 p.2} (3 * Fintype.card α + 1) := by
    intro p
    have h2 : ∀ a ∈ Finset.univ, Computes S' {fun ω => x a ω * R a p.1 p.2} 2 := fun a _ =>
      ((Computes.of_subset (sub_single.mpr (h ⟨a, rfl⟩)) 0).mul (cost_gauss (hR a p.1 p.2))).le
        (by omega)
    have h3 := cost_sum Finset.univ h2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact h3.le (by rw [Finset.card_univ]; omega)
  have h4 := Computes.range this
  rwa [Fintype.card_prod] at h4

/-- A sum of matrices. -/
lemma cost_madd {A B : Ω → Matrix κ ι ℂ} (hA : Computes S (mEnt A) k) (hB : Computes S (mEnt B) k') :
    Computes S (mEnt fun ω => A ω + B ω) (k + (k' + Fintype.card κ * Fintype.card ι)) := by
  refine hA.bind fun S₁ h1 h2 => (hB.mono h1 subset_rfl le_rfl).bind fun S₂ h3 h4 => ?_
  have := Computes.range (S := S₂) fun p : κ × ι => cost_add (h3 (mEnt_sub.mp h2 p.1 p.2))
    (mEnt_sub.mp h4 p.1 p.2)
  rw [Fintype.card_prod, mul_one] at this
  exact this

/-- A linear image of a matrix, if the map has constant coefficients. -/
lemma cost_linear {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : Matrix m n ℂ →ₗ[ℂ] Matrix κ ι ℂ) (hφ : ∀ i j, GMat (φ (Matrix.single i j 1)))
    {A : Ω → Matrix m n ℂ} (hA : mEnt A ⊆ S) : Computes S (mEnt fun ω => φ (A ω))
      (Fintype.card κ * Fintype.card ι * (3 * (Fintype.card m * Fintype.card n) + 1)) := by
  have e : ∀ B : Matrix m n ℂ, φ B = ∑ p : m × n, B p.1 p.2 • φ (Matrix.single p.1 p.2 1) := by
    intro B
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have := cost_lincomb (S := S) (k := 0) (x := fun (p : m × n) ω => A ω p.1 p.2)
    (R := fun p => φ (Matrix.single p.1 p.2 1))
    (fun p => .of_subset (sub_single.mpr (mEnt_sub.mp hA p.1 p.2)) 0) fun p => hφ p.1 p.2
  rw [Fintype.card_prod, mul_zero, zero_add] at this
  rw [funext fun ω => e (A ω)]
  exact this

/-! ## Evolution by Taylor polynomials -/

section taylor
variable [DecidableEq ι]

/-- The Taylor polynomial `∑_{r<R} x^r / r!` of the exponential. -/
noncomputable def tay {A : Type*} [Ring A] [Algebra ℂ A] (R : ℕ) (x : A) : A :=
  ∑ r ∈ Finset.range R, ((r.factorial : ℂ))⁻¹ • x ^ r

/-- A Taylor polynomial of `t G / n` applied to a vector, by `R` matrix-vector products. -/
lemma cost_tay {t : Ω → ℂ} {G : Ω → Matrix ι ι ℂ} {w : Ω → ι → ℂ} (ht : t ∈ S) (hG : mEnt G ⊆ S)
    (hw : vEnt w ⊆ S) (n R : ℕ) : Computes S (vEnt fun ω => tay R ((t ω / n) • G ω) *ᵥ w ω)
      ((R + 2) * (2 * (Fintype.card ι + 1) ^ 2)) := by
  set N := Fintype.card ι
  set c : Ω → ℂ := fun ω => t ω * ((1 / n : ℚ) : ℂ) with hc
  set u : ℕ → Ω → ι → ℂ := fun r ω => ((r.factorial : ℂ))⁻¹ • ((t ω / n) • G ω) ^ r *ᵥ w ω with hu
  have hstep : ∀ r ω, u (r + 1) ω = (c ω * ((1 / (r + 1) : ℚ) : ℂ)) • G ω *ᵥ u r ω := by
    intro r ω
    simp only [hu, hc]
    rw [pow_succ', ← mulVec_mulVec, smul_mulVec, mulVec_smul, smul_smul, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    rw [mul_inv]; ring
  let V : ℕ → Set (Ω → ℂ) := fun r =>
    {c} ∪ (vEnt (u r) ∪ vEnt fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω)
  have h1 : Computes S (V 0) 3 := by
    refine ((cost_rat (1 / n : ℚ)).bind (k' := 1) fun S' h1 h2 => ?_).union
      ((Computes.of_subset ?_ 0).union (cost_zero.mono subset_rfl ?_ le_rfl))
    · exact cost_mul (h1 ht) (sub_single.mp h2)
    · refine (le_of_eq ?_).trans hw
      simp only [hu]; simp
    · rintro _ ⟨i, rfl⟩
      simp [tay]
  have h2 : ∀ r, ∀ S', S ⊆ S' → V r ⊆ S' → Computes S' (V (r + 1)) (2 * (N + 1) ^ 2) := by
    intro r S' hS hV
    have hc' : c ∈ S' := hV (.inl rfl)
    have hu' : vEnt (u r) ⊆ S' := fun x hx => hV (.inr (.inl hx))
    have hp' : vEnt (fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω) ⊆ S' := fun x hx => hV (.inr (.inr hx))
    refine Computes.le ((cost_vadd hp' hu').bind (k' := 1 + (1 + (N * (2 * N + 1) + N)))
      fun S₁ s1 g1 => (cost_rat (1 / (r + 1) : ℚ)).bind fun S₂ s2 g2 =>
      (cost_mul (s2 (s1 hc')) (sub_single.mp g2)).bind fun S₃ s3 g3 =>
      (cost_mulVec ((hG.trans hS).trans (s1.trans (s2.trans s3)))
        (hu'.trans (s1.trans (s2.trans s3)))).bind fun S₄ s4 g4 =>
      (cost_smul (s4 (sub_single.mp g3)) g4).union (.of_subset (T := {c} ∪ vEnt fun ω =>
        tay (r + 1) ((t ω / n) • G ω) *ᵥ w ω) ?_ 0) |>.mono subset_rfl ?_ le_rfl) ?_
    · refine Set.union_subset (sub_single.mpr (s4 (s3 (s2 (s1 hc'))))) ?_
      refine (le_of_eq ?_).trans (g1.trans (s2.trans (s3.trans s4)))
      congr 1; funext ω
      rw [tay, Finset.sum_range_succ, add_mulVec, smul_mulVec]; rfl
    · have e : vEnt (u (r + 1)) = vEnt fun ω => (c ω * ((1 / (r + 1) : ℚ) : ℂ)) • G ω *ᵥ u r ω := by
        congr 1; funext ω; exact hstep r ω
      simp only [V, e]
      intro x hx
      simp only [Set.mem_union] at hx ⊢
      tauto
    · nlinarith
  have h3 : Computes S (V R) (3 + R * (2 * (N + 1) ^ 2)) := h1.bind fun S' s1 g1 =>
    Computes.loop (T := V) R g1 fun j _ S'' s2 g2 => h2 j S'' (s1.trans s2) g2
  have h4 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ N.succ_pos
  exact h3.mono subset_rfl (fun x hx => Or.inr (Or.inr hx)) (by rw [add_mul]; omega)

/-- A stage of the evolution: time `t`, generator `G`, then the operator `X`. -/
structure Stage (Ω ι : Type*) where
  t : Ω → ℝ
  G : Ω → Matrix ι ι ℂ
  X : Ω → Matrix ι ι ℂ

/-- The input numbers of a stage. -/
def Stage.ent (s : Stage Ω ι) : Set (Ω → ℂ) := {fun ω => (s.t ω : ℂ)} ∪ (mEnt s.G ∪ mEnt s.X)

/-- The product of the stages, latest first, with `n` Taylor steps of order `R` for each stage. -/
noncomputable def evoT (n R : ℕ) (l : List (Stage Ω ι)) (ω : Ω) : Matrix ι ι ℂ :=
  l.foldr (fun s Y => s.X ω * tay R (((s.t ω : ℂ) / n) • s.G ω) ^ n * Y) 1

/-- **Cost of the evolution.** -/
theorem cost_evoT (n R : ℕ) {w : Ω → ι → ℂ} (hw : vEnt w ⊆ S) (l : List (Stage Ω ι))
    (hl : ∀ s ∈ l, s.ent ⊆ S) : Computes S (vEnt fun ω => evoT n R l ω *ᵥ w ω)
      (l.length * ((n * (R + 2) + 1) * (2 * (Fintype.card ι + 1) ^ 2))) := by
  set N := Fintype.card ι
  induction l with
  | nil =>
    refine .of_subset ((le_of_eq ?_).trans hw) _
    simp [evoT]
  | cons s l ih =>
    have hs := hl s List.mem_cons_self
    have h1 : (fun ω => (s.t ω : ℂ)) ∈ S := hs (.inl rfl)
    have h2 : mEnt s.G ⊆ S := fun x hx => hs (.inr (.inl hx))
    have h3 : mEnt s.X ⊆ S := fun x hx => hs (.inr (.inr hx))
    let V : ℕ → Set (Ω → ℂ) := fun j => vEnt fun ω =>
      (tay R (((s.t ω : ℂ) / n) • s.G ω) ^ j * evoT n R l ω) *ᵥ w ω
    refine Computes.le ((ih fun s' h => hl s' (List.mem_cons_of_mem _ h)).bind
      (k' := n * ((R + 2) * (2 * (N + 1) ^ 2)) + N * (2 * N + 1)) fun S₁ s1 g1 =>
      (Computes.loop (T := V) n ((le_of_eq ?_).trans g1) fun j _ S₂ s2 g2 => ?_).bind
      fun S₃ s3 g3 => (cost_mulVec (h3.trans (s1.trans s3)) g3).mono subset_rfl
        (le_of_eq ?_) le_rfl) ?_
    · simp [V]
    · refine (cost_tay (s2 (s1 h1)) (h2.trans (s1.trans s2)) g2 n R).mono subset_rfl
        (le_of_eq ?_) le_rfl
      simp only [V, mulVec_mulVec, pow_succ', Matrix.mul_assoc]
    · simp only [mulVec_mulVec, ← Matrix.mul_assoc]; rfl
    · rw [List.length_cons, Nat.succ_mul]
      have : N * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 := by nlinarith
      nlinarith

end taylor

end ImpurityComplexity.Arith
