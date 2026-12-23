import ImpurityComplexity.ArithmeticCost

/-!
# Counting arithmetic operations with square roots

`ComputesRt S T k`: straight-line programs as in `Computes` with one more step, the square root `√x`
of a known number `x` that is real and nonnegative for every instance. Every program without square
roots is one (`Computes.toRt`), and programs compose as before (`ComputesRt.bind`,
`ComputesRt.union`, `ComputesRt.biUnion`, `ComputesRt.range`). Programs restrict to subfamilies of
instances (`Computes.comap`, `ComputesRt.comap`).
-/

namespace ImpurityComplexity.Arith

variable {Ω Ω' : Type*} {S S' T U : Set (Ω → ℂ)} {k k' : ℕ}

/-- One step: a step of `Op`, or the square root of a known number that is real and nonnegative for
    every instance. -/
inductive OpRt (S : Set (Ω → ℂ)) : (Ω → ℂ) → Prop
  | arith {z : Ω → ℂ} : Op S z → OpRt S z
  | sqrt {x : Ω → ℝ} : (fun ω => (x ω : ℂ)) ∈ S → (∀ ω, 0 ≤ x ω) →
      OpRt S fun ω => ((√(x ω) : ℝ) : ℂ)

/-- `l` is a program with inputs `S`: each entry is one step from `S` and the entries before it. -/
def RunsRt : Set (Ω → ℂ) → List (Ω → ℂ) → Prop
  | _, [] => True
  | S, z :: l => OpRt S z ∧ RunsRt (insert z S) l

/-- **Arithmetic cost with square roots**: a program with at most `k` steps computes all of `T`
    from `S`. -/
def ComputesRt (S T : Set (Ω → ℂ)) (k : ℕ) : Prop :=
  ∃ l : List (Ω → ℂ), l.length ≤ k ∧ RunsRt S l ∧ T ⊆ S ∪ {z | z ∈ l}

lemma OpRt.mono (h : S ⊆ S') {z : Ω → ℂ} (hz : OpRt S z) : OpRt S' z := by
  cases hz with
  | arith hz => exact .arith (hz.mono h)
  | sqrt hx h0 => exact .sqrt (h hx) h0

lemma Runs.toRt : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, Runs S l → RunsRt S l
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨.arith h1, h2.toRt⟩

lemma RunsRt.mono : ∀ {l : List (Ω → ℂ)} {S S' : Set (Ω → ℂ)}, S ⊆ S' → RunsRt S l → RunsRt S' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ => ⟨h1.mono h, h2.mono (Set.insert_subset_insert h)⟩

lemma RunsRt.append : ∀ {l l' : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, RunsRt S l →
    RunsRt (S ∪ {z | z ∈ l}) l' → RunsRt S (l ++ l')
  | [], _, _, _, h' => by simpa using h'
  | z :: l, l', S, ⟨h1, h2⟩, h' => ⟨h1, h2.append (h'.mono (by
      intro x hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢
      tauto))⟩

/-- A program without square roots is a program. -/
lemma Computes.toRt (h : Computes S T k) : ComputesRt S T k := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2.toRt, h3⟩

namespace ComputesRt

lemma mono (h : ComputesRt S T k) (hS : S ⊆ S') (hT : U ⊆ T) (hk : k ≤ k') :
    ComputesRt S' U k' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hk, h2.mono hS, hT.trans (h3.trans (Set.union_subset_union_left _ hS))⟩

lemma le (h : ComputesRt S T k) (hk : k ≤ k') : ComputesRt S T k' := h.mono subset_rfl subset_rfl hk

lemma of_subset (h : T ⊆ S) (k : ℕ) : ComputesRt S T k := (Computes.of_subset h k).toRt

lemma op {z : Ω → ℂ} (h : OpRt S z) : ComputesRt S {z} 1 :=
  ⟨[z], le_rfl, ⟨h, trivial⟩, by simp⟩

/-- Two programs in sequence. The second one uses the results of the first. -/
lemma bind (h : ComputesRt S T k) (h' : ∀ S', S ⊆ S' → T ⊆ S' → ComputesRt S' U k') :
    ComputesRt S U (k + k') := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h' (S ∪ {z | z ∈ l}) Set.subset_union_left h3
  refine ⟨l ++ l', by rw [List.length_append]; omega, h2.append h2', h3'.trans ?_⟩
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append] at hx ⊢
  tauto

/-- A program followed by one without square roots. -/
lemma bindA (h : ComputesRt S T k) (h' : ∀ S', S ⊆ S' → T ⊆ S' → Computes S' U k') :
    ComputesRt S U (k + k') := h.bind fun S' h1 h2 => (h' S' h1 h2).toRt

lemma union (h : ComputesRt S T k) (h' : ComputesRt S U k') : ComputesRt S (T ∪ U) (k + k') :=
  h.bind fun S' h1 h2 => by
    obtain ⟨l, h3, h4, h5⟩ := h'.mono h1 subset_rfl le_rfl
    exact ⟨l, h3, h4, Set.union_subset (h2.trans Set.subset_union_left) h5⟩

/-- The results of a program together with its inputs. -/
lemma keep (h : ComputesRt S T k) (hU : U ⊆ S) : ComputesRt S (U ∪ T) k := by
  have := (of_subset hU 0).union h
  rwa [zero_add] at this

lemma biUnion {α : Type*} (s : Finset α) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ s, ComputesRt S (T a) k) : ComputesRt S (⋃ a ∈ s, T a) (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp) _
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A finite family of programs. -/
lemma iUnion {α : Type*} [Fintype α] {T : α → Set (Ω → ℂ)} (h : ∀ a, ComputesRt S (T a) k) :
    ComputesRt S (⋃ a, T a) (Fintype.card α * k) := by
  have := biUnion (S := S) Finset.univ fun a _ => h a
  simpa using this

/-- A family of numbers. -/
lemma range {α : Type*} [Fintype α] {f : α → Ω → ℂ} (h : ∀ a, ComputesRt S {f a} k) :
    ComputesRt S (Set.range f) (Fintype.card α * k) := by
  refine (iUnion h).mono subset_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  exact Set.mem_iUnion.mpr ⟨a, rfl⟩

lemma list {α : Type*} (l : List α) {T : α → Set (Ω → ℂ)} (h : ∀ a ∈ l, ComputesRt S (T a) k) :
    ComputesRt S {z | ∃ a ∈ l, z ∈ T a} (l.length * k) := by
  induction l with
  | nil => exact of_subset (by simp) _
  | cons a l ih =>
    have := (h a List.mem_cons_self).union (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    refine this.mono subset_rfl ?_ (by rw [List.length_cons, Nat.succ_mul, add_comm])
    rintro z ⟨b, hb, hz⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl hz
    · exact .inr ⟨b, hb, hz⟩

/-- A loop: `T j` is known after `j` rounds. -/
lemma loop {T : ℕ → Set (Ω → ℂ)} (n : ℕ) (h0 : T 0 ⊆ S)
    (h : ∀ j < n, ∀ S', S ⊆ S' → T j ⊆ S' → ComputesRt S' (T (j + 1)) k) :
    ComputesRt S (T n) (n * k) := by
  induction n with
  | zero => exact of_subset h0 _
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun j hj => h j (by omega)).bind (h n (by omega))

end ComputesRt

/-- One square root. -/
lemma cost_sqrt {x : Ω → ℝ} (hx : (fun ω => (x ω : ℂ)) ∈ S) (h0 : ∀ ω, 0 ≤ x ω) :
    ComputesRt S {fun ω => ((√(x ω) : ℝ) : ℂ)} 1 := .op (.sqrt hx h0)

/-! ## Subfamilies of instances -/

/-- The numbers of `S` read along a map of instances. -/
def pull (f : Ω' → Ω) (S : Set (Ω → ℂ)) : Set (Ω' → ℂ) := (fun z ω => z (f ω)) '' S

lemma mem_pull (f : Ω' → Ω) {z : Ω → ℂ} (hz : z ∈ S) : (fun ω => z (f ω)) ∈ pull f S := ⟨z, hz, rfl⟩

lemma pull_mono (f : Ω' → Ω) (h : S ⊆ S') : pull f S ⊆ pull f S' := Set.image_mono h

lemma pull_insert (f : Ω' → Ω) (z : Ω → ℂ) (S : Set (Ω → ℂ)) :
    pull f (insert z S) = insert (fun ω => z (f ω)) (pull f S) := Set.image_insert_eq

lemma Op.comap (f : Ω' → Ω) {z : Ω → ℂ} (hz : Op S z) : Op (pull f S) fun ω => z (f ω) := by
  cases hz with
  | const p q => exact .const p q
  | add ha hb => exact .add (mem_pull f ha) (mem_pull f hb)
  | sub ha hb => exact .sub (mem_pull f ha) (mem_pull f hb)
  | mul ha hb => exact .mul (mem_pull f ha) (mem_pull f hb)
  | div ha hb h0 => exact .div (mem_pull f ha) (mem_pull f hb) fun ω => h0 (f ω)
  | conj ha => exact .conj (mem_pull f ha)

lemma OpRt.comap (f : Ω' → Ω) {z : Ω → ℂ} (hz : OpRt S z) :
    OpRt (pull f S) fun ω => z (f ω) := by
  cases hz with
  | arith hz => exact .arith (hz.comap f)
  | sqrt hx h0 => exact .sqrt (mem_pull f hx) fun ω => h0 (f ω)

lemma Runs.comap (f : Ω' → Ω) : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, Runs S l →
    Runs (pull f S) (l.map fun z ω => z (f ω))
  | [], _, _ => trivial
  | z :: l, S, ⟨h1, h2⟩ => ⟨h1.comap f, by rw [← pull_insert]; exact h2.comap f⟩

lemma RunsRt.comap (f : Ω' → Ω) : ∀ {l : List (Ω → ℂ)} {S : Set (Ω → ℂ)}, RunsRt S l →
    RunsRt (pull f S) (l.map fun z ω => z (f ω))
  | [], _, _ => trivial
  | z :: l, S, ⟨h1, h2⟩ => ⟨h1.comap f, by rw [← pull_insert]; exact h2.comap f⟩

lemma pull_sub_of_sub (f : Ω' → Ω) {l : List (Ω → ℂ)} (h : T ⊆ S ∪ {z | z ∈ l}) :
    pull f T ⊆ pull f S ∪ {z | z ∈ l.map fun z ω => z (f ω)} := by
  rintro _ ⟨z, hz, rfl⟩
  rcases h hz with hz | hz
  · exact .inl (mem_pull f hz)
  · exact .inr (List.mem_map.mpr ⟨z, hz, rfl⟩)

/-- **Subfamilies.** A program for a family of instances is a program for the instances `f ω`. -/
lemma Computes.comap (f : Ω' → Ω) (h : Computes S T k) : Computes (pull f S) (pull f T) k := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨_, by rwa [List.length_map], h2.comap f, pull_sub_of_sub f h3⟩

/-- **Subfamilies**, with square roots. -/
lemma ComputesRt.comap (f : Ω' → Ω) (h : ComputesRt S T k) :
    ComputesRt (pull f S) (pull f T) k := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨_, by rwa [List.length_map], h2.comap f, pull_sub_of_sub f h3⟩

end ImpurityComplexity.Arith
