import ImpurityComplexity.JiangCostFull
import ImpurityComplexity.JiangStatics

/-!
# Cost of one CT-QMC run

`RunArr` holds the arrays of a CT-QMC run for a family of instances: a bright Hamiltonian, a dark
one-particle matrix, insertions `X_b ⊗ a♯(v_b)`, weights and an observable `∑_s O₁ s ⊗ (dark word)`.
The configurations have a fixed shape (order and indices) and varying jump times. `cost_dark_list`
and `cost_bright_list` compute the two factors of a configuration value; the dark words of the
observable enter the insertion list at time `β`. `cost_run`: one program computes the estimate
`muHat` to accuracy `ε` at every point where `d/2 < Ȳ`, from the arrays, `β` and the jump times,
in at most `runCost` steps, which is polynomial in all sizes, norms and logarithms.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC Arith
open scoped Matrix.Norms.L2Operator Kronecker

/-! ## The arrays of a run -/

/-- The dark operator with the vector `v`: a creator if `b` is true, an annihilator otherwise. -/
noncomputable def dkMat {L : ℕ} (b : Bool) (v : Fin L → ℂ) :
    Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ :=
  if b then (Free.Op.cr v).mat else (Free.Op.an v).mat

/-- **The arrays of a CT-QMC run** for a family `Ω` of instances. `n` is the bright basis, `L` the
    number of dark modes, `R` the number of product terms of the perturbation, `ν` the index type of
    the terms of the observable. `kind b` says whether the dark factor of the insertion `b` is a
    creator, `wd s` lists the dark operators of the observable term `s`. -/
structure RunArr (Ω n ν : Type*) (L R : ℕ) where
  /-- inverse temperature -/
  β : Ω → ℝ
  /-- bright Hamiltonian -/
  Hb : Ω → Matrix n n ℂ
  /-- one-particle matrix of the dark Hamiltonian -/
  h : Ω → Matrix (Fin L) (Fin L) ℂ
  /-- constant of the dark Hamiltonian; it is not an input of the program -/
  shift : Ω → ℝ
  /-- bright factors of the insertions -/
  X : Fin R → Ω → Matrix n n ℂ
  /-- kinds of the dark factors of the insertions -/
  kind : Fin R → Bool
  /-- vectors of the dark factors of the insertions -/
  v : Fin R → Ω → Fin L → ℂ
  /-- weights of the insertions; they are not inputs of the program -/
  w : Ω → Fin R → ℝ
  /-- bright factors of the observable -/
  O₁ : ν → Ω → Matrix n n ℂ
  /-- dark words of the observable -/
  wd : ν → List (Bool × (Ω → Fin L → ℂ))

/-- The `j`-th jump time of a configuration (`0` beyond its order). -/
noncomputable def cfgTime {R : ℕ} (c : Cfg R) (j : ℕ) : ℝ :=
  if hj : j < c.1 then c.2.2 ⟨j, hj⟩ else 0

namespace RunArr

variable {Ω n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] {L R : ℕ} (D : RunArr Ω n ν L R)

/-- The reference Hamiltonian `H_b ⊗ 1 + 1 ⊗ (Q(h) + shift)`. -/
noncomputable def A (y : Ω) : Matrix (n × Finset (Fin L)) (n × Finset (Fin L)) ℂ :=
  D.Hb y ⊗ₖ 1 + 1 ⊗ₖ (quad (D.h y) + (D.shift y : ℂ) • 1)

/-- The insertions `X_b ⊗ a♯(v_b)`. -/
noncomputable def U (y : Ω) (b : Fin R) : Matrix (n × Finset (Fin L)) (n × Finset (Fin L)) ℂ :=
  D.X b y ⊗ₖ dkMat (D.kind b) (D.v b y)

/-- The observable `∑_s O₁ s ⊗ (word s)`. -/
noncomputable def O (y : Ω) : Matrix (n × Finset (Fin L)) (n × Finset (Fin L)) ℂ :=
  ∑ s, D.O₁ s y ⊗ₖ ((D.wd s).map fun x => dkMat x.1 (x.2 y)).prod

/-- **The inputs of the program**: `β`, the entries of `H_b`, `h`, `X_b`, `v_b`, `O₁ s` and of the
    vectors of the dark words, and the jump times of the first `M` configurations, where the
    configuration `i` has the indices `sh i`. -/
def inp (c : ℕ → Ω → Cfg R) (M : ℕ) (sh : ℕ → List (Fin R)) : Set (Ω → ℂ) :=
  {z | z = (fun y => (D.β y : ℂ)) ∨ z ∈ mEnt D.Hb ∨ z ∈ mEnt D.h ∨ (∃ b, z ∈ mEnt (D.X b)) ∨
    (∃ b, z ∈ vEnt (D.v b)) ∨ (∃ s, z ∈ mEnt (D.O₁ s)) ∨ (∃ s, ∃ x ∈ D.wd s, z ∈ vEnt x.2) ∨
    ∃ i < M, ∃ j < (sh i).length, z = fun y => (cfgTime (c i y) j : ℂ)}

end RunArr

/-- **Operation count of one run**: `d` bright states, `L` dark modes, orders at most `K`, dark
    words of length at most `q`, `Q` terms in the observable, `M` samples, `a = B ‖H_b‖`,
    `b = B ‖h‖` and `ℓ` the logarithm of the inverse accuracy. -/
noncomputable def runCost (d L K q Q M : ℕ) (a b ℓ : ℝ) : ℝ :=
  M * (Q + 1) * (200 * (d + 1) ^ 3 * (K + 1) ^ 2 * (a + ℓ + 1) +
    1000 * (L + K + q + 1) ^ 6 * (b + ℓ + 1))

/-! ## The dark factor -/

section Dark

variable {L : ℕ}

lemma norm_dkMat_le (b : Bool) {v : Fin L → ℂ} (hv : ∑ k, ‖v k‖ ^ 2 ≤ 1) : ‖dkMat b v‖ ≤ 1 := by
  have key : ∀ u : Fin L → ℂ, ∑ k, ‖u k‖ ^ 2 ≤ 1 → ‖Free.an u‖ ≤ 1 := by
    intro u hu
    set s := ∑ k, ‖u k‖ ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · have : u = 0 := by
        funext k
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0.symm k
          (Finset.mem_univ k)
        simpa using this
      rw [this]; simp [Free.an]
    · set t := √s with ht
      have ht0 : 0 < t := Real.sqrt_pos.mpr h0
      have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hu
      have htt : (t : ℂ) * t = s := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs0]
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      set f := Free.an ((t : ℂ)⁻¹ • u)
      have hf : Free.an u = (t : ℂ) • f := by
        simp only [f, Free.an, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, mul_inv_cancel₀ htc, one_mul]
      have h1 : f * f = 0 := by
        have := Free.an_an ((t : ℂ)⁻¹ • u) ((t : ℂ)⁻¹ • u)
        rw [← two_smul ℂ] at this
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      have h2 : fᴴ * f + f * fᴴ = 1 := by
        rw [add_comm, Free.an_conjTranspose, Free.an_cr]
        have : ((t : ℂ)⁻¹ • u) ⬝ᵥ star ((t : ℂ)⁻¹ • u) = 1 := by
          have e : u ⬝ᵥ star u = (s : ℂ) := by
            rw [dotProduct, hs, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [star_smul, smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul,
            Complex.star_def, map_inv₀, Complex.conj_ofReal, ← htt]
          field_simp
        rw [this, one_smul]
      have h3 := norm_le_one_of_car h1 h2
      rw [hf, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul ht1 h3 (norm_nonneg _) zero_le_one).trans (one_mul _).le
  cases b with
  | false => exact key v hv
  | true =>
    have e : dkMat true v = (Free.an (star v))ᴴ := by
      rw [Free.an_conjTranspose, star_star]; rfl
    rw [e, l2_opNorm_conjTranspose]
    exact key _ (by simpa using hv)

/-- Every list is the merge of its entries with `κ` and of its entries without `κ`. -/
lemma mergeL_filter {α γ : Type*} (κ : α → Bool) (d : α) (f g : α → γ) : ∀ l : List α,
    Free.mergeL (l.map κ) (fun k => f ((l.filter κ).getD k d))
      (fun k => g ((l.filter fun x => !κ x).getD k d)) = l.map fun x => if κ x then f x else g x
  | [] => rfl
  | x :: l => by
    have ih := mergeL_filter κ d f g l
    cases h : κ x <;> simpa [h, Free.mergeL] using ih

lemma count_map_true {α : Type*} (κ : α → Bool) (l : List α) :
    (l.map κ).count true = (l.filter κ).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : κ x <;> simp [h, ih]

lemma count_map_false {α : Type*} (κ : α → Bool) (l : List α) :
    (l.map κ).count false = (l.filter fun x => !κ x).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : κ x <;> simp [h, ih]

lemma desc_mem : ∀ {t : ℝ} {l : List ℝ}, Desc t l → ∀ x ∈ l, 0 ≤ x ∧ x ≤ t
  | _, [], _, x, hx => absurd hx List.not_mem_nil
  | t, τ :: l, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.2.nonneg, h.1⟩
    · exact ⟨(desc_mem h.2 x hx).1, (desc_mem h.2 x hx).2.trans h.1⟩

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- The dark insertions `(τ, kind, vector)` at an instance. -/
noncomputable def dkInst (l : List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ))) (y : Ω) :
    List (ℝ × Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) :=
  l.map fun x => (x.1 y, dkMat x.2.1 (x.2.2 y))

/-- The steps for a dark factor with at most `m` insertions. -/
noncomputable def dkCost (L m : ℕ) (b ℓ : ℝ) : ℝ := 900 * (L + m + 1) ^ 6 * (b + ℓ + 1)

lemma dkCost_ge {L m r : ℕ} (hr : r ≤ m) {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    20 * (L + r + 1) ^ 4 * (b + wOrder (L + r) b ε + 4) +
      10 * (L + 1) ^ 4 * (b + gtOrder L b ε + 4) + 1 ≤ dkCost L m b (Real.log (1 / ε)) := by
  have hℓ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set ℓ := Real.log (1 / ε)
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hrm : (r : ℝ) ≤ m := by exact_mod_cast hr
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L + m + 1 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by linarith
  have h1 : (L : ℝ) + r + 1 ≤ x := by linarith
  have h2 : (L : ℝ) + 1 ≤ x := by linarith
  have x2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have x4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
  have x6 : 1 ≤ x ^ 6 := one_le_pow₀ hx1
  have w1 : b + wOrder (L + r) b ε + 4 ≤ x ^ 2 * (28 * (b + ℓ + 1)) := by
    have e : wOrder (L + r) b ε = 12 * (L + r + 1) ^ 2 * (b + 2) + ℓ := by
      simp only [wOrder, ℓ]; push_cast; ring
    have q : ((L : ℝ) + r + 1) ^ 2 ≤ x ^ 2 := by gcongr
    have q' : 12 * ((L : ℝ) + r + 1) ^ 2 * (b + 2) ≤ 12 * x ^ 2 * (b + 2) := by gcongr
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr x2) hb, mul_nonneg (sub_nonneg.mpr x2) hℓ]
  have w2 : b + gtOrder L b ε + 4 ≤ x ^ 2 * (28 * (b + ℓ + 1)) := by
    have e : gtOrder L b ε = (L + 1) ^ 2 + (L + 2) * (b + 1) + ℓ := rfl
    have q : ((L : ℝ) + 1) ^ 2 ≤ x ^ 2 := by gcongr
    have q2 : (L : ℝ) + 2 ≤ 2 * x ^ 2 := by nlinarith
    have q' : ((L : ℝ) + 2) * (b + 1) ≤ 2 * x ^ 2 * (b + 1) := by gcongr
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr x2) hb, mul_nonneg (sub_nonneg.mpr x2) hℓ]
  have g1 : 20 * ((L : ℝ) + r + 1) ^ 4 * (b + wOrder (L + r) b ε + 4) ≤
      20 * x ^ 4 * (x ^ 2 * (28 * (b + ℓ + 1))) :=
    mul_le_mul (by gcongr) w1 (by unfold wOrder; positivity) (by positivity)
  have g2 : 10 * ((L : ℝ) + 1) ^ 4 * (b + gtOrder L b ε + 4) ≤
      10 * x ^ 4 * (x ^ 2 * (28 * (b + ℓ + 1))) :=
    mul_le_mul (by gcongr) w2 (by unfold gtOrder; positivity) (by positivity)
  have g3 : 1 ≤ x ^ 6 * (b + ℓ + 1) := one_le_mul_of_one_le_of_one_le x6 (by linarith)
  rw [dkCost, ← hx]
  calc _ ≤ 20 * x ^ 4 * (x ^ 2 * (28 * (b + ℓ + 1))) + 10 * x ^ 4 * (x ^ 2 * (28 * (b + ℓ + 1))) +
        x ^ 6 * (b + ℓ + 1) := by linarith
    _ = 841 * (x ^ 6 * (b + ℓ + 1)) := by ring
    _ ≤ 900 * (x ^ 6 * (b + ℓ + 1)) := by nlinarith
    _ = _ := by ring

lemma one_le_dkCost {L m : ℕ} {b ℓ : ℝ} (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) : 1 ≤ dkCost L m b ℓ := by
  have h1 : (1 : ℝ) ≤ ((L : ℝ) + m + 1) ^ 6 :=
    one_le_pow₀ (by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L), (m.cast_nonneg : (0 : ℝ) ≤ m)])
  have h2 : (1 : ℝ) ≤ ((L : ℝ) + m + 1) ^ 6 * (b + ℓ + 1) :=
    one_le_mul_of_one_le_of_one_le h1 (by linarith)
  rw [dkCost, mul_assoc]; linarith

/-- The dark operators are pure creators or annihilators: a list with unequal numbers of the two
    has trace zero. -/
lemma trace_dk_eq_zero (h : Matrix (Fin L) (Fin L) ℂ) (t : ℝ)
    (l : List (ℝ × Bool × (Fin L → ℂ)))
    (hc : (l.map fun x => x.2.1).count true ≠ (l.map fun x => x.2.1).count false) :
    trace (chainL (quad h) t (l.map fun x => (x.1, dkMat x.2.1 x.2.2))) = 0 := by
  have e : (l.map fun x => (x.1, dkMat x.2.1 x.2.2)) =
      (l.map fun x => (x.1, if x.2.1 then Free.Op.cr x.2.2 else Free.Op.an x.2.2)).map
        fun x => (x.1, x.2.mat) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp, dkMat, Prod.mk.injEq, true_and]
    split_ifs <;> rfl
  rw [e, chainL_quad]
  refine Free.trace_tord_eq_zero h _ _ ?_
  have h1 : ∀ l : List (ℝ × Bool × (Fin L → ℂ)),
      Free.ncr (((l.map fun x => (x.1, if x.2.1 then Free.Op.cr x.2.2 else Free.Op.an x.2.2)).map
        fun x => ((x.1 : ℂ), x.2)).map Prod.snd) = (l.map fun x => x.2.1).count true ∧
      Free.nan (((l.map fun x => (x.1, if x.2.1 then Free.Op.cr x.2.2 else Free.Op.an x.2.2)).map
        fun x => ((x.1 : ℂ), x.2)).map Prod.snd) = (l.map fun x => x.2.1).count false := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons x l ih =>
      obtain ⟨τ, b, v⟩ := x
      obtain ⟨i1, i2⟩ := ih
      cases b <;> simp [Free.ncr, Free.nan] at i1 i2 ⊢ <;> exact ⟨i1, i2⟩
  rwa [(h1 l).1, (h1 l).2]

/-- **Cost of a dark factor** for any list of creators and annihilators, up to `3 ε Tr e^{-β Q}`. -/
theorem cost_dark_list (l : List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ))) {m : ℕ} (hm : l.length ≤ m)
    (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ) {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ y, (h y).IsHermitian) (hhJ : ∀ y, ‖h y‖ ≤ J)
    (hβ0 : ∀ y, 0 ≤ β y) (hβ : ∀ y, β y ≤ B) (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y))
    (hv : ∀ x ∈ l, ∀ y, ∑ k, ‖x.2.2 y k‖ ^ 2 ≤ 1) (ih : mEnt h ⊆ S)
    (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ vEnt x.2.2 ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ dkCost L m (B * J) (Real.log (1 / ε)) ∧
      ∀ y, ‖z y - trace (chainL (quad (h y)) (β y) (dkInst l y))‖ ≤
        3 * ε * (heat (quad (h y)) (β y : ℂ)).trace.re := by
  have hℓ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hone := one_le_dkCost (L := L) (m := m) (mul_nonneg hB hJ) hℓ
  have hZ0 : ∀ y, 0 ≤ (heat (quad (h y)) (β y : ℂ)).trace.re := fun y =>
    (partition_pos (quad_herm (hh y)) (hβ0 y)).1.le
  -- a value that does not depend on the instance
  have hconst : ∀ w : ℂ, w ∈ gauss →
      (∀ y, trace (chainL (quad (h y)) (β y) (dkInst l y)) = w) → ∃ (z : Ω → ℂ) (k : ℕ),
        Computes S {z} k ∧ (k : ℝ) ≤ dkCost L m (B * J) (Real.log (1 / ε)) ∧
          ∀ y, ‖z y - trace (chainL (quad (h y)) (β y) (dkInst l y))‖ ≤
            3 * ε * (heat (quad (h y)) (β y : ℂ)).trace.re := fun w hw he =>
    ⟨fun _ => w, 1, cost_gauss hw, by push_cast; exact hone, fun y => by
      rw [he y, sub_self, norm_zero]; have := hZ0 y; positivity⟩
  by_cases hc : (l.map fun x => x.2.1).count true = (l.map fun x => x.2.1).count false
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · cases l with
      | nil =>
        refine hconst 1 gauss.one_mem fun y => ?_
        have : quad (h y) = 0 := by simp [quad]
        simp [dkInst, chainL, this, heat]
      | cons x l =>
        refine hconst 0 gauss.zero_mem fun y => ?_
        have : dkMat x.2.1 (x.2.2 y) = 0 := by
          unfold dkMat; split_ifs <;> simp [Free.Op.mat, Free.cr, Free.an]
        simp [dkInst, chainL, this]
    · set κ : (Ω → ℝ) × Bool × (Ω → Fin L → ℂ) → Bool := fun x => x.2.1
      set d₀ : (Ω → ℝ) × Bool × (Ω → Fin L → ℂ) := (fun _ => 0, false, fun _ _ => 0)
      set lc := l.filter κ
      set la := l.filter fun x => !κ x
      have hc' : lc.length = la.length := by
        rw [← count_map_true, ← count_map_false]; exact hc
      have hr : lc.length ≤ m := (List.length_filter_le _ _).trans hm
      have memc : ∀ k, lc.getD k d₀ = d₀ ∨ lc.getD k d₀ ∈ l := fun k => by
        by_cases hk : k < lc.length
        · right; rw [List.getD_eq_getElem _ _ hk]
          exact (List.mem_filter.mp (List.getElem_mem hk)).1
        · left; exact List.getD_eq_default _ _ (not_lt.mp hk)
      have mema : ∀ k, la.getD k d₀ = d₀ ∨ la.getD k d₀ ∈ l := fun k => by
        by_cases hk : k < la.length
        · right; rw [List.getD_eq_getElem _ _ hk]
          exact (List.mem_filter.mp (List.getElem_mem hk)).1
        · left; exact List.getD_eq_default _ _ (not_lt.mp hk)
      have habs : ∀ x, x = d₀ ∨ x ∈ l → ∀ y, |x.1 y| ≤ B := by
        rintro x (rfl | hx) y
        · simpa [d₀] using hB
        · obtain ⟨h1, h2⟩ := desc_mem (hdesc y) (x.1 y) (List.mem_map.mpr ⟨x, hx, rfl⟩)
          rw [abs_of_nonneg h1]; exact h2.trans (hβ y)
      have hvec : ∀ x, x = d₀ ∨ x ∈ l → ∀ y, ∑ k, ‖x.2.2 y k‖ ^ 2 ≤ 1 := by
        rintro x (rfl | hx) y
        · simp [d₀]
        · exact hv x hx y
      have ec : ∀ k : Fin lc.length, lc.getD k d₀ ∈ l := fun k => by
        rw [List.getD_eq_getElem _ _ k.2]; exact (List.mem_filter.mp (List.getElem_mem k.2)).1
      have ea : ∀ k : Fin lc.length, la.getD k d₀ ∈ l := fun k => by
        rw [List.getD_eq_getElem _ _ (hc' ▸ k.2)]
        exact (List.mem_filter.mp (List.getElem_mem _)).1
      obtain ⟨z, k, h1, h2, h3⟩ := cost_dark (S := S) (r := lc.length) hL (l.map κ)
        (count_map_true κ l) ((count_map_false κ l).trans hc'.symm) h β
        (fun y k => (lc.getD k d₀).1 y) (fun y k => (la.getD k d₀).1 y)
        (fun y k => (lc.getD k d₀).2.2 y) (fun y k => (la.getD k d₀).2.2 y) hJ hB hε hε1 hh hhJ hβ
        (fun y => by
          rw [mergeL_filter κ d₀ (fun x => x.1 y) (fun x => x.1 y) l]; simpa using hdesc y)
        (fun y k => habs _ (memc k) y) (fun y k => habs _ (mema k) y)
        (fun y k => hvec _ (memc k) y) (fun y k => hvec _ (mema k) y) ih iβ
        (vEnt_sub.mpr fun k => (il _ (ec k)).1) (vEnt_sub.mpr fun k => (il _ (ea k)).1)
        (mEnt_sub.mpr fun k q => vEnt_sub.mp (il _ (ec k)).2 q)
        (mEnt_sub.mpr fun k q => vEnt_sub.mp (il _ (ea k)).2 q)
      refine ⟨z, k, h1, h2.trans (dkCost_ge hr (mul_nonneg hB hJ) hε hε1), fun y => ?_⟩
      have e := mergeL_filter κ d₀ (fun x => (x.1 y, (Free.Op.cr (x.2.2 y)).mat))
        (fun x => (x.1 y, (Free.Op.an (x.2.2 y)).mat)) l
      have e' : dkInst l y = l.map fun x => if κ x then (x.1 y, (Free.Op.cr (x.2.2 y)).mat) else
          (x.1 y, (Free.Op.an (x.2.2 y)).mat) := by
        refine List.map_congr_left fun x _ => ?_
        simp only [dkMat, κ]; split_ifs <;> rfl
      rw [e', ← e]
      exact h3 y
  · refine hconst 0 gauss.zero_mem fun y => ?_
    have := trace_dk_eq_zero (h y) (β y) (l.map fun x => (x.1 y, x.2.1, x.2.2 y))
      (by simpa [List.map_map, Function.comp_def] using hc)
    simpa [dkInst, List.map_map, Function.comp_def] using this

end Dark

/-! ## The bright factor -/

section Bright

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Chains in another order of the basis. -/
lemma chainL_submatrix {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (g : m ≃ n) :
    ∀ (t : ℝ) (l : List (ℝ × Matrix n n ℂ)),
      chainL (A.submatrix g g) t (l.map fun x => (x.1, x.2.submatrix g g)) =
        (chainL A t l).submatrix g g
  | t, [] => heat_submatrix_equiv A g t
  | t, x :: l => by
    rw [List.map_cons, chainL, chainL, chainL_submatrix A g x.1 l, heat_submatrix_equiv,
      submatrix_mul_equiv, submatrix_mul_equiv]

/-- The steps for a bright factor with at most `K` insertions. -/
noncomputable def brCost (d K : ℕ) (a ℓ : ℝ) : ℝ := 60 * (d + 1) ^ 3 * (K + 1) ^ 2 * (a + ℓ + 1)

lemma brCost_ge {d K r : ℕ} (hr : r ≤ K) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    6 * (r + 2) * (d + 1) ^ 3 * (a + chOrder r a ε + 4) ≤ brCost d K a (Real.log (1 / ε)) := by
  have hℓ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set ℓ := Real.log (1 / ε)
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hrK : (r : ℝ) ≤ K := by exact_mod_cast hr
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have e : a + chOrder r a ε + 4 = 4 * a + r + 5 + ℓ := by simp only [chOrder, ℓ]; ring
  have h1 : a + chOrder r a ε + 4 ≤ 5 * (K + 1) * (a + ℓ + 1) := by
    rw [e]; nlinarith [mul_nonneg hK0 ha, mul_nonneg hK0 hℓ]
  have h2 : (r : ℝ) + 2 ≤ 2 * (K + 1) := by linarith
  calc 6 * ((r : ℝ) + 2) * (d + 1) ^ 3 * (a + chOrder r a ε + 4)
      ≤ 6 * (2 * ((K : ℝ) + 1)) * (d + 1) ^ 3 * (5 * (K + 1) * (a + ℓ + 1)) :=
        mul_le_mul (by gcongr) h1 (by rw [e]; positivity) (by positivity)
    _ = brCost d K a ℓ := by rw [brCost]; ring

variable {Ω : Type*} {S : Set (Ω → ℂ)}

/-- **Cost of a bright factor** on any finite basis, up to `ε Tr e^{-β A}`. -/
theorem cost_bright_list [Nonempty n] (l : List ((Ω → ℝ) × (Ω → Matrix n n ℂ))) {K : ℕ}
    (hK : l.length ≤ K) (A X : Ω → Matrix n n ℂ) (β : Ω → ℝ) {Λ B ε : ℝ} (hΛ : 0 ≤ Λ)
    (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : ∀ y, (A y).IsHermitian)
    (hAΛ : ∀ y, ‖A y‖ ≤ Λ) (hβ : ∀ y, β y ≤ B)
    (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y)) (hX : ∀ y, ‖X y‖ ≤ 1)
    (hl : ∀ x ∈ l, ∀ y, ‖x.2 y‖ ≤ 1) (iA : mEnt A ⊆ S) (iX : mEnt X ⊆ S)
    (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ brCost (Fintype.card n) K (B * Λ) (Real.log (1 / ε)) ∧
      ∀ y, ‖z y - trace (X y * chainL (A y) (β y) (inst l y))‖ ≤
        ε * (heat (A y) (β y : ℂ)).trace.re := by
  set g : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  set l' : List ((Ω → ℝ) × (Ω → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ)) :=
    l.map fun x => (x.1, fun y => (x.2 y).submatrix g g)
  have hins : ∀ y, inst l' y = (inst l y).map fun x => (x.1, x.2.submatrix g g) := fun y => by
    simp only [l', inst, List.map_map]; rfl
  have hent : ∀ Y : Ω → Matrix n n ℂ, mEnt Y ⊆ S → mEnt (fun y => (Y y).submatrix g g) ⊆ S :=
    fun Y hY => mEnt_sub.mpr fun i j => mEnt_sub.mp hY (g i) (g j)
  have hnorm : ∀ Y : Matrix n n ℂ, ‖Y.submatrix g g‖ ≤ ‖Y‖ := fun Y =>
    norm_submatrix_le Y g.injective
  obtain ⟨z, k, h1, h2, h3⟩ := cost_heatTrace (S := S) (Fintype.card_pos (α := n)) l'
    (fun y => (A y).submatrix g g) (fun y => (X y).submatrix g g) β hΛ hB hε hε1
    (fun y => (hA y).submatrix g) (fun y => (hnorm _).trans (hAΛ y)) hβ
    (fun y => by
      rw [hins, List.map_map]
      simpa [inst, List.map_map, Function.comp_def] using hdesc y)
    (fun y => (hnorm _).trans (hX y))
    (fun x hx y => by
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      exact (hnorm _).trans (hl x' hx' y))
    (hent A iA) (hent X iX) iβ
    (fun x hx => by
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      exact ⟨(il x' hx').1, hent _ (il x' hx').2⟩)
  have hlen : l'.length = l.length := List.length_map _
  refine ⟨z, k, h1, ?_, fun y => ?_⟩
  · rw [hlen] at h2
    exact h2.trans (brCost_ge hK (mul_nonneg hB hΛ) hε hε1)
  · have := h3 y
    rwa [hins, chainL_submatrix, submatrix_mul_equiv, trace_submatrix_equiv, heat_submatrix_equiv,
      trace_submatrix_equiv] at this

/-- **Cost of a product term** `C Tr (X 𝒢_bright) Tr 𝒢_dark` with `‖X‖ ≤ 1`, up to
    `7 C ε Tr e^{-β H_b} Tr e^{-β Q(h)}`, together with the bound of the term. -/
theorem cost_pair [Nonempty n] {L : ℕ} (l : List ((Ω → ℝ) × (Ω → Matrix n n ℂ)))
    (l' : List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ))) {K m : ℕ} (hK : l.length ≤ K)
    (hm : l'.length ≤ m) (A X : Ω → Matrix n n ℂ) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    (C : ℕ) {Λ J B ε : ℝ} (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ y, (A y).IsHermitian) (hAΛ : ∀ y, ‖A y‖ ≤ Λ) (hh : ∀ y, (h y).IsHermitian)
    (hhJ : ∀ y, ‖h y‖ ≤ J) (hβ0 : ∀ y, 0 ≤ β y) (hβ : ∀ y, β y ≤ B)
    (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y))
    (hdesc' : ∀ y, Desc (β y) (l'.map fun x => x.1 y)) (hX : ∀ y, ‖X y‖ ≤ 1)
    (hl : ∀ x ∈ l, ∀ y, ‖x.2 y‖ ≤ 1) (hl' : ∀ x ∈ l', ∀ y, ∑ k, ‖x.2.2 y k‖ ^ 2 ≤ 1)
    (iA : mEnt A ⊆ S) (iX : Computes S (mEnt X) (Fintype.card n * Fintype.card n + 1))
    (ih : mEnt h ⊆ S) (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S)
    (il' : ∀ x ∈ l', (fun y => (x.1 y : ℂ)) ∈ S ∧ vEnt x.2.2 ⊆ S) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes S {z} k ∧
      (k : ℝ) ≤ brCost (Fintype.card n) K (B * Λ) (Real.log (1 / ε)) +
        dkCost L m (B * J) (Real.log (1 / ε)) + (Fintype.card n * Fintype.card n + 4) ∧
      ∀ y, ‖z y - C * (trace (X y * chainL (A y) (β y) (inst l y)) *
          trace (chainL (quad (h y)) (β y) (dkInst l' y)))‖ ≤
        7 * C * ε * ((heat (A y) (β y : ℂ)).trace.re * (heat (quad (h y)) (β y : ℂ)).trace.re) ∧
        ‖(C : ℂ) * (trace (X y * chainL (A y) (β y) (inst l y)) *
          trace (chainL (quad (h y)) (β y) (dkInst l' y)))‖ ≤
        C * ((heat (A y) (β y : ℂ)).trace.re * (heat (quad (h y)) (β y : ℂ)).trace.re) := by
  obtain ⟨z₁, k₁, a1, a2, a3⟩ := cost_bright_list (S := S ∪ mEnt X) l hK A X β hΛ hB hε hε1 hA hAΛ
    hβ hdesc hX hl (iA.trans Set.subset_union_left) Set.subset_union_right (.inl iβ)
    fun x hx => ⟨.inl (il x hx).1, (il x hx).2.trans Set.subset_union_left⟩
  obtain ⟨z₂, k₂, b1, b2, b3⟩ := cost_dark_list l' hm h β hJ hB hε hε1 hh hhJ hβ0 hβ hdesc' hl' ih
    iβ il'
  have comp := iX.bind fun S₁ s1 g1 => (a1.mono (Set.union_subset s1 g1) subset_rfl le_rfl).bind
    fun S₂ s2 g2 => (b1.mono (s1.trans s2) subset_rfl le_rfl).bind fun S₃ s3 g3 =>
    (cost_mul (s3 (sub_single.mp g2)) (sub_single.mp g3)).bind fun S₄ s4 g4 =>
    (cost_rat (S := S₄) (C : ℚ)).bind fun S₅ s5 g5 =>
    cost_mul (sub_single.mp g5) (s5 (sub_single.mp g4))
  refine ⟨_, _, comp, by push_cast; linarith, fun y => ?_⟩
  set a := trace (X y * chainL (A y) (β y) (inst l y))
  set b := trace (chainL (quad (h y)) (β y) (dkInst l' y))
  set ZA := (heat (A y) (β y : ℂ)).trace.re
  set ZQ := (heat (quad (h y)) (β y : ℂ)).trace.re
  have hZA : 0 ≤ ZA := (partition_pos (hA y) (hβ0 y)).1.le
  have hZQ : 0 ≤ ZQ := (partition_pos (quad_herm (hh y)) (hβ0 y)).1.le
  have na : ‖a‖ ≤ ZA := norm_trace_chainL_le (hA y)
    (by simpa [inst, List.map_map, Function.comp_def] using hdesc y)
    (fun x hx => by obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx; exact hl x' hx' y) (hX y)
  have nb : ‖b‖ ≤ ZQ := by
    have := norm_trace_chainL_le (quad_herm (hh y)) (l := dkInst l' y) (t := β y)
      (by simpa [dkInst, List.map_map, Function.comp_def] using hdesc' y)
      (fun x hx => by
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx; exact norm_dkMat_le _ (hl' x' hx' y))
      norm_one_matrix_le
    rwa [Matrix.one_mul] at this
  have hC : (0 : ℝ) ≤ C := C.cast_nonneg
  have nz : ‖z₂ y‖ ≤ 4 * ZQ := by
    have h1 := norm_sub_norm_le (z₂ y) b
    have h2 := b3 y
    have h3 : ε * ZQ ≤ 1 * ZQ := mul_le_mul_of_nonneg_right hε1 hZQ
    have h4 : ‖z₂ y - b‖ ≤ 3 * ε * ZQ := h2
    nlinarith
  have hcq : (((C : ℚ) : ℂ)) = C := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · have e : ((C : ℚ) : ℂ) * (z₁ y * z₂ y) - C * (a * b) =
        C * ((z₁ y - a) * z₂ y + a * (z₂ y - b)) := by rw [hcq]; ring
    rw [e, norm_mul, Complex.norm_natCast]
    have h1 : ‖(z₁ y - a) * z₂ y + a * (z₂ y - b)‖ ≤ 7 * ε * (ZA * ZQ) := by
      calc _ ≤ ‖z₁ y - a‖ * ‖z₂ y‖ + ‖a‖ * ‖z₂ y - b‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ ε * ZA * (4 * ZQ) + ZA * (3 * ε * ZQ) :=
            add_le_add (mul_le_mul (a3 y) nz (norm_nonneg _) (by positivity))
              (mul_le_mul na (b3 y) (norm_nonneg _) hZA)
        _ = 7 * ε * (ZA * ZQ) := by ring
    calc _ ≤ (C : ℝ) * (7 * ε * (ZA * ZQ)) := mul_le_mul_of_nonneg_left h1 hC
      _ = _ := by ring
  · rw [norm_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul na nb (norm_nonneg _) hZA) hC

end Bright

/-! ## Configuration values from the arrays -/

section Values

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A constant of the Hamiltonian is a factor of the chain. -/
lemma heat_shift (Q : Matrix n n ℂ) (κ s : ℝ) :
    heat (Q + (κ : ℂ) • 1) (s : ℂ) = Complex.exp (-(s * κ)) • heat Q (s : ℂ) := by
  have e : (s : ℂ) • -(Q + (κ : ℂ) • (1 : Matrix n n ℂ)) =
      (s : ℂ) • -Q + (-((s : ℂ) * κ)) • 1 := by
    rw [neg_add, smul_add, smul_neg (s : ℂ) ((κ : ℂ) • (1 : Matrix n n ℂ)), smul_smul, neg_smul]
  rw [heat, heat, e, ModeWords.exp_add_smul_one]

lemma chainL_shift (Q : Matrix n n ℂ) (κ : ℝ) : ∀ (t : ℝ) (l : List (ℝ × Matrix n n ℂ)),
    chainL (Q + (κ : ℂ) • 1) t l = Complex.exp (-(t * κ)) • chainL Q t l
  | t, [] => heat_shift Q κ t
  | t, x :: l => by
    rw [chainL, chainL, chainL_shift Q κ x.1 l, heat_shift, smul_mul_assoc, smul_mul_smul_comm,
      ← Complex.exp_add]
    congr 2
    push_cast; ring

/-- Operators at the time `t` stand in front of the chain. -/
lemma chainL_front (Q : Matrix n n ℂ) (t : ℝ) (l : List (ℝ × Matrix n n ℂ)) :
    ∀ w : List (Matrix n n ℂ), chainL Q t ((w.map fun x => (t, x)) ++ l) = w.prod * chainL Q t l
  | [] => by simp
  | x :: w => by
    rw [List.map_cons, List.cons_append, chainL, chainL_front Q t l w, sub_self,
      Complex.ofReal_zero, heat_zero, Matrix.one_mul, List.prod_cons, Matrix.mul_assoc]

/-- The insertions of a configuration with the indices `sl`, read from its jump times. -/
lemma ofFn_cfg {R : ℕ} {γ : Type*} (c : Cfg R) (sl : List (Fin R)) (hsl : List.ofFn c.2.1 = sl)
    (F : ℝ → Fin R → γ) :
    (List.ofFn fun j : Fin sl.length => F (cfgTime c j) (sl.get j)) =
      List.ofFn fun j : Fin c.1 => F (c.2.2 j) (c.2.1 j) := by
  subst hsl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [cfgTime]

/-- The sign of a configuration depends only on the signs of the weights. -/
lemma sgn_cfg {R : ℕ} (w : Fin R → ℝ) (σ : Fin R → SignType) (c : Cfg R) (sl : List (Fin R))
    (hsl : List.ofFn c.2.1 = sl) (hσ : ∀ b ∈ sl, SignType.sign (w b) = σ b) :
    CTQMC.sgn w c.1 c.2.1 = (((-1) ^ sl.length * (sl.map fun b => (σ b : ℤ)).prod : ℤ) : ℝ) := by
  subst hsl
  have h1 : ∀ j, SignType.sign (w (c.2.1 j)) = σ (c.2.1 j) := fun j =>
    hσ _ ((List.mem_ofFn' _ _).mpr ⟨j, rfl⟩)
  rw [CTQMC.sgn, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h1 j]
  simp only [Function.comp]
  generalize σ (c.2.1 j) = s
  cases s <;> simp

end Values

namespace RunArr

variable {Ω n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] {L R : ℕ} (D : RunArr Ω n ν L R)

/-- The bright insertions of the configuration `c` with the indices `sl`. -/
noncomputable def bList (c : Ω → Cfg R) (sl : List (Fin R)) :
    List ((Ω → ℝ) × (Ω → Matrix n n ℂ)) :=
  List.ofFn fun j : Fin sl.length => (fun y => cfgTime (c y) j, D.X (sl.get j))

/-- The dark insertions: the word `w` at the time `β`, then those of the configuration. -/
noncomputable def dList (c : Ω → Cfg R) (sl : List (Fin R)) (w : List (Bool × (Ω → Fin L → ℂ))) :
    List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ)) :=
  (w.map fun x => (D.β, x)) ++
    List.ofFn fun j : Fin sl.length =>
      (fun y => cfgTime (c y) j, D.kind (sl.get j), D.v (sl.get j))

/-- `Z_ref` without the factor `e^{-β shift}`. -/
noncomputable def Z (y : Ω) : ℝ :=
  (heat (D.Hb y) (D.β y : ℂ)).trace.re * (heat (quad (D.h y)) (D.β y : ℂ)).trace.re

lemma desc_front {t : ℝ} {l : List ℝ} (h : Desc t l) : ∀ {α : Type*} (w : List α),
    Desc t ((w.map fun _ => t) ++ l)
  | _, [] => h
  | _, _ :: w => ⟨le_rfl, desc_front h w⟩

lemma desc_bList {c : Ω → Cfg R} {sl : List (Fin R)} {y : Ω} (hsl : List.ofFn (c y).2.1 = sl)
    (hβ : 0 ≤ D.β y) (hs : (c y).2.2 ∈ simplex (c y).1 (D.β y)) :
    Desc (D.β y) ((D.bList c sl).map fun x => x.1 y) := by
  have := ofFn_cfg (c y) sl hsl fun t _ => t
  rw [bList, List.map_ofFn]
  simp only [Function.comp_def]
  rw [this]
  exact desc_of_simplex hβ hs

lemma desc_dList {c : Ω → Cfg R} {sl : List (Fin R)} {y : Ω} (hsl : List.ofFn (c y).2.1 = sl)
    (hβ : 0 ≤ D.β y) (hs : (c y).2.2 ∈ simplex (c y).1 (D.β y))
    (w : List (Bool × (Ω → Fin L → ℂ))) :
    Desc (D.β y) ((D.dList c sl w).map fun x => x.1 y) := by
  have := ofFn_cfg (c y) sl hsl fun t _ => t
  rw [dList, List.map_append, List.map_map, List.map_ofFn]
  simp only [Function.comp_def]
  rw [this]
  exact desc_front (desc_of_simplex hβ hs) w

/-- **The configuration value from the arrays.** The dark word of the observable stands at time `β`
    in front of the dark insertions, and the constant of the dark Hamiltonian is the factor
    `e^{-β shift}`. -/
theorem cfgValue_eq (c : Ω → Cfg R) (sl : List (Fin R)) (y : Ω) (hsl : List.ofFn (c y).2.1 = sl)
    (X : Matrix n n ℂ) (w : List (Bool × (Ω → Fin L → ℂ))) :
    cfgValue (D.A y) (D.U y) (D.β y) (X ⊗ₖ (w.map fun x => dkMat x.1 (x.2 y)).prod) (c y) =
      (Real.exp (-(D.β y * D.shift y)) : ℂ) *
        (trace (X * chainL (D.Hb y) (D.β y) (inst (D.bList c sl) y)) *
          trace (chainL (quad (D.h y)) (D.β y) (dkInst (D.dList c sl w) y))) := by
  have e1 : inst (D.bList c sl) y =
      List.ofFn fun j : Fin (c y).1 => ((c y).2.2 j, D.X ((c y).2.1 j) y) := by
    rw [← ofFn_cfg (c y) sl hsl fun t b => (t, D.X b y), inst, bList, List.map_ofFn]
    rfl
  have e2 : dkInst (D.dList c sl w) y =
      ((w.map fun x => dkMat x.1 (x.2 y)).map fun x => (D.β y, x)) ++
        List.ofFn fun j : Fin (c y).1 =>
          ((c y).2.2 j, dkMat (D.kind ((c y).2.1 j)) (D.v ((c y).2.1 j) y)) := by
    rw [← ofFn_cfg (c y) sl hsl fun t b => (t, dkMat (D.kind b) (D.v b y)), dkInst, dList,
      List.map_append, List.map_map, List.map_map, List.map_ofFn]
    rfl
  rw [show D.U y = fun b => D.X b y ⊗ₖ dkMat (D.kind b) (D.v b y) from rfl, A, cfgValue_kron,
    cfgValue, cfgValue, chain_eq_chainL, chain_eq_chainL, chainL_shift, e1, e2, chainL_front,
    Matrix.mul_smul, trace_smul, smul_eq_mul]
  push_cast; ring

lemma trace_A (y : Ω) (hH : (D.Hb y).IsHermitian) (hh : (D.h y).IsHermitian) [Nonempty n]
    (hβ : 0 ≤ D.β y) : (heat (D.A y) (D.β y : ℂ)).trace.re =
      Real.exp (-(D.β y * D.shift y)) * D.Z y := by
  have h1 := (partition_pos hH hβ).2
  have h2 := (partition_pos (quad_herm hh) hβ).2
  have e : Complex.exp (-((D.β y : ℂ) * D.shift y)) =
      ((Real.exp (-(D.β y * D.shift y)) : ℝ) : ℂ) := by push_cast; rfl
  rw [A, heat_kron', trace_kronecker, heat_shift, trace_smul, smul_eq_mul, h1, h2, e, Z,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **The constant cancels**: a sample is `w Re V / Z` if the configuration value is
    `e^{-β shift} V`. -/
lemma sample_eq (y : Ω) (hH : (D.Hb y).IsHermitian) (hh : (D.h y).IsHermitian) [Nonempty n]
    (hβ : 0 ≤ D.β y) {X : Matrix (n × Finset (Fin L)) (n × Finset (Fin L)) ℂ} {c : Cfg R} {V : ℂ}
    (hV : cfgValue (D.A y) (D.U y) (D.β y) X c = (Real.exp (-(D.β y * D.shift y)) : ℂ) * V) :
    sample (D.A y) (D.U y) (D.w y) (D.β y) X c =
      CTQMC.sgn (D.w y) c.1 c.2.1 * V.re / D.Z y := by
  have hE := Real.exp_pos (-(D.β y * D.shift y))
  have h1 : (X * chain (D.A y) c.1 (fun j => D.U y (c.2.1 j)) (D.β y) c.2.2).trace.re =
      Real.exp (-(D.β y * D.shift y)) * V.re := by
    have := congrArg Complex.re hV
    rwa [Complex.re_ofReal_mul] at this
  rw [sample, h1, D.trace_A y hH hh hβ]
  rw [mul_left_comm, mul_div_mul_left _ _ hE.ne']

end RunArr

/-! ## The ratio -/

/-- Errors of a mean of signed values. -/
lemma mean_err {M : ℕ} (hM : 0 < M) {Z t : ℝ} (hZ : 0 < Z) (s : Fin M → ℝ) (hs : ∀ i, |s i| ≤ 1)
    (z V : Fin M → ℂ) (h : ∀ i, ‖z i - V i‖ ≤ t * Z) :
    |(∑ i, s i * (z i).re) / (M * Z) - (∑ i, s i * (V i).re / Z) / M| ≤ t := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (∑ i, s i * (z i).re) / (M * Z) - (∑ i, s i * (V i).re / Z) / M =
      (∑ i, s i * (z i - V i).re) / (M * Z) := by
    rw [← Finset.sum_div, div_div, mul_comm Z, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.sub_re]; ring
  rw [e, abs_div, abs_of_pos (mul_pos hM0 hZ), div_le_iff₀ (mul_pos hM0 hZ)]
  calc |∑ i, s i * (z i - V i).re| ≤ ∑ i, |s i * (z i - V i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin M, 1 * (t * Z) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hs i) ((Complex.abs_re_le_norm _).trans (h i)) (abs_nonneg _) zero_le_one
    _ = t * (M * Z) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring

lemma mean_abs_le {M : ℕ} {Z P : ℝ} (hP : 0 ≤ P) (hZ : 0 < Z) (s : Fin M → ℝ)
    (hs : ∀ i, |s i| ≤ 1) (V : Fin M → ℂ) (h : ∀ i, ‖V i‖ ≤ P * Z) :
    |(∑ i, s i * (V i).re / Z) / M| ≤ P := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hP
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  calc |∑ i, s i * (V i).re / Z| ≤ ∑ i, |s i * (V i).re / Z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin M, P := Finset.sum_le_sum fun i _ => by
        rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, abs_mul]
        calc |s i| * |(V i).re| ≤ 1 * (P * Z) :=
              mul_le_mul (hs i) ((Complex.abs_re_le_norm _).trans (h i)) (abs_nonneg _) zero_le_one
          _ = P * Z := one_mul _
    _ = P * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring

/-- The inner accuracy `e = g² ε / (84 P²)` makes the ratio accurate to `ε`. -/
lemma ratio_err {a b x y P g ε : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 1 ≤ P) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hx : |x| ≤ P) (hy : g / 2 < y)
    (ha : |a - x| ≤ 7 * P * (g ^ 2 * ε / (84 * P ^ 2)))
    (hb : |b - y| ≤ 7 * P * (g ^ 2 * ε / (84 * P ^ 2))) : 0 < b ∧ |a / b - x / y| ≤ ε := by
  have hP0 : 0 < P := by linarith
  set t := 7 * P * (g ^ 2 * ε / (84 * P ^ 2)) with ht
  have et : t = g ^ 2 * ε / (12 * P) := by rw [ht]; field_simp; ring
  have hgP : g ^ 2 * ε / (12 * P) ≤ g / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : g ^ 2 * ε ≤ g * 1 := by
      have : g ^ 2 * ε ≤ g ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
      nlinarith
    nlinarith
  have hb' : g / 4 ≤ b := by linarith [(abs_le.mp hb).1]
  have hb0 : 0 < b := by linarith
  have hy0 : 0 < y := by linarith
  refine ⟨hb0, ?_⟩
  have hxy : |x| ≤ 2 * P / g * y := by
    refine hx.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith
  refine (abs_div_sub_div_le hy0 hb0 hxy ha hb).trans ?_
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : 1 + 2 * P / g ≤ 3 * P / g := by
    rw [← sub_nonneg]
    have : 3 * P / g - (1 + 2 * P / g) = (P - g) / g := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hg.le
  calc (1 + 2 * P / g) * t / b ≤ 3 * P / g * t / (g / 4) := by gcongr
    _ = ε := by rw [et]; field_simp; ring

/-! ## The run -/

section Run

variable {Ω n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] {L R : ℕ}

lemma one_mEnt_cost {S : Set (Ω → ℂ)} :
    Computes S (mEnt fun _ : Ω => (1 : Matrix n n ℂ)) (Fintype.card n * Fintype.card n + 1) :=
  (cost_ent' (S := S) (X := fun _ : Ω => (1 : Matrix n n ℂ)) (c := 1)
    fun i j => cost_gauss (one_mem_gauss' i j)).le (by omega)

lemma smul_mEnt_cost {S : Set (Ω → ℂ)} {X : Ω → Matrix n n ℂ} (hX : mEnt X ⊆ S) (q : ℚ) :
    Computes S (mEnt fun y => (q : ℂ) • X y) (Fintype.card n * Fintype.card n + 1) := by
  refine ((cost_rat (S := S) q).bind (k' := Fintype.card n * Fintype.card n * 1)
    fun S₁ s1 g1 => ?_).le (by omega)
  exact cost_ent' fun i j => by
    simpa using cost_mul (sub_single.mp g1) (s1 (mEnt_sub.mp hX i j))

lemma runCost_ge {d L K q Q M N : ℕ} {a b ℓ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ)
    (hM : 0 < M)
    (hN : (N : ℝ) ≤ brCost d K a ℓ + dkCost L (K + q) b ℓ + (d * d + 4)) :
    (((M * Q * (N + 2 + 1) + 1) + ((M * (N + 2 + 1) + 1) + 5) : ℕ) : ℝ) ≤
      runCost d L K q Q M a b ℓ := by
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hQ0 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have h1 : (d : ℝ) * d + 14 ≤ 140 * ((d + 1) ^ 3 * (K + 1) ^ 2 * (a + ℓ + 1)) := by
    have k1 : (1 : ℝ) ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
    have k2 : (1 : ℝ) ≤ a + ℓ + 1 := by linarith
    have k3 : (d : ℝ) * d + 14 ≤ 14 * (d + 1) ^ 3 := by
      nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hd0]
    have k4 : (1 : ℝ) ≤ (d + 1) ^ 3 := one_le_pow₀ (by linarith)
    have k5 : ((d : ℝ) + 1) ^ 3 * 1 * 1 ≤ (d + 1) ^ 3 * (K + 1) ^ 2 * (a + ℓ + 1) := by gcongr
    linarith
  have h2 : dkCost L (K + q) b ℓ ≤ 1000 * (L + K + q + 1) ^ 6 * (b + ℓ + 1) := by
    rw [dkCost, show (L : ℝ) + (K + q : ℕ) + 1 = L + K + q + 1 by push_cast; ring]
    gcongr
    norm_num
  have h3 : (N : ℝ) + 10 ≤ 200 * (d + 1) ^ 3 * (K + 1) ^ 2 * (a + ℓ + 1) +
      1000 * (L + K + q + 1) ^ 6 * (b + ℓ + 1) := by
    rw [brCost] at hN; linarith
  have h4 : (((M * Q * (N + 2 + 1) + 1) + ((M * (N + 2 + 1) + 1) + 5) : ℕ) : ℝ) ≤
      M * (Q + 1) * (N + 10) := by
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M) hQ0]
  exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **Cost of one CT-QMC run.** Consider a family `Ω` of instances with bright Hamiltonians `H_b`
    (`‖H_b‖ ≤ Λ`), dark one-particle matrices `h` (`‖h‖ ≤ J`), inverse temperatures `β ≤ B`,
    insertions `X_b ⊗ a♯(v_b)` with `‖X_b‖ ≤ 1`, `∑ |v_b|² ≤ 1`, and an observable
    `∑_s O₁ s ⊗ (word of at most q dark operators)` with `‖O₁ s‖ ≤ C`. Let the configuration `i < M`
    have the same indices `sh i` (at most `K`) at every instance, with weights of constant sign, and
    ordered times. At all instances where `d/2 < Ȳ` (`hgood`) one program computes `muHat` to
    accuracy `ε` from `D.inp`, in at most `runCost` steps with
    `ℓ = log (84 (Q C + 1)² / (g² ε))`, `g` a lower bound of the gap `d = (15/16) e^{-2βW}`.
    The inputs are `β`, the entries of the arrays and the jump times. The configuration values and
    `Z_ref` are computed in the program; the weights and the constant `shift` are not used. The
    kinds of the dark operators, the indices `sh i` and the signs `σ` do not vary over `Ω`. -/
theorem cost_run (D : RunArr Ω n ν L R) (c : ℕ → Ω → Cfg R) (M : ℕ) (sh : ℕ → List (Fin R))
    (σ : Fin R → SignType) {Λ J B g ε : ℝ} {K q C : ℕ} (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : ∀ y, 0 ≤ D.β y)
    (hβ : ∀ y, D.β y ≤ B) (hHb : ∀ y, (D.Hb y).IsHermitian) (hHbΛ : ∀ y, ‖D.Hb y‖ ≤ Λ)
    (hh : ∀ y, (D.h y).IsHermitian) (hhJ : ∀ y, ‖D.h y‖ ≤ J)
    (hX : ∀ b y, ‖D.X b y‖ ≤ 1) (hv : ∀ b y, ∑ k, ‖D.v b y k‖ ^ 2 ≤ 1)
    (hO : ∀ s y, ‖D.O₁ s y‖ ≤ C) (hwd : ∀ s, ∀ x ∈ D.wd s, ∀ y, ∑ k, ‖x.2 y k‖ ^ 2 ≤ 1)
    (hq : ∀ s, (D.wd s).length ≤ q) (hsh : ∀ i < M, ∀ y, List.ofFn (c i y).2.1 = sh i)
    (hK : ∀ i < M, (sh i).length ≤ K)
    (hsim : ∀ i < M, ∀ y, (c i y).2.2 ∈ simplex (c i y).1 (D.β y))
    (hσ : ∀ i < M, ∀ b ∈ sh i, ∀ y, SignType.sign (D.w y b) = σ b)
    (hgap : ∀ y, g ≤ gap (D.β y) (D.w y))
    (hgood : ∀ y, gap (D.β y) (D.w y) / 2 < empMean (D.A y) (D.U y) (D.w y) (D.β y) 1 c M y) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (D.inp c M sh) {z} k ∧
      (k : ℝ) ≤ runCost (Fintype.card n) L K q (Fintype.card ν) M (B * Λ) (B * J)
        (Real.log (84 * (Fintype.card ν * C + 1) ^ 2 / (g ^ 2 * ε))) ∧
      ∀ y, ‖z y - (muHat (D.A y) (D.U y) (D.w y) (D.β y) (D.O y) c M y : ℂ)‖ ≤ ε := by
  classical
  set S := D.inp c M sh with hS
  have iβ : (fun y => (D.β y : ℂ)) ∈ S := .inl rfl
  have iH : mEnt D.Hb ⊆ S := fun z hz => .inr (.inl hz)
  have ih : mEnt D.h ⊆ S := fun z hz => .inr (.inr (.inl hz))
  have iX : ∀ b, mEnt (D.X b) ⊆ S := fun b z hz => .inr (.inr (.inr (.inl ⟨b, hz⟩)))
  have iv : ∀ b, vEnt (D.v b) ⊆ S := fun b z hz => .inr (.inr (.inr (.inr (.inl ⟨b, hz⟩))))
  have iO : ∀ s, mEnt (D.O₁ s) ⊆ S := fun s z hz =>
    .inr (.inr (.inr (.inr (.inr (.inl ⟨s, hz⟩)))))
  have iw : ∀ s, ∀ x ∈ D.wd s, vEnt x.2 ⊆ S := fun s x hx z hz =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, x, hx, hz⟩))))))
  have iτ : ∀ i < M, ∀ j < (sh i).length, (fun y => (cfgTime (c i y) j : ℂ)) ∈ S :=
    fun i hi j hj => .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, j, hj, rfl⟩))))))
  set P : ℝ := Fintype.card ν * C + 1 with hP
  have hC0 : (0 : ℝ) ≤ C := C.cast_nonneg
  have hν0 : (0 : ℝ) ≤ Fintype.card ν := Nat.cast_nonneg _
  have hP1 : 1 ≤ P := by rw [hP]; linarith [mul_nonneg hν0 hC0]
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  set e : ℝ := g ^ 2 * ε / (84 * P ^ 2) with he
  have he0 : 0 < e := by positivity
  have hge : g ^ 2 * ε ≤ 1 := by
    have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    nlinarith
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  have hℓe : Real.log (84 * P ^ 2 / (g ^ 2 * ε)) = Real.log (1 / e) := by rw [he, one_div_div]
  have hℓ : 0 ≤ Real.log (1 / e) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  rw [hℓe]
  have ha := mul_nonneg hB hΛ
  have hb := mul_nonneg hB hJ
  -- no instances
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨y₀⟩⟩
  · refine ⟨fun y => (D.β y : ℂ), 0, .of_subset (sub_single.mpr iβ) 0, ?_, fun y => hΩ.elim y⟩
    unfold runCost; positivity
  have hgap0 : ∀ y, 0 < gap (D.β y) (D.w y) := fun y => hg.trans_le (hgap y)
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · have := hgood y₀
      simp only [empMean, sampleMean, Finset.range_zero, Finset.sum_empty, zero_div] at this
      linarith [hgap0 y₀]
    · exact h
  have hn : Nonempty n := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hgood y₀
    simp only [empMean, sampleMean, sample, Matrix.trace, Finset.univ_eq_empty,
      Finset.sum_empty, Complex.zero_re, div_zero, Finset.sum_const_zero, zero_div] at this
    linarith [hgap0 y₀]
  set d := Fintype.card n
  set TB : ℝ := brCost d K (B * Λ) (Real.log (1 / e)) +
    dkCost L (K + q) (B * J) (Real.log (1 / e)) + (d * d + 4) with hTB
  set N := ⌊TB⌋₊
  have hTB0 : 0 ≤ TB := by rw [hTB, brCost, dkCost]; positivity
  have hZpos : ∀ y, 0 < D.Z y := fun y => mul_pos (partition_pos (hHb y) (hβ0 y)).1
    (partition_pos (quad_herm (hh y)) (hβ0 y)).1
  -- the value of a product term without the factor `e^{-β shift}`
  set V : (Ω → Matrix n n ℂ) → List (Bool × (Ω → Fin L → ℂ)) → ℕ → Ω → ℂ := fun X w i y =>
    trace (X y * chainL (D.Hb y) (D.β y) (inst (D.bList (c i) (sh i)) y)) *
      trace (chainL (quad (D.h y)) (D.β y) (dkInst (D.dList (c i) (sh i) w) y)) with hV
  have hval : ∀ i < M, ∀ y, ∀ (X : Ω → Matrix n n ℂ) (w : List (Bool × (Ω → Fin L → ℂ))),
      cfgValue (D.A y) (D.U y) (D.β y) (X y ⊗ₖ (w.map fun x => dkMat x.1 (x.2 y)).prod) (c i y) =
        (Real.exp (-(D.β y * D.shift y)) : ℂ) * V X w i y := fun i hi y X w =>
    D.cfgValue_eq (c i) (sh i) y (hsh i hi y) (X y) w
  have term : ∀ (X : Ω → Matrix n n ℂ) (w : List (Bool × (Ω → Fin L → ℂ))) (C' : ℕ),
      (∀ y, ‖X y‖ ≤ 1) → Computes S (mEnt X) (d * d + 1) → w.length ≤ q →
      (∀ x ∈ w, ∀ y, ∑ k, ‖x.2 y k‖ ^ 2 ≤ 1) → (∀ x ∈ w, vEnt x.2 ⊆ S) → ∀ i : Fin M,
      ∃ z : Ω → ℂ, Computes S {z} N ∧ ∀ y, ‖z y - C' * V X w i y‖ ≤ 7 * C' * e * D.Z y ∧
        ‖(C' : ℂ) * V X w i y‖ ≤ C' * D.Z y := by
    intro X w C' hX1 cX hw1 hw2 hw3 i
    have hi := i.2
    obtain ⟨z, k, h1, h2, h3⟩ := cost_pair (S := S) (K := K) (m := K + q)
      (D.bList (c i) (sh i)) (D.dList (c i) (sh i) w)
      (by rw [RunArr.bList, List.length_ofFn]; exact hK i hi)
      (by
        rw [RunArr.dList, List.length_append, List.length_map, List.length_ofFn]
        have := hK i hi; omega)
      D.Hb X D.h D.β C' hΛ hJ hB he0 he1 hHb hHbΛ hh hhJ hβ0 hβ
      (fun y => D.desc_bList (hsh i hi y) (hβ0 y) (hsim i hi y))
      (fun y => D.desc_dList (hsh i hi y) (hβ0 y) (hsim i hi y) w) hX1
      (fun x hx y => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx; exact hX _ y)
      (fun x hx y => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx; exact hw2 x' hx' y
        · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx; exact hv _ y)
      iH cX ih iβ
      (fun x hx => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx; exact ⟨iτ i hi j j.2, iX _⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx; exact ⟨iβ, hw3 x' hx'⟩
        · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hx; exact ⟨iτ i hi j j.2, iv _⟩)
    exact ⟨z, h1.le (Nat.le_floor h2), h3⟩
  -- the terms of the numerator and of the denominator
  set X₁ : ν → Ω → Matrix n n ℂ := fun s y => ((1 / C : ℚ) : ℂ) • D.O₁ s y with hX₁
  have hX₁n : ∀ s y, ‖X₁ s y‖ ≤ 1 := fun s y => by
    simp only [hX₁]
    rw [norm_smul]
    have h1 : ‖((1 / C : ℚ) : ℂ)‖ = 1 / C := by push_cast; simp
    rw [h1, one_div, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hO s y) hC0
  have hX₁s : ∀ s y, (C : ℂ) • X₁ s y = D.O₁ s y := fun s y => by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · have := hO s y
      rw [h0, Nat.cast_zero] at this
      have h2 := norm_le_zero_iff.mp this
      rw [h2, h0]; simp
    · have h1 : (C : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [hX₁]
      rw [smul_smul]; push_cast; rw [mul_one_div_cancel h1, one_smul]
  choose zO cO eO using fun (i : Fin M) (s : ν) => term (X₁ s) (D.wd s) C (hX₁n s)
    (smul_mEnt_cost (iO s) _) (hq s) (hwd s) (iw s) i
  choose z₁ c₁ e₁ using fun i : Fin M => term (fun _ => 1) [] 1 (fun _ => norm_one_matrix_le)
    one_mEnt_cost (Nat.zero_le _) (by simp) (by simp) i
  -- signs
  set sg : Fin M → ℤ := fun i => (-1) ^ (sh i).length * ((sh i).map fun b => (σ b : ℤ)).prod
  have hsg : ∀ (i : Fin M) y, CTQMC.sgn (D.w y) (c i y).1 (c i y).2.1 = (sg i : ℝ) := fun i y =>
    sgn_cfg (D.w y) σ (c i y) (sh i) (hsh i i.2 y) fun b hb => hσ i i.2 b hb y
  have hsg1 : ∀ i : Fin M, |((sg i : ℤ) : ℝ)| ≤ 1 := fun i => by
    rw [← hsg i y₀]; exact abs_sgn_le _ _ _
  have csg : ∀ (i : Fin M) (S' : Set (Ω → ℂ)), Computes S' {fun _ => ((sg i : ℤ) : ℂ)} 1 :=
    fun i S' => cost_gauss (intCast_mem gauss _)
  -- the exact means
  have hO' : ∀ (i : Fin M) y, cfgValue (D.A y) (D.U y) (D.β y) (D.O y) (c i y) =
      (Real.exp (-(D.β y * D.shift y)) : ℂ) * ∑ s, (C : ℂ) * V (X₁ s) (D.wd s) i y := by
    intro i y
    rw [RunArr.O, cfgValue_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hval i i.2 y (D.O₁ s) (D.wd s)]
    congr 1
    simp only [hV]
    rw [← hX₁s s y, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc]
  have h1' : ∀ (i : Fin M) y, cfgValue (D.A y) (D.U y) (D.β y) 1 (c i y) =
      (Real.exp (-(D.β y * D.shift y)) : ℂ) * (((1 : ℕ) : ℂ) * V (fun _ => 1) [] i y) := by
    intro i y
    rw [Nat.cast_one, one_mul, ← hval i i.2 y (fun _ => 1) []]
    simp
  have hmean : ∀ (X : Matrix (n × Finset (Fin L)) (n × Finset (Fin L)) ℂ) (W : Fin M → ℂ) y,
      (∀ i : Fin M, cfgValue (D.A y) (D.U y) (D.β y) X (c i y) =
        (Real.exp (-(D.β y * D.shift y)) : ℂ) * W i) →
      empMean (D.A y) (D.U y) (D.w y) (D.β y) X c M y =
        (∑ i, (sg i : ℝ) * (W i).re / D.Z y) / M := by
    intro X W y hW
    rw [empMean, sampleMean, ← Fin.sum_univ_eq_sum_range
      (fun i => sample (D.A y) (D.U y) (D.w y) (D.β y) X (c i y)) M]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.sample_eq y (hHb y) (hh y) (hβ0 y) (hW i), hsg i y]
  -- the program
  set NO : Ω → ℂ := fun y => ∑ p : Fin M × ν, ((sg p.1 : ℤ) : ℂ) * zO p.1 p.2 y with hNO
  set N₁ : Ω → ℂ := fun y => ∑ i : Fin M, ((sg i : ℤ) : ℂ) * z₁ i y with hN₁
  have cNO : Computes S {NO} (M * Fintype.card ν * (N + 2 + 1) + 1) := by
    have := cost_sum (S := S) Finset.univ (f := fun (p : Fin M × ν) y =>
      ((sg p.1 : ℤ) : ℂ) * zO p.1 p.2 y) (k := N + 2) fun p _ =>
        ((csg p.1 S).mul (cO p.1 p.2)).le (by omega)
    rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  have cN₁ : Computes S {N₁} (M * (N + 2 + 1) + 1) := by
    have := cost_sum (S := S) Finset.univ (f := fun (i : Fin M) y =>
      ((sg i : ℤ) : ℂ) * z₁ i y) (k := N + 2) fun i _ => ((csg i S).mul (c₁ i)).le (by omega)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have key : ∀ y, 0 < (N₁ y).re ∧
      |(NO y).re / (N₁ y).re - muHat (D.A y) (D.U y) (D.w y) (D.β y) (D.O y) c M y| ≤ ε := by
    intro y
    have hZ := hZpos y
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have mO := hmean (D.O y) (fun i => ∑ s, (C : ℂ) * V (X₁ s) (D.wd s) i y) y fun i => hO' i y
    have m1 := hmean 1 (fun i => ((1 : ℕ) : ℂ) * V (fun _ => 1) [] i y) y fun i => h1' i y
    have hy := hgood y
    rw [muHat, ite_eq_left hy, mO, m1]
    rw [m1] at hy
    have rO : (NO y).re = ∑ i : Fin M, (sg i : ℝ) * (∑ s, zO i s y).re := by
      rw [hNO]
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.re_sum]
    have r1 : (N₁ y).re = ∑ i : Fin M, (sg i : ℝ) * (z₁ i y).re := by
      rw [hN₁, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    have errO := mean_err hM hZ (fun i => (sg i : ℝ)) hsg1 (fun i => ∑ s, zO i s y)
      (fun i => ∑ s, (C : ℂ) * V (X₁ s) (D.wd s) i y) (t := 7 * P * e) fun i => by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => (eO i s y).1).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card ν : ℝ) * (7 * C * e * D.Z y) =
            7 * (Fintype.card ν * C) * e * D.Z y := by ring
        rw [this]
        gcongr
        rw [hP]; linarith
    have err1 := mean_err hM hZ (fun i => (sg i : ℝ)) hsg1 (fun i => z₁ i y)
      (fun i => ((1 : ℕ) : ℂ) * V (fun _ => 1) [] i y) (t := 7 * P * e) fun i => by
        refine (e₁ i y).1.trans ?_
        rw [Nat.cast_one]
        gcongr
    have absO := mean_abs_le (P := P) (by linarith) hZ (fun i => (sg i : ℝ)) hsg1
      (fun i => ∑ s, (C : ℂ) * V (X₁ s) (D.wd s) i y) fun i => by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => (eO i s y).2).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        gcongr
        rw [hP]; linarith
    rw [← rO] at errO
    rw [← r1] at err1
    obtain ⟨k1, k2⟩ := ratio_err hg hg1 hP1 hε hε1 absO (by linarith [hgap y]) errO err1
    have hMZ : 0 < M * D.Z y := mul_pos hM0 hZ
    refine ⟨(div_pos_iff_of_pos_right hMZ).mp k1, ?_⟩
    rwa [div_div_div_cancel_right₀ hMZ.ne'] at k2
  have hre : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.add_conj]
  have hne : ∀ y, N₁ y + star (N₁ y) ≠ 0 := fun y => by
    rw [hre, Complex.ofReal_ne_zero]
    exact (mul_pos two_pos (key y).1).ne'
  have comp := cNO.bind fun S₁ s1 g1 => (cN₁.mono s1 subset_rfl le_rfl).bind fun S₂ s2 g2 =>
    (Computes.op (.conj (s2 (sub_single.mp g1)))).bind fun S₃ s3 g3 =>
    (cost_add (s3 (s2 (sub_single.mp g1))) (sub_single.mp g3)).bind fun S₄ s4 g4 =>
    (Computes.op (.conj (s4 (s3 (sub_single.mp g2))))).bind fun S₅ s5 g5 =>
    (cost_add (s5 (s4 (s3 (sub_single.mp g2)))) (sub_single.mp g5)).bind fun S₆ s6 g6 =>
    Computes.op (.div (s6 (s5 (sub_single.mp g4))) (sub_single.mp g6) hne)
  refine ⟨_, _, comp, ?_, fun y => ?_⟩
  · exact runCost_ge ha hb hℓ hM (Nat.floor_le hTB0)
  · show ‖(NO y + star (NO y)) / (N₁ y + star (N₁ y)) - _‖ ≤ ε
    rw [hre, hre, ← Complex.ofReal_div, mul_div_mul_left _ _ two_ne_zero, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (key y).2

end Run

/-! ## Runs with a fixed branch -/

section Branch

variable {Ω n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] {L R : ℕ}

/-- The estimate is `0` if the mean of the denominator samples is too small. -/
lemma muHat_bad {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℂ}
    {U : Fin R → Matrix k k ℂ} {v : Fin R → ℝ} {β : ℝ} {O : Matrix k k ℂ} {c : ℕ → Ω → Cfg R}
    {M : ℕ} {y : Ω} (h : ¬ gap β v / 2 < empMean A U v β 1 c M y) : muHat A U v β O c M y = 0 :=
  ite_eq_right h

/-- **Cost of one run with a fixed branch.** As `cost_run`, on a family where the test `d/2 < Ȳ` has
    the same answer `br` at every instance: one program computes `muHat` to accuracy `ε`, with one
    step more. -/
theorem cost_run_branch (D : RunArr Ω n ν L R) (c : ℕ → Ω → Cfg R) (M : ℕ)
    (sh : ℕ → List (Fin R)) (σ : Fin R → SignType) {Λ J B g ε : ℝ} {K q C : ℕ} (hΛ : 0 ≤ Λ)
    (hJ : 0 ≤ J) (hB : 0 ≤ B) (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : ∀ y, 0 ≤ D.β y) (hβ : ∀ y, D.β y ≤ B) (hHb : ∀ y, (D.Hb y).IsHermitian)
    (hHbΛ : ∀ y, ‖D.Hb y‖ ≤ Λ) (hh : ∀ y, (D.h y).IsHermitian) (hhJ : ∀ y, ‖D.h y‖ ≤ J)
    (hX : ∀ b y, ‖D.X b y‖ ≤ 1) (hv : ∀ b y, ∑ k, ‖D.v b y k‖ ^ 2 ≤ 1)
    (hO : ∀ s y, ‖D.O₁ s y‖ ≤ C) (hwd : ∀ s, ∀ x ∈ D.wd s, ∀ y, ∑ k, ‖x.2 y k‖ ^ 2 ≤ 1)
    (hq : ∀ s, (D.wd s).length ≤ q) (hsh : ∀ i < M, ∀ y, List.ofFn (c i y).2.1 = sh i)
    (hK : ∀ i < M, (sh i).length ≤ K)
    (hsim : ∀ i < M, ∀ y, (c i y).2.2 ∈ simplex (c i y).1 (D.β y))
    (hσ : ∀ i < M, ∀ b ∈ sh i, ∀ y, SignType.sign (D.w y b) = σ b)
    (hgap : ∀ y, g ≤ gap (D.β y) (D.w y)) (br : Prop)
    (hbr : ∀ y, gap (D.β y) (D.w y) / 2 < empMean (D.A y) (D.U y) (D.w y) (D.β y) 1 c M y ↔ br) :
    ∃ (z : Ω → ℂ) (k : ℕ), Computes (D.inp c M sh) {z} k ∧
      (k : ℝ) ≤ runCost (Fintype.card n) L K q (Fintype.card ν) M (B * Λ) (B * J)
        (Real.log (84 * (Fintype.card ν * C + 1) ^ 2 / (g ^ 2 * ε))) + 1 ∧
      ∀ y, ‖z y - (muHat (D.A y) (D.U y) (D.w y) (D.β y) (D.O y) c M y : ℂ)‖ ≤ ε := by
  by_cases hb : br
  · obtain ⟨z, k, h1, h2, h3⟩ := cost_run D c M sh σ hΛ hJ hB hg hg1 hε hε1 hβ0 hβ hHb hHbΛ hh hhJ
      hX hv hO hwd hq hsh hK hsim hσ hgap fun y => (hbr y).mpr hb
    exact ⟨z, k, h1, h2.trans (by linarith), h3⟩
  · refine ⟨fun _ => 0, 1, cost_zero, ?_, fun y => ?_⟩
    · have h0 : 0 ≤ Real.log (84 * (Fintype.card ν * (C : ℝ) + 1) ^ 2 / (g ^ 2 * ε)) := by
        refine Real.log_nonneg ?_
        rw [le_div_iff₀ (by positivity)]
        have h1 : g ^ 2 * ε ≤ 1 := by
          have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
          nlinarith
        have h2 : (1 : ℝ) ≤ (Fintype.card ν * C + 1) ^ 2 :=
          one_le_pow₀ (le_add_of_nonneg_left (by positivity))
        linarith
      have h3 := mul_nonneg hB hΛ
      have h4 := mul_nonneg hB hJ
      have : 0 ≤ runCost (Fintype.card n) L K q (Fintype.card ν) M (B * Λ) (B * J)
          (Real.log (84 * (Fintype.card ν * (C : ℝ) + 1) ^ 2 / (g ^ 2 * ε))) := by
        unfold runCost; positivity
      push_cast; linarith
    · rw [muHat_bad fun h => hb ((hbr y).mp h)]
      simpa using hε.le

end Branch
end ImpurityComplexity.Jiang
