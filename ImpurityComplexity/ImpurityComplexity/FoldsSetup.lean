import ImpurityComplexity.FoldsModes

/-!
# The impurity model on several folds as a system with modes

`JF` embeds states of the impurity on `P + 1` folds into states of impurity and bath: it adds the
ring of the bath, with the signs that move all impurity operators to one side. `setupF` is the
resulting `Setup`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix NormedSpace Thermofield Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

section ring
variable {n : Type*} [Fintype n] [DecidableEq n] {P : ℕ}

/-- A ring of unit links is supported on matching indices. -/
lemma gg_ne {Y : Matrix n n ℂ} {q : Fin (P + 1) → n × n} (h : gg Y (fun _ => 1) q ≠ 0) :
    Y (q 0).1 (q (Fin.last P)).2 ≠ 0 ∧ ∀ k : Fin P, (q k.succ).1 = (q k.castSucc).2 := by
  refine ⟨left_ne_zero_of_mul h, fun k => ?_⟩
  by_contra h2
  exact right_ne_zero_of_mul h (Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne h2))

end ring

variable {m L : ℕ} (D : DiscreteModel m L) (β : ℝ) {P : ℕ}

/-- States of the impurity on one fold. -/
abbrev IS (m : ℕ) := Finset (Fin m) × Finset (Fin m)
/-- States of the bath on one fold. -/
abbrev BS (L : ℕ) := Finset (Fin L) × Finset (Fin L)

/-- Impurity part. -/
def ip (x : Occ m L × Occ m L) : IS m := (x.1.1, x.2.1)
/-- Bath part. -/
def bp (x : Occ m L × Occ m L) : BS L := (x.1.2, x.2.2)

/-- Sign of a set. -/
def pm {κ : Type*} (S : Finset κ) : ℂ := (-1) ^ S.card

lemma pm_sq {κ : Type*} (S : Finset κ) : pm S * pm S = 1 := by
  rw [pm, ← mul_pow]; simp

/-- Bath parity of one fold. -/
def sb (b : BS L) : ℂ := pm b.1 * pm b.2

lemma sb_sq (b : BS L) : sb b * sb b = 1 := by
  rw [sb]; linear_combination pm b.2 * pm b.2 * pm_sq b.1 + pm_sq b.2

/-- Bath parity of the folds before `k`. -/
def Bk (b : Fin (P + 1) → BS L) (k : Fin (P + 1)) : ℂ := ∏ j, if j < k then sb (b j) else 1

lemma Bk_sq (b : Fin (P + 1) → BS L) (k : Fin (P + 1)) : Bk b k * Bk b k = 1 := by
  rw [Bk, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by split_ifs <;> simp [sb_sq]

lemma Bk_zero (b : Fin (P + 1) → BS L) : Bk b 0 = 1 := by simp [Bk]

lemma Bk_succ (b : Fin (P + 1) → BS L) (k : Fin P) :
    Bk b k.succ = Bk b k.castSucc * sb (b k.castSucc) := by
  have : sb (b k.castSucc) = ∏ j, if j = k.castSucc then sb (b j) else 1 := by simp
  rw [this, Bk, Bk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : j < k.succ ↔ j ≤ k.castSucc := Fin.le_castSucc_iff.symm
  rcases lt_trichotomy j k.castSucc with h1 | h1 | h1
  · simp [h, h1, h1.le, h1.ne]
  · subst h1; simp
  · simp [h, not_le.mpr h1, not_lt.mpr h1.le, h1.ne']

lemma prod_sb (b : Fin (P + 1) → BS L) :
    ∏ j, sb (b j) = Bk b (Fin.last P) * sb (b (Fin.last P)) := by
  have : sb (b (Fin.last P)) = ∏ j, if j = Fin.last P then sb (b j) else 1 := by simp
  rw [this, Bk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases (Fin.le_last j).eq_or_lt with h | h
  · subst h; simp
  · simp [h, h.ne]

/-- Sign that moves the impurity of fold `k` past the bath. -/
def ww (b : Fin (P + 1) → BS L) (k : Fin (P + 1)) (i : IS m) : ℂ :=
  Bk b k ^ i.1.card * (Bk b k * sb (b k)) ^ i.2.card

/-- Adding the bath. -/
noncomputable def JF (P : ℕ) : Matrix (Fin (P + 1) → Occ m L × Occ m L) (Fin (P + 1) → IS m) ℂ :=
  fun q q' => gg (ρb D β) (fun _ => 1) (fun k => bp (q k)) *
    ∏ k, ww (fun k => bp (q k)) k (ip (q k)) * (1 : Matrix (IS m) (IS m) ℂ) (ip (q k)) (q' k)

lemma ρb_ne {S T : Finset (Fin L)} (h : ρb D β S T ≠ 0) : S = T := by
  by_contra h2; exact h (diagonal_apply_ne _ h2)

section support
variable {b : Fin (P + 1) → BS L} (h : gg (ρb D β) (fun _ => 1) b ≠ 0)
include h

lemma Bk_ring (k : Fin (P + 1)) : Bk b k = pm (b 0).1 * pm (b k).1 := by
  obtain ⟨-, h2⟩ := gg_ne h
  induction k using Fin.induction with
  | zero => rw [Bk_zero, pm_sq]
  | succ k ih =>
    rw [Bk_succ, ih, h2, sb]
    linear_combination pm (b 0).1 * pm (b k.castSucc).2 * pm_sq (b k.castSucc).1

lemma Bk_ring' (k : Fin (P + 1)) : Bk b k * sb (b k) = pm (b 0).1 * pm (b k).2 := by
  rw [Bk_ring D β h, sb]
  linear_combination pm (b 0).1 * pm (b k).2 * pm_sq (b k).1

lemma Bk_last : Bk b (Fin.last P) * sb (b (Fin.last P)) = 1 := by
  rw [Bk_ring' D β h, ρb_ne D β (gg_ne h).1, pm_sq]

lemma prod_ww {i : Fin (P + 1) → IS m} (hi : gg (1 : IOp m) (fun _ => 1) i ≠ 0) :
    ∏ k, ww b k (i k) = 1 := by
  obtain ⟨-, i2⟩ := gg_ne hi
  simp only [ww]
  rw [Finset.prod_mul_distrib, Fin.prod_univ_succ,
    Fin.prod_univ_castSucc (f := fun k => (Bk b k * sb (b k)) ^ (i k).2.card), Bk_last D β h, Bk_zero]
  simp only [one_pow, one_mul, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [i2, ← Bk_succ, ← mul_pow, Bk_sq, one_pow]

end support

/-! ## Operators and the embedding -/

/-- `N` acts on the impurity as `ν`, on the bath as a sign `s`. -/
def Splits (N : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ) (s : BS L → ℂ)
    (ν : Matrix (IS m) (IS m) ℂ) : Prop :=
  ∀ x y, N x y = s (bp x) * (1 : Matrix (BS L) (BS L) ℂ) (bp x) (bp y) * ν (ip x) (ip y)

lemma splits_one : Splits (1 : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ) (fun _ => 1) 1 := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  simp only [ip, bp, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> by_cases h4 : d = d' <;>
    simp [h1, h2, h3, h4]

lemma parity_apply {κ : Type*} [Fintype κ] [LinearOrder κ] (S T : Finset κ) :
    parity κ S T = pm S * (1 : Matrix (Finset κ) (Finset κ) ℂ) S T := by
  by_cases h : S = T
  · subst h; simp [parity, pm]
  · simp [parity, h]

lemma splits_sp : Splits (SQ m L) sb (sp (pp m)) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  show (pp m a a' * parity (Fin L) b b') * (pp m c' c * parity (Fin L) d' d) =
    (pm b * pm d) * (1 : Matrix (BS L) (BS L) ℂ) (b, d) (b', d') * (pp m a a' * pp m c' c)
  rw [parity_apply b b', parity_apply d' d]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : b = b' <;> by_cases h4 : d = d'
  · subst h2; subst h4; simp; ring
  · simp [h2, h4, Ne.symm h4]
  · simp [h2, h4]
  · simp [h2, h4]

lemma splits_sl (A : IOp m) : Splits (sl (imp A : Matrix (Occ m L) (Occ m L) ℂ)) (fun _ => 1) (sl A) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  show (A a a' * (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) b b') *
    (1 : Matrix (Occ m L) (Occ m L) ℂ) (c, d) (c', d') = 1 * (1 : Matrix (BS L) (BS L) ℂ) (b, d) (b', d') *
    (A a a' * (1 : IOp m) c c')
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> by_cases h4 : d = d' <;> simp [h2, h3, h4]

lemma splits_sr (A : IOp m) : Splits (sr (imp A : Matrix (Occ m L) (Occ m L) ℂ)) (fun _ => 1) (sr A) := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  show (1 : Matrix (Occ m L) (Occ m L) ℂ) (a, b) (a', b') *
    (A c' c * (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) d' d) =
    1 * (1 : Matrix (BS L) (BS L) ℂ) (b, d) (b', d') * ((1 : IOp m) a a' * A c' c)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : b = b' <;> by_cases h3 : a = a' <;> by_cases h4 : d = d' <;>
    simp [h2, h3, h4, eq_comm]

lemma Splits.mul {N N' : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ} {s s' : BS L → ℂ}
    {ν ν' : Matrix (IS m) (IS m) ℂ} (h : Splits N s ν) (h' : Splits N' s' ν') :
    Splits (N * N') (fun b => s b * s' b) (ν * ν') := by
  intro x y
  let e : IS m × BS L ≃ Occ m L × Occ m L :=
    ⟨fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2)), fun x => (ip x, bp x), fun _ => rfl, fun _ => rfl⟩
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ b, N x (e (i, b)) * N' (e (i, b)) y =
      (s (bp x) * (1 : Matrix (BS L) (BS L) ℂ) (bp x) b * ν (ip x) i) *
        (s' b * (1 : Matrix (BS L) (BS L) ℂ) b (bp y) * ν' i (ip y)) := by
    intro b; rw [h, h']; rfl
  simp only [h1]
  rw [Finset.sum_eq_single (bp x)]
  · simp; ring
  · intro b _ hb; simp [hb.symm]
  · simp

/-- The bath sign of an external operator. -/
def sE (left o : Bool) (b : BS L) : ℂ := if left = false ∧ o = true then sb b else 1

lemma splits_Eop (A : IOp m) (left o : Bool) : Splits (Eop L A left o) (sE left o) (eo A left o) := by
  cases left
  · cases o
    · have : sE (L := L) false false = fun _ => 1 := by funext b; simp [sE]
      rw [this]; exact splits_sr A
    · have : sE (L := L) false true = fun b => sb b * 1 := by funext b; simp [sE]
      rw [this]; exact splits_sp.mul (splits_sr A)
  · have : sE (L := L) true o = fun _ => 1 := by funext b; simp [sE]
    rw [this]; exact splits_sl A

/-- Products of split operators pass the embedding. -/
lemma Pr_JF {N : Fin (P + 1) → Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ}
    {s : Fin (P + 1) → BS L → ℂ} {ν : Fin (P + 1) → Matrix (IS m) (IS m) ℂ}
    (h : ∀ j, Splits (N j) (s j) (ν j))
    (c : (Fin (P + 1) → BS L) → Fin (P + 1) → ℂ)
    (h1 : ∀ b j x y, ν j x y * ww b j y = c b j * (ww b j x * ν j x y))
    (h2 : ∀ b, gg (ρb D β) (fun _ => 1) b ≠ 0 → ∏ j, s j (b j) * c b j = 1) :
    Pr N * JF D β P = JF D β P * Pr ν := by
  ext q q'
  set b : Fin (P + 1) → BS L := fun k => bp (q k) with hb
  have e1 : (Pr N * JF D β P) q q' = gg (ρb D β) (fun _ => 1) b *
      ∏ j, s j (b j) * (ν j (ip (q j)) (q' j) * ww b j (q' j)) := by
    have t : ∀ q'' : Fin (P + 1) → Occ m L × Occ m L, Pr N q q'' * JF D β P q'' q' =
        gg (ρb D β) (fun _ => 1) b * ∏ j, s j (b j) *
          (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp (q'' j)) * ν j (ip (q j)) (ip (q'' j)) *
          (ww b j (ip (q'' j)) * (1 : Matrix (IS m) (IS m) ℂ) (ip (q'' j)) (q' j)) := by
      intro q''
      have a1 : Pr N q q'' = ∏ j, s j (b j) * (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp (q'' j)) *
          ν j (ip (q j)) (ip (q'' j)) := Finset.prod_congr rfl fun j _ => h j _ _
      by_cases hq : (fun k => bp (q'' k)) = b
      · rw [a1, JF, hq, Finset.prod_mul_distrib (f := fun j => s j (b j) *
          (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp (q'' j)) * ν j (ip (q j)) (ip (q'' j)))]
        ring
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
        have hj' : (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp (q'' j)) = 0 :=
          Matrix.one_apply_ne (Ne.symm hj)
        rw [a1, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj']; ring),
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj']; ring), zero_mul, mul_zero]
    rw [Matrix.mul_apply]
    simp only [t, ← Finset.mul_sum]
    congr 1
    rw [sum_prod_pi fun (j : Fin (P + 1)) (x : Occ m L × Occ m L) => s j (b j) *
          (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp x) * ν j (ip (q j)) (ip x) *
          (ww b j (ip x) * (1 : Matrix (IS m) (IS m) ℂ) (ip x) (q' j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    let e : IS m × BS L ≃ Occ m L × Occ m L :=
      ⟨fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2)), fun x => (ip x, bp x), fun _ => rfl, fun _ => rfl⟩
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (q' j)]
    · rw [Finset.sum_eq_single (b j)]
      · show s j (b j) * (1 : Matrix (BS L) (BS L) ℂ) (b j) (b j) * ν j (ip (q j)) (q' j) *
          (ww b j (q' j) * (1 : Matrix (IS m) (IS m) ℂ) (q' j) (q' j)) = _
        simp; ring
      · intro x _ hx
        have : (1 : Matrix (BS L) (BS L) ℂ) (b j) (bp (e (q' j, x))) = 0 :=
          Matrix.one_apply_ne (Ne.symm hx)
        rw [this]; ring
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun x _ => ?_
      have : (1 : Matrix (IS m) (IS m) ℂ) (ip (e (i, x))) (q' j) = 0 := Matrix.one_apply_ne hi
      rw [this]; ring
    · simp
  have e2 : (JF D β P * Pr ν) q q' = gg (ρb D β) (fun _ => 1) b *
      ∏ j, ww b j (ip (q j)) * ν j (ip (q j)) (q' j) := by
    rw [Matrix.mul_apply]
    have t : ∀ i : Fin (P + 1) → IS m, JF D β P q i * Pr ν i q' = gg (ρb D β) (fun _ => 1) b *
        ∏ j, ww b j (ip (q j)) * (1 : Matrix (IS m) (IS m) ℂ) (ip (q j)) (i j) * ν j (i j) (q' j) := by
      intro i
      rw [Finset.prod_mul_distrib (f := fun j => ww b j (ip (q j)) *
        (1 : Matrix (IS m) (IS m) ℂ) (ip (q j)) (i j)), ← mul_assoc]; rfl
    simp only [t, ← Finset.mul_sum]
    congr 1
    rw [sum_prod_pi fun (j : Fin (P + 1)) (i : IS m) => ww b j (ip (q j)) *
      (1 : Matrix (IS m) (IS m) ℂ) (ip (q j)) i * ν j i (q' j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (ip (q j)) (fun i _ hi => by simp [hi.symm]) (by simp)]
    simp
  rw [e1, e2]
  by_cases hg : gg (ρb D β) (fun _ => 1) b = 0
  · rw [hg, zero_mul, zero_mul]
  · congr 1
    have := h2 b hg
    calc _ = (∏ j, s j (b j) * c b j) * ∏ j, ww b j (ip (q j)) * ν j (ip (q j)) (q' j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [h1]; ring
      _ = _ := by rw [this, one_mul]

lemma diag_comm {ν : Matrix (IS m) (IS m) ℂ} (h : ∀ x y, x ≠ y → ν x y = 0) (f : IS m → ℂ)
    (x y : IS m) : ν x y * f y = 1 * (f x * ν x y) := by
  by_cases hxy : x = y
  · subst hxy; ring
  · rw [h x y hxy]; ring

lemma sp_diag (x y : IS m) (h : x ≠ y) : sp (pp m) x y = 0 := by
  show parity (Fin m) x.1 y.1 * parity (Fin m) y.2 x.2 = 0
  by_cases h1 : x.1 = y.1
  · have h2 : y.2 ≠ x.2 := fun h2 => h (Prod.ext h1 h2.symm)
    rw [parity_apply y.2, Matrix.one_apply_ne h2]; ring
  · rw [parity_apply x.1, Matrix.one_apply_ne h1]; ring

lemma one_diag (x y : IS m) (h : x ≠ y) : (1 : Matrix (IS m) (IS m) ℂ) x y = 0 :=
  Matrix.one_apply_ne h

/-- An operator of parity `o` changes the occupation by a number of parity `o`. -/
lemma par_entry {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m)) {S T : Finset (Fin m)}
    (h : A S T ≠ 0) : pm S = sg o * pm T := by
  have := congrFun (congrFun hA S) T
  rw [Matrix.smul_apply, smul_eq_mul] at this
  have e1 : (pp m * A) S T = pm S * A S T := by
    rw [pp, parity, diagonal_mul]; rfl
  have e2 : (A * pp m) S T = A S T * pm T := by
    rw [pp, parity, mul_diagonal]; rfl
  rw [e1, e2] at this
  refine mul_right_cancel₀ h ?_
  rw [this]; ring

lemma pow_pm {κ : Type*} {e : ℂ} (he : e * e = 1) (S : Finset κ) : e ^ S.card = 1 ∧ e = 1 ∨
    e ^ S.card = pm S ∧ e = -1 := by
  rcases mul_self_eq_one_iff.mp he with h | h
  · left; simp [h]
  · right; rw [h]; exact ⟨rfl, rfl⟩

lemma pow_par {e : ℂ} (he : e * e = 1) {A : IOp m} {o : Bool}
    (hA : pp m * A = sg o • (A * pp m)) (S T : Finset (Fin m)) :
    A S T * e ^ T.card = (if o then e else 1) * (e ^ S.card * A S T) := by
  by_cases h : A S T = 0
  · rw [h]; ring
  have h1 := par_entry hA h
  have h2 : e ^ T.card = (if o then e else 1) * e ^ S.card := by
    rcases mul_self_eq_one_iff.mp he with h' | h'
    · subst h'; simp
    · subst h'
      show pm T = _ * pm S
      rw [h1]
      cases o
      · simp [sg]
      · simp [sg]
  rw [h2]; ring

lemma eo_ww {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m)) (left : Bool)
    (b : Fin (P + 1) → BS L) (j : Fin (P + 1)) (x y : IS m) :
    eo A left o x y * ww b j y =
      (if o then (if left then Bk b j else Bk b j * sb (b j)) else 1) *
        (ww b j x * eo A left o x y) := by
  have s1 := Bk_sq b j
  have s2 : (Bk b j * sb (b j)) * (Bk b j * sb (b j)) = 1 := by
    linear_combination sb (b j) * sb (b j) * s1 + sb_sq (b j)
  have hr : ∀ x y : IS m, sr A x y * ww b j y =
      (if o then Bk b j * sb (b j) else 1) * (ww b j x * sr A x y) := by
    intro x y
    show (1 : IOp m) x.1 y.1 * A y.2 x.2 * _ = _ * (_ * ((1 : IOp m) x.1 y.1 * A y.2 x.2))
    by_cases h1 : x.1 = y.1
    · have := pow_par s2 hA y.2 x.2
      have h3 : A y.2 x.2 * (Bk b j * sb (b j)) ^ y.2.card =
          (if o then Bk b j * sb (b j) else 1) * ((Bk b j * sb (b j)) ^ x.2.card * A y.2 x.2) := by
        cases o
        · simp only [Bool.false_eq_true, ite_false, one_mul] at this ⊢
          linear_combination -this
        · simp only [ite_true] at this ⊢
          calc _ = ((Bk b j * sb (b j)) * (Bk b j * sb (b j))) *
                ((Bk b j * sb (b j)) ^ y.2.card * A y.2 x.2) := by rw [s2]; ring
            _ = (Bk b j * sb (b j)) * (A y.2 x.2 * (Bk b j * sb (b j)) ^ x.2.card) := by
                rw [this]; ring
            _ = _ := by ring
      rw [ww, ww, ← h1]
      linear_combination (1 : IOp m) x.1 x.1 * Bk b j ^ x.1.card * h3
    · rw [Matrix.one_apply_ne h1]; ring
  cases left
  · cases o
    · exact hr x y
    · show (sp (pp m) * sr A) x y * _ = _ * (_ * (sp (pp m) * sr A) x y)
      have e : ∀ y, (sp (pp m) * sr A) x y = sp (pp m) x x * sr A x y := by
        intro y
        rw [Matrix.mul_apply, Finset.sum_eq_single x (fun z _ hz => by
          rw [sp_diag x z hz.symm, zero_mul]) (by simp)]
      rw [e]
      have := hr x y
      simp only [ite_true] at this
      simp only [ite_true, Bool.false_eq_true, ite_false]
      linear_combination sp (pp m) x x * this
  · show (A x.1 y.1 * (1 : IOp m) x.2 y.2) * _ = _ * (_ * (A x.1 y.1 * (1 : IOp m) x.2 y.2))
    by_cases h1 : x.2 = y.2
    · have := pow_par s1 hA x.1 y.1
      rw [ww, ww, ← h1]
      simp only [ite_true]
      linear_combination (1 : IOp m) x.2 x.2 * (Bk b j * sb (b j)) ^ x.2.card * this
    · rw [Matrix.one_apply_ne h1]; ring

/-- **External operators pass the embedding.** -/
theorem dr_JF {A : IOp m} {o : Bool} (hA : pp m * A = sg o • (A * pp m)) (left : Bool)
    (k : Fin (P + 1)) : dr (SQ m L) o k (Eop L A left o) * JF D β P =
      JF D β P * dr (sp (pp m)) o k (eo A left o) := by
  refine Pr_JF D β (s := fun j b => if j = k then sE left o b else if j < k ∧ o = true then sb b else 1)
    (fun j => ?_) (fun b j => if j = k then (if o then (if left then Bk b j else Bk b j * sb (b j))
      else 1) else 1) (fun b j x y => ?_) fun b _ => ?_
  · by_cases h : j = k
    · simp only [dc, h, ite_true]; exact splits_Eop A left o
    · by_cases h2 : j < k ∧ o = true
      · simp only [dc, h, h2, ite_true, ite_false]; exact splits_sp
      · simp only [dc, h, h2, ite_false]; exact splits_one
  · by_cases h : j = k
    · simp only [dc, h, ite_true]; exact eo_ww hA left b k x y
    · by_cases h2 : j < k ∧ o = true
      · simp only [dc, h, h2, ite_true, ite_false]
        exact diag_comm sp_diag _ _ _
      · simp only [dc, h, h2, ite_false]
        exact diag_comm one_diag _ _ _
  · have e : ∀ j, ((if j = k then sE left o (b j) else if j < k ∧ o = true then sb (b j) else 1) *
        if j = k then (if o then (if left then Bk b j else Bk b j * sb (b j)) else 1) else 1) =
        (if j < k then (if o then sb (b j) else 1) else 1) *
          if j = k then (if o then Bk b k else 1) else 1 := by
      intro j
      by_cases h : j = k
      · subst h
        have := sb_sq (b j)
        cases o <;> cases left <;> simp [sE]
        linear_combination Bk b j * this
      · by_cases h2 : j < k <;> cases o <;> simp [h, h2]
    simp only [e]
    rw [Finset.prod_mul_distrib]
    cases o
    · simp
    · have := Bk_sq b k
      simpa [Bk] using this

lemma Q_JF : Pr (fun _ : Fin (P + 1) => SQ m L) * JF D β P =
    JF D β P * Pr fun _ => sp (pp m) := by
  refine Pr_JF D β (s := fun _ => sb) (fun _ => splits_sp) (fun _ _ => 1)
    (fun b j x y => diag_comm sp_diag _ _ _) fun b hb => ?_
  simp only [mul_one]
  rw [prod_sb, Bk_last D β hb]

lemma JF_mulVec (v : (Fin (P + 1) → IS m) → ℂ) (q : Fin (P + 1) → Occ m L × Occ m L) :
    (JF D β P *ᵥ v) q = gg (ρb D β) (fun _ => 1) (fun k => bp (q k)) *
      (∏ k, ww (fun k => bp (q k)) k (ip (q k))) * v fun k => ip (q k) := by
  have h : (JF D β P *ᵥ v) q = ∑ i, JF D β P q i * v i := rfl
  rw [h, Finset.sum_eq_single fun k => ip (q k)]
  · simp only [JF, Matrix.one_apply_eq, mul_one]
  · intro i _ hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    have : ∏ k, ww (fun k => bp (q k)) k (ip (q k)) *
        (1 : Matrix (IS m) (IS m) ℂ) (ip (q k)) (i k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero])
    rw [JF, this]; ring
  · simp

/-- The ring of impurity and bath is the ring of the impurity with the bath added. -/
lemma cF_eq : cF D β P = JF D β P *ᵥ gg (1 : IOp m) fun _ => 1 := by
  funext q
  rw [JF_mulVec]
  have h : cF D β P q = gg (1 : IOp m) (fun _ => 1) (fun k => ip (q k)) *
      gg (ρb D β) (fun _ => 1) fun k => bp (q k) := by
    have e : ∀ x y : Occ m L, (1 : Matrix (Occ m L) (Occ m L) ℂ) x y =
        (1 : IOp m) x.1 y.1 * (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) x.2 y.2 := by
      intro x y
      have := one_kronecker_one (α := ℂ) (m := Finset (Fin m)) (n := Finset (Fin L))
      rw [← this]; rfl
    rw [cF, gg]
    simp only [e, Finset.prod_mul_distrib]
    show (1 : IOp m) _ _ * ρb D β _ _ * _ = (1 : IOp m) (q 0).1.1 (q (Fin.last P)).2.1 *
      (∏ x : Fin P, (1 : IOp m) (q x.succ).1.1 (q x.castSucc).2.1) *
      (ρb D β (q 0).1.2 (q (Fin.last P)).2.2 * ∏ x : Fin P,
        (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) (q x.succ).1.2 (q x.castSucc).2.2)
    ring
  rw [h]
  by_cases h1 : gg (ρb D β) (fun _ => 1) (fun k => bp (q k)) = 0
  · rw [h1]; ring
  · by_cases h2 : gg (1 : IOp m) (fun _ => 1) (fun k => ip (q k)) = 0
    · rw [h2]; ring
    · rw [prod_ww D β h1 h2]; ring

/-- The trace of the bath ring is one. -/
lemma rr_JF : rr (Occ m L) (P + 1) ᵥ* JF D β P = rr (Finset (Fin m)) (P + 1) := by
  funext q'
  have h1 : (rr (Occ m L) (P + 1) ᵥ* JF D β P) q' =
      rr (Occ m L) (P + 1) ⬝ᵥ fun q => JF D β P q q' := rfl
  have w1 : ∀ (T : Fin (P + 1) → Finset (Fin L)) (k : Fin (P + 1)) (i : IS m),
      ww (fun k => (T k, T k)) k i = 1 := by
    intro T k i
    have s1 : ∀ S : Finset (Fin L), sb (S, S) = 1 := fun S => pm_sq S
    have : Bk (fun k => (T k, T k)) k = 1 := Finset.prod_eq_one fun j _ => by simp [s1]
    rw [ww, this, s1]; simp
  let e1 : (Fin (P + 1) → Occ m L) ≃ (Fin (P + 1) → Finset (Fin m)) × (Fin (P + 1) → Finset (Fin L)) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  rw [h1, rr_sum, ← e1.symm.sum_comp, Fintype.sum_prod_type]
  have h2 : ∀ (A : Fin (P + 1) → Finset (Fin m)) (T : Fin (P + 1) → Finset (Fin L)),
      JF D β P (fun k => (e1.symm (A, T) k, e1.symm (A, T) k)) q' =
        (∏ k, (1 : Matrix (IS m) (IS m) ℂ) (A k, A k) (q' k)) *
          gg (ρb D β) (fun _ => 1) fun k => (T k, T k) := by
    intro A T
    show gg (ρb D β) (fun _ => 1) (fun k => (T k, T k)) * ∏ k, ww (fun k => (T k, T k)) k (A k, A k) *
      (1 : Matrix (IS m) (IS m) ℂ) (A k, A k) (q' k) = _
    simp only [w1, one_mul]; ring
  simp only [h2, ← Finset.mul_sum]
  have h3 : ∑ T : Fin (P + 1) → Finset (Fin L), gg (ρb D β) (fun _ => 1) (fun k => (T k, T k)) = 1 := by
    rw [← rr_sum, rr_gg]
    have : oP P (fun _ => (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ)) = 1 := by
      clear h1 h2 e1 w1 q'
      induction P with
      | zero => rfl
      | succ P ih => rw [oP, ih, Matrix.one_mul]
    rw [this, Matrix.one_mul, trace_ρb]
  rw [h3]
  simp only [mul_one]
  rw [sum_prod_pi fun (k : Fin (P + 1)) (S : Finset (Fin m)) =>
    (1 : Matrix (IS m) (IS m) ℂ) (S, S) (q' k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  show _ = (1 : IOp m) (q' k).1 (q' k).2
  rw [Finset.sum_eq_single (q' k).1]
  · by_cases h : (q' k).1 = (q' k).2
    · have : ((q' k).1, (q' k).1) = q' k := Prod.ext rfl h
      rw [this, h]; simp
    · have : ((q' k).1, (q' k).1) ≠ q' k := fun h2 => h (congrArg Prod.snd h2)
      rw [Matrix.one_apply_ne this, Matrix.one_apply_ne h]
  · intro S _ hS
    exact Matrix.one_apply_ne fun h => hS (congrArg Prod.fst h)
  · simp

/-! ## The setup -/

lemma Q_odd {X : Matrix (Occ m L × Occ m L) (Occ m L × Occ m L) ℂ}
    (h : SQ m L * X = -(X * SQ m L)) (k : Fin (P + 1)) :
    Pr (fun _ => SQ m L) * dr (SQ m L) true k X = -(dr (SQ m L) true k X * Pr fun _ => SQ m L) := by
  have := Q_dr true k SQ_sq (X := X) (by simp [sg, h])
  simpa [sg] using this

lemma Q_f1 (j : Fin (P + 1)) (a : Two L) : Pr (fun _ => SQ m L) * f1 D β j a =
    -(f1 D β j a * Pr fun _ => SQ m L) := Q_odd ((setup D β).F_odd a) j
lemma Q_fd1 (j : Fin (P + 1)) (a : Two L) : Pr (fun _ => SQ m L) * fd1 D β j a =
    -(fd1 D β j a * Pr fun _ => SQ m L) := Q_odd ((setup D β).Fd_odd a) j

lemma Q_FF (j : Fin (P + 1)) (a : Two L) : Pr (fun _ => SQ m L) * FF D β j a =
    -(FF D β j a * Pr fun _ => SQ m L) := by
  rw [FF, mul_add, add_mul, Q_f1, Finset.mul_sum, Finset.sum_mul, neg_add,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, Q_fd1, smul_mul_assoc, smul_neg]

/-- The bath modes on all folds, ordered. -/
abbrev TwoF (P L : ℕ) := Lex (Fin (P + 1) × Two L)

/-- **The impurity model on `P + 1` folds.** -/
noncomputable def setupF (P : ℕ) :
    Setup (Fin (P + 1) → Occ m L × Occ m L) (Fin (P + 1) → IS m) (TwoF P L) where
  Q := Pr fun _ => SQ m L
  Q_sq := by rw [Pr_mul]; simp only [SQ_sq]; exact Pr_one
  F k := FF D β (ofLex k).1 (ofLex k).2
  Fd k := fd1 D β (ofLex k).1 (ofLex k).2
  F_car k k' := by
    rw [FF_car]
    have : ((ofLex k).1 = (ofLex k').1 ∧ (ofLex k).2 = (ofLex k').2) ↔ k = k' :=
      Prod.ext_iff.symm.trans ofLex.apply_eq_iff_eq
    exact if_congr this rfl rfl
  F_F k k' := FF_FF D β _ _ _ _
  Fd_Fd k k' := fd1_fd1 D β _ _ _ _
  F_odd k := Q_FF D β _ _
  Fd_odd k := Q_fd1 D β _ _
  r := rr (Occ m L) (P + 1)
  c := cF D β P
  r_Fd k := by
    rw [rr, fd1, dr, Pv_Pr]
    funext q
    refine Finset.prod_eq_zero (Finset.mem_univ (ofLex k).1) ?_
    have : vc (1 : Matrix (Occ m L) (Occ m L) ℂ) ᵥ* (setup D β).Fd (ofLex k).2 = 0 :=
      (setup D β).r_Fd _
    simp [dc, this]
  F_c k := FF_c D β _ _
  J := JF D β P
  q := Pr fun _ => sp (pp m)
  q_sq := by rw [Pr_mul]; simp only [sp_sq pp_isParity]; exact Pr_one
  Q_J := Q_JF D β
  c₀ := gg (1 : IOp m) fun _ => 1
  c_eq := cF_eq D β

end ImpurityComplexity.Folds
