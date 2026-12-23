import ImpurityComplexity.FreeFermion
import Mathlib.Data.List.GetD

/-!
# Wick's theorem for number-conserving Gaussian operators

For a Gaussian `G` with single-particle matrix `M` and `1 + M` invertible, and a word `w` with `r`
creators and `r` annihilators in any order, `IsGauss.wick`:
`Tr (G w) = Tr G · ε(w) · det T`, where `T_kl` is the time-ordered contraction of the `k`-th
creator with the `l`-th annihilator and `ε(w)` is a sign. The proof is Gaudin's recursion
(`IsGauss.trace_step`) matched with the Laplace expansion of `det T` (`pf_det`). With the word
`∏_p b_p b_p†`, the vacuum projector, it gives `Tr G = G_∅∅ det (1 + M)` (`IsGauss.trace_eq`).
-/

namespace ImpurityComplexity.Free

set_option linter.unusedSectionVars false

open Matrix NormedSpace

variable {L : ℕ}

namespace Op

/-- Creators. -/
def IsCr : Op L → Bool
  | cr _ => true
  | an _ => false

end Op

/-- The number of creators. -/
def ncr : List (Op L) → ℕ
  | [] => 0
  | .cr _ :: w => ncr w + 1
  | .an _ :: w => ncr w

/-- The number of annihilators. -/
def nan : List (Op L) → ℕ
  | [] => 0
  | .cr _ :: w => nan w
  | .an _ :: w => nan w + 1

/-- The `k`-th creator. -/
def crAt : List (Op L) → ℕ → Op L
  | [], _ => .cr 0
  | .cr u :: _, 0 => .cr u
  | .cr _ :: w, k + 1 => crAt w k
  | .an _ :: w, k => crAt w k

/-- The `l`-th annihilator. -/
def anAt : List (Op L) → ℕ → Op L
  | [], _ => .an 0
  | .an v :: _, 0 => .an v
  | .an _ :: w, l + 1 => anAt w l
  | .cr _ :: w, l => anAt w l

/-- The time-ordered contraction of the `k`-th creator with the `l`-th annihilator: `g c_k a_l` if
    the creator comes first, `-g a_l c_k` otherwise. -/
def tf (g : Op L → Op L → ℂ) : List (Op L) → ℕ → ℕ → ℂ
  | [], _, _ => 0
  | .cr u :: w, 0, l => g (.cr u) (anAt w l)
  | .cr _ :: w, k + 1, l => tf g w k l
  | .an v :: w, k, 0 => -g (.an v) (crAt w k)
  | .an _ :: w, k, l + 1 => tf g w k l

/-- The number of pairs of an annihilator followed by a creator. -/
def inv : List (Op L) → ℕ
  | [] => 0
  | .cr _ :: w => inv w
  | .an _ :: w => inv w + ncr w

/-- The sign of a word. -/
def sgnW (w : List (Op L)) : ℂ := (-1) ^ (inv w + (ncr w).choose 2)

/-- The matrix of time-ordered contractions. -/
def tmat (g : Op L → Op L → ℂ) (w : List (Op L)) (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun k l => tf g w k l

/-! ## Counting -/

lemma ncr_add_nan : ∀ w : List (Op L), ncr w + nan w = w.length
  | [] => rfl
  | .cr _ :: w => by simp [ncr, nan, ← ncr_add_nan w]; ring
  | .an _ :: w => by simp [ncr, nan, ← ncr_add_nan w]; ring

lemma take_count {w : List (Op L)} {j : ℕ} (hj : j < w.length) :
    ncr (w.take j) + nan (w.take j) = j := by
  rw [ncr_add_nan, List.length_take, min_eq_left hj.le]

section erase_an

variable {v : Fin L → ℂ}

lemma ncr_erase_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    ncr (w.eraseIdx j) = ncr w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [ncr]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_erase_an h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_erase_an h]

lemma nan_erase_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    nan (w.eraseIdx j) + 1 = nan w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [nan]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [nan, nan_erase_an h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [nan, nan_erase_an h]

lemma crAt_erase_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    ∀ k, crAt (w.eraseIdx j) k = crAt w k
  | [], _, h, _ => by simp at h
  | _ :: _, 0, h, k => by simp at h; subst h; simp [crAt]
  | .cr _ :: _, _ + 1, h, 0 => by simp [crAt]
  | .cr _ :: _, _ + 1, h, k + 1 => by simp at h; simp [crAt, crAt_erase_an h k]
  | .an _ :: _, _ + 1, h, k => by simp at h; simp [crAt, crAt_erase_an h k]

lemma anAt_erase_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    ∀ l, anAt (w.eraseIdx j) l = anAt w (if l < nan (w.take j) then l else l + 1)
  | [], _, h, _ => by simp at h
  | _ :: _, 0, h, l => by simp at h; subst h; simp [anAt, nan]
  | .cr _ :: _, _ + 1, h, l => by simp at h; simp [anAt, nan, anAt_erase_an h l]
  | .an _ :: _, _ + 1, h, 0 => by simp [anAt, nan]
  | .an _ :: _, j + 1, h, l + 1 => by
    simp at h
    simp only [List.eraseIdx_cons_succ, anAt, anAt_erase_an h l, List.take_succ_cons, nan]
    split_ifs <;> first | rfl | omega

lemma tf_erase_an (g : Op L → Op L → ℂ) : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    ∀ k l, tf g (w.eraseIdx j) k l = tf g w k (if l < nan (w.take j) then l else l + 1)
  | [], _, h, _, _ => by simp at h
  | _ :: _, 0, h, k, l => by simp at h; subst h; simp [tf, nan]
  | .cr _ :: _, _ + 1, h, 0, l => by simp at h; simp [tf, nan, anAt_erase_an h l]
  | .cr _ :: _, _ + 1, h, k + 1, l => by simp at h; simp [tf, nan, tf_erase_an g h k l]
  | .an _ :: _, _ + 1, h, k, 0 => by simp at h; simp [tf, nan, crAt_erase_an h k]
  | .an _ :: _, j + 1, h, k, l + 1 => by
    simp at h
    simp only [List.eraseIdx_cons_succ, tf, tf_erase_an g h k l, List.take_succ_cons, nan]
    split_ifs <;> first | rfl | omega

lemma anAt_take_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    anAt w (nan (w.take j)) = .an v
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [anAt, nan]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [anAt, nan, anAt_take_an h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [anAt, nan, anAt_take_an h]

lemma nan_take_lt : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    nan (w.take j) < nan w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [nan]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [nan, nan_take_lt h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [nan, nan_take_lt h]

lemma inv_erase_an : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.an v) →
    inv (w.eraseIdx j) + ncr w = inv w + ncr (w.take j)
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [inv, ncr]
  | .cr _ :: _, _ + 1, h => by
    simp at h; have := inv_erase_an h; simp [inv, ncr]; omega
  | .an _ :: _, _ + 1, h => by
    simp at h; have := inv_erase_an h; have := ncr_erase_an h; simp [inv, ncr]; omega

end erase_an

section erase_cr

variable {u : Fin L → ℂ}

lemma nan_erase_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    nan (w.eraseIdx j) = nan w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [nan]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [nan, nan_erase_cr h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [nan, nan_erase_cr h]

lemma ncr_erase_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    ncr (w.eraseIdx j) + 1 = ncr w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [ncr]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_erase_cr h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_erase_cr h]

lemma anAt_erase_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    ∀ l, anAt (w.eraseIdx j) l = anAt w l
  | [], _, h, _ => by simp at h
  | _ :: _, 0, h, l => by simp at h; subst h; simp [anAt]
  | .an _ :: _, _ + 1, h, 0 => by simp [anAt]
  | .an _ :: _, _ + 1, h, l + 1 => by simp at h; simp [anAt, anAt_erase_cr h l]
  | .cr _ :: _, _ + 1, h, l => by simp at h; simp [anAt, anAt_erase_cr h l]

lemma crAt_erase_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    ∀ k, crAt (w.eraseIdx j) k = crAt w (if k < ncr (w.take j) then k else k + 1)
  | [], _, h, _ => by simp at h
  | _ :: _, 0, h, k => by simp at h; subst h; simp [crAt, ncr]
  | .an _ :: _, _ + 1, h, k => by simp at h; simp [crAt, ncr, crAt_erase_cr h k]
  | .cr _ :: _, _ + 1, h, 0 => by simp [crAt, ncr]
  | .cr _ :: _, j + 1, h, k + 1 => by
    simp at h
    simp only [List.eraseIdx_cons_succ, crAt, crAt_erase_cr h k, List.take_succ_cons, ncr]
    split_ifs <;> first | rfl | omega

lemma tf_erase_cr (g : Op L → Op L → ℂ) : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    ∀ k l, tf g (w.eraseIdx j) k l = tf g w (if k < ncr (w.take j) then k else k + 1) l
  | [], _, h, _, _ => by simp at h
  | _ :: _, 0, h, k, l => by simp at h; subst h; simp [tf, ncr]
  | .an _ :: _, _ + 1, h, k, 0 => by simp at h; simp [tf, ncr, crAt_erase_cr h k]
  | .an _ :: _, _ + 1, h, k, l + 1 => by simp at h; simp [tf, ncr, tf_erase_cr g h k l]
  | .cr _ :: _, _ + 1, h, 0, l => by simp at h; simp [tf, ncr, anAt_erase_cr h l]
  | .cr _ :: _, j + 1, h, k + 1, l => by
    simp at h
    simp only [List.eraseIdx_cons_succ, tf, tf_erase_cr g h k l, List.take_succ_cons, ncr]
    split_ifs <;> first | rfl | omega

lemma crAt_take_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    crAt w (ncr (w.take j)) = .cr u
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [crAt, ncr]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [crAt, ncr, crAt_take_cr h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [crAt, ncr, crAt_take_cr h]

lemma ncr_take_lt : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    ncr (w.take j) < ncr w
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [ncr]
  | .cr _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_take_lt h]
  | .an _ :: _, _ + 1, h => by simp at h; simp [ncr, ncr_take_lt h]

lemma inv_erase_cr : ∀ {w : List (Op L)} {j : ℕ}, w[j]? = some (.cr u) →
    inv w = inv (w.eraseIdx j) + nan (w.take j)
  | [], _, h => by simp at h
  | _ :: _, 0, h => by simp at h; subst h; simp [inv, nan]
  | .cr _ :: _, _ + 1, h => by
    simp at h; have := inv_erase_cr h; simp [inv, nan]; omega
  | .an _ :: _, _ + 1, h => by
    simp at h; have := inv_erase_cr h; have := ncr_erase_cr h; simp [inv, nan]; omega

end erase_cr

/-! ## Sums over the positions of a word -/

lemma sum_an_pos (w : List (Op L)) (Φ : ℕ → ℂ) :
    ∑ j : Fin w.length, (if w[j].IsCr then 0 else Φ (nan (w.take j))) =
      ∑ l ∈ Finset.range (nan w), Φ l := by
  induction w generalizing Φ with
  | nil => simp [nan]
  | cons b w ih =>
    rw [sum_fin_cons]
    cases b with
    | cr u =>
      simp only [getElem_cons_fin_succ, Fin.val_succ, List.take_succ_cons, nan, ih]
      simp [Op.IsCr]
    | an v =>
      simp only [getElem_cons_fin_succ, Fin.val_succ, List.take_succ_cons, nan]
      rw [ih (fun l => Φ (l + 1)), Finset.sum_range_succ']
      simp [Op.IsCr, nan, add_comm]

lemma sum_cr_pos (w : List (Op L)) (Φ : ℕ → ℂ) :
    ∑ j : Fin w.length, (if w[j].IsCr then Φ (ncr (w.take j)) else 0) =
      ∑ k ∈ Finset.range (ncr w), Φ k := by
  induction w generalizing Φ with
  | nil => simp [ncr]
  | cons b w ih =>
    rw [sum_fin_cons]
    cases b with
    | an v =>
      simp only [getElem_cons_fin_succ, Fin.val_succ, List.take_succ_cons, ncr, ih]
      simp [Op.IsCr]
    | cr u =>
      simp only [getElem_cons_fin_succ, Fin.val_succ, List.take_succ_cons, ncr]
      rw [ih (fun k => Φ (k + 1)), Finset.sum_range_succ']
      simp [Op.IsCr, ncr, add_comm]

lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  rcases lt_or_ge (i : ℕ) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp [show ¬ (i : ℕ) < p by omega]

lemma neg_one_pow_congr {a b c d : ℕ} (h : a + 2 * c = b + 2 * d) :
    (-1 : ℂ) ^ a = (-1) ^ b := by
  have := congrArg (fun n => (-1 : ℂ) ^ n) h
  simpa [pow_add, pow_mul] using this

/-! ## From Gaudin's recursion to a determinant -/

/-- **The recursion of Gaudin gives a determinant.** If `W` satisfies the recursion of
    `IsGauss.trace_step` with a contraction `g` that vanishes between two creators and between
    two annihilators, then `W w = W [] · ε(w) · det T(w)` for every word with `r` creators and `r`
    annihilators. -/
theorem pf_det (g : Op L → Op L → ℂ) (hcc : ∀ u u', g (.cr u) (.cr u') = 0)
    (haa : ∀ v v', g (.an v) (.an v') = 0) (W : List (Op L) → ℂ)
    (hs : ∀ a w, Odd w.length → W (a :: w) =
      ∑ j : Fin w.length, ((-1) ^ (j : ℕ) * g a w[j]) * W (w.eraseIdx j)) :
    ∀ r (w : List (Op L)), ncr w = r → nan w = r → W w = W [] * sgnW w * det (tmat g w r) := by
  intro r
  induction r with
  | zero =>
    intro w h1 h2
    have h3 := ncr_add_nan w
    rw [h1, h2] at h3
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero h3.symm
    simp [sgnW, inv, ncr]
  | succ r ih =>
    intro w h1 h2
    cases w with
    | nil => simp [ncr] at h1
    | cons a w =>
      have hodd : Odd w.length := by
        have h3 := ncr_add_nan (a :: w)
        rw [h1, h2, List.length_cons] at h3
        exact ⟨r, by omega⟩
      rw [hs a w hodd]
      cases a with
      | cr u =>
        have hc : ncr w = r := by simpa [ncr] using h1
        have hn : nan w = r + 1 := by simpa [nan] using h2
        set A := tmat g (.cr u :: w) (r + 1)
        rw [det_succ_row_zero, Finset.mul_sum]
        let Φ : ℕ → ℂ := fun l => if h : l < r + 1 then W [] * sgnW (.cr u :: w) *
          ((-1) ^ l * A 0 ⟨l, h⟩ * det (A.submatrix Fin.succ (Fin.succAbove ⟨l, h⟩))) else 0
        have key : ∀ j : Fin w.length, (-1) ^ (j : ℕ) * g (.cr u) w[j] * W (w.eraseIdx j) =
            if w[j].IsCr then 0 else Φ (nan (w.take j)) := by
          intro j
          have hj : w[(j : ℕ)]? = some w[j] := List.getElem?_eq_getElem j.isLt
          generalize w[j] = b at hj ⊢
          cases b with
          | cr u' => simp [hcc, Op.IsCr]
          | an v =>
            have hl : nan (w.take j) < r + 1 := hn ▸ nan_take_lt hj
            have e1 := ih (w.eraseIdx j) (by rw [ncr_erase_an hj, hc])
              (by have := nan_erase_an hj; omega)
            have e2 : tmat g (w.eraseIdx j) r =
                A.submatrix Fin.succ (Fin.succAbove ⟨nan (w.take j), hl⟩) := by
              ext k l
              simp only [tmat, A, of_apply, submatrix_apply, Fin.val_succ, tf, val_succAbove]
              exact tf_erase_an g hj k l
            have e3 : A 0 ⟨nan (w.take j), hl⟩ = g (.cr u) (.an v) := by
              simp [A, tmat, tf, anAt_take_an hj]
            have e4 : (-1 : ℂ) ^ (j : ℕ) * sgnW (w.eraseIdx j) =
                sgnW (.cr u :: w) * (-1) ^ nan (w.take j) := by
              have i1 := inv_erase_an hj
              have i2 := take_count j.isLt
              have i3 : (r + 1).choose 2 = r.choose 2 + r := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
              have i4 := ncr_erase_an hj
              have p : (-1 : ℂ) ^ ((j : ℕ) + (inv (w.eraseIdx j) + r.choose 2)) =
                  (-1) ^ (inv w + (r + 1).choose 2 + nan (w.take j)) :=
                neg_one_pow_congr (c := r) (d := ncr (w.take j)) (by rw [i3]; omega)
              simp only [sgnW, inv, ncr, i4, hc, ← pow_add, p]
            simp only [Op.IsCr, Bool.false_eq_true, ite_false, Φ, hl, ↓reduceDIte, e1, ← e2, e3]
            linear_combination (W [] * g (Op.cr u) (Op.an v) * det (tmat g (w.eraseIdx j) r)) * e4
        rw [Finset.sum_congr rfl fun j _ => key j, sum_an_pos w Φ, hn, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Φ, l.isLt, ↓reduceDIte, Fin.eta]
      | an v =>
        have hc : ncr w = r + 1 := by simpa [ncr] using h1
        have hn : nan w = r := by simpa [nan] using h2
        set A := tmat g (.an v :: w) (r + 1)
        rw [det_succ_column_zero, Finset.mul_sum]
        let Φ : ℕ → ℂ := fun k => if h : k < r + 1 then W [] * sgnW (.an v :: w) *
          ((-1) ^ k * A ⟨k, h⟩ 0 * det (A.submatrix (Fin.succAbove ⟨k, h⟩) Fin.succ)) else 0
        have key : ∀ j : Fin w.length, (-1) ^ (j : ℕ) * g (.an v) w[j] * W (w.eraseIdx j) =
            if w[j].IsCr then Φ (ncr (w.take j)) else 0 := by
          intro j
          have hj : w[(j : ℕ)]? = some w[j] := List.getElem?_eq_getElem j.isLt
          generalize w[j] = b at hj ⊢
          cases b with
          | an v' => simp [haa, Op.IsCr]
          | cr u =>
            have hk : ncr (w.take j) < r + 1 := hc ▸ ncr_take_lt hj
            have e1 := ih (w.eraseIdx j) (by have := ncr_erase_cr hj; omega)
              (by rw [nan_erase_cr hj, hn])
            have e2 : tmat g (w.eraseIdx j) r =
                A.submatrix (Fin.succAbove ⟨ncr (w.take j), hk⟩) Fin.succ := by
              ext k l
              simp only [tmat, A, of_apply, submatrix_apply, Fin.val_succ, tf, val_succAbove]
              exact tf_erase_cr g hj k l
            have e3 : A ⟨ncr (w.take j), hk⟩ 0 = -g (.an v) (.cr u) := by
              simp [A, tmat, tf, crAt_take_cr hj]
            have e4 : (-1 : ℂ) ^ (j : ℕ) * sgnW (w.eraseIdx j) =
                -(sgnW (.an v :: w) * (-1) ^ ncr (w.take j)) := by
              have i1 := inv_erase_cr hj
              have i2 := take_count j.isLt
              have i3 : (r + 1).choose 2 = r.choose 2 + r := by
                rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
              have i4 : ncr (w.eraseIdx j) = r := by have := ncr_erase_cr hj; omega
              have p : (-1 : ℂ) ^ ((j : ℕ) + (inv (w.eraseIdx j) + r.choose 2)) =
                  (-1) ^ (inv w + (r + 1) + (r + 1).choose 2 + ncr (w.take j) + 1) :=
                neg_one_pow_congr (c := r + 1) (d := 0) (by rw [i3]; omega)
              simp only [sgnW, inv, ncr, i4, hc, ← pow_add, p, pow_succ]
              ring
            simp only [Op.IsCr, ite_true, Φ, hk, ↓reduceDIte, e1, ← e2, e3]
            linear_combination (W [] * g (Op.an v) (Op.cr u) * det (tmat g (w.eraseIdx j) r)) * e4
        rw [Finset.sum_congr rfl fun j _ => key j, sum_cr_pos w Φ, hc, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Φ, k.isLt, ↓reduceDIte, Fin.eta]

/-! ## Wick's theorem -/

variable {M : Matrix (Fin L) (Fin L) ℂ} {G : Fock L}

/-- **Wick's theorem.** For a Gaussian `G` with single-particle matrix `M`, `1 + M` invertible,
    and a word `w` with `r` creators and `r` annihilators in any order,
    `Tr (G w) = Tr G · ε(w) · det T`, where `T_kl` is the time-ordered contraction `contr M` of
    the `k`-th creator with the `l`-th annihilator. -/
theorem IsGauss.wick (hG : IsGauss M G) (hM : IsUnit (1 + M).det) {r : ℕ} {w : List (Op L)}
    (h1 : ncr w = r) (h2 : nan w = r) :
    trace (G * word w) = trace G * sgnW w * det (tmat (contr M) w r) := by
  have := pf_det (contr M) (fun _ _ => rfl) (fun _ _ => rfl) (fun w => trace (G * word w))
    (fun a w hw => hG.trace_step hM a hw) r w h1 h2
  simpa [word] using this

/-! ## The trace of a Gaussian -/

/-- The word `c(v₁) c†(u₁) c(v₂) c†(u₂) ⋯`. -/
def pairW : List ((Fin L → ℂ) × (Fin L → ℂ)) → List (Op L)
  | [] => []
  | x :: ps => .an x.1 :: .cr x.2 :: pairW ps

lemma ncr_pairW : ∀ ps : List ((Fin L → ℂ) × (Fin L → ℂ)), ncr (pairW ps) = ps.length
  | [] => rfl
  | _ :: ps => by simp [pairW, ncr, ncr_pairW ps]

lemma nan_pairW : ∀ ps : List ((Fin L → ℂ) × (Fin L → ℂ)), nan (pairW ps) = ps.length
  | [] => rfl
  | _ :: ps => by simp [pairW, nan, nan_pairW ps]

lemma crAt_pairW : ∀ (ps : List ((Fin L → ℂ) × (Fin L → ℂ))) (k : ℕ),
    crAt (pairW ps) k = .cr (ps.getD k 0).2
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ps, k + 1 => by simp [pairW, crAt, crAt_pairW ps k]

lemma anAt_pairW : ∀ (ps : List ((Fin L → ℂ) × (Fin L → ℂ))) (l : ℕ),
    anAt (pairW ps) l = .an (ps.getD l 0).1
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ps, l + 1 => by simp [pairW, anAt, anAt_pairW ps l]

lemma tf_pairW (g : Op L → Op L → ℂ) : ∀ (ps : List ((Fin L → ℂ) × (Fin L → ℂ))) (k l : ℕ),
    k < ps.length → l < ps.length →
    tf g (pairW ps) k l = if k < l then g (.cr (ps.getD k 0).2) (.an (ps.getD l 0).1)
      else -g (.an (ps.getD l 0).1) (.cr (ps.getD k 0).2)
  | [], _, _, hk, _ => absurd hk (by simp)
  | x :: ps, k, 0, _, _ => by
    cases k <;> simp [pairW, tf, crAt, crAt_pairW]
  | x :: ps, 0, l + 1, _, _ => by simp [pairW, tf, anAt_pairW]
  | x :: ps, k + 1, l + 1, hk, hl => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk hl
    simp [pairW, tf, tf_pairW g ps k l hk hl]

lemma sgnW_pairW : ∀ ps : List ((Fin L → ℂ) × (Fin L → ℂ)), sgnW (pairW ps) = (-1) ^ ps.length
  | [] => rfl
  | x :: ps => by
    have h := sgnW_pairW ps
    have i3 : (ps.length + 1).choose 2 = ps.length.choose 2 + ps.length := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [sgnW, pairW, inv, ncr, ncr_pairW, List.length_cons] at h ⊢
    rw [pow_succ, ← h, ← pow_succ, i3]
    exact neg_one_pow_congr (c := 0) (d := ps.length) (by omega)

lemma word_pairW : ∀ ps : List ((Fin L → ℂ) × (Fin L → ℂ)),
    word (pairW ps) = (ps.map fun x => an x.1 * cr x.2).prod
  | [] => rfl
  | x :: ps => by simp [pairW, word_cons, word_pairW ps, Op.mat, Matrix.mul_assoc]

/-- The word `∏_p b_p b_p†`. -/
def vacW (L : ℕ) : List (Op L) :=
  pairW ((List.finRange L).map fun p => (Pi.single p 1, Pi.single p 1))

lemma jw_mul_jwH (p : Fin L) :
    jw p * (jw p)ᴴ = diagonal fun S => if p ∈ S then 0 else 1 := by
  have h := jw_car p p
  simp only [↓reduceIte, jw_number] at h
  rw [eq_sub_of_add_eq' h, ← diagonal_one, diagonal_sub]
  congr 1; ext S; split_ifs <;> simp

lemma prod_jw_mul_jwH (l : List (Fin L)) :
    (l.map fun p => jw p * (jw p)ᴴ).prod = diagonal fun S => if ∀ p ∈ l, p ∉ S then 1 else 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, jw_mul_jwH, diagonal_mul_diagonal]
    congr 1; ext S
    by_cases hp : p ∈ S <;> simp [hp]

lemma word_vacW : word (vacW L) = Quench.vacB L := by
  rw [vacW, word_pairW, List.map_map]
  have e : ((fun x : (Fin L → ℂ) × (Fin L → ℂ) => an x.1 * cr x.2) ∘
      fun p => ((Pi.single p 1 : Fin L → ℂ), (Pi.single p 1 : Fin L → ℂ))) =
      fun p => jw p * (jw p)ᴴ := by
    funext p; simp [an_single, cr_single]
  have hc : ∀ S : Finset (Fin L), (∀ p ∈ List.finRange L, p ∉ S) ↔ S = ∅ := fun S => by
    simp [Finset.eq_empty_iff_forall_notMem]
  rw [e, prod_jw_mul_jwH]
  ext S T
  rw [Quench.vacB, single_apply, diagonal_apply]
  simp only [hc]
  by_cases hS : S = ∅
  · subst hS
    by_cases hT : T = ∅
    · subst hT; simp
    · simp [Ne.symm hT]
  · simp [hS, Ne.symm hS]

/-- **Trace of a Gaussian.** `Tr G = G_∅∅ det (1 + M)`. -/
theorem IsGauss.trace_eq (hG : IsGauss M G) (hM : IsUnit (1 + M).det) :
    trace G = G ∅ ∅ * det (1 + M) := by
  have h := hG.wick hM (r := L) (w := vacW L) (by simp [vacW, ncr_pairW])
    (by simp [vacW, nan_pairW])
  have hK : M * (1 + M)⁻¹ = 1 - (1 + M)⁻¹ := by
    have := mul_nonsing_inv _ hM
    rw [Matrix.add_mul, Matrix.one_mul] at this
    exact eq_sub_of_add_eq' this
  have e1 : sgnW (vacW L) = (-1) ^ L := by simp [vacW, sgnW_pairW]
  have e2 : tmat (contr M) (vacW L) L = -((1 + M)⁻¹)ᵀ := by
    ext k l
    have hk : (k : ℕ) < ((List.finRange L).map fun p =>
        ((Pi.single p 1 : Fin L → ℂ), (Pi.single p 1 : Fin L → ℂ))).length := by simp
    have hl : (l : ℕ) < ((List.finRange L).map fun p =>
        ((Pi.single p 1 : Fin L → ℂ), (Pi.single p 1 : Fin L → ℂ))).length := by simp
    simp only [tmat, vacW, of_apply, tf_pairW _ _ _ _ hk hl, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ hl, List.getElem_map, List.getElem_finRange, contr,
      single_one_dotProduct, mulVec_single_one, Fin.cast_mk, Fin.eta, col_apply, hK]
    by_cases h1 : (k : ℕ) < l
    · have h2 : l ≠ k := fun h => by simp [h] at h1
      simp [h1, h2]
    · simp [h1]
  have e3 : trace (G * word (vacW L)) = G ∅ ∅ := by
    rw [word_vacW, Quench.vacB, trace_mul_single]; simp
  have e4 : det (1 + M)⁻¹ * det (1 + M) = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  rw [e3, e1, e2, det_neg, det_transpose, Fintype.card_fin] at h
  calc trace G = trace G * (((-1) ^ L * (-1) ^ L) * (det (1 + M)⁻¹ * det (1 + M))) := by
        rw [e4, ← mul_pow]; simp
    _ = _ := by rw [h]; ring

lemma vac_entry {G : Fock L} (h : G * Quench.vacB L = Quench.vacB L) : G ∅ ∅ = 1 := by
  have := congrFun (congrFun h ∅) ∅
  simpa [Quench.vacB, mul_apply, single_apply] using this

/-- The product `e^{-z₁ Q(h₁)} ⋯ e^{-z_k Q(h_k)}` on the Fock space. -/
noncomputable def gaussF (l : List (ℂ × Matrix (Fin L) (Fin L) ℂ)) : Fock L :=
  (l.map fun x => exp (-(x.1 • quad x.2))).prod

/-- The product `e^{-z₁ h₁} ⋯ e^{-z_k h_k}` of single-particle matrices. -/
noncomputable def gaussM (l : List (ℂ × Matrix (Fin L) (Fin L) ℂ)) : Matrix (Fin L) (Fin L) ℂ :=
  (l.map fun x => exp (-(x.1 • x.2))).prod

lemma isGauss_gaussF : ∀ l : List (ℂ × Matrix (Fin L) (Fin L) ℂ), IsGauss (gaussM l) (gaussF l)
  | [] => isGauss_one
  | x :: l => by
    simpa [gaussF, gaussM] using (isGauss_exp x.2 x.1).mul (isGauss_gaussF l)

lemma gaussF_vac : ∀ l : List (ℂ × Matrix (Fin L) (Fin L) ℂ),
    gaussF l * Quench.vacB L = Quench.vacB L
  | [] => by simp [gaussF]
  | x :: l => by
    have ih := gaussF_vac l
    simp only [gaussF, List.map_cons, List.prod_cons] at ih ⊢
    rw [Matrix.mul_assoc, ih, exp_vac]

/-- **Trace of a product of Gaussians.**
    `Tr (e^{-z₁ Q(h₁)} ⋯ e^{-z_k Q(h_k)}) = det (1 + e^{-z₁ h₁} ⋯ e^{-z_k h_k})` if the right
    side does not vanish. -/
theorem trace_gaussF (l : List (ℂ × Matrix (Fin L) (Fin L) ℂ)) (hM : IsUnit (1 + gaussM l).det) :
    trace (gaussF l) = det (1 + gaussM l) := by
  rw [(isGauss_gaussF l).trace_eq hM, vac_entry (gaussF_vac l), one_mul]

open scoped ComplexOrder in
lemma isUnit_one_add_exp {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (τ : ℝ) :
    IsUnit (1 + exp (-((τ : ℂ) • h))).det := by
  set X := exp (-(((τ / 2 : ℝ) : ℂ) • h))
  have h1 : Xᴴ = X := by
    rw [← exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, hh.eq, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : Xᴴ * X = exp (-((τ : ℂ) • h)) := by
    rw [h1, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← neg_add, ← add_smul]
    congr 3; push_cast; ring
  rw [← h2, ← Matrix.isUnit_iff_isUnit_det]
  exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)).isUnit

/-- **Trace of a Gaussian.** `Tr e^{-τ Q(h)} = det (1 + e^{-τ h})` for Hermitian `h` and real
    `τ`. -/
theorem trace_exp_quad {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (τ : ℝ) :
    trace (exp (-((τ : ℂ) • quad h))) = det (1 + exp (-((τ : ℂ) • h))) := by
  rw [(isGauss_exp h τ).trace_eq (isUnit_one_add_exp hh τ), vac_entry (exp_vac h τ), one_mul]

/-! ## Imaginary time -/

/-- The operator at imaginary time `τ`, `e^{τ Q(h)} a e^{-τ Q(h)}`. -/
noncomputable def Op.heis (h : Matrix (Fin L) (Fin L) ℂ) (τ : ℂ) : Op L → Op L
  | .cr u => .cr (exp (τ • h) *ᵥ u)
  | .an v => .an ((exp (-(τ • h)))ᵀ *ᵥ v)

lemma heis_mat (h : Matrix (Fin L) (Fin L) ℂ) (τ : ℂ) (a : Op L) :
    exp (τ • quad h) * a.mat * exp (-(τ • quad h)) = (a.heis h τ).mat := by
  cases a with
  | cr u =>
    rw [Matrix.mul_assoc, Op.mat, exp_cr, ← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul]; rfl
  | an v =>
    have e := exp_an h (-τ) v
    simp only [neg_smul, neg_neg] at e
    rw [Op.mat, e, Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]; rfl

/-- `e^{-(s - τ₁) Q} a₁ e^{-(τ₁ - τ₂) Q} a₂ ⋯ a_n e^{-τ_n Q}` for the insertions `(τ_i, a_i)`. -/
noncomputable def tord (h : Matrix (Fin L) (Fin L) ℂ) : ℂ → List (ℂ × Op L) → Fock L
  | s, [] => exp (-(s • quad h))
  | s, x :: ts => exp (-((s - x.1) • quad h)) * x.2.mat * tord h x.1 ts

/-- The word of the operators at their imaginary times. -/
noncomputable def heisW (h : Matrix (Fin L) (Fin L) ℂ) (ts : List (ℂ × Op L)) : List (Op L) :=
  ts.map fun x => x.2.heis h x.1

/-- **Pull-through.** The insertions between the factors move to the end, at their imaginary
    times. -/
theorem tord_eq (h : Matrix (Fin L) (Fin L) ℂ) :
    ∀ (s : ℂ) (ts : List (ℂ × Op L)), tord h s ts = exp (-(s • quad h)) * word (heisW h ts)
  | s, [] => by simp [tord, heisW, word]
  | s, x :: ts => by
    have e : exp (-((s - x.1) • quad h)) = exp (-(s • quad h)) * exp (x.1 • quad h) := by
      rw [← Matrix.exp_add_of_commute]
      · congr 1; rw [sub_smul]; abel
      · exact ((Commute.refl (quad h)).smul_left _).smul_right _ |>.neg_left
    rw [tord, tord_eq h x.1 ts, e]
    simp only [heisW, List.map_cons, word_cons, ← heis_mat, Matrix.mul_assoc]

lemma ncr_heisW (h : Matrix (Fin L) (Fin L) ℂ) :
    ∀ ts : List (ℂ × Op L), ncr (heisW h ts) = ncr (ts.map Prod.snd)
  | [] => rfl
  | (τ, .cr u) :: ts => by simp [heisW, Op.heis, ncr, ← ncr_heisW h ts]
  | (τ, .an v) :: ts => by simp [heisW, Op.heis, ncr, ← ncr_heisW h ts]

lemma nan_heisW (h : Matrix (Fin L) (Fin L) ℂ) :
    ∀ ts : List (ℂ × Op L), nan (heisW h ts) = nan (ts.map Prod.snd)
  | [] => rfl
  | (τ, .cr u) :: ts => by simp [heisW, Op.heis, nan, ← nan_heisW h ts]
  | (τ, .an v) :: ts => by simp [heisW, Op.heis, nan, ← nan_heisW h ts]

/-- **Wick's theorem in imaginary time.** For Hermitian `h`, real `β` and insertions
    `(τ_i, a_i)` with `r` creators and `r` annihilators,
    `Tr (e^{-(β - τ₁) Q} a₁ ⋯ a_n e^{-τ_n Q}) = det (1 + e^{-β h}) · ε · det T`, where `T` are the
    time-ordered contractions of the operators at their imaginary times. -/
theorem wick_time {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ)
    {ts : List (ℂ × Op L)} {r : ℕ} (h1 : ncr (ts.map Prod.snd) = r)
    (h2 : nan (ts.map Prod.snd) = r) :
    trace (tord h β ts) = det (1 + exp (-((β : ℂ) • h))) * sgnW (heisW h ts) *
      det (tmat (contr (exp (-((β : ℂ) • h)))) (heisW h ts) r) := by
  rw [tord_eq, (isGauss_exp h β).wick (isUnit_one_add_exp hh β) ((ncr_heisW h ts).trans h1)
    ((nan_heisW h ts).trans h2), trace_exp_quad hh]

/-! ## Insertions in a given order -/

/-- The word with the pattern `p`: `true` takes the next creator `c k`, `false` the next
    annihilator `a l`. -/
def mergeL {α : Type*} : List Bool → (ℕ → α) → (ℕ → α) → List α
  | [], _, _ => []
  | true :: p, c, a => c 0 :: mergeL p (fun k => c (k + 1)) a
  | false :: p, c, a => a 0 :: mergeL p c (fun l => a (l + 1))

lemma map_mergeL {α β : Type*} (f : α → β) : ∀ (p : List Bool) (c a : ℕ → α),
    (mergeL p c a).map f = mergeL p (fun k => f (c k)) (fun l => f (a l))
  | [], _, _ => rfl
  | true :: p, c, a => by simp [mergeL, map_mergeL f p]
  | false :: p, c, a => by simp [mergeL, map_mergeL f p]

/-- Whether the `k`-th creator comes before the `l`-th annihilator in the pattern. -/
def befP : List Bool → ℕ → ℕ → Bool
  | [], _, _ => false
  | true :: _, 0, _ => true
  | true :: p, k + 1, l => befP p k l
  | false :: _, _, 0 => false
  | false :: p, k, l + 1 => befP p k l

/-- The number of pairs of an annihilator followed by a creator in the pattern. -/
def invP : List Bool → ℕ
  | [] => 0
  | true :: p => invP p
  | false :: p => invP p + p.count true

/-- The sign of a pattern. -/
def sgnP (p : List Bool) : ℂ := (-1) ^ (invP p + (p.count true).choose 2)

section merge

variable (U V : ℕ → Fin L → ℂ)

/-- The word of creators `c†(U k)` and annihilators `c(V l)` with the pattern `p`. -/
def opW (p : List Bool) : List (Op L) := mergeL p (fun k => .cr (U k)) (fun l => .an (V l))

lemma ncr_opW : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ), ncr (opW U V p) = p.count true
  | [], _, _ => rfl
  | true :: p, U, V => by simp [opW, mergeL, ncr, ← ncr_opW p (fun k => U (k + 1)) V]
  | false :: p, U, V => by simp [opW, mergeL, ncr, ← ncr_opW p U (fun l => V (l + 1))]

lemma nan_opW : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ), nan (opW U V p) = p.count false
  | [], _, _ => rfl
  | true :: p, U, V => by simp [opW, mergeL, nan, ← nan_opW p (fun k => U (k + 1)) V]
  | false :: p, U, V => by simp [opW, mergeL, nan, ← nan_opW p U (fun l => V (l + 1))]

lemma sgnW_opW : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ), sgnW (opW U V p) = sgnP p := by
  have hi : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ), inv (opW U V p) = invP p := by
    intro p
    induction p with
    | nil => intro U V; rfl
    | cons b p ih =>
      intro U V
      cases b
      · have := ncr_opW p U (fun l => V (l + 1))
        simp only [opW] at this ih ⊢
        simp [mergeL, inv, invP, ih, this]
      · simp only [opW] at ih ⊢
        simp [mergeL, inv, invP, ih]
  intro p U V
  rw [sgnW, sgnP, hi, ncr_opW]

lemma crAt_opW : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ) (k : ℕ), k < p.count true →
    crAt (opW U V p) k = .cr (U k)
  | [], _, _, _, hk => by simp at hk
  | true :: p, U, V, 0, _ => rfl
  | true :: p, U, V, k + 1, hk => by
    simp only [List.count_cons_self, Nat.add_lt_add_iff_right] at hk
    exact crAt_opW p (fun k => U (k + 1)) V k hk
  | false :: p, U, V, k, hk => by
    simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ite_false, add_zero] at hk
    exact crAt_opW p U (fun l => V (l + 1)) k hk

lemma anAt_opW : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ) (l : ℕ), l < p.count false →
    anAt (opW U V p) l = .an (V l)
  | [], _, _, _, hl => by simp at hl
  | false :: p, U, V, 0, _ => rfl
  | false :: p, U, V, l + 1, hl => by
    simp only [List.count_cons_self, Nat.add_lt_add_iff_right] at hl
    exact anAt_opW p U (fun l => V (l + 1)) l hl
  | true :: p, U, V, l, hl => by
    simp only [List.count_cons, Bool.true_eq_false, beq_iff_eq, ite_false, add_zero] at hl
    exact anAt_opW p (fun k => U (k + 1)) V l hl

lemma tf_opW (g : Op L → Op L → ℂ) : ∀ (p : List Bool) (U V : ℕ → Fin L → ℂ) (k l : ℕ),
    k < p.count true → l < p.count false →
    tf g (opW U V p) k l = if befP p k l then g (.cr (U k)) (.an (V l))
      else -g (.an (V l)) (.cr (U k))
  | [], _, _, _, _, hk, _ => by simp at hk
  | true :: p, U, V, 0, l, _, hl => by
    simp only [List.count_cons, Bool.true_eq_false, beq_iff_eq, ite_false, add_zero] at hl
    have := anAt_opW p (fun k => U (k + 1)) V l hl
    simp only [opW] at this
    simp [opW, mergeL, tf, befP, this]
  | true :: p, U, V, k + 1, l, hk, hl => by
    simp only [List.count_cons_self, Nat.add_lt_add_iff_right] at hk
    simp only [List.count_cons, Bool.true_eq_false, beq_iff_eq, ite_false, add_zero] at hl
    have := tf_opW g p (fun k => U (k + 1)) V k l hk hl
    simp only [opW] at this
    simp only [opW, mergeL, tf, befP]
    exact this
  | false :: p, U, V, k, 0, hk, _ => by
    simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ite_false, add_zero] at hk
    have := crAt_opW p U (fun l => V (l + 1)) k hk
    simp only [opW] at this
    simp [opW, mergeL, tf, befP, this]
  | false :: p, U, V, k, l + 1, hk, hl => by
    simp only [List.count_cons_self, Nat.add_lt_add_iff_right] at hl
    simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ite_false, add_zero] at hk
    have := tf_opW g p U (fun l => V (l + 1)) k l hk hl
    simp only [opW] at this
    simp only [opW, mergeL, tf, befP]
    exact this

end merge

/-- The matrix of time-ordered contractions for the pattern `p`. -/
noncomputable def contrMat (M : Matrix (Fin L) (Fin L) ℂ) (p : List Bool) (U V : ℕ → Fin L → ℂ)
    (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun k l => if befP p k l then contr M (.cr (U k)) (.an (V l))
    else -contr M (.an (V l)) (.cr (U k))

/-- **Wick's theorem for a pattern of insertions.** Creators `c†(u_k)` at the times `s_k` and
    annihilators `c(v_l)` at the times `t_l`, in the order given by `p`. -/
theorem wick_pattern {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ) (p : List Bool)
    {r : ℕ} (h1 : p.count true = r) (h2 : p.count false = r) (s t : ℕ → ℂ)
    (u v : ℕ → Fin L → ℂ) :
    trace (tord h β (mergeL p (fun k => (s k, .cr (u k))) (fun l => (t l, .an (v l))))) =
      det (1 + exp (-((β : ℂ) • h))) * sgnP p *
        det (contrMat (exp (-((β : ℂ) • h))) p (fun k => exp (s k • h) *ᵥ u k)
          (fun l => (exp (-(t l • h)))ᵀ *ᵥ v l) r) := by
  have e : heisW h (mergeL p (fun k => (s k, .cr (u k))) (fun l => (t l, .an (v l)))) =
      opW (fun k => exp (s k • h) *ᵥ u k) (fun l => (exp (-(t l • h)))ᵀ *ᵥ v l) p := by
    rw [heisW, map_mergeL]; rfl
  have h1' : ncr ((mergeL p (fun k => (s k, .cr (u k))) (fun l => (t l, .an (v l)))).map
      Prod.snd) = r := by
    rw [← ncr_heisW h, e, ncr_opW, h1]
  have h2' : nan ((mergeL p (fun k => (s k, .cr (u k))) (fun l => (t l, .an (v l)))).map
      Prod.snd) = r := by
    rw [← nan_heisW h, e, nan_opW, h2]
  rw [wick_time hh β h1' h2', e, sgnW_opW]
  congr 2
  ext k l
  rw [tmat, contrMat, of_apply, of_apply, tf_opW _ _ _ _ _ _ (h1 ▸ k.isLt) (h2 ▸ l.isLt)]

/-- The bordered matrix `((1 + M)ᵀ, V; U, E)` with `E_kl = v_l · u_k` if the creator `k` comes
    before the annihilator `l` and `0` otherwise. -/
noncomputable def bord (M : Matrix (Fin L) (Fin L) ℂ) (p : List Bool) (U V : ℕ → Fin L → ℂ)
    (r : ℕ) : Matrix (Fin L ⊕ Fin r) (Fin L ⊕ Fin r) ℂ :=
  fromBlocks (1 + M)ᵀ (of fun q (l : Fin r) => V l q) (of fun (k : Fin r) q => U k q)
    (of fun (k l : Fin r) => if befP p k l then V l ⬝ᵥ U k else 0)

/-- **Wick's theorem as one determinant.** `det (1 + M) · det T` is the determinant of the
    bordered matrix. No inverse is needed. -/
theorem det_bordered {M : Matrix (Fin L) (Fin L) ℂ} (hM : IsUnit (1 + M).det) (p : List Bool)
    (U V : ℕ → Fin L → ℂ) (r : ℕ) :
    det (bord M p U V r) = det (1 + M) * det (contrMat M p U V r) := by
  have hA : IsUnit ((1 + M)ᵀ).det := by rwa [det_transpose]
  have := invertibleOfIsUnitDet _ hA
  rw [bord, det_fromBlocks₁₁, det_transpose, invOf_eq_nonsing_inv, ← transpose_nonsing_inv]
  congr 2
  have hK : M * (1 + M)⁻¹ = 1 - (1 + M)⁻¹ := by
    have := mul_nonsing_inv _ hM
    rw [Matrix.add_mul, Matrix.one_mul] at this
    exact eq_sub_of_add_eq' this
  have key : ∀ k l : Fin r, (((of fun k q => U k q : Matrix (Fin r) (Fin L) ℂ) *
      ((1 + M)⁻¹)ᵀ * (of fun q l => V l q : Matrix (Fin L) (Fin r) ℂ)) :
        Matrix (Fin r) (Fin r) ℂ) k l = V l ⬝ᵥ ((1 + M)⁻¹ *ᵥ U k) := by
    intro k l
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext k l
  rw [Matrix.sub_apply, key]
  simp only [contrMat, contr, of_apply, hK, sub_mulVec, one_mulVec, dotProduct_sub]
  split_ifs <;> ring

/-! ## Normalized correlations -/

/-- The normalized correlation `Tr (e^{-(β - τ₁) Q} a₁ ⋯ a_n e^{-τ_n Q}) / Tr e^{-β Q}` of
    creators `c†(u_k)` at the times `s_k` and annihilators `c(v_l)` at the times `t_l`, in the
    order `p`. -/
noncomputable def corr (h : Matrix (Fin L) (Fin L) ℂ) (β : ℝ) (p : List Bool) (s t : ℕ → ℂ)
    (u v : ℕ → Fin L → ℂ) : ℂ :=
  trace (tord h β (mergeL p (fun k => (s k, .cr (u k))) (fun l => (t l, .an (v l))))) /
    trace (exp (-((β : ℂ) • quad h)))

/-- **Correlations as a ratio of determinants.** -/
theorem corr_eq {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ) (p : List Bool)
    {r : ℕ} (h1 : p.count true = r) (h2 : p.count false = r) (s t : ℕ → ℂ)
    (u v : ℕ → Fin L → ℂ) :
    corr h β p s t u v = sgnP p * (det (bord (exp (-((β : ℂ) • h))) p
      (fun k => exp (s k • h) *ᵥ u k) (fun l => (exp (-(t l • h)))ᵀ *ᵥ v l) r) /
        det (1 + exp (-((β : ℂ) • h)))) := by
  have hM := isUnit_one_add_exp hh β
  rw [corr, wick_pattern hh β p h1 h2, trace_exp_quad hh, det_bordered hM]
  have := hM.ne_zero
  field_simp

open scoped ComplexOrder in
/-- The partition function is at least one: `‖det (1 + e^{-β h})‖ ≥ 1` for Hermitian `h`. -/
lemma one_le_norm_det {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ) :
    1 ≤ ‖det (1 + exp (-((β : ℂ) • h)))‖ := by
  rw [← trace_exp_quad hh]
  set X := exp (-(((β / 2 : ℝ) : ℂ) • quad h))
  have h1 : Xᴴ = X := by
    rw [← exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, quad_conjTranspose, hh.eq,
      Complex.star_def, Complex.conj_ofReal]
  have h2 : Xᴴ * X = exp (-((β : ℂ) • quad h)) := by
    rw [h1, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← neg_add, ← add_smul]
    congr 3; push_cast; ring
  have hP := posSemidef_conjTranspose_mul_self X
  rw [h2] at hP
  have hv := vac_entry (exp_vac h β)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [trace, Complex.re_sum]
  have hd : ∀ S, 0 ≤ (exp (-((β : ℂ) • quad h)) S S).re := fun S =>
    (Complex.nonneg_iff.mp hP.diag_nonneg).1
  calc (1 : ℝ) = (exp (-((β : ℂ) • quad h)) ∅ ∅).re := by rw [hv, Complex.one_re]
    _ ≤ _ := Finset.single_le_sum (fun S _ => hd S) (Finset.mem_univ ∅)

end ImpurityComplexity.Free
