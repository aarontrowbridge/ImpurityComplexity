import ImpurityComplexity.ModesBitsLevel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Elimination for a positive matrix

The solution of `H x = b` for a Hermitian matrix `H ≥ λ > 0` by elimination without pivoting.
After `k` rounds the program knows `x = E b`, the residual `r = b - H E b`, and the matrices
`S = H - H E H` and `V = 1 - E H`, where `E` (`elimE`) is the inverse of the leading `k × k` block
of `H`, extended by zero. The pivots are the diagonal entries of the Schur complements `S` and are at
least `λ` (`pivot_le`), and the entries of `E` are at most `1/λ` (`known_le`), so all numbers are
bounded. `dcost_solve` and `cost_solve`: `M (4 M² + 5 M + 1)` operations on `3 M` levels.
-/

namespace ImpurityComplexity.Ridge

set_option linter.unusedSectionVars false

open Matrix Arith

variable {M : ℕ}

/-! ## The recursion -/

/-- The Schur complement `H - H E H`. -/
noncomputable def sM (H E : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ := H - H * E * H

/-- The matrix `1 - E H`. -/
noncomputable def vM (H E : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ := 1 - E * H

/-- The next `E`, with the pivot `(k, k)`. -/
noncomputable def nextE (H E : Matrix (Fin M) (Fin M) ℂ) (k : Fin M) : Matrix (Fin M) (Fin M) ℂ :=
  E + (sM H E k k)⁻¹ • (vM H E * single k k 1 * (vM H E)ᴴ)

/-- The inverse of the leading `k × k` block of `H`, extended by zero. -/
noncomputable def elimE (H : Matrix (Fin M) (Fin M) ℂ) : ℕ → Matrix (Fin M) (Fin M) ℂ
  | 0 => 0
  | k + 1 => if h : k < M then nextE H (elimE H k) ⟨k, h⟩ else elimE H k

/-- What is known of `E` after `k` rounds. -/
structure Known (H : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) (E : Matrix (Fin M) (Fin M) ℂ) : Prop where
  herm : Eᴴ = E
  idem : E * H * E = E
  zero : ∀ i j : Fin M, k ≤ i.1 → E i j = 0
  fix : ∀ i j : Fin M, j.1 < k → (E * H) i j = (1 : Matrix (Fin M) (Fin M) ℂ) i j

lemma rank_one (X Y : Matrix (Fin M) (Fin M) ℂ) (k i j : Fin M) :
    (X * single k k (1 : ℂ) * Y : Matrix (Fin M) (Fin M) ℂ) i j = X i k * Y k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [mul_single_apply_same, mul_one]
  · intro l _ hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
  · simp

section algebra
variable {H E : Matrix (Fin M) (Fin M) ℂ} {k : ℕ}

lemma vM_star (hH : Hᴴ = H) (hE : Eᴴ = E) : (vM H E)ᴴ = 1 - H * E := by
  rw [vM, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hH, hE]

lemma mul_vM (H E : Matrix (Fin M) (Fin M) ℂ) : H * vM H E = sM H E := by
  rw [vM, sM, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

lemma vM_mul (hH : Hᴴ = H) (hE : Eᴴ = E) : (vM H E)ᴴ * H = sM H E := by
  rw [vM_star hH hE, sM, Matrix.sub_mul, Matrix.one_mul]

lemma vM_form (hH : Hᴴ = H) (h : Known H k E) : (vM H E)ᴴ * H * vM H E = sM H E := by
  rw [vM_mul hH h.herm, vM, Matrix.mul_sub, Matrix.mul_one, sub_eq_self, sM, Matrix.sub_mul]
  have : H * E * H * (E * H) = H * (E * H * E) * H := by simp only [Matrix.mul_assoc]
  rw [this, h.idem, Matrix.mul_assoc, sub_self]

lemma vM_right (h : Known H k E) : E * H * vM H E = 0 := by
  rw [vM, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.idem, sub_self]

lemma vM_left (hH : Hᴴ = H) (h : Known H k E) : (vM H E)ᴴ * H * E = 0 := by
  rw [vM_star hH h.herm, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (H * E),
    Matrix.mul_assoc H E, ← Matrix.mul_assoc E H E, h.idem, sub_self]

lemma sM_star (hH : Hᴴ = H) (hE : Eᴴ = E) : (sM H E)ᴴ = sM H E := by
  rw [sM, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH, hE, Matrix.mul_assoc]

/-- The new Schur complement. -/
lemma sM_next (hH : Hᴴ = H) (h : Known H k E) (p i j : Fin M) :
    sM H (nextE H E p) i j = sM H E i j - sM H E i p * (sM H E p j / sM H E p p) := by
  have e : sM H (nextE H E p) =
      sM H E - (sM H E p p)⁻¹ • (sM H E * single p p 1 * sM H E) := by
    have e1 : sM H E * single p p 1 * sM H E =
        H * (vM H E * single p p 1 * (vM H E)ᴴ) * H := by
      conv_lhs => rw [← mul_vM H E]
      conv_lhs => enter [2]; rw [mul_vM, ← vM_mul hH h.herm]
      simp only [Matrix.mul_assoc]
    rw [e1, sM, nextE, sM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      sub_sub]
  rw [e, Matrix.sub_apply, Matrix.smul_apply, rank_one, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The new matrix `1 - E H`. -/
lemma vM_next (hH : Hᴴ = H) (h : Known H k E) (p i j : Fin M) :
    vM H (nextE H E p) i j = vM H E i j - vM H E i p * (sM H E p j / sM H E p p) := by
  have e : vM H (nextE H E p) =
      vM H E - (sM H E p p)⁻¹ • (vM H E * single p p 1 * sM H E) := by
    conv_rhs => enter [2, 2, 2]; rw [← vM_mul hH h.herm]
    rw [← Matrix.mul_assoc _ _ H]
    rw [vM, nextE, Matrix.add_mul, Matrix.smul_mul, ← sub_sub, ← vM]
  rw [e, Matrix.sub_apply, Matrix.smul_apply, rank_one, smul_eq_mul, div_eq_mul_inv]
  ring

lemma rank_one_mulVec (X : Matrix (Fin M) (Fin M) ℂ) (u : Fin M → ℂ) (p i : Fin M) :
    ((X * single p p 1) *ᵥ u) i = X i p * u p := by
  rw [mulVec, dotProduct, Finset.sum_eq_single p]
  · rw [mul_single_apply_same, mul_one]
  · intro l _ hl
    rw [mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
  · simp

/-- The new solution. -/
lemma x_next (hH : Hᴴ = H) (h : Known H k E) (b : Fin M → ℂ) (p i : Fin M) :
    (nextE H E p *ᵥ b) i =
      (E *ᵥ b) i + vM H E i p * ((b - H *ᵥ (E *ᵥ b)) p / sM H E p p) := by
  have e : (vM H E)ᴴ *ᵥ b = b - H *ᵥ (E *ᵥ b) := by
    rw [vM_star hH h.herm, sub_mulVec, one_mulVec, mulVec_mulVec]
  rw [nextE, add_mulVec, Pi.add_apply, smul_mulVec, ← mulVec_mulVec, e, Pi.smul_apply,
    rank_one_mulVec, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The new residual. -/
lemma r_next (hH : Hᴴ = H) (h : Known H k E) (b : Fin M → ℂ) (p i : Fin M) :
    (b - H *ᵥ (nextE H E p *ᵥ b)) i =
      (b - H *ᵥ (E *ᵥ b)) i - sM H E i p * ((b - H *ᵥ (E *ᵥ b)) p / sM H E p p) := by
  have e : (vM H E)ᴴ *ᵥ b = b - H *ᵥ (E *ᵥ b) := by
    rw [vM_star hH h.herm, sub_mulVec, one_mulVec, mulVec_mulVec]
  have e2 : H *ᵥ (nextE H E p *ᵥ b) = H *ᵥ (E *ᵥ b) +
      (sM H E p p)⁻¹ • ((sM H E * single p p 1) *ᵥ (b - H *ᵥ (E *ᵥ b))) := by
    rw [nextE, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ← mulVec_mulVec b, e,
      mulVec_mulVec (_ - _), ← Matrix.mul_assoc, mul_vM]
  rw [e2]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, rank_one_mulVec, smul_eq_mul,
    div_eq_mul_inv]
  ring

lemma vM_diag (h : Known H k E) {i j : Fin M} (hi : k ≤ i.1) :
    vM H E i j = (1 : Matrix (Fin M) (Fin M) ℂ) i j := by
  rw [vM, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_eq_zero fun l _ => by rw [h.zero i l hi, zero_mul], sub_zero]

lemma vM_zero (h : Known H k E) {i j : Fin M} (hj : j.1 < k) : vM H E i j = 0 := by
  rw [vM, Matrix.sub_apply, h.fix i j hj, sub_self]

lemma Known.start (H : Matrix (Fin M) (Fin M) ℂ) : Known H 0 0 :=
  ⟨by simp, by simp, by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

lemma Known.next (hH : Hᴴ = H) (h : Known H k E) (hk : k < M) (h0 : sM H E ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0) :
    Known H (k + 1) (nextE H E ⟨k, hk⟩) := by
  set p : Fin M := ⟨k, hk⟩ with hp
  set s := sM H E p p with hs
  set V := vM H E with hV
  have hsr : star s = s := by
    have := congrFun (congrFun (sM_star hH h.herm) p) p
    rwa [conjTranspose_apply] at this
  have he : (single p p (1 : ℂ))ᴴ = single p p 1 := by rw [conjTranspose_single, star_one]
  refine ⟨?_, ?_, fun i j hi => ?_, fun i j hj => ?_⟩
  · rw [nextE, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, he, h.herm, ← hs, star_inv₀, hsr, Matrix.mul_assoc]
  · have a1 : E * H * (V * single p p 1 * Vᴴ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vM_right h, Matrix.zero_mul, Matrix.zero_mul]
    have a2 : V * single p p 1 * Vᴴ * H * E = 0 := by
      rw [Matrix.mul_assoc (V * _), Matrix.mul_assoc (V * _), vM_left hH h, Matrix.mul_zero]
    have a3 : V * single p p 1 * Vᴴ * H * (V * single p p 1 * Vᴴ) =
        s • (V * single p p 1 * Vᴴ) := by
      have : V * single p p 1 * Vᴴ * H * (V * single p p 1 * Vᴴ) =
          V * (single p p 1 * (Vᴴ * H * V) * single p p 1) * Vᴴ := by simp only [Matrix.mul_assoc]
      rw [this, vM_form hH h, single_mul_mul_single, one_mul, mul_one, ← hs]
      have h1 : single p p s = s • single p p (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    rw [nextE, ← hs, ← hV, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.idem,
      Matrix.mul_smul, a1, Matrix.smul_mul, Matrix.smul_mul, a2, Matrix.mul_smul, Matrix.smul_mul,
      a3, smul_zero, smul_smul, smul_smul, add_zero, zero_add, mul_assoc, inv_mul_cancel₀ h0,
      mul_one]
  · have h1 : V i p = 0 := by
      rw [hV, vM_diag h (show k ≤ i.1 by omega), one_apply_ne]
      intro h2
      have h3 : i.1 = k := by rw [h2]
      omega
    rw [nextE, Matrix.add_apply, Matrix.smul_apply, rank_one, ← hV, h1, h.zero i j (by omega),
      zero_mul, smul_zero, add_zero]
  · have h1 := vM_next hH h p i j
    have h2 : (nextE H E p * H) i j =
        (1 : Matrix (Fin M) (Fin M) ℂ) i j - vM H (nextE H E p) i j := by
      rw [vM, Matrix.sub_apply, sub_sub_cancel]
    rw [h2, h1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h3 | h3
    · have h4 : sM H E p j = 0 := by
        rw [← mul_vM, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by rw [vM_zero h h3, mul_zero]
      rw [vM_zero h h3, h4, zero_div, mul_zero, sub_zero, sub_zero]
    · have h4 : j = p := Fin.ext h3
      rw [h4, ← hs, div_self h0, mul_one, sub_self, sub_zero]

/-! ## Bounds -/

lemma form_entry (X : Matrix (Fin M) (Fin M) ℂ) (j : Fin M) :
    (Xᴴ * H * X) j j = star (fun i => X i j) ⬝ᵥ (H *ᵥ fun i => X i j) := by
  rw [Matrix.mul_assoc]; rfl

variable {lam : ℝ} (hpos : ∀ u : Fin M → ℂ, lam * ∑ i, ‖u i‖ ^ 2 ≤ (star u ⬝ᵥ (H *ᵥ u)).re)
include hpos

/-- **The pivots are at least `λ`.** -/
lemma pivot_le (hH : Hᴴ = H) (hl : 0 ≤ lam) (h : Known H k E) (hk : k < M) :
    lam ≤ ‖sM H E ⟨k, hk⟩ ⟨k, hk⟩‖ := by
  set p : Fin M := ⟨k, hk⟩ with hp
  have h1 := hpos fun i => vM H E i p
  rw [← form_entry, vM_form hH h] at h1
  have h2 : (1 : ℝ) ≤ ∑ i, ‖vM H E i p‖ ^ 2 := by
    have h3 := Finset.single_le_sum (f := fun i => ‖vM H E i p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    simpa [vM_diag h (show k ≤ p.1 from le_rfl)] using h3
  calc lam = lam * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hl
    _ ≤ _ := h1
    _ ≤ _ := Complex.re_le_norm _

/-- The entries of `E` are at most `1/λ`. -/
lemma known_le (hl : 0 < lam) (h : Known H k E) (i j : Fin M) : ‖E i j‖ ≤ 1 / lam := by
  have h1 := hpos fun i => E i j
  rw [← form_entry, h.herm, h.idem] at h1
  have h2 : ∀ i, ‖E i j‖ ^ 2 ≤ ∑ i, ‖E i j‖ ^ 2 := fun i =>
    Finset.single_le_sum (f := fun i => ‖E i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : (E j j).re ≤ ‖E j j‖ := Complex.re_le_norm _
  have h4 : lam * ‖E j j‖ ^ 2 ≤ ‖E j j‖ :=
    (mul_le_mul_of_nonneg_left (h2 j) hl.le).trans (h1.trans h3)
  have h5 : lam * ‖E j j‖ ≤ 1 := by
    rcases (norm_nonneg (E j j)).eq_or_lt with h6 | h6
    · rw [← h6]; simp
    · refine le_of_mul_le_mul_right ?_ h6
      rw [one_mul]; calc _ = lam * ‖E j j‖ ^ 2 := by ring
        _ ≤ _ := h4
  have h6 : lam * ‖E i j‖ ^ 2 ≤ ‖E j j‖ :=
    (mul_le_mul_of_nonneg_left (h2 i) hl.le).trans (h1.trans h3)
  have h7 : (lam * ‖E i j‖) ^ 2 ≤ 1 := by
    calc _ = lam * (lam * ‖E i j‖ ^ 2) := by ring
      _ ≤ lam * ‖E j j‖ := by gcongr
      _ ≤ 1 := h5
  rw [le_div_iff₀ hl, mul_comm]
  exact (sq_le_one_iff₀ (by positivity)).mp h7

lemma elimE_known (hH : Hᴴ = H) (hl : 0 < lam) : ∀ k ≤ M, Known H k (elimE H k)
  | 0, _ => Known.start H
  | k + 1, hk => by
    have ih := elimE_known hH hl k (by omega)
    rw [elimE, dite_eq_left (show k < M by omega)]
    exact ih.next hH (by omega) (norm_pos_iff.mp (hl.trans_le (pivot_le hpos hH hl.le ih _)))

/-- After `M` rounds `E` is the inverse. -/
lemma elimE_last (hH : Hᴴ = H) (hl : 0 < lam) : elimE H M = H⁻¹ := by
  refine (inv_eq_left_inv ?_).symm
  ext i j
  exact (elimE_known hpos hH hl M le_rfl).fix i j j.2

end algebra

/-- The entries of a product. -/
lemma mulVec_le {X : Matrix (Fin M) (Fin M) ℂ} {u : Fin M → ℂ} {x c : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ x)
    (hu : ∀ i, ‖u i‖ ≤ c) (i : Fin M) : ‖(X *ᵥ u) i‖ ≤ M * (x * c) := by
  rw [mulVec, dotProduct]
  have e : (M : ℝ) * (x * c) = ∑ _j : Fin M, x * c := by simp
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hX i j) (hu j) (norm_nonneg _) ((norm_nonneg _).trans (hX i j))

lemma mul_le {X Y : Matrix (Fin M) (Fin M) ℂ} {x c : ℝ} (hX : ∀ i j, ‖X i j‖ ≤ x)
    (hY : ∀ i j, ‖Y i j‖ ≤ c) (i j : Fin M) : ‖(X * Y) i j‖ ≤ M * (x * c) :=
  mulVec_le (u := fun l => Y l j) hX (fun l => hY l j) i

/-! ## One round -/

variable {Ω : Type*} {S₀ : Set (Ω → ℂ)} {R μ X : ℝ}

/-- The numbers of the next round. -/
noncomputable def nextSet (S V : Ω → Matrix (Fin M) (Fin M) ℂ) (x r : Ω → Fin M → ℂ) (p : Fin M) :
    Set (Ω → ℂ) :=
  ((Set.range fun (q : Fin M × Fin M) ω => S ω q.1 q.2 - S ω q.1 p * (S ω p q.2 / S ω p p)) ∪
    Set.range fun (q : Fin M × Fin M) ω => V ω q.1 q.2 - V ω q.1 p * (S ω p q.2 / S ω p p)) ∪
  ((Set.range fun (i : Fin M) ω => x ω i + V ω i p * (r ω p / S ω p p)) ∪
    Set.range fun (i : Fin M) ω => r ω i - S ω i p * (r ω p / S ω p p))

section round
variable {S V : Ω → Matrix (Fin M) (Fin M) ℂ} {x r : Ω → Fin M → ℂ} (p : Fin M)
  (hS : mEnt S ⊆ S₀) (hV : mEnt V ⊆ S₀) (hx : vEnt x ⊆ S₀) (hr : vEnt r ⊆ S₀)
include hS hV hx hr

/-- One round of the elimination takes `4 M² + 5 M + 1` operations on three levels. -/
lemma dcost_round (hμ : 0 < μ) (hX : 1 ≤ X) (hR : X + X ^ 2 / μ ≤ R)
    (bS : ∀ ω i j, ‖S ω i j‖ ≤ X) (bV : ∀ ω i j, ‖V ω i j‖ ≤ X) (bx : ∀ ω i, ‖x ω i‖ ≤ X)
    (br : ∀ ω i, ‖r ω i‖ ≤ X) (hp : ∀ ω, μ ≤ ‖S ω p p‖) :
    DComputes R μ S₀ (nextSet S V x r p) (4 * M ^ 2 + 5 * M + 1) 3 := by
  have hdiv : ∀ {a : ℂ} (ω : Ω), ‖a‖ ≤ X → ‖a / S ω p p‖ ≤ X / μ := fun {a} ω ha => by
    rw [norm_div]; exact div_le_div₀ (by linarith) ha hμ (hp ω)
  have hXμ : X / μ ≤ R := by
    refine le_trans ?_ hR
    have : X / μ ≤ X ^ 2 / μ := by gcongr; nlinarith
    linarith
  have hprod : ∀ {a c : ℂ} (ω : Ω), ‖a‖ ≤ X → ‖c‖ ≤ X → ‖a * (c / S ω p p)‖ ≤ X ^ 2 / μ :=
    fun {a c} ω ha hc => by
      rw [norm_mul, sq, mul_div_assoc]
      exact mul_le_mul ha (hdiv ω hc) (norm_nonneg _) (by linarith)
  have h1 : DComputes R μ S₀ ((Set.range fun (j : Fin M) ω => S ω p j / S ω p p) ∪
      {fun ω => r ω p / S ω p p}) (M + 1) 1 := by
    have h := DComputes.range (R := R) (μ := μ) (S := S₀) (k := 1) (d := 1)
      (f := fun (j : Fin M) ω => S ω p j / S ω p p) fun j =>
        dcost_div (mEnt_sub.mp hS p j) (mEnt_sub.mp hS p p) hp fun ω =>
          (hdiv ω (bS ω p j)).trans hXμ
    rw [Fintype.card_fin, mul_one] at h
    exact h.union (dcost_div (vEnt_sub.mp hr p) (mEnt_sub.mp hS p p) hp fun ω =>
      (hdiv ω (br ω p)).trans hXμ)
  refine (h1.bind (k' := M * M * 2 + M * M * 2 + (M * 2 + M * 2)) (d' := 2)
    fun S₁ s1 t1 => ?_).le (by nlinarith) (by omega)
  have ht : ∀ j, (fun ω => S ω p j / S ω p p) ∈ S₁ := fun j => t1 (.inl ⟨j, rfl⟩)
  have hq : (fun ω => r ω p / S ω p p) ∈ S₁ := t1 (.inr rfl)
  have hsub : ∀ {a b c : Ω → ℂ}, a ∈ S₀ → b ∈ S₀ → (fun ω => c ω / S ω p p) ∈ S₁ →
      (∀ ω, ‖a ω‖ ≤ X) → (∀ ω, ‖b ω‖ ≤ X) → (∀ ω, ‖c ω‖ ≤ X) →
        DComputes R μ S₁ {fun ω => a ω - b ω * (c ω / S ω p p)} 2 2 := fun ha hb hc na nb nc =>
    (dcost_mul (s1 hb) hc fun ω => (hprod ω (nb ω) (nc ω)).trans (by linarith)).bind
      fun S₂ s2 t2 => dcost_sub (s2 (s1 ha)) (sub_single.mp t2) fun ω =>
        (norm_sub_le _ _).trans ((add_le_add (na ω) (hprod ω (nb ω) (nc ω))).trans hR)
  have hadd : ∀ {a b c : Ω → ℂ}, a ∈ S₀ → b ∈ S₀ → (fun ω => c ω / S ω p p) ∈ S₁ →
      (∀ ω, ‖a ω‖ ≤ X) → (∀ ω, ‖b ω‖ ≤ X) → (∀ ω, ‖c ω‖ ≤ X) →
        DComputes R μ S₁ {fun ω => a ω + b ω * (c ω / S ω p p)} 2 2 := fun ha hb hc na nb nc =>
    (dcost_mul (s1 hb) hc fun ω => (hprod ω (nb ω) (nc ω)).trans (by linarith)).bind
      fun S₂ s2 t2 => dcost_add (s2 (s1 ha)) (sub_single.mp t2) fun ω =>
        (norm_add_le _ _).trans ((add_le_add (na ω) (hprod ω (nb ω) (nc ω))).trans hR)
  have hc : Fintype.card (Fin M × Fin M) = M * M := by simp
  have g1 := DComputes.range (α := Fin M × Fin M) fun q => hsub (mEnt_sub.mp hS q.1 q.2)
    (mEnt_sub.mp hS q.1 p) (ht q.2) (fun ω => bS ω q.1 q.2) (fun ω => bS ω q.1 p)
    fun ω => bS ω p q.2
  have g2 := DComputes.range (α := Fin M × Fin M) fun q => hsub (mEnt_sub.mp hV q.1 q.2)
    (mEnt_sub.mp hV q.1 p) (ht q.2) (fun ω => bV ω q.1 q.2) (fun ω => bV ω q.1 p)
    fun ω => bS ω p q.2
  have g3 := DComputes.range (α := Fin M) fun i => hadd (vEnt_sub.mp hx i) (mEnt_sub.mp hV i p) hq
    (fun ω => bx ω i) (fun ω => bV ω i p) fun ω => br ω p
  have g4 := DComputes.range (α := Fin M) fun i => hsub (vEnt_sub.mp hr i) (mEnt_sub.mp hS i p) hq
    (fun ω => br ω i) (fun ω => bS ω i p) fun ω => br ω p
  rw [hc] at g1 g2
  rw [Fintype.card_fin] at g3 g4
  exact (g1.union g2).union (g3.union g4)

/-- One round of the elimination, without bounds. -/
lemma cost_round (hp : ∀ ω, S ω p p ≠ 0) :
    Computes S₀ (nextSet S V x r p) (4 * M ^ 2 + 5 * M + 1) := by
  have h1 : Computes S₀ ((Set.range fun (j : Fin M) ω => S ω p j / S ω p p) ∪
      {fun ω => r ω p / S ω p p}) (M + 1) := by
    have h := Computes.range (S := S₀) (k := 1) (f := fun (j : Fin M) ω => S ω p j / S ω p p)
      fun j => .op (.div (mEnt_sub.mp hS p j) (mEnt_sub.mp hS p p) hp)
    rw [Fintype.card_fin, mul_one] at h
    exact h.union (.op (.div (vEnt_sub.mp hr p) (mEnt_sub.mp hS p p) hp))
  refine (h1.bind (k' := M * M * 2 + M * M * 2 + (M * 2 + M * 2)) fun S₁ s1 t1 => ?_).le
    (by nlinarith)
  have ht : ∀ j, (fun ω => S ω p j / S ω p p) ∈ S₁ := fun j => t1 (.inl ⟨j, rfl⟩)
  have hq : (fun ω => r ω p / S ω p p) ∈ S₁ := t1 (.inr rfl)
  have hsub : ∀ {a b c : Ω → ℂ}, a ∈ S₀ → b ∈ S₀ → (fun ω => c ω / S ω p p) ∈ S₁ →
      Computes S₁ {fun ω => a ω - b ω * (c ω / S ω p p)} 2 := fun ha hb hc =>
    (cost_mul (s1 hb) hc).bind fun S₂ s2 t2 => .op (.sub (s2 (s1 ha)) (sub_single.mp t2))
  have hadd : ∀ {a b c : Ω → ℂ}, a ∈ S₀ → b ∈ S₀ → (fun ω => c ω / S ω p p) ∈ S₁ →
      Computes S₁ {fun ω => a ω + b ω * (c ω / S ω p p)} 2 := fun ha hb hc =>
    (cost_mul (s1 hb) hc).bind fun S₂ s2 t2 => .op (.add (s2 (s1 ha)) (sub_single.mp t2))
  have hc : Fintype.card (Fin M × Fin M) = M * M := by simp
  have g1 := Computes.range (α := Fin M × Fin M) fun q => hsub (mEnt_sub.mp hS q.1 q.2)
    (mEnt_sub.mp hS q.1 p) (ht q.2)
  have g2 := Computes.range (α := Fin M × Fin M) fun q => hsub (mEnt_sub.mp hV q.1 q.2)
    (mEnt_sub.mp hV q.1 p) (ht q.2)
  have g3 := Computes.range (α := Fin M) fun i => hadd (vEnt_sub.mp hx i) (mEnt_sub.mp hV i p) hq
  have g4 := Computes.range (α := Fin M) fun i => hsub (vEnt_sub.mp hr i) (mEnt_sub.mp hS i p) hq
  rw [hc] at g1 g2
  rw [Fintype.card_fin] at g3 g4
  exact (g1.union g2).union (g3.union g4)

end round

/-! ## The program -/

section solve
variable {H : Ω → Matrix (Fin M) (Fin M) ℂ} {b : Ω → Fin M → ℂ}

/-- The numbers known after `k` rounds. -/
noncomputable def roundSet (H : Ω → Matrix (Fin M) (Fin M) ℂ) (b : Ω → Fin M → ℂ) (k : ℕ) :
    Set (Ω → ℂ) :=
  (mEnt (fun ω => sM (H ω) (elimE (H ω) k)) ∪ mEnt fun ω => vM (H ω) (elimE (H ω) k)) ∪
    ((vEnt fun ω => elimE (H ω) k *ᵥ b ω) ∪ vEnt fun ω => b ω - H ω *ᵥ (elimE (H ω) k *ᵥ b ω))

lemma roundSet_zero (hS : mEnt H ⊆ S₀) (hb : vEnt b ⊆ S₀) (h0 : (fun _ => (0 : ℂ)) ∈ S₀)
    (h1 : (fun _ => (1 : ℂ)) ∈ S₀) : roundSet H b 0 ⊆ S₀ := by
  rintro _ ((⟨q, rfl⟩ | ⟨q, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩))
  · have := mEnt_sub.mp hS q.1 q.2
    simpa [sM, elimE] using this
  · by_cases h : q.1 = q.2
    · simpa [vM, elimE, h] using h1
    · simpa [vM, elimE, one_apply_ne h] using h0
  · simpa [elimE] using h0
  · have := vEnt_sub.mp hb i
    simpa [elimE] using this

lemma roundSet_succ (hH : ∀ ω, (H ω)ᴴ = H ω) {k : ℕ} (hk : k < M)
    (hK : ∀ ω, Known (H ω) k (elimE (H ω) k)) : roundSet H b (k + 1) =
      nextSet (fun ω => sM (H ω) (elimE (H ω) k)) (fun ω => vM (H ω) (elimE (H ω) k))
        (fun ω => elimE (H ω) k *ᵥ b ω) (fun ω => b ω - H ω *ᵥ (elimE (H ω) k *ᵥ b ω)) ⟨k, hk⟩ := by
  have hE : ∀ ω, elimE (H ω) (k + 1) = nextE (H ω) (elimE (H ω) k) ⟨k, hk⟩ := fun ω => by
    rw [elimE, dite_eq_left hk]
  rw [roundSet, nextSet, mEnt, mEnt, vEnt, vEnt]
  simp only [hE, sM_next (hH _) (hK _), vM_next (hH _) (hK _), x_next (hH _) (hK _),
    r_next (hH _) (hK _)]

/-- **Solution of a positive system, with levels.** For a family of Hermitian `M × M` matrices
    `H ≥ λ > 0`, with entries at most `h`, and right-hand sides `b` with entries at most
    `β`, one program computes `H⁻¹ b` from the entries of `H` and `b` and the constants `0` and `1`
    by `M (4 M² + 5 M + 1)` operations on `3 M` levels. Its divisors are at least `λ`, its values at
    most `X + X²/λ`, `X = (M + 1) h β (1 + M h/λ)`. -/
theorem dcost_solve {lam h β : ℝ} (hl : 0 < lam) (hH : ∀ ω, (H ω)ᴴ = H ω)
    (hpos : ∀ ω (u : Fin M → ℂ), lam * ∑ i, ‖u i‖ ^ 2 ≤ (star u ⬝ᵥ (H ω *ᵥ u)).re) (h1 : 1 ≤ h)
    (hβ1 : 1 ≤ β) (hh : ∀ ω i j, ‖H ω i j‖ ≤ h) (hβ : ∀ ω i, ‖b ω i‖ ≤ β)
    (hX : (M + 1) * h * β * (1 + M * h / lam) ≤ X) (hR : X + X ^ 2 / lam ≤ R)
    (hS : mEnt H ⊆ S₀) (hb : vEnt b ⊆ S₀) (c0 : (fun _ => (0 : ℂ)) ∈ S₀)
    (c1 : (fun _ => (1 : ℂ)) ∈ S₀) :
    DComputes R lam S₀ (vEnt fun ω => (H ω)⁻¹ *ᵥ b ω) (M * (4 * M ^ 2 + 5 * M + 1)) (M * 3) := by
  set W := 1 + M * h / lam with hW
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hq0 : 0 ≤ M * h / lam := by positivity
  have hW1 : 1 ≤ W := by linarith
  have hhβ : 1 ≤ h * β := one_le_mul_of_one_le_of_one_le h1 hβ1
  have hmono : ∀ c : ℝ, 0 ≤ c → c ≤ M + 1 → ∀ g, 0 ≤ g → g ≤ h * β → c * g * W ≤ X :=
    fun c hc hc1 g hg hg1 => by
      refine le_trans ?_ hX
      rw [mul_assoc ((M : ℝ) + 1)]
      gcongr
  have hl' : ∀ k ≤ M, ∀ ω, (∀ i j, ‖sM (H ω) (elimE (H ω) k) i j‖ ≤ X) ∧
      (∀ i j, ‖vM (H ω) (elimE (H ω) k) i j‖ ≤ X) ∧ (∀ i, ‖(elimE (H ω) k *ᵥ b ω) i‖ ≤ X) ∧
        ∀ i, ‖(b ω - H ω *ᵥ (elimE (H ω) k *ᵥ b ω)) i‖ ≤ X := fun k hk ω => by
    have hE := known_le (hpos ω) hl (elimE_known (hpos ω) (hH ω) hl k hk)
    have bV : ∀ i j, ‖vM (H ω) (elimE (H ω) k) i j‖ ≤ W := fun i j => by
      rw [vM, Matrix.sub_apply]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Matrix.one_apply]; split_ifs <;> simp
      · refine (mul_le hE (hh ω) i j).trans (le_of_eq ?_)
        field_simp
    have bx : ∀ i, ‖(elimE (H ω) k *ᵥ b ω) i‖ ≤ M * (1 / lam * β) := mulVec_le hE (hβ ω)
    have hqh : (M : ℝ) * (1 / lam) ≤ M * h / lam := by
      rw [mul_one_div]; gcongr; nlinarith
    refine ⟨fun i j => ?_, fun i j => (bV i j).trans ?_, fun i => (bx i).trans ?_, fun i => ?_⟩
    · rw [← mul_vM]
      refine (mul_le (hh ω) bV i j).trans ?_
      calc _ = M * h * W := by ring
        _ ≤ X := hmono M hM0 (by linarith) h (by linarith) (by nlinarith)
    · calc W = 1 * 1 * W := by ring
        _ ≤ X := hmono 1 zero_le_one (by linarith) 1 zero_le_one hhβ
    · calc _ = 1 * β * (M * (1 / lam)) := by ring
        _ ≤ 1 * β * W := by gcongr; linarith
        _ ≤ X := hmono 1 zero_le_one (by linarith) β (by linarith) (by nlinarith)
    · rw [Pi.sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (hβ ω i) (mulVec_le (hh ω) bx i)).trans ?_)
      calc _ = β * (1 + M * (M * h / lam)) := by field_simp
        _ ≤ β * ((M + 1) * W) := by
          gcongr
          rw [hW]
          nlinarith
        _ = (M + 1) * β * W := by ring
        _ ≤ X := hmono _ (by linarith) le_rfl β (by linarith) (by nlinarith)
  have hX1 : 1 ≤ X := by
    have := hmono 1 zero_le_one (by linarith) 1 zero_le_one hhβ
    linarith
  have key := DComputes.loop (R := R) (μ := lam) (S := S₀) (T := roundSet H b)
    (k := 4 * M ^ 2 + 5 * M + 1) (d := 3) M (roundSet_zero hS hb c0 c1) fun k hk S' _ hT => by
      rw [roundSet_succ hH hk fun ω => elimE_known (hpos ω) (hH ω) hl k hk.le]
      have hb' := hl' k hk.le
      exact dcost_round ⟨k, hk⟩ (fun _ h => hT (.inl (.inl h))) (fun _ h => hT (.inl (.inr h)))
        (fun _ h => hT (.inr (.inl h))) (fun _ h => hT (.inr (.inr h))) hl hX1 hR
        (fun ω => (hb' ω).1) (fun ω => (hb' ω).2.1) (fun ω => (hb' ω).2.2.1)
        (fun ω => (hb' ω).2.2.2) fun ω =>
          pivot_le (hpos ω) (hH ω) hl.le (elimE_known (hpos ω) (hH ω) hl k hk.le) hk
  refine key.mono subset_rfl ?_ le_rfl le_rfl le_rfl
  intro f hf
  refine .inr (.inl ?_)
  simpa only [elimE_last (hpos _) (hH _) hl] using hf

/-- **Solution of a positive system.** For a family of Hermitian positive definite `M × M` matrices
    `H` one program computes `H⁻¹ b` from the entries of `H` and `b` and the constants `0` and `1`
    by `M (4 M² + 5 M + 1)` operations. -/
theorem cost_solve {lam : Ω → ℝ} (hl : ∀ ω, 0 < lam ω) (hH : ∀ ω, (H ω)ᴴ = H ω)
    (hpos : ∀ ω (u : Fin M → ℂ), lam ω * ∑ i, ‖u i‖ ^ 2 ≤ (star u ⬝ᵥ (H ω *ᵥ u)).re)
    (hS : mEnt H ⊆ S₀) (hb : vEnt b ⊆ S₀) (c0 : (fun _ => (0 : ℂ)) ∈ S₀)
    (c1 : (fun _ => (1 : ℂ)) ∈ S₀) :
    Computes S₀ (vEnt fun ω => (H ω)⁻¹ *ᵥ b ω) (M * (4 * M ^ 2 + 5 * M + 1)) := by
  have hK : ∀ k ≤ M, ∀ ω, Known (H ω) k (elimE (H ω) k) := fun k hk ω =>
    elimE_known (hpos ω) (hH ω) (hl ω) k hk
  have key := Computes.loop (S := S₀) (T := roundSet H b) (k := 4 * M ^ 2 + 5 * M + 1) M
    (roundSet_zero hS hb c0 c1) fun k hk S' _ hT => by
      rw [roundSet_succ hH hk (hK k hk.le)]
      exact cost_round ⟨k, hk⟩ (fun _ h => hT (.inl (.inl h))) (fun _ h => hT (.inl (.inr h)))
        (fun _ h => hT (.inr (.inl h))) (fun _ h => hT (.inr (.inr h))) fun ω =>
          norm_pos_iff.mp ((hl ω).trans_le (pivot_le (hpos ω) (hH ω) (hl ω).le (hK k hk.le ω) hk))
  refine key.mono subset_rfl ?_ le_rfl
  intro f hf
  refine .inr (.inl ?_)
  simpa only [elimE_last (hpos _) (hH _) (hl _)] using hf

end solve

end ImpurityComplexity.Ridge
