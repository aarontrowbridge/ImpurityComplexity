import ImpurityComplexity.GroundIso

/-!
# Evolution with empty ancilla modes

After the swap the ancilla modes are empty and stay so: `evol_noAnc`. `kstate_ground` computes the
trace of the truncated state after the two steps of the model for the ground state.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {m L M n₀ K : ℕ}

section entries
variable {c : Type*}

lemma mul_noAnc (X : Matrix c (St (Occ m M) L) ℂ) (r : c) (b : Occ m L) :
    (X * noAnc m M L) r b = X r ((b.1, ∅), b.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((b.1, ∅), b.2)]
  · simp [noAnc]
  · rintro ⟨⟨S, A⟩, T⟩ _ h
    have : ¬ (S = b.1 ∧ A = ∅ ∧ T = b.2) := by
      rintro ⟨rfl, rfl, rfl⟩; exact h rfl
    simp [noAnc, this]
  · simp

lemma noAnc_entry (Y : Matrix (Occ m L) c ℂ) (a : St (Occ m M) L) (r : c) :
    (noAnc m M L * Y) a r = if a.1.2 = ∅ then Y (a.1.1, a.2) r else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.1.1, a.2)]
  · by_cases h : a.1.2 = ∅ <;> simp [noAnc, h]
  · rintro ⟨S, T⟩ _ h
    have : ¬ (a.1.1 = S ∧ a.1.2 = ∅ ∧ a.2 = T) := by
      rintro ⟨h1, _, h3⟩; exact h (by rw [h1, h3])
    simp [noAnc, this]
  · simp

lemma mul_noAncK (X : Matrix c (Few (Occ m M) L K) ℂ) (r : c) (b : Kept m L K) :
    (X * noAncK m M L K) r b = X r ⟨((b.1.1, ∅), b.1.2), b.2⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨((b.1.1, ∅), b.1.2), b.2⟩ : Few (Occ m M) L K)]
  · simp [noAncK, noAnc]
  · rintro ⟨⟨⟨S, A⟩, T⟩, hT⟩ _ h
    have : ¬ (S = b.1.1 ∧ A = ∅ ∧ T = b.1.2) := by
      rintro ⟨h1, h2, h3⟩; exact h (Subtype.ext (by simp [h1, h2, h3]))
    simp [noAncK, noAnc, this]
  · simp

lemma noAncK_entry (Y : Matrix (Kept m L K) c ℂ) (a : Few (Occ m M) L K) (r : c) :
    (noAncK m M L K * Y) a r = if a.1.1.2 = ∅ then Y ⟨(a.1.1.1, a.1.2), a.2⟩ r else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨(a.1.1.1, a.1.2), a.2⟩ : Kept m L K)]
  · by_cases h : a.1.1.2 = ∅ <;> simp [noAncK, noAnc, h]
  · rintro ⟨⟨S, T⟩, hT⟩ _ h
    have : ¬ (a.1.1.1 = S ∧ a.1.1.2 = ∅ ∧ a.1.2 = T) := by
      rintro ⟨h1, _, h3⟩; exact h (Subtype.ext (by simp [h1, h3]))
    simp [noAncK, noAnc, this]
  · simp
end entries

lemma noAncK_iso : (noAncK m M L K)ᴴ * noAncK m M L K = 1 := by
  ext a b
  rw [mul_noAncK, conjTranspose_apply, Matrix.one_apply, noAncK]
  by_cases h : a = b
  · subst h; simp [noAnc]
  · have : ¬ (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2) := fun h' => h (Subtype.ext (Prod.ext h'.1.symm h'.2.symm))
    simp [noAnc, h, this]

/-- `X` acts on the states with empty ancilla modes as `Y`. -/
def Rides (X : Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ) (Y : Matrix (Occ m L) (Occ m L) ℂ) : Prop :=
  X * noAnc m M L = noAnc m M L * Y

namespace Rides
variable {X X' : Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ} {Y Y' : Matrix (Occ m L) (Occ m L) ℂ}

lemma add (h : Rides X Y) (h' : Rides X' Y') : Rides (X + X') (Y + Y') := by
  rw [Rides, Matrix.add_mul, h, h', Matrix.mul_add]
lemma smul (h : Rides X Y) (z : ℂ) : Rides (z • X) (z • Y) := by
  rw [Rides, Matrix.smul_mul, h, Matrix.mul_smul]
lemma sum {ι : Type*} {s : Finset ι} {X : ι → Matrix (St (Occ m M) L) (St (Occ m M) L) ℂ}
    {Y : ι → Matrix (Occ m L) (Occ m L) ℂ} (h : ∀ c ∈ s, Rides (X c) (Y c)) :
    Rides (∑ c ∈ s, X c) (∑ c ∈ s, Y c) := by
  rw [Rides, Matrix.sum_mul, Matrix.mul_sum]; exact Finset.sum_congr rfl h

/-- Products of operators on impurity, ancillas and bath. -/
lemma kron (X : IOp m) {Z : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} (hZ : ∀ A, Z A ∅ = if A = ∅ then 1 else 0)
    (Y : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : Rides ((X ⊗ₖ Z) ⊗ₖ Y) (X ⊗ₖ Y) := by
  ext ⟨⟨S, A⟩, T⟩ ⟨S', T'⟩
  rw [mul_noAnc, noAnc_entry]
  show X S S' * Z A ∅ * Y T T' = if A = ∅ then X S S' * Y T T' else 0
  rw [hZ]; split_ifs <;> simp

/-- Truncation to fewer than `K` quanta in the bath. -/
lemma few (h : Rides X Y) : few K X * noAncK m M L K = noAncK m M L K * keep K Y := by
  ext a b
  rw [mul_noAncK, noAncK_entry]
  have := congrFun (congrFun h a.1) b.1
  rw [mul_noAnc, noAnc_entry] at this
  exact this
end Rides

lemma one_empty (A : Finset (Fin M)) :
    (1 : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) A ∅ = if A = ∅ then 1 else 0 := Matrix.one_apply

lemma parity_empty (A : Finset (Fin M)) : parity (Fin M) A ∅ = if A = ∅ then 1 else 0 := by
  rw [parity, diagonal_apply]; split_ifs with h
  · subst h; simp
  · rfl

lemma rides_imp (X : IOp m) : Rides (ext (Fin L) (ext (Fin M) X)) (imp X) :=
  Rides.kron X one_empty 1

variable {D : DiscreteModel m L} {E : ℝ}

lemma gamp_ch0 (c : Fin (m + m)) (p : Fin L) : gamp D E n₀ (ch0 n₀ c) p = amp1 D c p := by
  simp [gamp, amp, gch, gφ, chp_ch0]

lemma sum_channels {A : Type*} [AddCommMonoid A] (F : Fin (Nch m n₀) → A) (hF : ∀ c, (chp c).2 ≠ 0 → F c = 0) :
    ∑ c, F c = ∑ c, F (ch0 n₀ c) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_eq_single 0 (fun j _ hj => hF _ ?_) (by simp)
  rw [chp, Equiv.symm_apply_apply]; exact hj

lemma bf_eq {i : Type*} [Fintype i] [DecidableEq i] {n : ℕ} (P : Matrix i i ℂ) (f : Fin n → Fin L → ℂ) (c : Fin n) :
    bf P f c = P ⊗ₖ ∑ p, f c p • jw p := by
  ext ⟨S, T⟩ ⟨S', T'⟩
  simp only [bf, Matrix.sum_apply, Matrix.smul_apply, ef, kroneckerMap_apply, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The evolution of impurity and bath with empty ancilla modes.** -/
lemma evol_noAnc {h : IOp m} (hh : HasPar (parity (Fin m)) h false) (hD : D.Himp = h) {t : ℝ} (ht : 0 ≤ t)
    {A : IOp m} {o : Bool} (hA : HasPar (parity (Fin m)) A o) :
    Rides (HS (fun p => |D.ε p|) (gamp D E n₀) (evolStep M n₀ h hh ht A o hA)) (HQ D) := by
  subst hD
  rw [← HS_eq (D := D) (mstep D.Himp hh t ht A o hA) rfl rfl rfl, HS, HS]
  have e0 : ∀ c, (evolStep M n₀ D.Himp hh ht A o hA).O (ch0 n₀ c) = ext (Fin M) (chO m c) := fun c => by
    show evolO m M n₀ (ch0 n₀ c) = _
    rw [evolO, chp_ch0]; simp
  have e1 : ∀ c, bf (aP m M) (gamp D E n₀) (ch0 n₀ c) =
      (parity (Fin m) ⊗ₖ parity (Fin M)) ⊗ₖ ∑ p, amp1 D c p • jw p := fun c => by
    rw [bf_eq]; simp only [gamp_ch0]; rfl
  have key : ∀ c, Rides ((ext (Fin L) (ext (Fin M) (chO m c)))ᴴ * bf (aP m M) (gamp D E n₀) (ch0 n₀ c))
      ((ext (Fin L) (chO m c))ᴴ * bf (parity (Fin m)) (amp1 D) c) := fun c => by
    rw [e1, bf_eq, ext_H, ext_H, ext_H, ext, ext, ext, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    exact Rides.kron _ parity_empty _
  have key' : ∀ c, Rides ((bf (aP m M) (gamp D E n₀) (ch0 n₀ c))ᴴ * ext (Fin L) (ext (Fin M) (chO m c)))
      ((bf (parity (Fin m)) (amp1 D) c)ᴴ * ext (Fin L) (chO m c)) := fun c => by
    rw [e1, bf_eq, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker, parity_conj,
      parity_conj, ext, ext, ext, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one]
    exact Rides.kron _ parity_empty _
  refine ((rides_imp _).add ?_).add ?_
  · rw [sum_channels]
    · refine Rides.sum fun c _ => ?_
      rw [e0]; exact (key c).add (key' c)
    · intro c hc
      have : (evolStep M n₀ D.Himp hh ht A o hA).O c = 0 := ite_eq_right hc
      rw [this, ext, zero_kronecker, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  · show Rides (Hq _ _) (Hq _ _)
    rw [Hq, Hq]
    refine Rides.sum fun p _ => Rides.smul ?_ _
    rw [efd_eq aP_par, efd_eq (par_parity m), efd, ef, efd, ef, ← mul_kronecker_mul, ← mul_kronecker_mul,
      aP_par.sq, (par_parity m).sq, ← one_kronecker_one]
    exact Rides.kron _ one_empty _

end ImpurityComplexity.Quench
