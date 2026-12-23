import ImpurityComplexity.QuenchValue

/-!
# Truncated dynamics is the dynamics of an impurity with a counter

Give the impurity a counter with values `0, …, K-1` that goes up when the bath gains a quantum and
down when it loses one; at the top it blocks the gain. Started from zero the counter equals the
number of quanta. So the dynamics truncated to fewer than `K` quanta is the dynamics of an impurity
model with the same bath (`counter_state`), to which the exchange theorem applies.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {i : Type*} [Fintype i] [DecidableEq i] {L n : ℕ} {P : Matrix i i ℂ} {K : ℕ}

/-- The counter goes up. -/
def up (K : ℕ) : Matrix (Fin K) (Fin K) ℂ := fun a b => if a.val = b.val + 1 then 1 else 0

lemma norm_up_le : ‖up K‖ ≤ 1 := by
  have h : (up K)ᴴ * up K = diagonal fun b : Fin K => if b.val + 1 < K then (1 : ℂ) else 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hb : b.val + 1 < K
    · rw [Finset.sum_eq_single (⟨b.val + 1, hb⟩ : Fin K)]
      · by_cases hab : a = b
        · subst hab; simp [up, hb]
        · have : ¬ b.val = a.val := fun h => hab (Fin.ext h.symm)
          simp [up, hab, this]
      · intro c _ hc
        have : ¬ c.val = b.val + 1 := fun h => hc (Fin.ext h)
        simp [up, this]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_cases hab : a = b
        · subst hab; simp only [ite_true]; rw [ite_eq_right hb]
        · rw [ite_eq_right hab]
      · intro c _
        have : ¬ c.val = b.val + 1 := fun h => hb (h ▸ c.isLt)
        simp [up, this]
  have h2 : ‖up K‖ * ‖up K‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, h, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
    split_ifs <;> simp
  nlinarith [norm_nonneg (up K)]

/-- Configurations of impurity and bath with fewer than `K` quanta. -/
abbrev Few (i : Type*) (L K : ℕ) := {x : St i L // x.2.card < K}

/-- Restriction to fewer than `K` quanta. -/
def few (K : ℕ) (X : Matrix (St i L) (St i L) ℂ) : Matrix (Few i L K) (Few i L K) ℂ :=
  X.submatrix Subtype.val Subtype.val

/-- `|x, S⟩ ↦ |x, |S|, S⟩`. -/
def cnt (i : Type*) [DecidableEq i] (L K : ℕ) : Matrix (St (i × Fin K) L) (Few i L K) ℂ := fun a b =>
  if a.1.1 = b.1.1 ∧ a.2 = b.1.2 ∧ a.1.2.val = b.1.2.card then 1 else 0

lemma mul_cnt {c : Type*} (M : Matrix c (St (i × Fin K) L) ℂ) (r : c) (b : Few i L K) :
    (M * cnt i L K) r b = M r ((b.1.1, ⟨b.1.2.card, b.2⟩), b.1.2) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((b.1.1, ⟨b.1.2.card, b.2⟩), b.1.2)]
  · simp [cnt]
  · rintro ⟨⟨x, k⟩, S⟩ _ h
    have : ¬ (x = b.1.1 ∧ S = b.1.2 ∧ k.val = b.1.2.card) := by
      rintro ⟨rfl, rfl, h3⟩
      exact h (by congr; exact Fin.ext h3)
    simp [cnt, this]
  · simp

lemma cnt_mul {c : Type*} (M : Matrix (Few i L K) c ℂ) (a : St (i × Fin K) L) (r : c) :
    (cnt i L K * M) a r = if h : a.1.2.val = a.2.card then
      M ⟨(a.1.1, a.2), h ▸ a.1.2.isLt⟩ r else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(a.1.1, a.2), h ▸ a.1.2.isLt⟩ : Few i L K)]
    · simp [cnt, h]
    · rintro ⟨⟨x, S⟩, hS⟩ _ hne
      have : ¬ (a.1.1 = x ∧ a.2 = S ∧ a.1.2.val = S.card) := by
        rintro ⟨h1, h2, _⟩
        exact hne (by subst h1; subst h2; rfl)
      simp [cnt, this]
    · simp
  · refine Finset.sum_eq_zero ?_
    rintro ⟨⟨x, S⟩, hS⟩ _
    have : ¬ (a.1.1 = x ∧ a.2 = S ∧ a.1.2.val = S.card) := by
      rintro ⟨_, h2, h3⟩; exact h (by rw [h2]; exact h3)
    simp [cnt, this]

lemma cnt_iso : (cnt i L K)ᴴ * cnt i L K = 1 := by
  ext a b
  rw [mul_cnt, conjTranspose_apply, cnt, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have : ¬ (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 ∧ b.1.2.card = a.1.2.card) := by
      rintro ⟨h1, h2, _⟩; exact h (Subtype.ext (Prod.ext h1.symm h2.symm))
    simp [h, this]

/-- The counter follows the bath. -/
def Follows (Z : Matrix (Fin K) (Fin K) ℂ) (Y : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) : Prop :=
  ∀ S T, Y S T ≠ 0 → ∀ (hT : T.card < K) (k : Fin K),
    Z k ⟨T.card, hT⟩ = if k.val = S.card then 1 else 0

lemma follow {Z : Matrix (Fin K) (Fin K) ℂ} {Y : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ}
    (h : Follows Z Y) (X : Matrix i i ℂ) :
    ((X ⊗ₖ Z) ⊗ₖ Y) * cnt i L K = cnt i L K * few K (X ⊗ₖ Y) := by
  ext ⟨⟨x, k⟩, S⟩ ⟨⟨y, T⟩, hT⟩
  rw [mul_cnt, cnt_mul]
  show X x y * Z k _ * Y S T = _
  by_cases hY : Y S T = 0
  · split_ifs
    · show _ = X x y * Y S T; rw [hY]; ring
    · rw [hY, mul_zero]
  · rw [h S T hY hT k]
    split_ifs with h1
    · show _ = X x y * Y S T; ring
    · ring

lemma follows_one {Y : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ}
    (h : ∀ S T, Y S T ≠ 0 → S.card = T.card) : Follows (1 : Matrix (Fin K) (Fin K) ℂ) Y := by
  intro S T hY hT k
  rw [h S T hY, Matrix.one_apply]
  simp [Fin.ext_iff]

lemma jw_card {p : Fin L} {S T : Finset (Fin L)} (h : jw p S T ≠ 0) : S.card + 1 = T.card := by
  rw [jw] at h
  split_ifs at h with h1
  · rw [h1.2, Finset.card_insert_of_notMem h1.1]
  · exact absurd rfl h

lemma follows_up (p : Fin L) : Follows (up K) (jw p)ᴴ := by
  intro S T hY hT k
  have h : jw p T S ≠ 0 := by
    intro h0; apply hY; rw [conjTranspose_apply, h0, star_zero]
  rw [up, ← jw_card h]

lemma follows_down (p : Fin L) : Follows (up K)ᴴ (jw p) := by
  intro S T hY hT k
  have h := jw_card hY
  rw [conjTranspose_apply, up]
  by_cases h1 : k.val = S.card
  · simp [h1, ← h]
  · have : ¬ T.card = k.val + 1 := by omega
    simp [h1, this]

lemma follows_diag (g : Finset (Fin L) → ℂ) : Follows (1 : Matrix (Fin K) (Fin K) ℂ) (diagonal g) :=
  follows_one fun S T h => by
    by_contra hne
    exact h (diagonal_apply_ne _ fun h2 => hne (by rw [h2]))

lemma follows_unit : Follows (1 : Matrix (Fin K) (Fin K) ℂ)
    (1 : Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ) := follows_one fun S T h => by
  by_contra hne
  exact h (one_apply_ne fun h2 => hne (by rw [h2]))

/-! ## The impurity with a counter -/

/-- The parity ignores the counter. -/
def cP (P : Matrix i i ℂ) (K : ℕ) : Matrix (i × Fin K) (i × Fin K) ℂ := P ⊗ₖ 1

lemma cP_par (hP : Par P) : Par (cP P K) where
  sq := by rw [cP, ← mul_kronecker_mul, hP.sq, Matrix.one_mul, one_kronecker_one]
  herm := by rw [cP, conjTranspose_kronecker, hP.herm, conjTranspose_one]

lemma HasPar.counter {A : Matrix i i ℂ} {o : Bool} (h : HasPar P A o) (Z : Matrix (Fin K) (Fin K) ℂ) :
    HasPar (cP P K) (A ⊗ₖ Z) o := by
  rw [HasPar, cP, ← mul_kronecker_mul, ← mul_kronecker_mul, h, smul_kronecker, Matrix.one_mul,
    Matrix.mul_one]

section
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma norm_kron_one_le (X : Matrix a a ℂ) : ‖X ⊗ₖ (1 : Matrix b b ℂ)‖ ≤ ‖X‖ := by
  let φ : Matrix a a ℂ →⋆ₐ[ℂ] Matrix (a × b) (a × b) ℂ :=
    { toFun := fun X => X ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := zero_kronecker _
      map_add' := fun X Y => add_kronecker _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, smul_kronecker,
        one_kronecker_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

lemma norm_one_kron_le (X : Matrix b b ℂ) : ‖(1 : Matrix a a ℂ) ⊗ₖ X‖ ≤ ‖X‖ := by
  let φ : Matrix b b ℂ →⋆ₐ[ℂ] Matrix (a × b) (a × b) ℂ :=
    { toFun := fun X => 1 ⊗ₖ X
      map_one' := one_kronecker_one
      map_mul' := fun X Y => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun X Y => kronecker_add _ _ _
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul,
        one_kronecker_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one] }
  exact NonUnitalStarAlgHom.norm_apply_le φ X

lemma norm_kron_le {X : Matrix a a ℂ} {Z : Matrix b b ℂ} (hX : ‖X‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) :
    ‖X ⊗ₖ Z‖ ≤ 1 := by
  have e : X ⊗ₖ Z = (X ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix a a ℂ) ⊗ₖ Z) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_kron_one_le X).trans hX)
    ((norm_one_kron_le Z).trans hZ) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
end

/-- A step of the impurity with a counter. -/
noncomputable def cstep (K : ℕ) (s : QStep P n) : QStep (cP P K) n where
  h := s.h ⊗ₖ 1
  O c := s.O c ⊗ₖ up K
  on := s.on
  t := s.t
  A := s.A ⊗ₖ 1
  left := s.left
  o := s.o
  h_even := s.h_even.counter 1
  O_odd c := (s.O_odd c).counter _
  O_le c := norm_kron_le (s.O_le c) norm_up_le
  t_nonneg := s.t_nonneg
  A_par := s.A_par.counter 1

lemma few_add (X Y : Matrix (St i L) (St i L) ℂ) : few K (X + Y) = few K X + few K Y := rfl
lemma few_smul (z : ℂ) (X : Matrix (St i L) (St i L) ℂ) : few K (z • X) = z • few K X := rfl
lemma few_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (St i L) (St i L) ℂ) :
    few K (∑ c ∈ s, X c) = ∑ c ∈ s, few K (X c) := by
  ext a b; simp [few, Matrix.sum_apply]

/-- `M` acts on the followed states as the truncation of `X`. -/
def Tracks (K : ℕ) (M : Matrix (St (i × Fin K) L) (St (i × Fin K) L) ℂ)
    (X : Matrix (St i L) (St i L) ℂ) : Prop := M * cnt i L K = cnt i L K * few K X

namespace Tracks
variable {M M' : Matrix (St (i × Fin K) L) (St (i × Fin K) L) ℂ} {X X' : Matrix (St i L) (St i L) ℂ}

lemma add (h : Tracks K M X) (h' : Tracks K M' X') : Tracks K (M + M') (X + X') := by
  rw [Tracks, Matrix.add_mul, h, h', few_add, Matrix.mul_add]
lemma smul (h : Tracks K M X) (z : ℂ) : Tracks K (z • M) (z • X) := by
  rw [Tracks, Matrix.smul_mul, h, few_smul, Matrix.mul_smul]
lemma sum {ι : Type*} {s : Finset ι} {M : ι → Matrix (St (i × Fin K) L) (St (i × Fin K) L) ℂ}
    {X : ι → Matrix (St i L) (St i L) ℂ} (h : ∀ c ∈ s, Tracks K (M c) (X c)) :
    Tracks K (∑ c ∈ s, M c) (∑ c ∈ s, X c) := by
  rw [Tracks, Matrix.sum_mul, few_sum, Matrix.mul_sum]; exact Finset.sum_congr rfl h
lemma zero : Tracks K (0 : Matrix (St (i × Fin K) L) (St (i × Fin K) L) ℂ) 0 := by
  rw [Tracks, Matrix.zero_mul]
  exact (Matrix.mul_zero _).symm
lemma exp (h : Tracks K M X) : cnt i L K * NormedSpace.exp (few K X) =
    NormedSpace.exp M * cnt i L K := (exp_intertwine h).symm
/-- From the other side. -/
lemma dag (h : Tracks K M X) : (cnt i L K)ᴴ * Mᴴ = few K Xᴴ * (cnt i L K)ᴴ := by
  have := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul] at this
  exact this
end Tracks

lemma tracks_ext (X : Matrix i i ℂ) : Tracks K (ext (Fin L) (X ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)))
    (ext (Fin L) X) := follow follows_unit X

lemma tracks_TP : Tracks K (TP (cP P K) L) (TP P L) := follow (follows_diag _) P

lemma tracks_HS (hP : Par P) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (s : QStep P n) :
    Tracks K (HS e f (cstep K s)) (HS e f s) := by
  have hP' := cP_par (K := K) hP
  refine ((tracks_ext s.h).add (Tracks.sum fun c _ => Tracks.add ?_ ?_)).add ?_
  · rw [bf, bf, Finset.mul_sum, Finset.mul_sum]
    refine Tracks.sum fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul]
    refine Tracks.smul ?_ _
    have h1 : (ext (Fin L) ((cstep K s).O c))ᴴ * ef (cP P K) p =
        (((s.O c)ᴴ * P) ⊗ₖ (up K)ᴴ) ⊗ₖ jw p := by
      rw [ext_H, ef, ext_kron]
      show ((s.O c ⊗ₖ up K)ᴴ * (P ⊗ₖ 1)) ⊗ₖ _ = _
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    have h2 : (ext (Fin L) (s.O c))ᴴ * ef P p = ((s.O c)ᴴ * P) ⊗ₖ jw p := by
      rw [ext_H, ef, ext_kron]
    rw [h1, h2]; exact follow (follows_down p) _
  · rw [bfH, bfH, Finset.sum_mul, Finset.sum_mul]
    refine Tracks.sum fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul]
    refine Tracks.smul ?_ _
    have h1 : (ef (cP P K) p)ᴴ * ext (Fin L) ((cstep K s).O c) =
        ((P * s.O c) ⊗ₖ up K) ⊗ₖ (jw p)ᴴ := by
      rw [efd_eq hP', efd, kron_ext]
      show ((P ⊗ₖ 1) * (s.O c ⊗ₖ up K)) ⊗ₖ _ = _
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have h2 : (ef P p)ᴴ * ext (Fin L) (s.O c) = (P * s.O c) ⊗ₖ (jw p)ᴴ := by
      rw [efd_eq hP, efd, kron_ext]
    rw [h1, h2]; exact follow (follows_up p) _
  · show Tracks K (if s.on then _ else _) (if s.on then _ else _)
    split_ifs
    · refine Tracks.sum fun p _ => Tracks.smul ?_ _
      have h1 : (ef (cP P K) p)ᴴ * ef (cP P K) p = ((1 : Matrix i i ℂ) ⊗ₖ 1) ⊗ₖ ((jw p)ᴴ * jw p) := by
        rw [efd_eq hP', efd, ef, ← mul_kronecker_mul, hP'.sq, one_kronecker_one]
      have h2 : (ef P p)ᴴ * ef P p = (1 : Matrix i i ℂ) ⊗ₖ ((jw p)ᴴ * jw p) := by
        rw [efd_eq hP, efd, ef, ← mul_kronecker_mul, hP.sq]
      rw [h1, h2, jw_number]; exact follow (follows_diag _) _
    · exact Tracks.zero

/-! ## The correlator -/

/-- The external operator of a step on truncated density matrices. -/
def kact (K : ℕ) (s : QStep P n) (Y : Matrix (Few i L K) (Few i L K) ℂ) :
    Matrix (Few i L K) (Few i L K) ℂ :=
  if s.left then few K (ext (Fin L) s.A) * Y
    else if s.o then few K (TP P L) * (Y * few K (ext (Fin L) s.A)) * few K (TP P L)
      else Y * few K (ext (Fin L) s.A)

/-- The truncated state after the steps `l`. -/
noncomputable def kstate (K : ℕ) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (l : List (QStep P n))
    (ρ : Matrix (Few i L K) (Few i L K) ℂ) : Matrix (Few i L K) (Few i L K) ℂ :=
  l.foldr (fun s Y => kact K s (NormedSpace.exp ((-(Complex.I * s.t)) • few K (HS e f s)) * Y *
    NormedSpace.exp ((Complex.I * s.t) • few K (HS e f s)))) ρ

lemma counter_act (hP : Par P) (s : QStep P n) (Y : Matrix (Few i L K) (Few i L K) ℂ) :
    qact (cstep K s) (cnt i L K * Y * (cnt i L K)ᴴ) = cnt i L K * kact K s Y * (cnt i L K)ᴴ := by
  have h1 : ext (Fin L) (cstep K s).A * cnt i L K = cnt i L K * few K (ext (Fin L) s.A) :=
    tracks_ext s.A
  have h2 : (cnt i L K)ᴴ * ext (Fin L) (cstep K s).A = few K (ext (Fin L) s.A) * (cnt i L K)ᴴ := by
    have := (tracks_ext (K := K) (L := L) (s.A)ᴴ).dag
    rw [ext_H, ext_H, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one] at this
    exact this
  have h3 : TP (cP P K) L * cnt i L K = cnt i L K * few K (TP P L) := tracks_TP
  have h4 : (cnt i L K)ᴴ * TP (cP P K) L = few K (TP P L) * (cnt i L K)ᴴ := by
    have := (tracks_TP (P := P) (K := K) (L := L)).dag
    rwa [TP_herm hP, TP_herm (cP_par hP)] at this
  show (if s.left then _ else if s.o then _ else _) = _ * (if s.left then _ else if s.o then _ else _) * _
  split_ifs
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
  · calc _ = (TP (cP P K) L * cnt i L K) * Y * ((cnt i L K)ᴴ * ext (Fin L) (cstep K s).A) *
          TP (cP P K) L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, h2]; simp only [Matrix.mul_assoc]; rw [h4]
  · rw [Matrix.mul_assoc, h2]; simp only [Matrix.mul_assoc]

/-- **Truncated dynamics is the dynamics of the impurity with a counter.** -/
theorem counter_state (hP : Par P) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (l : List (QStep P n))
    (hl : ∀ s ∈ l, s.h.IsHermitian) (ρ : Matrix (Few i L K) (Few i L K) ℂ) :
    qstate e f (l.map (cstep K)) (cnt i L K * ρ * (cnt i L K)ᴴ) =
      cnt i L K * kstate K e f l ρ * (cnt i L K)ᴴ := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := hl s List.mem_cons_self
    have hs' : (cstep K s).h.IsHermitian := by
      show (s.h ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ = s.h ⊗ₖ 1
      rw [conjTranspose_kronecker, hs.eq, conjTranspose_one]
    have hT := tracks_HS (K := K) hP e f s
    have h1 := (hT.smul (-(Complex.I * s.t))).exp
    have h2 : NormedSpace.exp ((Complex.I * s.t) • few K (HS e f s)) * (cnt i L K)ᴴ =
        (cnt i L K)ᴴ * NormedSpace.exp ((Complex.I * s.t) • HS e f (cstep K s)) := by
      refine exp_intertwine ?_
      have := hT.dag
      rw [(HS_herm e f hs).eq, (HS_herm e f hs').eq] at this
      rw [Matrix.smul_mul, Matrix.mul_smul, this]
    show qact (cstep K s) (_ * qstate e f (l.map (cstep K)) _ * _) = _
    rw [ih fun s hs => hl s (List.mem_cons_of_mem _ hs)]
    show _ = cnt i L K * kact K s (NormedSpace.exp ((-(Complex.I * s.t)) • few K (HS e f s)) *
      kstate K e f l ρ * NormedSpace.exp ((Complex.I * s.t) • few K (HS e f s))) * _
    rw [← counter_act hP]
    congr 1
    rw [few_smul] at h1
    simp only [Matrix.mul_assoc]
    rw [h2]
    simp only [← Matrix.mul_assoc]
    rw [h1]; rfl

/-- The counter at zero. -/
def zeroK (K : ℕ) : Matrix (Fin K) (Fin K) ℂ := fun a b => if a.val = 0 ∧ b.val = 0 then 1 else 0

lemma cnt_sandwich (X : Matrix (St i L) (St i L) ℂ) (a b : St (i × Fin K) L) :
    (cnt i L K * few K X * (cnt i L K)ᴴ) a b =
      if a.1.2.val = a.2.card ∧ b.1.2.val = b.2.card then X (a.1.1, a.2) (b.1.1, b.2) else 0 := by
  have h2 : ∀ (M : Matrix (St (i × Fin K) L) (Few i L K) ℂ), (M * (cnt i L K)ᴴ) a b =
      star ((cnt i L K * Mᴴ) b a) := by
    intro M
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h2, cnt_mul]
  by_cases hb : b.1.2.val = b.2.card
  · rw [dite_eq_left hb, conjTranspose_apply, star_star, cnt_mul]
    by_cases ha : a.1.2.val = a.2.card
    · rw [dite_eq_left ha, ite_eq_left ⟨ha, hb⟩]; rfl
    · rw [dite_eq_right ha, ite_eq_right fun h => ha h.1]
  · rw [dite_eq_right hb, star_zero, ite_eq_right fun h => hb h.2]

lemma counter_start (σ : Matrix i i ℂ) : (σ ⊗ₖ zeroK K) ⊗ₖ vacB L =
    cnt i L K * few K (σ ⊗ₖ vacB L) * (cnt i L K)ᴴ := by
  have hv : ∀ S T : Finset (Fin L), vacB L S T = if S = ∅ ∧ T = ∅ then 1 else 0 := by
    intro S T
    rw [vacB, Matrix.single_apply]
    simp only [eq_comm]
  ext ⟨⟨x, k⟩, S⟩ ⟨⟨y, k'⟩, T⟩
  rw [cnt_sandwich]
  show σ x y * zeroK K k k' * vacB L S T = if k.val = S.card ∧ k'.val = T.card then
    σ x y * vacB L S T else 0
  rw [hv, zeroK]
  by_cases h : S = ∅ ∧ T = ∅
  · obtain ⟨rfl, rfl⟩ := h
    by_cases h2 : k.val = 0 ∧ k'.val = 0 <;> simp [h2]
  · simp [h]

/-- The correlator truncated to fewer than `K` quanta is a correlator of the impurity with a
    counter. -/
theorem counter_corr (hP : Par P) (e : Fin L → ℝ) (f : Fin n → Fin L → ℂ) (l : List (QStep P n))
    (hl : ∀ s ∈ l, s.h.IsHermitian) (σ : Matrix i i ℂ) :
    qcorr e f (σ ⊗ₖ zeroK K) (l.map (cstep K)) =
      (kstate K e f l (few K (σ ⊗ₖ vacB L))).trace := by
  rw [qcorr, counter_start, counter_state hP e f l hl, trace_mul_comm, ← Matrix.mul_assoc, cnt_iso,
    Matrix.one_mul]

end ImpurityComplexity.Quench
