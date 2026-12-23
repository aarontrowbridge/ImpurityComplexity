import ImpurityComplexity.ModesBitsLevel

/-!
# Evolution of a vector with sparse generators

`Applies R μ S A k d c`: a program with at most `k` steps on `d` levels applies the matrix `A` to
any known vector, and `|A w| ≤ c |w|` in the maximum norm. `applies_sparse`: a combination of
constant matrices with at most `s` nonzero entries in each row is applied in `N (4 s + 1)` steps. No
matrix of dimension `N` is ever formed. `sparse_evolution`: the matrix element `v · (X₁ e^{t₁ G₁} ⋯
X_J e^{t_J G_J}) w` up to `δ`, by Taylor polynomials applied to vectors, at a cost of first order in
the cost of one application of a generator.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [Fintype ι] {S S' : Set (Ω → ℂ)} {R μ : ℝ}

/-- `A` is applied to a known vector `w` in at most `k` steps on `d` levels, and `|A w| ≤ c |w|`. -/
def Applies (R μ : ℝ) (S : Set (Ω → ℂ)) (A : Ω → Matrix ι ι ℂ) (k d : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ S', S ⊆ S' → ∀ (w : Ω → ι → ℂ) (V : ℝ), vEnt w ⊆ S' → 0 ≤ V → (∀ ω i, ‖w ω i‖ ≤ V) →
    c * V ≤ R → DComputes R μ S' (vEnt fun ω => A ω *ᵥ w ω) k d ∧ ∀ ω i, ‖(A ω *ᵥ w ω) i‖ ≤ c * V

namespace Applies
variable {A B : Ω → Matrix ι ι ℂ} {k k' d d' : ℕ} {c c' : ℝ}

lemma mono (h : Applies R μ S A k d c) (hS : S ⊆ S') (hk : k ≤ k') (hd : d ≤ d') :
    Applies R μ S' A k' d' c :=
  ⟨h.1, fun S₁ h1 w V hw hV hwV hR => by
    obtain ⟨a1, a2⟩ := h.2 S₁ (hS.trans h1) w V hw hV hwV hR
    exact ⟨a1.le hk hd, a2⟩⟩

lemma add (hA : Applies R μ S A k d c) (hB : Applies R μ S B k' d c') :
    Applies R μ S (fun ω => A ω + B ω) (k + k' + Fintype.card ι) (d + 1) (c + c') := by
  refine ⟨by linarith [hA.1, hB.1], fun S₁ h1 w V hw hV hwV hR => ?_⟩
  have h2 : 0 ≤ c * V := mul_nonneg (by linarith [hA.1]) hV
  have h3 : 0 ≤ c' * V := mul_nonneg (by linarith [hB.1]) hV
  rw [add_mul] at hR
  obtain ⟨a1, a2⟩ := hA.2 S₁ h1 w V hw hV hwV (by linarith)
  obtain ⟨b1, b2⟩ := hB.2 S₁ h1 w V hw hV hwV (by linarith)
  have hb : ∀ ω i, ‖(A ω *ᵥ w ω) i + (B ω *ᵥ w ω) i‖ ≤ c * V + c' * V := fun ω i =>
    norm_add_le_of_le (a2 ω i) (b2 ω i)
  refine ⟨?_, fun ω i => by rw [add_mulVec, add_mul]; exact hb ω i⟩
  have h4 := (a1.union b1).bind (k' := Fintype.card ι * 1) (d' := 1) fun S₂ _ g =>
    DComputes.range fun i : ι => dcost_add (R := R) (μ := μ) (S := S₂)
      (g (.inl ⟨i, rfl⟩)) (g (.inr ⟨i, rfl⟩)) fun ω => (hb ω i).trans hR
  refine h4.sub subset_rfl ?_ |>.le (by omega) le_rfl
  refine (le_of_eq ?_)
  simp only [vEnt, add_mulVec, Pi.add_apply]

/-- `A B`, by applying `B` first. -/
lemma mul (hA : Applies R μ S A k d c) (hB : Applies R μ S B k' d' c') :
    Applies R μ S (fun ω => A ω * B ω) (k' + k) (d' + d) (c * c') := by
  refine ⟨one_le_mul_of_one_le_of_one_le hA.1 hB.1, fun S₁ h1 w V hw hV hwV hR => ?_⟩
  have h3 : 0 ≤ c' * V := mul_nonneg (by linarith [hB.1]) hV
  rw [mul_assoc] at hR
  obtain ⟨b1, b2⟩ := hB.2 S₁ h1 w V hw hV hwV ((le_mul_of_one_le_left h3 hA.1).trans hR)
  have key : ∀ S₂, S₁ ⊆ S₂ → vEnt (fun ω => B ω *ᵥ w ω) ⊆ S₂ → _ := fun S₂ s1 s2 =>
    hA.2 S₂ (h1.trans s1) (fun ω => B ω *ᵥ w ω) (c' * V) s2 h3 b2 hR
  simp only [mulVec_mulVec] at key
  refine ⟨b1.bind fun S₂ s1 s2 => (key S₂ s1 s2).1, fun ω i => ?_⟩
  rw [mul_assoc]
  exact (key Set.univ (Set.subset_univ _) (Set.subset_univ _)).2 ω i

lemma one [DecidableEq ι] : Applies R μ S (fun _ => (1 : Matrix ι ι ℂ)) 0 0 1 :=
  ⟨le_rfl, fun S₁ _ w V hw _ hwV _ => by
    simp only [one_mulVec, one_mul]
    exact ⟨.of_subset hw _ _, hwV⟩⟩

lemma pow [DecidableEq ι] (hA : Applies R μ S A k d c) (n : ℕ) :
    Applies R μ S (fun ω => A ω ^ n) (n * k) (n * d) (c ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    have := hA.mul ih
    simp only [← pow_succ'] at this
    rwa [← Nat.succ_mul, ← Nat.succ_mul] at this

end Applies

/-! ## Combinations of sparse constant matrices -/

section sparse
variable {α : Type*} [Fintype α]

open Classical in
/-- The nonzero entries of a family of matrices in the row `i`. -/
noncomputable def supp {κ : Type*} [Fintype κ] (Q : α → Matrix ι κ ℂ) (i : ι) : Finset (α × κ) :=
  Finset.univ.filter fun p => Q p.1 i p.2 ≠ 0

omit [Fintype ι] in
lemma mem_supp {κ : Type*} [Fintype κ] {Q : α → Matrix ι κ ℂ} {i : ι} {p : α × κ} :
    p ∈ supp Q i ↔ Q p.1 i p.2 ≠ 0 := by simp [supp]

lemma comb_mulVec (x : α → ℂ) (Q : α → Matrix ι ι ℂ) (w : ι → ℂ) (i : ι) :
    ((∑ a, x a • Q a) *ᵥ w) i = ∑ p ∈ supp Q i, x p.1 * w p.2 * Q p.1 i p.2 := by
  classical
  have h1 : ((∑ a, x a • Q a) *ᵥ w) i = ∑ p : α × ι, x p.1 * w p.2 * Q p.1 i p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (∑ a, x a • Q a) i j * w j = _
    rw [Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
  rw [mem_supp, not_not] at hp
  rw [hp, mul_zero]

/-- **A sparse matrix-vector product.** Constant matrices `Q a` with entries of modulus at most one
    and at most `s ≤ 2^D` nonzero entries in each row of the family, coefficients of modulus at most
    `c`. -/
lemma applies_sparse {x : α → Ω → ℂ} {Q : α → Matrix ι ι ℂ} (hx : ∀ a, x a ∈ S)
    (hQ : ∀ a, GMat (Q a)) (hQ1 : ∀ a i j, ‖Q a i j‖ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ a ω, ‖x a ω‖ ≤ c) (h1R : 1 ≤ R) {s D : ℕ} (hs : ∀ i, (supp Q i).card ≤ s)
    (hD : s ≤ 2 ^ D) : Applies R μ S (fun ω => ∑ a, x a ω • Q a) (Fintype.card ι * (4 * s + 1))
      (2 + D) (1 + s * c) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  refine ⟨by nlinarith, fun S₁ h1 w V hw hV hwV hR => ?_⟩
  have hcV : 0 ≤ c * V := mul_nonneg hc0 hV
  have t2 : ∀ (i : ι) (p : α × ι) ω, ‖x p.1 ω * w ω p.2‖ ≤ c * V := fun i p ω => by
    rw [norm_mul]; exact mul_le_mul (hc _ _) (hwV _ _) (norm_nonneg _) hc0
  have t3 : ∀ (i : ι) (p : α × ι) ω, ‖x p.1 ω * w ω p.2 * Q p.1 i p.2‖ ≤ c * V := fun i p ω => by
    rw [norm_mul]
    exact (mul_le_mul (t2 i p ω) (hQ1 _ _ _) (norm_nonneg _) hcV).trans (mul_one _).le
  have hsum : ∀ i ω, ∑ p ∈ supp Q i, ‖x p.1 ω * w ω p.2 * Q p.1 i p.2‖ ≤ s * (c * V) := by
    intro i ω
    refine (Finset.sum_le_sum fun p _ => t3 i p ω).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) hcV
  have hsR : s * (c * V) ≤ R := by
    refine le_trans ?_ hR
    rw [add_mul, one_mul]; linarith [mul_assoc (s : ℝ) c V]
  refine ⟨?_, fun ω i => ?_⟩
  · refine .range fun i => ?_
    simp only [comb_mulVec]
    have hterm : ∀ p ∈ supp Q i,
        DComputes R μ S₁ {fun ω => x p.1 ω * w ω p.2 * Q p.1 i p.2} 3 2 := by
      intro p hp
      have hs1 : (1 : ℝ) ≤ s := by
        exact_mod_cast (Finset.card_pos.mpr ⟨p, hp⟩).trans_le (hs i)
      have hle : c * V ≤ R := (le_mul_of_one_le_left hcV hs1).trans hsR
      exact ((dcost_mul (h1 (hx p.1)) (vEnt_sub.mp hw p.2) fun ω => (t2 i p ω).trans hle).mul
        ((dcost_gauss (hQ p.1 i p.2) ((hQ1 _ _ _).trans h1R)).le le_rfl (Nat.zero_le _))
        fun ω => (t3 i p ω).trans hle).le (by omega) le_rfl
    have hc' := hs i
    have hset := DComputes.biUnion (T := fun p : α × ι =>
      {fun ω => x p.1 ω * w ω p.2 * Q p.1 i p.2}) (supp Q i) hterm
    have hall : DComputes R μ S₁ {fun ω => ∑ p ∈ supp Q i, x p.1 ω * w ω p.2 * Q p.1 i p.2}
        ((supp Q i).card * 3 + ((supp Q i).card + 1)) (2 + D) := by
      refine hset.bind fun S₂ _ g => ?_
      have q1 : ∀ p ∈ supp Q i, (fun ω => x p.1 ω * w ω p.2 * Q p.1 i p.2) ∈ S₂ :=
        fun p hp => g (Set.mem_iUnion₂.mpr ⟨p, hp, Set.mem_singleton _⟩)
      have q2 : ∀ ω, ∑ p ∈ supp Q i, ‖x p.1 ω * w ω p.2 * Q p.1 i p.2‖ ≤ R :=
        fun ω => (hsum i ω).trans hsR
      have q3 : (supp Q i).card ≤ 2 ^ D := hc'.trans hD
      have q4 : 0 ≤ R := by linarith
      exact dcost_tree' D (supp Q i) q3 q1 q4 q2
    exact hall.le (by omega) le_rfl
  · rw [comb_mulVec]
    refine (norm_sum_le _ _).trans ((hsum i ω).trans ?_)
    rw [add_mul, one_mul]; linarith [mul_assoc (s : ℝ) c V]

end sparse

/-! ## Taylor polynomials -/

section taylor
variable [DecidableEq ι] [Nonempty ι]

/-- A Taylor polynomial of `t G / n` with `‖(t/n) G‖ ≤ 1`, by applying `G` to vectors. -/
lemma applies_tay {t : Ω → ℂ} {G : Ω → Matrix ι ι ℂ} {k d : ℕ} {c : ℝ}
    (hG : Applies R μ S G k d c) (ht : t ∈ S) (htR : ∀ ω, ‖t ω‖ ≤ R) (n R' : ℕ)
    (hx : ∀ ω, ‖(t ω / n) • G ω‖ ≤ 1) (h1R : 1 ≤ R) :
    Applies R μ S (fun ω => tay R' ((t ω / n) • G ω))
      (3 + R' * (k + 2 * Fintype.card ι + 2)) (1 + R' * (d + 3)) (3 * (Fintype.card ι * c)) := by
  set N := Fintype.card ι with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos (α := ι)
  have hc1 := hG.1
  have hNc : 1 ≤ N * c := one_le_mul_of_one_le_of_one_le hN1 hc1
  refine ⟨by linarith, fun S₁ hS w V hw hV hwV hR => ?_⟩
  have hwV' : ∀ ω, ‖w ω‖ ≤ V := fun ω => (pi_norm_le_iff_of_nonneg hV).mpr (hwV ω)
  have r1 : N * V ≤ R := by
    refine le_trans ?_ hR
    have : N * V * 1 ≤ N * V * (3 * c) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have r2 : c * (N * V) ≤ R := by
    refine le_trans ?_ hR
    have : 0 ≤ c * (N * V) := by positivity
    linarith
  have r3 : 3 * (N * V) ≤ 3 * (N * c) * V := by
    have : N * V * 1 ≤ N * V * c := mul_le_mul_of_nonneg_left hc1 (by positivity)
    linarith
  set c₀ : Ω → ℂ := fun ω => t ω * ((1 / n : ℚ) : ℂ) with hc₀
  set u : ℕ → Ω → ι → ℂ := fun r ω => ((r.factorial : ℂ))⁻¹ • ((t ω / n) • G ω) ^ r *ᵥ w ω
    with hu
  have hstep : ∀ r ω, u (r + 1) ω = (c₀ ω * ((1 / (r + 1) : ℚ) : ℂ)) • G ω *ᵥ u r ω := by
    intro r ω
    simp only [hu, hc₀]
    rw [pow_succ', ← mulVec_mulVec, smul_mulVec, mulVec_smul, smul_smul, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    rw [mul_inv]; ring
  have hcb : ∀ ω, ‖c₀ ω‖ ≤ R := fun ω => by
    rw [hc₀, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_rat_inv_le n)).trans (htR ω)
  have hcr : ∀ r : ℕ, ∀ ω, ‖c₀ ω * ((1 / (r + 1) : ℚ) : ℂ)‖ ≤ R := fun r ω => by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hcb ω)
    have := norm_rat_inv_le (r + 1); push_cast at this ⊢; exact this
  have hub : ∀ r ω i, ‖u r ω i‖ ≤ N * V := fun r ω i => by
    show ‖(((r.factorial : ℂ))⁻¹ • (((t ω / n) • G ω) ^ r *ᵥ w ω)) i‖ ≤ _
    rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)).trans
      ((norm_mulVec_apply_le _ _ i).trans ?_)
    have h5 : ‖((t ω / n) • G ω) ^ r‖ ≤ 1 :=
      (norm_pow_le _ r).trans (pow_le_one₀ (norm_nonneg _) (hx ω))
    have := mul_le_mul h5 (hwV' ω) (norm_nonneg _) zero_le_one
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hpb : ∀ r ω i, ‖(tay r ((t ω / n) • G ω) *ᵥ w ω) i‖ ≤ 3 * (N * c) * V := fun r ω i => by
    refine (norm_mulVec_apply_le _ _ i).trans (le_trans ?_ r3)
    have h5 : ‖tay r ((t ω / n) • G ω)‖ ≤ 3 :=
      (norm_tay_le r _).trans ((Real.exp_le_exp.mpr (hx ω)).trans Real.exp_one_lt_three.le)
    have := mul_le_mul h5 (hwV' ω) (norm_nonneg _) (by norm_num)
    nlinarith
  refine ⟨?_, hpb R'⟩
  let V' : ℕ → Set (Ω → ℂ) := fun r =>
    {c₀} ∪ (vEnt (u r) ∪ vEnt fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω)
  have b1 : DComputes R μ S₁ (V' 0) 3 1 := by
    have e1 : DComputes R μ S₁ {c₀} 2 1 :=
      ((dcost_rat (1 / n : ℚ) ((norm_rat_inv_le n).trans h1R)).bind (k' := 1) (d' := 1)
        fun S' h1' h2' => dcost_mul (h1' (hS ht)) (sub_single.mp h2') hcb).le le_rfl (by omega)
    have e2 : DComputes R μ S₁ (vEnt (u 0)) 0 1 := .of_subset ((le_of_eq (by
      simp only [hu]; simp)).trans hw) _ _
    have e3 : DComputes R μ S₁ (vEnt fun ω => tay 0 ((t ω / n) • G ω) *ᵥ w ω) 1 1 :=
      ((dcost_zero (by linarith)).le le_rfl (Nat.zero_le _)).sub subset_rfl (by
        rintro _ ⟨i, rfl⟩
        simp [tay])
    exact e1.union (e2.union e3)
  have b2 : ∀ r, ∀ S', S₁ ⊆ S' → V' r ⊆ S' →
      DComputes R μ S' (V' (r + 1)) (k + 2 * N + 2) (d + 3) := by
    intro r S' hS' hV'
    have hc' : c₀ ∈ S' := hV' (.inl rfl)
    have hu' : vEnt (u r) ⊆ S' := fun x hx => hV' (.inr (.inl hx))
    have hp' : vEnt (fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω) ⊆ S' :=
      fun x hx => hV' (.inr (.inr hx))
    have ep : ∀ ω, tay (r + 1) ((t ω / n) • G ω) *ᵥ w ω = tay r ((t ω / n) • G ω) *ᵥ w ω + u r ω :=
      fun ω => by rw [tay, Finset.sum_range_succ, add_mulVec, smul_mulVec]; rfl
    have g1 : DComputes R μ S' (vEnt fun ω => tay (r + 1) ((t ω / n) • G ω) *ᵥ w ω)
        (N * 1) (d + 3) := by
      refine .range fun i => (DComputes.le ?_ le_rfl (by omega : 1 ≤ d + 3))
      have := dcost_add (R := R) (μ := μ) (hp' ⟨i, rfl⟩) (hu' ⟨i, rfl⟩) fun ω => by
        have := hpb (r + 1) ω i
        rw [ep] at this
        exact this.trans hR
      simpa only [ep, Pi.add_apply] using this
    have g2 : DComputes R μ S' {fun ω => c₀ ω * ((1 / (r + 1) : ℚ) : ℂ)} 2 1 :=
      ((dcost_rat (1 / (r + 1) : ℚ) (by
        have := norm_rat_inv_le (r + 1); push_cast at this ⊢; exact this.trans h1R)).bind
          (k' := 1) (d' := 1) fun S₂ s1 s2 => dcost_mul (s1 hc') (sub_single.mp s2) (hcr r)).le
            le_rfl (by omega)
    have g3 : DComputes R μ S' (vEnt (u (r + 1))) (2 + (k + N * 1)) (1 + (d + 1)) := by
      refine g2.bind fun S₂ s1 s2 => ?_
      obtain ⟨a1, -⟩ := hG.2 S₂ (hS.trans (hS'.trans s1)) (u r) (N * V) (hu'.trans s1)
        (by positivity) (hub r) r2
      refine a1.bind fun S₃ s3 s4 => .range fun i => ?_
      have := dcost_mul (R := R) (μ := μ) (s3 (sub_single.mp s2)) (s4 ⟨i, rfl⟩) fun ω => by
        have := hub (r + 1) ω i
        rw [hstep] at this
        exact this.trans r1
      simpa only [hstep, Pi.smul_apply, smul_eq_mul] using this
    have g4 := (g3.le le_rfl (by omega : _ ≤ d + 3)).union g1
    refine ((DComputes.of_subset (T := {c₀}) (sub_single.mpr hc') 0 _).union g4).le
      (by omega) le_rfl
  have b3 : DComputes R μ S₁ (V' R') (3 + R' * (k + 2 * N + 2)) (1 + R' * (d + 3)) :=
    b1.bind fun S' s1 g1 => DComputes.loop (T := V') R' g1 fun j _ S'' s2 g2 =>
      b2 j S'' (s1.trans s2) g2
  exact b3.sub subset_rfl fun x hx => Or.inr (Or.inr hx)

/-- The growth of the bound over the evolution. -/
noncomputable def evC (N n : ℕ) (c cX : ℝ) (J : ℕ) : ℝ := (cX * (3 * (N * c)) ^ n) ^ J

/-- **The evolution applied to a vector.** -/
lemma applies_evoT (n R' : ℕ) (l : List (Stage Ω ι)) {k d kX dX : ℕ} {c cX : ℝ} (h1R : 1 ≤ R)
    (hl : ∀ s ∈ l, (fun ω => (s.t ω : ℂ)) ∈ S ∧ (∀ ω, ‖(s.t ω : ℂ)‖ ≤ R) ∧
      Applies R μ S s.G k d c ∧ (∀ ω, ‖((s.t ω : ℂ) / n) • s.G ω‖ ≤ 1) ∧
        Applies R μ S s.X kX dX cX) :
    Applies R μ S (evoT n R' l)
      (l.length * (n * (3 + R' * (k + 2 * Fintype.card ι + 2)) + kX))
      (l.length * (n * (1 + R' * (d + 3)) + dX)) (evC (Fintype.card ι) n c cX l.length) := by
  induction l with
  | nil =>
    have e : evoT n R' ([] : List (Stage Ω ι)) = fun _ => 1 := rfl
    rw [e]
    simpa [evC] using Applies.one (S := S) (R := R) (μ := μ) (ι := ι)
  | cons s l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl s List.mem_cons_self
    have hrest := ih fun s' h => hl s' (List.mem_cons_of_mem _ h)
    have h6 := (h5.mul ((applies_tay h3 h1 h2 n R' h4 h1R).pow n)).mul hrest
    have e : evC (Fintype.card ι) n c cX (s :: l).length =
        cX * (3 * (Fintype.card ι * c)) ^ n * evC (Fintype.card ι) n c cX l.length := by
      rw [evC, evC, List.length_cons, pow_succ']
    rw [e]
    refine h6.mono subset_rfl (le_of_eq ?_) (le_of_eq ?_)
    · rw [List.length_cons]; ring
    · rw [List.length_cons]; ring

/-- The number of Taylor steps. -/
noncomputable def evn (g T : ℝ) : ℕ := ⌈g * T⌉₊ + 1
/-- The order of the Taylor polynomials. -/
noncomputable def evr (N J : ℕ) (g T δ : ℝ) : ℕ := ⌈2 * order N J g T 1 1 δ⌉₊ + 1

/-- The output of the program: the matrix element with Taylor polynomials for the exponentials. -/
noncomputable def evz (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ) (J : ℕ) (g T δ : ℝ) : Ω → ℂ :=
  fun ω => v ω ⬝ᵥ (evoT (evn g T) (evr (Fintype.card ι) J g T δ) l ω *ᵥ w ω)

/-- **Cost of the evolution with sparse generators.** Let `‖G‖ ≤ g`, `‖X‖ ≤ 1`, `∑ t ≤ T` for all
    instances, and let the generators be applied in `k` steps on `d` levels, the operators in `kX`
    steps on `dX` levels. One program computes `v · (∏ X e^{tG}) w` up to `δ` for all instances. All
    its values are at most `R`. -/
theorem sparse_evolution (l : List (Stage Ω ι)) {v w : Ω → ι → ℂ} {g T δ : ℝ} {J : ℕ}
    (hJ : l.length = J) (hg : 0 ≤ g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ 1)
    (ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ T) (hv : vEnt v ⊆ S) (hw : vEnt w ⊆ S)
    (hv1 : ∀ ω, ‖v ω‖ ≤ 1) (hw1 : ∀ ω, ‖w ω‖ ≤ 1) {k d kX dX DN : ℕ} {c cX : ℝ}
    (hs : ∀ s ∈ l, (fun ω => (s.t ω : ℂ)) ∈ S ∧ Applies R μ S s.G k d c ∧
      Applies R μ S s.X kX dX cX) (hDN : Fintype.card ι ≤ 2 ^ DN)
    (hR : Fintype.card ι * evC (Fintype.card ι) (evn g T) c cX J + T + 1 ≤ R) (hc1 : 1 ≤ c)
    (hcX : 1 ≤ cX) :
    DComputes R μ S {evz l v w J g T δ}
      (J * (evn g T * (3 + evr (Fintype.card ι) J g T δ * (k + 2 * Fintype.card ι + 2)) + kX) +
        (2 * Fintype.card ι + 1))
      (J * (evn g T * (1 + evr (Fintype.card ι) J g T δ * (d + 3)) + dX) + (1 + DN)) ∧
      ∀ ω, ‖evz l v w J g T δ ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)‖ ≤ δ := by
  unfold evz
  set N := Fintype.card ι with hN
  set n := evn g T with hn
  set R' := evr N J g T δ with hR'
  have hgT : 0 ≤ g * T := mul_nonneg hg hT
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos (α := ι)
  have hn1 : g * T ≤ n := by rw [hn, evn]; push_cast; linarith [Nat.le_ceil (g * T)]
  have hn2 : (n : ℝ) ≤ g * T + 2 := by
    rw [hn, evn]; push_cast; linarith [Nat.ceil_lt_add_one hgT]
  have hn0 : n ≠ 0 := by rw [hn, evn]; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hR1 : 2 * order N J g T 1 1 δ + 1 ≤ R' := by
    rw [hR', evr]; push_cast; linarith [Nat.le_ceil (2 * order N J g T 1 1 δ)]
  obtain ⟨-, hmain⟩ := order_spec (N := N) (J := J) hgT le_rfl le_rfl hδ hδ1 hn2 hR1
  have hle : ∀ ω, ∀ s ∈ l, s.Le g 1 T ω := fun ω s hs => ⟨(hl ω s hs).1,
    (List.single_le_sum (fun a ha => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp ha; exact (hl ω s' hs').1) _
      (List.mem_map_of_mem hs)).trans (ht ω), (hl ω s hs).2⟩
  have hC1 : 1 ≤ evC N n c cX J := by
    have : 1 ≤ N * c := one_le_mul_of_one_le_of_one_le hN1 hc1
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hcX (one_le_pow₀ (by linarith)))
  have hNC : 1 ≤ N * evC N n c cX J := one_le_mul_of_one_le_of_one_le hN1 hC1
  have h1R : 1 ≤ R := by linarith
  have hTR : T ≤ R := by linarith
  have hCR : evC N n c cX J * 1 ≤ R := by
    have : evC N n c cX J ≤ N * evC N n c cX J := le_mul_of_one_le_left (by linarith) hN1
    linarith
  have hE := applies_evoT (S := S) (μ := μ) n R' l h1R (k := k) (d := d) (kX := kX) (dX := dX)
    (c := c) (cX := cX) fun s h => ⟨(hs s h).1, ?_, (hs s h).2.1, ?_, (hs s h).2.2⟩
  · rw [hJ] at hE
    obtain ⟨e1, e2⟩ := hE.2 S subset_rfl w 1 hw zero_le_one
      (fun ω i => (norm_le_pi_norm _ i).trans (hw1 ω)) hCR
    refine ⟨e1.bind fun S' s1 s2 =>
      dcost_dot hDN (hv.trans s1) s2 (by linarith) fun ω => ?_, fun ω => ?_⟩
    · refine (Finset.sum_le_sum (g := fun _ => evC N n c cX J) fun i _ => ?_).trans ?_
      · rw [norm_mul]
        refine (mul_le_mul ((norm_le_pi_norm _ i).trans (hv1 ω)) (e2 ω i) (norm_nonneg _)
          zero_le_one).trans (le_of_eq (by ring))
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
    · obtain ⟨-, -, h⟩ := norm_evo_sub_le hg le_rfl hn0 hn1 R' ω l (hle ω)
      have e : v ω ⬝ᵥ (evoT n R' l ω *ᵥ w ω) - v ω ⬝ᵥ (evo l ω *ᵥ w ω) =
          -(v ω ⬝ᵥ ((evo l ω - evoT n R' l ω) *ᵥ w ω)) := by
        rw [sub_mulVec, dotProduct_sub]; ring
      rw [e, norm_neg]
      refine (norm_dot_mulVec_le _ _ _).trans (le_trans ?_ hmain)
      rw [hJ] at h
      refine mul_le_mul ?_ (h.trans ?_) (norm_nonneg _) (by positivity)
      · gcongr
        exact (mul_le_mul (hv1 ω) (hw1 ω) (norm_nonneg _) zero_le_one).trans (one_mul _).le
      · gcongr
        exact ht ω
  · intro ω
    rw [Complex.norm_real, Real.norm_of_nonneg (hl ω s h).1]
    exact (hle ω s h).2.1.trans hTR
  · intro ω
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hl ω s h).1,
      Complex.norm_natCast]
    have h7 := (hl ω s h).1
    have h8 := (hle ω s h).2.1
    calc s.t ω / n * ‖s.G ω‖ ≤ s.t ω / n * g := by gcongr; exact (hl ω s h).2.1
      _ = g * s.t ω / n := by ring
      _ ≤ 1 := by
        rw [div_le_one hnp]
        exact (mul_le_mul_of_nonneg_left h8 hg).trans hn1

end taylor

end ImpurityComplexity.Arith
