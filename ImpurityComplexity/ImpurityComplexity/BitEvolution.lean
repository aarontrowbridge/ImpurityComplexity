import ImpurityComplexity.BitCost

/-!
# Bit complexity of the evolution by Taylor polynomials

`bcost_tay`, `bcost_evoT`: the programs of `cost_tay` and `cost_evoT` with bounds on all values.
The vectors in a stage are `Y w` with `‖Y‖ ≤ x^J e^{gT}`, so all values are at most `evoBound`.
`bevolution_cost`: `evolution_cost` with values at most `evoBound · (1 + U)`, `U` a bound on the
two vectors.
-/

namespace ImpurityComplexity.Arith

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (Ω → ℂ)} {R μ : ℝ}

/-- Entries of a matrix-vector product, with the maximum norm of the vector. -/
lemma norm_mulVec_apply_le (M : Matrix ι ι ℂ) (w : ι → ℂ) (i : ι) :
    ‖(M *ᵥ w) i‖ ≤ Fintype.card ι * (‖M‖ * ‖w‖) := by
  have h : ∀ j, ‖M i j * w j‖ ≤ ‖M‖ * ‖w‖ := fun j => by
    rw [norm_mul]
    exact mul_le_mul (norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm w j) (norm_nonneg _)
      (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma norm_rat_inv_le (n : ℕ) : ‖(((1 : ℚ) / n : ℚ) : ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    push_cast
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact (div_le_one (by linarith)).mpr this

/-- A Taylor polynomial of `t G / n` applied to a vector, with bounds `|t| ≤ τ`, `‖G‖ ≤ g`,
    `‖(t/n) G‖ ≤ 1` and `‖w‖ ≤ V`. -/
lemma bcost_tay {t : Ω → ℂ} {G : Ω → Matrix ι ι ℂ} {w : Ω → ι → ℂ} (ht : t ∈ S)
    (hG : mEnt G ⊆ S) (hw : vEnt w ⊆ S) (n R' : ℕ) {τ g V : ℝ} (htb : ∀ ω, ‖t ω‖ ≤ τ)
    (hGb : ∀ ω, ‖G ω‖ ≤ g) (hx : ∀ ω, ‖(t ω / n) • G ω‖ ≤ 1) (hV : ∀ ω, ‖w ω‖ ≤ V)
    (h1 : 1 ≤ R) (h2 : τ ≤ R) (h3 : 3 * (Fintype.card ι * V) ≤ R)
    (h4 : Fintype.card ι * (g * (Fintype.card ι * V)) ≤ R) :
    BComputes R μ S (vEnt fun ω => tay R' ((t ω / n) • G ω) *ᵥ w ω)
      ((R' + 2) * (2 * (Fintype.card ι + 1) ^ 2)) := by
  set N := Fintype.card ι
  set c : Ω → ℂ := fun ω => t ω * ((1 / n : ℚ) : ℂ) with hc
  set u : ℕ → Ω → ι → ℂ := fun r ω => ((r.factorial : ℂ))⁻¹ • ((t ω / n) • G ω) ^ r *ᵥ w ω
    with hu
  have hstep : ∀ r ω, u (r + 1) ω = (c ω * ((1 / (r + 1) : ℚ) : ℂ)) • G ω *ᵥ u r ω := by
    intro r ω
    simp only [hu, hc]
    rw [pow_succ', ← mulVec_mulVec, smul_mulVec, mulVec_smul, smul_smul, smul_smul,
      Nat.factorial_succ]
    congr 1
    push_cast
    rw [mul_inv]; ring
  have hV0 : ∀ ω, 0 ≤ V := fun ω => (norm_nonneg _).trans (hV ω)
  have hcb : ∀ ω, ‖c ω‖ ≤ τ := fun ω => by
    rw [hc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_rat_inv_le n)).trans (htb ω)
  have hcr : ∀ r : ℕ, ∀ ω, ‖c ω * ((1 / (r + 1) : ℚ) : ℂ)‖ ≤ τ := fun r ω => by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hcb ω)
    have := norm_rat_inv_le (r + 1); push_cast at this ⊢; exact this
  have hub : ∀ r ω i, ‖u r ω i‖ ≤ N * V := fun r ω i => by
    have : Nonempty ι := ⟨i⟩
    show ‖(((r.factorial : ℂ))⁻¹ • (((t ω / n) • G ω) ^ r *ᵥ w ω)) i‖ ≤ _
    rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hf)).trans
      ((norm_mulVec_apply_le _ _ i).trans ?_)
    have h5 : ‖((t ω / n) • G ω) ^ r‖ ≤ 1 :=
      (norm_pow_le _ r).trans (pow_le_one₀ (norm_nonneg _) (hx ω))
    have := mul_le_mul h5 (hV ω) (norm_nonneg _) zero_le_one
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hpb : ∀ r ω i, ‖(tay r ((t ω / n) • G ω) *ᵥ w ω) i‖ ≤ 3 * (N * V) := fun r ω i => by
    have : Nonempty ι := ⟨i⟩
    refine (norm_mulVec_apply_le _ _ i).trans ?_
    have h5 : ‖tay r ((t ω / n) • G ω)‖ ≤ 3 :=
      (norm_tay_le r _).trans ((Real.exp_le_exp.mpr (hx ω)).trans Real.exp_one_lt_three.le)
    have := mul_le_mul h5 (hV ω) (norm_nonneg _) (by norm_num)
    have h6 := hV0 ω
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hGe : ∀ ω i j, ‖G ω i j‖ ≤ g := fun ω i j => (norm_apply_le_l2_opNorm _ i j).trans (hGb ω)
  have hg0 : ∀ ω (i j : ι), 0 ≤ g := fun ω i j => (norm_nonneg _).trans (hGe ω i j)
  let V' : ℕ → Set (Ω → ℂ) := fun r =>
    {c} ∪ (vEnt (u r) ∪ vEnt fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω)
  have b1 : BComputes R μ S (V' 0) 3 := by
    refine ((bcost_rat (1 / n : ℚ) ((norm_rat_inv_le n).trans h1)).bind (k' := 1)
      fun S' h1' h2' => ?_).union ((BComputes.of_subset ?_ 0).union
        ((bcost_zero (by linarith)).mono subset_rfl ?_ le_rfl le_rfl))
    · exact bcost_mul (h1' ht) (sub_single.mp h2') fun ω => (hcb ω).trans h2
    · refine (le_of_eq ?_).trans hw
      simp only [hu]; simp
    · rintro _ ⟨i, rfl⟩
      simp [tay]
  have b2 : ∀ r, ∀ S', S ⊆ S' → V' r ⊆ S' → BComputes R μ S' (V' (r + 1)) (2 * (N + 1) ^ 2) := by
    intro r S' hS hV'
    have hc' : c ∈ S' := hV' (.inl rfl)
    have hu' : vEnt (u r) ⊆ S' := fun x hx => hV' (.inr (.inl hx))
    have hp' : vEnt (fun ω => tay r ((t ω / n) • G ω) *ᵥ w ω) ⊆ S' :=
      fun x hx => hV' (.inr (.inr hx))
    have ep : ∀ ω, tay (r + 1) ((t ω / n) • G ω) *ᵥ w ω = tay r ((t ω / n) • G ω) *ᵥ w ω + u r ω :=
      fun ω => by rw [tay, Finset.sum_range_succ, add_mulVec, smul_mulVec]; rfl
    refine BComputes.le ((bcost_vadd hp' hu' fun ω i => ?_).bind
      (k' := 1 + (1 + (N * (2 * N + 1) + N)))
      fun S₁ s1 g1 => (bcost_rat (1 / (r + 1) : ℚ) ?_).bind fun S₂ s2 g2 =>
      (bcost_mul (s2 (s1 hc')) (sub_single.mp g2) fun ω => (hcr r ω).trans h2).bind
        fun S₃ s3 g3 =>
      (bcost_mulVec ((hG.trans hS).trans (s1.trans (s2.trans s3)))
        (hu'.trans (s1.trans (s2.trans s3))) fun ω i => ?_).bind fun S₄ s4 g4 =>
      (bcost_smul (s4 (sub_single.mp g3)) g4 fun ω i => ?_).union
        (.of_subset (T := {c} ∪ vEnt fun ω => tay (r + 1) ((t ω / n) • G ω) *ᵥ w ω) ?_ 0) |>.mono
          subset_rfl ?_ le_rfl le_rfl) ?_
    · rw [← Pi.add_apply, ← ep]; exact (hpb (r + 1) ω i).trans h3
    · have := norm_rat_inv_le (r + 1); push_cast at this ⊢; exact this.trans h1
    · refine (Finset.sum_le_sum (g := fun _ => g * (N * V)) fun j _ => ?_).trans
        ((le_of_eq ?_).trans h4)
      · rw [norm_mul]
        exact mul_le_mul (hGe ω i j) (hub r ω j) (norm_nonneg _) (hg0 ω i j)
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · have e : c ω * ((1 / (r + 1) : ℚ) : ℂ) * (G ω *ᵥ u r ω) i = u (r + 1) ω i := by
        rw [hstep]; rfl
      rw [e]
      have := hub (r + 1) ω i
      have := hV0 ω
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · refine Set.union_subset (sub_single.mpr (s4 (s3 (s2 (s1 hc'))))) ?_
      refine (le_of_eq ?_).trans (g1.trans (s2.trans (s3.trans s4)))
      congr 1; funext ω
      exact ep ω
    · have e : vEnt (u (r + 1)) =
          vEnt fun ω => (c ω * ((1 / (r + 1) : ℚ) : ℂ)) • G ω *ᵥ u r ω := by
        congr 1; funext ω; exact hstep r ω
      simp only [V', e]
      intro x hx
      simp only [Set.mem_union] at hx ⊢
      tauto
    · nlinarith
  have b3 : BComputes R μ S (V' R') (3 + R' * (2 * (N + 1) ^ 2)) := b1.bind fun S' s1 g1 =>
    BComputes.loop (T := V') R' g1 fun j _ S'' s2 g2 => b2 j S'' (s1.trans s2) g2
  have b4 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ N.succ_pos
  exact b3.mono subset_rfl (fun x hx => Or.inr (Or.inr hx)) (by rw [add_mul]; omega) le_rfl

/-- A bound for all values of the evolution: dimension `N`, `J` stages, `‖G‖ ≤ g`, `‖X‖ ≤ x`,
    time `T`, entries of the vector `≤ V`. -/
noncomputable def evoBound (N J : ℕ) (g x T V : ℝ) : ℝ :=
  3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * x ^ (J + 1) * Real.exp (g * T) * (1 + V)

lemma evoBound_spec {N J : ℕ} {g x T V : ℝ} (hg : 0 ≤ g) (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 0 ≤ V) :
    1 ≤ evoBound N J g x T V ∧ T ≤ evoBound N J g x T V ∧
    3 * (N * (N * (x ^ J * Real.exp (g * T) * V))) ≤ evoBound N J g x T V ∧
    N * (g * (N * (N * (x ^ J * Real.exp (g * T) * V)))) ≤ evoBound N J g x T V ∧
    N * (x * (N * (x ^ J * Real.exp (g * T) * V))) ≤ evoBound N J g x T V := by
  set E := x ^ J * Real.exp (g * T) with hE
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Real.one_le_exp (mul_nonneg hg hT))
  have e : evoBound N J g x T V =
      3 * ((N : ℝ) + 1) ^ 3 * (1 + T) * (1 + g) * (x * E) * (1 + V) := by
    rw [evoBound, hE, pow_succ]; ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hxE : 1 ≤ x * E := one_le_mul_of_one_le_of_one_le hx hE1
  have hEx : E ≤ x * E := le_mul_of_one_le_left (by linarith) hx
  have hNN : (N : ℝ) * N ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
  have hNNN : (N : ℝ) * (N * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc T = 1 * 1 * T * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc 3 * (N * (N * (E * V))) = 3 * (N * N) * 1 * 1 * E * V := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc (N : ℝ) * (g * (N * (N * (E * V)))) = 1 * (N * (N * N)) * 1 * g * E * V := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc (N : ℝ) * (x * (N * (E * V))) = 1 * (N * N) * 1 * 1 * (x * E) * V := by ring
      _ ≤ _ := by gcongr <;> linarith

lemma evoBound_mono {N J J' : ℕ} {g x T V : ℝ} (hJ : J ≤ J') (hx : 1 ≤ x) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hV : 0 ≤ V) : evoBound N J g x T V ≤ evoBound N J' g x T V := by
  have : x ^ (J + 1) ≤ x ^ (J' + 1) := pow_le_pow_right₀ hx (by omega)
  unfold evoBound
  gcongr

variable [Nonempty ι]

/-- **The evolution with bounded values.** -/
theorem bcost_evoT (n R' : ℕ) {w : Ω → ι → ℂ} (hw : vEnt w ⊆ S) (l : List (Stage Ω ι))
    (hl : ∀ s ∈ l, s.ent ⊆ S) {g x T V : ℝ} {J : ℕ} (hJ : l.length ≤ J) (hg : 0 ≤ g) (hx : 1 ≤ x)
    (hT : 0 ≤ T) (hn : g * T ≤ n) (hn0 : n ≠ 0) (hb : ∀ ω, ∀ s ∈ l, s.Le g x T ω)
    (hsum : ∀ ω, (l.map fun s => s.t ω).sum ≤ T) (hV0 : 0 ≤ V) (hV : ∀ ω, ‖w ω‖ ≤ V)
    (hR : evoBound (Fintype.card ι) J g x T V ≤ R) :
    BComputes R μ S (vEnt fun ω => evoT n R' l ω *ᵥ w ω)
      (l.length * ((n * (R' + 2) + 1) * (2 * (Fintype.card ι + 1) ^ 2))) := by
  set N := Fintype.card ι
  obtain ⟨b1, b2, b3, b4, b5⟩ := evoBound_spec (N := N) (J := J) hg hx hT hV0
  replace b1 := b1.trans hR
  replace b2 := b2.trans hR
  replace b3 := b3.trans hR
  replace b4 := b4.trans hR
  replace b5 := b5.trans hR
  set E := x ^ J * Real.exp (g * T) with hE
  have hn1 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  induction l with
  | nil =>
    refine .of_subset ((le_of_eq ?_).trans hw) _
    simp [evoT]
  | cons s l ih =>
    have hs := hl s List.mem_cons_self
    have h1 : (fun ω => (s.t ω : ℂ)) ∈ S := hs (.inl rfl)
    have h2 : mEnt s.G ⊆ S := fun x hx => hs (.inr (.inl hx))
    have h3 : mEnt s.X ⊆ S := fun x hx => hs (.inr (.inr hx))
    have hJ' : l.length ≤ J := by rw [List.length_cons] at hJ; omega
    have hsl : ∀ ω, s.Le g x T ω := fun ω => hb ω s List.mem_cons_self
    have hbl : ∀ ω, ∀ s' ∈ l, s'.Le g x T ω := fun ω s' h => hb ω s' (List.mem_cons_of_mem _ h)
    have ht0 : ∀ ω, 0 ≤ (l.map fun s => s.t ω).sum := fun ω => List.sum_nonneg (by
      intro a ha; obtain ⟨s', hs', rfl⟩ := List.mem_map.mp ha; exact (hbl ω s' hs').1)
    have hsum' : ∀ ω, s.t ω + (l.map fun s => s.t ω).sum ≤ T := fun ω => by
      have := hsum ω; rwa [List.map_cons, List.sum_cons] at this
    have hrest : ∀ ω, (l.map fun s => s.t ω).sum ≤ T := fun ω => by
      linarith [hsum' ω, (hsl ω).1]
    have hG1 : ∀ ω, ‖((s.t ω : ℂ) / n) • s.G ω‖ ≤ g * s.t ω / n := fun ω => by
      rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hsl ω).1,
        Complex.norm_natCast]
      have := (hsl ω).1
      calc s.t ω / n * ‖s.G ω‖ ≤ s.t ω / n * g := by gcongr; exact (hsl ω).2.2.1
        _ = _ := by ring
    have hG2 : ∀ ω, ‖((s.t ω : ℂ) / n) • s.G ω‖ ≤ 1 := fun ω => by
      refine (hG1 ω).trans ?_
      rw [div_le_one hn1]
      have := (hsl ω).2.1
      nlinarith
    have hY : ∀ ω (j : ℕ), j ≤ n →
        ‖tay R' (((s.t ω : ℂ) / n) • s.G ω) ^ j * evoT n R' l ω‖ ≤ E := fun ω j hj => by
      obtain ⟨-, a2, -⟩ := norm_evo_sub_le hg hx hn0 hn R' ω l (hbl ω)
      have a3 : ‖tay R' (((s.t ω : ℂ) / n) • s.G ω) ^ j‖ ≤ Real.exp (g * s.t ω) := by
        refine (norm_pow_le _ j).trans ?_
        have a4 := (norm_tay_le R' _).trans (Real.exp_le_exp.mpr (hG1 ω))
        calc _ ≤ Real.exp (g * s.t ω / n) ^ j := by gcongr
          _ = Real.exp (j * (g * s.t ω / n)) := by rw [Real.exp_natCast_mul]
          _ ≤ _ := by
            refine Real.exp_le_exp.mpr ?_
            have : 0 ≤ g * s.t ω := mul_nonneg hg (hsl ω).1
            have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
            rw [mul_div_assoc']
            exact div_le_of_le_mul₀ hn1.le (by positivity) (by nlinarith)
      refine (norm_mul_le _ _).trans ?_
      have a5 : x ^ l.length ≤ x ^ J := pow_le_pow_right₀ hx hJ'
      calc _ ≤ Real.exp (g * s.t ω) * (x ^ l.length * Real.exp (g * (l.map fun s => s.t ω).sum)) :=
            mul_le_mul a3 a2 (norm_nonneg _) (Real.exp_pos _).le
        _ = x ^ l.length * Real.exp (g * (s.t ω + (l.map fun s => s.t ω).sum)) := by
            rw [mul_add, Real.exp_add]; ring
        _ ≤ x ^ J * Real.exp (g * T) := by
            gcongr
            exact hsum' ω
    have hYw : ∀ ω (j : ℕ), j ≤ n →
        ‖(tay R' (((s.t ω : ℂ) / n) • s.G ω) ^ j * evoT n R' l ω) *ᵥ w ω‖ ≤ N * (E * V) :=
      fun ω j hj => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (norm_mulVec_apply_le _ _ i).trans (by gcongr; exacts [hY ω j hj, hV ω])
    let V' : ℕ → Set (Ω → ℂ) := fun j => vEnt fun ω =>
      (tay R' (((s.t ω : ℂ) / n) • s.G ω) ^ j * evoT n R' l ω) *ᵥ w ω
    refine BComputes.le ((ih (fun s' h => hl s' (List.mem_cons_of_mem _ h)) hJ' hbl hrest).bind
      (k' := n * ((R' + 2) * (2 * (N + 1) ^ 2)) + N * (2 * N + 1)) fun S₁ s1 g1 =>
      (BComputes.loop (T := V') n ((le_of_eq ?_).trans g1) fun j hj S₂ s2 g2 => ?_).bind
      fun S₃ s3 g3 => (bcost_mulVec (h3.trans (s1.trans s3)) g3 fun ω i => ?_).mono subset_rfl
        (le_of_eq ?_) le_rfl le_rfl) ?_
    · simp [V']
    · refine (bcost_tay (s2 (s1 h1)) (h2.trans (s1.trans s2)) g2 n R' (τ := T) (g := g)
        (V := N * (E * V)) (fun ω => ?_) (fun ω => (hsl ω).2.2.1) hG2 (fun ω => hYw ω j hj.le) b1
          b2 b3 b4).mono subset_rfl (le_of_eq ?_) le_rfl le_rfl
      · rw [Complex.norm_real, Real.norm_of_nonneg (hsl ω).1]; exact (hsl ω).2.1
      · simp only [V', mulVec_mulVec, pow_succ', Matrix.mul_assoc]
    · refine (Finset.sum_le_sum (g := fun _ => x * (N * (E * V))) fun j _ => ?_).trans
        ((le_of_eq ?_).trans b5)
      · rw [norm_mul]
        refine mul_le_mul ((norm_apply_le_l2_opNorm _ i j).trans (hsl ω).2.2.2) ?_
          (norm_nonneg _) (by linarith)
        exact (norm_le_pi_norm _ j).trans (hYw ω n le_rfl)
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · simp only [mulVec_mulVec, ← Matrix.mul_assoc]; rfl
    · rw [List.length_cons, Nat.succ_mul]
      have : N * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 := by nlinarith
      nlinarith

/-- **Cost of the evolution with bounded values.** `evolution_cost`, where all values of the
    program are at most `evoBound N J g x T U · (1 + U)` if the entries of the two vectors are at
    most `U`. -/
theorem bevolution_cost (l : List (Stage Ω ι)) (v w : Ω → ι → ℂ) {g x T V δ U : ℝ} (hg : 0 ≤ g)
    (hx : 1 ≤ x) (hT : 0 ≤ T) (hV : 1 ≤ V) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl : ∀ ω, ∀ s ∈ l, 0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ x)
    (ht : ∀ ω, (l.map fun s => s.t ω).sum ≤ T) (hv : ∀ ω, ‖v ω‖ * ‖w ω‖ ≤ V) (hU : 0 ≤ U)
    (hvU : ∀ ω, ‖v ω‖ ≤ U) (hwU : ∀ ω, ‖w ω‖ ≤ U)
    (hR : evoBound (Fintype.card ι) l.length g x T U * (1 + U) ≤ R) :
    ∃ (z : Ω → ℂ) (k : ℕ), BComputes R μ (vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}) {z} k ∧
      (k : ℝ) ≤ 4 * (l.length + 1) * (g * T + 2) *
        (order (Fintype.card ι) l.length g T x V δ + 3) * (Fintype.card ι + 1) ^ 2 ∧
      ∀ ω, ‖z ω - v ω ⬝ᵥ (evo l ω *ᵥ w ω)‖ ≤ δ := by
  set N := Fintype.card ι with hN
  set J := l.length with hJ
  set Λ := order N J g T x V δ with hΛ
  have hgT : 0 ≤ g * T := mul_nonneg hg hT
  set n := ⌈g * T⌉₊ + 1 with hn
  set R' := ⌈2 * Λ⌉₊ + 1 with hR'
  have hn1 : g * T ≤ n := by rw [hn]; push_cast; linarith [Nat.le_ceil (g * T)]
  have hn2 : (n : ℝ) ≤ g * T + 2 := by rw [hn]; push_cast; linarith [Nat.ceil_lt_add_one hgT]
  have hR1 : 2 * Λ + 1 ≤ R' := by rw [hR']; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := order_spec (N := N) (J := J) hgT hx hV hδ hδ1 hn2 hR1
  have hR2 : (R' : ℝ) ≤ 2 * Λ + 2 := by
    rw [hR']; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by positivity)]
  have hle : ∀ ω, ∀ s ∈ l, s.Le g x T ω := fun ω s hs => ⟨(hl ω s hs).1,
    (List.single_le_sum (fun a ha => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp ha; exact (hl ω s' hs').1) _
      (List.mem_map_of_mem hs)).trans (ht ω), (hl ω s hs).2⟩
  obtain ⟨-, -, b3, -, -⟩ := evoBound_spec (N := N) (J := J) hg hx hT hU
  have hE0 : 0 ≤ evoBound N J g x T U := by
    linarith [(evoBound_spec (N := N) (J := J) hg hx hT hU).1]
  have hRe : evoBound N J g x T U ≤ R := le_trans (le_mul_of_one_le_right hE0 (by linarith)) hR
  set S := vEnt v ∪ vEnt w ∪ {a | ∃ s ∈ l, a ∈ s.ent}
  refine ⟨fun ω => v ω ⬝ᵥ (evoT n R' l ω *ᵥ w ω),
    J * ((n * (R' + 2) + 1) * (2 * (N + 1) ^ 2)) + (2 * N + 1), ?_, ?_, fun ω => ?_⟩
  · refine (bcost_evoT (S := S) (μ := μ) n R' (fun x hx => .inl (.inr hx)) l
      (fun s hs x hx => .inr ⟨s, hs, hx⟩) le_rfl hg hx hT hn1 (Nat.succ_ne_zero _) hle ht hU hwU
      hRe).bind fun S' h1 h2 => bcost_dot (fun x hx => h1 (.inl (.inl hx))) h2 fun ω => ?_
    obtain ⟨-, a2, -⟩ := norm_evo_sub_le hg hx (Nat.succ_ne_zero _) hn1 R' ω l (hle ω)
    have a3 : ‖evoT n R' l ω‖ ≤ x ^ J * Real.exp (g * T) := a2.trans (by gcongr; exact ht ω)
    have a4 : ∀ i, ‖v ω i * (evoT n R' l ω *ᵥ w ω) i‖ ≤ U * (N * (x ^ J * Real.exp (g * T) * U)) :=
      fun i => by
        rw [norm_mul]
        refine mul_le_mul ((norm_le_pi_norm _ i).trans (hvU ω)) ((norm_mulVec_apply_le _ _ i).trans
          ?_) (norm_nonneg _) hU
        gcongr
        exact hwU ω
    refine (Finset.sum_le_sum fun i _ => a4 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    have : (N : ℝ) * (U * (N * (x ^ J * Real.exp (g * T) * U))) =
        U * (N * (N * (x ^ J * Real.exp (g * T) * U))) := by ring
    rw [this]
    have h0 : 0 ≤ N * (N * (x ^ J * Real.exp (g * T) * U)) := by positivity
    nlinarith
  · push_cast
    have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have a1 : (n : ℝ) * (R' + 2) + 1 ≤ (g * T + 2) * (2 * Λ + 5) := by
      calc (n : ℝ) * (R' + 2) + 1 ≤ (g * T + 2) * (2 * Λ + 2 + 2) + 1 := by gcongr
        _ ≤ _ := by nlinarith
    have a2 : (2 * N + 1 : ℝ) ≤ (g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2) := by
      have : (1 : ℝ) ≤ (g * T + 2) * (2 * Λ + 5) := by nlinarith
      nlinarith [sq_nonneg (N : ℝ)]
    calc (J : ℝ) * ((n * (R' + 2) + 1) * (2 * (N + 1) ^ 2)) + (2 * N + 1) ≤
          J * ((g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2)) +
            (g * T + 2) * (2 * Λ + 5) * (2 * (N + 1) ^ 2) := by gcongr
      _ = 4 * (J + 1) * (g * T + 2) * (Λ + 5 / 2) * (N + 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · obtain ⟨-, -, h⟩ := norm_evo_sub_le hg hx (Nat.succ_ne_zero _) hn1 R' ω l (hle ω)
    have e : v ω ⬝ᵥ (evoT n R' l ω *ᵥ w ω) - v ω ⬝ᵥ (evo l ω *ᵥ w ω) =
        -(v ω ⬝ᵥ ((evo l ω - evoT n R' l ω) *ᵥ w ω)) := by
      rw [sub_mulVec, dotProduct_sub]; ring
    rw [e, norm_neg]
    refine (norm_dot_mulVec_le _ _ _).trans (le_trans ?_ hmain)
    have hx0 : 0 < x := by linarith
    refine mul_le_mul (by gcongr; exact hv ω) (h.trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    exact ht ω

end ImpurityComplexity.Arith
