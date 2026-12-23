import ImpurityComplexity.TheoremEightFixedImpurityClosure

/-!
# Theorem 8: 14-Mode Impurity, Filled Reservoir Fermi Sea, and Single-Particle Greater Green's Function Readout

This module formalizes Section 7.2 of the paper in full detail, closing Item 1 of `MERGE_NOTES.md`:

1. **14-mode bare impurity interaction (`fixedImpurity14 = H_bulk + H_end`)**:
   Extends `fixedImpurity10` by the reservoir orbital `d_0` (channel `10`), the positive-energy
   mirror reservoir orbital `d_{0'}` (channel `11`), and the unhybridized readout clock endpoints
   `d_in` (channel `12`, serving as `a_0`) and `d_out` (channel `13`, serving as `a_{M,0}`).
   Proves `fixedImpurity14_isHermitian`, `fixedImpurity14_annihilates_fermiSea` (on the filled
   $n$-particle reservoir Fermi sea `|FS⟩ = ∏_{j=0}^{n-1} c̃_{h_j}† |0⟩`, NOT the vacuum), and
   an explicit row/column `ℓ¹` sparsity bound `fixedImpurity14_row_col_l1`.

2. **14-channel disjoint star-graph realization (`exists_disjoint_star_graph_channels_14`)**:
   Realizes any target dressed spectrum and disjoint-channel unit overlaps with zero bath–bath
   and zero inter-impurity couplings, with `d_in` and `d_out` strictly unhybridized (`η = 1`).

3. **Full 3-stage trajectory (`init → circuit → symmetrized un-init`) & non-resonant signed
   integer spectrum**:
   - Negative energies `ε(h_j) ≤ -Δ_det` for the `n` filled reservoir modes;
   - Positive energies `ε(p) ≥ +Δ_det` for every other mode (mirror reservoir `h_{j'}`, all
     generational dual-rail qubit modes, all main and mirror clock modes `a_{r,w}`, and all 12
     localized impurity modes), making `|FS⟩` the exact unique ground state of `H_quad` with
     spectral gap `≥ Δ_det`.
   - Exact Jordan–Wigner signs: `d_in† |FS⟩ = (-1)^n |enc14State 0 0^n⟩`, every resonant step
     along all 3 stages has sign `+1`, and `d_out |enc14State M x⟩ = if x = 0^n then (-1)^n |FS⟩ else 0`,
     so `(-1)^n · (-1)^n = +1` and every `w ≥ 1` mirror branch is annihilated identically by `d_out`.

4. **End-to-end single-particle greater Green's function readout**:
   `theorem_eight_14mode_green_function_closure` and
   `theorem_eight_14mode_bqp_green_function_readout` prove the `±7/30` BQP decision separation
   directly for
   `G^>_{out,in}(T) = Tr(ρ_β(H_bare) e^{i H_bare T} d_out e^{-i H_bare T} d_in†)`,
   with explicit polynomial bounds on `|k p|`, `β`, `1/g`, `T`, `u_in`, `u_out` for balanced
   circuits, plus a concrete non-vacuous witness instance `witness14Circuit` (`n = 4`, `L_circ = 3`,
   `M = 11`).
-/

namespace ImpurityComplexity

open Complex Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ## Part 1: 14-Mode Bare Impurity Interaction (`H_bulk + H_end`), Hermiticity, Fermi-Sea Annihilation & Sparsity -/

/-- The 14-mode bare impurity 3-body interaction `H_gate = H_bulk + H_end` from Section 7.2,
    expressed in the dressed Fock basis via the 14 bare-orbital overlap rows `η : Fin 14 → Fin N → ℂ`:
    - `0, 1`: Bank A (`d1, d2`)
    - `2, 3`: Bank B (`d3, d4`)
    - `4, 5`: Even / odd clock (`d5, d6`)
    - `6, 7`: Bank C (`d7, d8`)
    - `8, 9`: Bank D (`d9, d10`)
    - `10`: negative-energy reservoir (`d0`)
    - `11`: positive-energy mirror reservoir (`d0'`)
    - `12`: unhybridized initial clock readout (`d_in`)
    - `13`: unhybridized final clock readout (`d_out`)

    The real scalars `u_in, u_out` scale the two unhybridized endpoint terms of `H_end`
    (matching the `H_bulk` mirror branch at the final step as in Section 7.2). -/
noncomputable def fixedImpurity14 {N : ℕ} (u_in u_out : ℝ) (η : Fin 14 → Fin N → ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let d1   := dressedAnnihilate (η 0)
  let d2   := dressedAnnihilate (η 1)
  let d3   := dressedAnnihilate (η 2)
  let d4   := dressedAnnihilate (η 3)
  let d5   := dressedAnnihilate (η 4)
  let d6   := dressedAnnihilate (η 5)
  let d7   := dressedAnnihilate (η 6)
  let d8   := dressedAnnihilate (η 7)
  let d9   := dressedAnnihilate (η 8)
  let d10  := dressedAnnihilate (η 9)
  let d0   := dressedAnnihilate (η 10)
  let d0'  := dressedAnnihilate (η 11)
  let din  := dressedAnnihilate (η 12)
  let dout := dressedAnnihilate (η 13)
  let opInit := d1ᴴ * d0 + d0ᴴ * d1 + d2ᴴ * d0' + d0'ᴴ * d2
  let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
  let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
  let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
              (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
              (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
  let opCZ := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
  let H_bulk_half := d6ᴴ * d5 * (opInit + opH + opT + opXf + opCZ)
  let H_end_half  := (u_in : ℂ) • (d6ᴴ * din * opInit) + (u_out : ℂ) • (doutᴴ * d5 * opInit)
  (H_bulk_half + H_bulk_halfᴴ) + (H_end_half + H_end_halfᴴ)

/-- `fixedImpurity14` is Hermitian for any real endpoint couplings `u_in, u_out` and overlaps `η`. -/
theorem fixedImpurity14_isHermitian {N : ℕ} (u_in u_out : ℝ) (η : Fin 14 → Fin N → ℂ) :
    (fixedImpurity14 u_in u_out η).IsHermitian := by
  unfold fixedImpurity14
  dsimp only
  show ((_ + _ᴴ) + (_ + _ᴴ))ᴴ = (_ + _ᴴ) + (_ + _ᴴ)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  abel

/-! ### Disjoint-support Jordan–Wigner commutation and Fermi-sea annihilation -/

private lemma jwSign_update_of_lt {N : ℕ} {p q : Fin N} (hpq : p < q) (cfg : Fin N → Bool)
    (hp : cfg p = true) :
    jwSign q (Function.update cfg p false) = -jwSign q cfg := by
  unfold jwSign
  set S := Finset.univ.filter (fun k : Fin N => k < q ∧ cfg k = true)
  set S' := Finset.univ.filter (fun k : Fin N => k < q ∧ Function.update cfg p false k = true)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq, hp⟩
  have hS'_eq : S' = S.erase p := by
    ext k; simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkp : k = p
    · subst hkp; simp
    · simp [hkp]
  have hcard : S.card = S'.card + 1 := by
    rw [hS'_eq]; exact (Finset.card_erase_add_one hpS).symm
  rw [hcard, pow_succ]
  ring

private lemma jwSign_update_of_gt {N : ℕ} {p q : Fin N} (hqp : q < p) (cfg : Fin N → Bool) :
    jwSign q (Function.update cfg p false) = jwSign q cfg := by
  unfold jwSign
  congr 2
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hkp : k = p
  · subst hkp; constructor <;> intro h <;> exact absurd h.1 (not_lt.mpr (le_of_lt hqp))
  · simp [Function.update_of_ne hkp]

private lemma jwAnnihilate_anticomm_ne {N : ℕ} {p q : Fin N} (hne : p ≠ q) :
    jwAnnihilate p * jwAnnihilate q = -(jwAnnihilate q * jwAnnihilate p) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.neg_apply, jwAnnihilate, Matrix.of_apply]
  have h1 : ∑ c : Fin N → Bool,
      (if c p = true ∧ a = Function.update c p false then jwSign p c else 0) *
      (if b q = true ∧ c = Function.update b q false then jwSign q b else 0) =
      if b q = true ∧ b p = true ∧ a = Function.update (Function.update b q false) p false then
        jwSign p (Function.update b q false) * jwSign q b
      else 0 := by
    by_cases hbq : b q = true
    · rw [Finset.sum_eq_single (Function.update b q false)]
      · have hupd_p : Function.update b q false p = b p := Function.update_of_ne hne _ _
        simp only [hbq, hupd_p, true_and, ↓reduceIte]
        by_cases hbp : b p = true ∧ a = Function.update (Function.update b q false) p false
        · simp [hbp]
        · simp [hbp]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hbq]
  have h2 : ∑ c : Fin N → Bool,
      (if c q = true ∧ a = Function.update c q false then jwSign q c else 0) *
      (if b p = true ∧ c = Function.update b p false then jwSign p b else 0) =
      if b q = true ∧ b p = true ∧ a = Function.update (Function.update b q false) p false then
        jwSign q (Function.update b p false) * jwSign p b
      else 0 := by
    by_cases hbp : b p = true
    · rw [Finset.sum_eq_single (Function.update b p false)]
      · have hupd_q : Function.update b p false q = b q := Function.update_of_ne hne.symm _ _
        have hcomm_upd : Function.update (Function.update b p false) q false =
            Function.update (Function.update b q false) p false := Function.update_comm hne _ _ b
        simp only [hbp, hupd_q, hcomm_upd, true_and, ↓reduceIte]
        by_cases hbq : b q = true ∧ a = Function.update (Function.update b q false) p false
        · simp [hbq]
        · simp [hbq]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hbp]
  rw [h1, h2]
  split_ifs with h
  · rcases lt_or_gt_of_ne hne with hpq | hqp
    · rw [jwSign_update_of_gt hpq b, jwSign_update_of_lt hpq b h.2.1]; ring
    · rw [jwSign_update_of_lt hqp b h.1, jwSign_update_of_gt hqp b]; ring
  · simp

private lemma jwCreate_annihilate_anticomm_ne {N : ℕ} {p q : Fin N} (hne : p ≠ q) :
    (jwAnnihilate p)ᴴ * jwAnnihilate q = -(jwAnnihilate q * (jwAnnihilate p)ᴴ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply, jwAnnihilate,
    Matrix.of_apply]
  have h1 : ∑ c : Fin N → Bool,
      star (if a p = true ∧ c = Function.update a p false then jwSign p a else 0) *
      (if b q = true ∧ c = Function.update b q false then jwSign q b else 0) =
      if a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false then
        jwSign p a * jwSign q b
      else 0 := by
    by_cases hcond : a p = true ∧ b q = true
    · rw [Finset.sum_eq_single (Function.update b q false)]
      · simp only [hcond.1, hcond.2, true_and, ↓reduceIte]
        by_cases heq : Function.update b q false = Function.update a p false
        · rw [if_pos heq, if_pos heq.symm, star_jwSign]
        · rw [if_neg heq, if_neg (Ne.symm heq)]; simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h1' : ¬(a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      rw [if_neg h1']
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases ha : a p = true <;> by_cases hb : b q = true
      · exact absurd ⟨ha, hb⟩ hcond
      · simp [hb]
      · simp [ha]
      · simp [ha]
  have h2 : ∑ c : Fin N → Bool,
      (if c q = true ∧ a = Function.update c q false then jwSign q c else 0) *
      star (if c p = true ∧ b = Function.update c p false then jwSign p c else 0) =
      if a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false then
        jwSign q (Function.update b p true) * jwSign p (Function.update b p true)
      else 0 := by
    by_cases hcond : a p = true ∧ b q = true ∧ Function.update a p false = Function.update b q false
    · have hbp_f : b p = false := by
        have := congrFun hcond.2.2 p
        simp only [Function.update_self, Function.update_of_ne hne] at this
        exact this.symm
      have haq_f : a q = false := by
        have := congrFun hcond.2.2 q
        simp only [Function.update_of_ne hne.symm, Function.update_self] at this
        exact this
      set c₀ := Function.update b p true
      have hc₀_p : c₀ p = true := by simp [c₀]
      have hc₀_q : c₀ q = true := by simp [c₀, Function.update_of_ne hne.symm, hcond.2.1]
      have hc₀_b : b = Function.update c₀ p false := by
        funext k; by_cases hk : k = p
        · subst hk; simp [c₀, hbp_f]
        · simp [c₀, Function.update_of_ne hk]
      have hc₀_a : a = Function.update c₀ q false := by
        funext k; by_cases hkp : k = p
        · subst hkp; simp [c₀, Function.update_of_ne hne, hcond.1]
        · by_cases hkq : k = q
          · subst hkq; simp [c₀, haq_f]
          · have := congrFun hcond.2.2 k
            simp only [Function.update_of_ne hkp, Function.update_of_ne hkq] at this
            simp [c₀, Function.update_of_ne hkp, Function.update_of_ne hkq, this]
      rw [if_pos hcond, Finset.sum_eq_single c₀]
      · simp [hc₀_p, hc₀_q, hc₀_a, hc₀_b, star_jwSign]
      · intro c _ hcc₀
        by_cases hc : c p = true ∧ b = Function.update c p false
        · exfalso; apply hcc₀; funext k; by_cases hk : k = p
          · subst hk; simp [c₀, hc.1]
          · have := congrFun hc.2 k; simp [c₀, Function.update_of_ne hk, this]
        · simp [hc]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : c q = true ∧ a = Function.update c q false
      · by_cases hcb : c p = true ∧ b = Function.update c p false
        · exfalso; apply hcond
          refine ⟨?_, ?_, ?_⟩
          · rw [hca.2, Function.update_of_ne hne]; exact hcb.1
          · rw [hcb.2, Function.update_of_ne hne.symm]; exact hca.1
          · rw [hca.2, hcb.2]; exact Function.update_comm hne.symm _ _ c
        · simp [hcb]
      · simp [hca]
  rw [h1, h2]
  split_ifs with h
  · set c₀ := Function.update b p true
    have hbp_f : b p = false := by
      have := congrFun h.2.2 p
      simp only [Function.update_self, Function.update_of_ne hne] at this
      exact this.symm
    have haq_f : a q = false := by
      have := congrFun h.2.2 q
      simp only [Function.update_of_ne hne.symm, Function.update_self] at this
      exact this
    have hc₀_p : c₀ p = true := by simp [c₀]
    have hc₀_q : c₀ q = true := by simp [c₀, Function.update_of_ne hne.symm, h.2.1]
    have hb_eq : b = Function.update c₀ p false := by
      funext k; by_cases hk : k = p
      · subst hk; simp [c₀, hbp_f]
      · simp [c₀, Function.update_of_ne hk]
    have ha_eq : a = Function.update c₀ q false := by
      funext k; by_cases hkp : k = p
      · subst hkp; simp [c₀, Function.update_of_ne hne, h.1]
      · by_cases hkq : k = q
        · subst hkq; simp [c₀, haq_f]
        · have := congrFun h.2.2 k
          simp only [Function.update_of_ne hkp, Function.update_of_ne hkq] at this
          simp [c₀, Function.update_of_ne hkp, Function.update_of_ne hkq, this]
    rw [ha_eq, hb_eq]
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · rw [jwSign_update_of_gt hpq c₀, jwSign_update_of_lt hpq c₀ hc₀_p]; ring
    · rw [jwSign_update_of_lt hqp c₀ hc₀_q, jwSign_update_of_gt hqp c₀]; ring
  · simp

private lemma jwHop_comm_jwAnnihilate_of_ne {N : ℕ} {p q r : Fin N} (hrp : r ≠ p) (hrq : r ≠ q) :
    jwAnnihilate r * ((jwAnnihilate p)ᴴ * jwAnnihilate q) =
      ((jwAnnihilate p)ᴴ * jwAnnihilate q) * jwAnnihilate r := by
  calc jwAnnihilate r * ((jwAnnihilate p)ᴴ * jwAnnihilate q)
      = (jwAnnihilate r * (jwAnnihilate p)ᴴ) * jwAnnihilate q := (Matrix.mul_assoc _ _ _).symm
    _ = -((jwAnnihilate p)ᴴ * jwAnnihilate r) * jwAnnihilate q := by
        have h := jwCreate_annihilate_anticomm_ne hrp.symm
        rw [show jwAnnihilate r * (jwAnnihilate p)ᴴ = -((jwAnnihilate p)ᴴ * jwAnnihilate r) by
          rw [h, neg_neg]]
    _ = -((jwAnnihilate p)ᴴ * (jwAnnihilate r * jwAnnihilate q)) := by
        rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((jwAnnihilate p)ᴴ * -(jwAnnihilate q * jwAnnihilate r)) := by
        rw [jwAnnihilate_anticomm_ne hrq]
    _ = ((jwAnnihilate p)ᴴ * jwAnnihilate q) * jwAnnihilate r := by
        rw [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma jwHop_comm_jwCreate_of_ne {N : ℕ} {p q r : Fin N} (hrp : r ≠ p) (hrq : r ≠ q) :
    (jwAnnihilate r)ᴴ * ((jwAnnihilate p)ᴴ * jwAnnihilate q) =
      ((jwAnnihilate p)ᴴ * jwAnnihilate q) * (jwAnnihilate r)ᴴ := by
  have h := congrArg Matrix.conjTranspose (jwHop_comm_jwAnnihilate_of_ne hrq hrp)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h.symm

/-- Any dressed hopping `(d_u)ᴴ * d_v` commutes with `d_w` whenever `w` has support disjoint
    from both `u` and `v`. -/
lemma dressedAnnihilate_comm_dressedHop {N : ℕ} (u v w : Fin N → ℂ)
    (hdisj : ∀ p : Fin N, w p ≠ 0 → u p = 0 ∧ v p = 0) :
    dressedAnnihilate w * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) =
      ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * dressedAnnihilate w := by
  rw [dressedHop_expand u v]
  unfold dressedAnnihilate
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  by_cases hwr : w r = 0
  · simp [hwr]
  · have hru : r ≠ p ∨ u p = 0 := by
      by_cases h : r = p
      · subst h; exact Or.inr (hdisj r hwr).1
      · exact Or.inl h
    have hrv : r ≠ q ∨ v q = 0 := by
      by_cases h : r = q
      · subst h; exact Or.inr (hdisj r hwr).2
      · exact Or.inl h
    rcases hru with hrp | hup
    · rcases hrv with hrq | hvq
      · rw [jwHop_comm_jwAnnihilate_of_ne hrp hrq, mul_comm (w r)]
      · simp [hvq]
    · simp [hup]

/-- Any dressed hopping `(d_u)ᴴ * d_v` commutes with `(d_w)ᴴ` whenever `w` has support disjoint
    from both `u` and `v`. -/
lemma dressedCreate_comm_dressedHop {N : ℕ} (u v w : Fin N → ℂ)
    (hdisj : ∀ p : Fin N, w p ≠ 0 → u p = 0 ∧ v p = 0) :
    (dressedAnnihilate w)ᴴ * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) =
      ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * (dressedAnnihilate w)ᴴ := by
  have h := congrArg Matrix.conjTranspose
    (dressedAnnihilate_comm_dressedHop v u w (fun p hp => (hdisj p hp).symm))
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h.symm

/-- Clock hopping `(d_{w1})ᴴ * d_{w2}` commutes with any non-clock hopping `(d_u)ᴴ * d_v`
    when `{w1, w2}` have supports disjoint from `{u, v}`. -/
lemma dressedHop_comm_of_disjoint {N : ℕ} (w1 w2 u v : Fin N → ℂ)
    (hd1 : ∀ p : Fin N, w1 p ≠ 0 → u p = 0 ∧ v p = 0)
    (hd2 : ∀ p : Fin N, w2 p ≠ 0 → u p = 0 ∧ v p = 0) :
    ((dressedAnnihilate w1)ᴴ * dressedAnnihilate w2) * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) =
      ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * ((dressedAnnihilate w1)ᴴ * dressedAnnihilate w2) := by
  calc ((dressedAnnihilate w1)ᴴ * dressedAnnihilate w2) * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v)
      = (dressedAnnihilate w1)ᴴ * (dressedAnnihilate w2 * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v)) :=
        Matrix.mul_assoc _ _ _
    _ = (dressedAnnihilate w1)ᴴ * (((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * dressedAnnihilate w2) := by
        rw [dressedAnnihilate_comm_dressedHop u v w2 hd2]
    _ = ((dressedAnnihilate w1)ᴴ * ((dressedAnnihilate u)ᴴ * dressedAnnihilate v)) * dressedAnnihilate w2 :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * (dressedAnnihilate w1)ᴴ) * dressedAnnihilate w2 := by
        rw [dressedCreate_comm_dressedHop u v w1 hd1]
    _ = ((dressedAnnihilate u)ᴴ * dressedAnnihilate v) * ((dressedAnnihilate w1)ᴴ * dressedAnnihilate w2) :=
        Matrix.mul_assoc _ _ _

/-- **Exact Fermi-sea annihilation for `fixedImpurity14`**:
    Whenever the 4 clock/readout orbitals (`4 = d5, 5 = d6, 12 = d_in, 13 = d_out`) have supports
    disjoint from the 10 data/reservoir orbitals (`0..3, 6..11`) and vanish on every mode occupied
    in the Fermi sea `fsCfg`, `fixedImpurity14 u_in u_out η` annihilates `|fsCfg⟩` identically. -/
theorem fixedImpurity14_annihilates_fermiSea {N : ℕ} (u_in u_out : ℝ)
    (η : Fin 14 → Fin N → ℂ) (fsCfg : Fin N → Bool)
    (hdisj : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ (q : Fin 14), (q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 12 ∧ q ≠ 13) →
      ∀ p : Fin N, η c p ≠ 0 → η q p = 0)
    (hfs : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ p : Fin N, fsCfg p = true → η c p = 0) :
    fixedImpurity14 u_in u_out η *ᵥ (fockBasisVec fsCfg).ofLp = 0 := by
  have hclk_ann : ∀ c : Fin 14, (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      dressedAnnihilate (η c) *ᵥ (fockBasisVec fsCfg).ofLp = 0 :=
    fun c hc => dressedAnnihilate_fermiSea_zero (η c) fsCfg (hfs c hc)
  have hcomm_hop : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ (a b : Fin 14), (a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 12 ∧ a ≠ 13) →
        (b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 12 ∧ b ≠ 13) →
        dressedAnnihilate (η c) * ((dressedAnnihilate (η a))ᴴ * dressedAnnihilate (η b)) =
          ((dressedAnnihilate (η a))ᴴ * dressedAnnihilate (η b)) * dressedAnnihilate (η c) :=
    fun c hc a b ha hb => dressedAnnihilate_comm_dressedHop (η a) (η b) (η c)
      (fun p hp => ⟨hdisj c hc a ha p hp, hdisj c hc b hb p hp⟩)
  have hkill_left : ∀ (c1 c2 : Fin 14) (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (c2 = 4 ∨ c2 = 5 ∨ c2 = 12 ∨ c2 = 13) →
      dressedAnnihilate (η c2) * X = X * dressedAnnihilate (η c2) →
      ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2) * X) *ᵥ (fockBasisVec fsCfg).ofLp = 0 := by
    intro c1 c2 X hc2 hcomm
    calc ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2) * X) *ᵥ (fockBasisVec fsCfg).ofLp
        = ((dressedAnnihilate (η c1))ᴴ * (dressedAnnihilate (η c2) * X)) *ᵥ (fockBasisVec fsCfg).ofLp := by
          rw [Matrix.mul_assoc]
      _ = ((dressedAnnihilate (η c1))ᴴ * (X * dressedAnnihilate (η c2))) *ᵥ (fockBasisVec fsCfg).ofLp := by
          rw [hcomm]
      _ = ((dressedAnnihilate (η c1))ᴴ * X) *ᵥ (dressedAnnihilate (η c2) *ᵥ (fockBasisVec fsCfg).ofLp) := by
          rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hclk_ann c2 hc2, Matrix.mulVec_zero]
  have hkill_adj : ∀ (c1 c2 : Fin 14) (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (c1 = 4 ∨ c1 = 5 ∨ c1 = 12 ∨ c1 = 13) →
      ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2) * X)ᴴ *ᵥ (fockBasisVec fsCfg).ofLp = 0 := by
    intro c1 c2 X hc1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hclk_ann c1 hc1,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hcomm_add : ∀ {D A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      D * A = A * D → D * B = B * D → D * (A + B) = (A + B) * D := by
    intro D A B hA hB; rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
  have hcomm_sub : ∀ {D A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      D * A = A * D → D * B = B * D → D * (A - B) = (A - B) * D := by
    intro D A B hA hB; rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]
  have hcomm_smul : ∀ {D A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (s : ℂ),
      D * A = A * D → D * (s • A) = (s • A) * D := by
    intro D A s hA; rw [Matrix.mul_smul, Matrix.smul_mul, hA]
  have hcomm_mul : ∀ {D A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      D * A = A * D → D * B = B * D → D * (A * B) = (A * B) * D := by
    intro D A B hA hB; rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have hcomm_opInit : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      dressedAnnihilate (η c) *
        ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 10) +
         (dressedAnnihilate (η 10))ᴴ * dressedAnnihilate (η 0) +
         (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 11) +
         (dressedAnnihilate (η 11))ᴴ * dressedAnnihilate (η 1)) =
      ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 10) +
       (dressedAnnihilate (η 10))ᴴ * dressedAnnihilate (η 0) +
       (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 11) +
       (dressedAnnihilate (η 11))ᴴ * dressedAnnihilate (η 1)) * dressedAnnihilate (η c) := by
    intro c hc
    exact hcomm_add (hcomm_add (hcomm_add
      (hcomm_hop c hc 0 10 (by decide) (by decide))
      (hcomm_hop c hc 10 0 (by decide) (by decide)))
      (hcomm_hop c hc 1 11 (by decide) (by decide)))
      (hcomm_hop c hc 11 1 (by decide) (by decide))
  have hcomm_bulk :
      dressedAnnihilate (η 4) *
        (((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 10) +
          (dressedAnnihilate (η 10))ᴴ * dressedAnnihilate (η 0) +
          (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 11) +
          (dressedAnnihilate (η 11))ᴴ * dressedAnnihilate (η 1)) +
         (((1 / Real.sqrt 2 : ℝ) : ℂ) •
           ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 0) -
            (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 1) +
            (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 1) +
            (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 0))) +
         ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 2) +
          Complex.exp (I * (Real.pi / 4 : ℂ)) • ((dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 3))) +
         (((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 0) +
           (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 1) +
           (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 2) +
           (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 3)) +
          ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) +
           (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) +
           (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6) +
           (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)) +
          ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
           (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3) +
           (dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) +
           (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9))) +
         ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) *
            ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
             (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)) +
          (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) *
            ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) -
             (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)))) =
        (((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 10) +
          (dressedAnnihilate (η 10))ᴴ * dressedAnnihilate (η 0) +
          (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 11) +
          (dressedAnnihilate (η 11))ᴴ * dressedAnnihilate (η 1)) +
         (((1 / Real.sqrt 2 : ℝ) : ℂ) •
           ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 0) -
            (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 1) +
            (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 1) +
            (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 0))) +
         ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 2) +
          Complex.exp (I * (Real.pi / 4 : ℂ)) • ((dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 3))) +
         (((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 0) +
           (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 1) +
           (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 2) +
           (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 3)) +
          ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) +
           (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) +
           (dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6) +
           (dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)) +
          ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
           (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3) +
           (dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) +
           (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9))) +
         ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0) *
            ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
             (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)) +
          (dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1) *
            ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) -
             (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)))) *
          dressedAnnihilate (η 4) := by
    have h4 : (4 : Fin 14) = 4 ∨ (4 : Fin 14) = 5 ∨ (4 : Fin 14) = 12 ∨ (4 : Fin 14) = 13 := Or.inl rfl
    refine hcomm_add (hcomm_add (hcomm_add (hcomm_add (hcomm_opInit 4 h4) ?_) ?_) ?_) ?_
    · exact hcomm_smul _ (hcomm_add (hcomm_add (hcomm_sub
        (hcomm_hop 4 h4 0 0 (by decide) (by decide))
        (hcomm_hop 4 h4 1 1 (by decide) (by decide)))
        (hcomm_hop 4 h4 0 1 (by decide) (by decide)))
        (hcomm_hop 4 h4 1 0 (by decide) (by decide)))
    · exact hcomm_add (hcomm_hop 4 h4 2 2 (by decide) (by decide))
        (hcomm_smul _ (hcomm_hop 4 h4 3 3 (by decide) (by decide)))
    · exact hcomm_add (hcomm_add
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_hop 4 h4 2 0 (by decide) (by decide))
          (hcomm_hop 4 h4 3 1 (by decide) (by decide)))
          (hcomm_hop 4 h4 0 2 (by decide) (by decide)))
          (hcomm_hop 4 h4 1 3 (by decide) (by decide)))
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_hop 4 h4 6 0 (by decide) (by decide))
          (hcomm_hop 4 h4 7 1 (by decide) (by decide)))
          (hcomm_hop 4 h4 0 6 (by decide) (by decide)))
          (hcomm_hop 4 h4 1 7 (by decide) (by decide))))
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_hop 4 h4 8 2 (by decide) (by decide))
          (hcomm_hop 4 h4 9 3 (by decide) (by decide)))
          (hcomm_hop 4 h4 2 8 (by decide) (by decide)))
          (hcomm_hop 4 h4 3 9 (by decide) (by decide)))
    · exact hcomm_add
        (hcomm_mul (hcomm_hop 4 h4 6 0 (by decide) (by decide))
          (hcomm_add (hcomm_hop 4 h4 8 2 (by decide) (by decide))
                     (hcomm_hop 4 h4 9 3 (by decide) (by decide))))
        (hcomm_mul (hcomm_hop 4 h4 7 1 (by decide) (by decide))
          (hcomm_sub (hcomm_hop 4 h4 8 2 (by decide) (by decide))
                     (hcomm_hop 4 h4 9 3 (by decide) (by decide))))
  unfold fixedImpurity14
  dsimp only
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      hkill_left 5 4 _ (Or.inl rfl) hcomm_bulk,
      hkill_adj 5 4 _ (Or.inr (Or.inl rfl)),
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hkill_left 5 12 _ (Or.inr (Or.inr (Or.inl rfl))) (hcomm_opInit 12 (Or.inr (Or.inr (Or.inl rfl)))),
      hkill_left 13 4 _ (Or.inl rfl) (hcomm_opInit 4 (Or.inl rfl)),
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hkill_adj 5 12 _ (Or.inr (Or.inl rfl)),
      hkill_adj 13 4 _ (Or.inr (Or.inr (Or.inr rfl)))]
  simp

/-- Row and column `ℓ¹` sparsity bound for `fixedImpurity14 u_in u_out η` given
    `∑ p, ‖η α p‖ ≤ S` and `|u_in| ≤ 1`, `|u_out| ≤ 1`. -/
lemma fixedImpurity14_row_col_l1 {N : ℕ} {u_in u_out : ℝ}
    (huin : |u_in| ≤ 1) (huout : |u_out| ≤ 1)
    (η : Fin 14 → Fin N → ℂ) {S : ℝ}
    (hS : 0 ≤ S) (hη : ∀ α : Fin 14, ∑ p : Fin N, ‖η α p‖ ≤ S) :
    (∀ a, ∑ b, ‖fixedImpurity14 u_in u_out η a b‖ ≤ 2 * S ^ 2 * (30 * S ^ 2 + 4 * S ^ 4)) ∧
    (∀ b, ∑ a, ‖fixedImpurity14 u_in u_out η a b‖ ≤ 2 * S ^ 2 * (30 * S ^ 2 + 4 * S ^ 4)) := by
  have hd_l1 : ∀ α : Fin 14,
      (∀ a, ∑ b, ‖dressedAnnihilate (η α) a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖dressedAnnihilate (η α) a b‖ ≤ S) := by
    intro α
    have h := dressed_op_row_col_l1 (η α) (fun p => jwAnnihilate p)
      (fun p => (jw_annihilate_row_col_l1 p).1) (fun p => (jw_annihilate_row_col_l1 p).2)
    exact ⟨fun a => le_trans (h.1 a) (hη α), fun b => le_trans (h.2 b) (hη α)⟩
  have hdh_l1 : ∀ α : Fin 14,
      (∀ a, ∑ b, ‖(dressedAnnihilate (η α))ᴴ a b‖ ≤ S) ∧
      (∀ b, ∑ a, ‖(dressedAnnihilate (η α))ᴴ a b‖ ≤ S) := by
    intro α
    refine ⟨fun a => ?_, fun b => ?_⟩
    · simpa [Matrix.conjTranspose_apply, norm_star] using (hd_l1 α).2 a
    · simpa [Matrix.conjTranspose_apply, norm_star] using (hd_l1 α).1 b
  have hhop : ∀ α β : Fin 14,
      (∀ a, ∑ b, ‖((dressedAnnihilate (η α))ᴴ * dressedAnnihilate (η β)) a b‖ ≤ S ^ 2) ∧
      (∀ b, ∑ a, ‖((dressedAnnihilate (η α))ᴴ * dressedAnnihilate (η β)) a b‖ ≤ S ^ 2) := by
    intro α β
    have h1 := row_l1_mul_le _ _ (hdh_l1 α).1 (hd_l1 β).1
    have h2 := col_l1_mul_le _ _ hS (hdh_l1 α).2 (hd_l1 β).2
    simpa [sq] using And.intro h1 h2
  have hadd : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A + B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A + B) a b‖ ≤ r1 + r2) := by
    intro A B r1 r2 hA hB
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(A + B) a b‖ ≤ ∑ b, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun b _ => norm_add_le _ _
        _ = (∑ b, ‖A a b‖) + (∑ b, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.1 a) (hB.1 a)
    · calc ∑ a, ‖(A + B) a b‖ ≤ ∑ a, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun a _ => norm_add_le _ _
        _ = (∑ a, ‖A a b‖) + (∑ a, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.2 b) (hB.2 b)
  have hsub : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A - B) a b‖ ≤ r1 + r2) ∧ (∀ b, ∑ a, ‖(A - B) a b‖ ≤ r1 + r2) := by
    intro A B r1 r2 hA hB
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(A - B) a b‖ ≤ ∑ b, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun b _ => norm_sub_le _ _
        _ = (∑ b, ‖A a b‖) + (∑ b, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.1 a) (hB.1 a)
    · calc ∑ a, ‖(A - B) a b‖ ≤ ∑ a, (‖A a b‖ + ‖B a b‖) :=
            Finset.sum_le_sum fun a _ => norm_sub_le _ _
        _ = (∑ a, ‖A a b‖) + (∑ a, ‖B a b‖) := Finset.sum_add_distrib
        _ ≤ r1 + r2 := add_le_add (hA.2 b) (hB.2 b)
  have hsmul : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {c : ℂ} {r : ℝ},
      ‖c‖ ≤ 1 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖(c • A) a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖(c • A) a b‖ ≤ r) := by
    intro A c r hc hA
    refine ⟨fun a => ?_, fun b => ?_⟩
    · calc ∑ b, ‖(c • A) a b‖ = ‖c‖ * ∑ b, ‖A a b‖ := by
            simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
        _ ≤ 1 * r := mul_le_mul hc (hA.1 a) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · calc ∑ a, ‖(c • A) a b‖ = ‖c‖ * ∑ a, ‖A a b‖ := by
            simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
        _ ≤ 1 * r := mul_le_mul hc (hA.2 b) (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = r := one_mul r
  have hmul : ∀ {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r1 r2 : ℝ},
      0 ≤ r1 → 0 ≤ r2 →
      ((∀ a, ∑ b, ‖A a b‖ ≤ r1) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r1)) →
      ((∀ a, ∑ b, ‖B a b‖ ≤ r2) ∧ (∀ b, ∑ a, ‖B a b‖ ≤ r2)) →
      (∀ a, ∑ b, ‖(A * B) a b‖ ≤ r1 * r2) ∧ (∀ b, ∑ a, ‖(A * B) a b‖ ≤ r1 * r2) :=
    fun hr1 _ hA hB => ⟨row_l1_mul_le _ _ hA.1 hB.1, col_l1_mul_le _ _ hr1 hA.2 hB.2⟩
  have hadj : ∀ {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {r : ℝ},
      ((∀ a, ∑ b, ‖A a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖A a b‖ ≤ r)) →
      (∀ a, ∑ b, ‖Aᴴ a b‖ ≤ r) ∧ (∀ b, ∑ a, ‖Aᴴ a b‖ ≤ r) := by
    intro A r hA
    refine ⟨fun a => ?_, fun b => ?_⟩
    · simpa [Matrix.conjTranspose_apply, norm_star] using hA.2 a
    · simpa [Matrix.conjTranspose_apply, norm_star] using hA.1 b
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hsqrt2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    have h12 : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    simpa using h12
  have hexp : ‖Complex.exp (I * (Real.pi / 4 : ℂ))‖ ≤ 1 := by
    have : I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hopInit := hadd (hadd (hadd (hhop 0 10) (hhop 10 0)) (hhop 1 11)) (hhop 11 1)
  have hopH := hsmul hsqrt2 (hadd (hadd (hsub (hhop 0 0) (hhop 1 1)) (hhop 0 1)) (hhop 1 0))
  have hopT := hadd (hhop 2 2) (hsmul hexp (hhop 3 3))
  have hopXf := hadd (hadd
    (hadd (hadd (hadd (hhop 2 0) (hhop 3 1)) (hhop 0 2)) (hhop 1 3))
    (hadd (hadd (hadd (hhop 6 0) (hhop 7 1)) (hhop 0 6)) (hhop 1 7)))
    (hadd (hadd (hadd (hhop 8 2) (hhop 9 3)) (hhop 2 8)) (hhop 3 9))
  have hopCZ := hadd
    (hmul hS2 (by positivity) (hhop 6 0) (hadd (hhop 8 2) (hhop 9 3)))
    (hmul hS2 (by positivity) (hhop 7 1) (hsub (hhop 8 2) (hhop 9 3)))
  have hbulk_half := hmul hS2 (by positivity) (hhop 5 4)
    (hadd (hadd (hadd (hadd hopInit hopH) hopT) hopXf) hopCZ)
  have huin_c : ‖(u_in : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using huin
  have huout_c : ‖(u_out : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using huout
  have hend_half := hadd
    (hsmul huin_c (hmul hS2 (by positivity) (hhop 5 12) hopInit))
    (hsmul huout_c (hmul hS2 (by positivity) (hhop 13 4) hopInit))
  have htot := hadd (hadd hbulk_half (hadj hbulk_half)) (hadd hend_half (hadj hend_half))
  unfold fixedImpurity14
  refine ⟨fun a => le_trans (htot.1 a) (le_of_eq (by ring)),
          fun b => le_trans (htot.2 b) (le_of_eq (by ring))⟩

/-! ## Part 2: 14-Channel Disjoint Star-Graph Realization (with Unhybridized `d_in, d_out`) -/

/-- **14-Channel Disjoint Star-Graph Realization Theorem**:
    Given `N` dressed energies `ε : Fin N → ℝ`, a channel partition `chan : Fin N → Fin 14`,
    and 14 unit overlap vectors `η : Fin 14 → Fin N → ℝ` supported strictly on their respective
    channels, there exists a Hermitian `N × N` single-particle Hamiltonian `h_quad` and a unitary
    eigenbasis `W` (`Wᴴ * W = 1`, `W * diag(ε) * Wᴴ = h_quad`) with zero bath–bath couplings and
    zero inter-impurity couplings. Moreover, if channel `α` is a singleton `{p₀}` (as for the
    unhybridized readout modes `d_in` and `d_out`), then `impIdx α = p₀` and `h_quad p₀ j = 0` for
    all `j ≠ p₀` (strictly unhybridized). -/
theorem exists_disjoint_star_graph_channels_14 {N : ℕ}
    (ε : Fin N → ℝ) (chan : Fin N → Fin 14)
    (η : Fin 14 → Fin N → ℝ)
    (hsupp : ∀ α p, chan p ≠ α → η α p = 0)
    (hunit : ∀ α, ∑ p : Fin N, (η α p) ^ 2 = 1)
    (hnonempty : ∀ α, ∃ p : Fin N, chan p = α) :
    ∃ (impIdx : Fin 14 → Fin N) (W : Matrix (Fin N) (Fin N) ℂ) (h_quad : Matrix (Fin N) (Fin N) ℂ),
      Function.Injective impIdx ∧
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      h_quad = W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W (impIdx α) p = (η α p : ℂ)) ∧
      (∀ α, chan (impIdx α) = α) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β, j ≠ impIdx β) → h_quad i j = 0) ∧
      (∀ α β : Fin 14, α ≠ β → h_quad (impIdx α) (impIdx β) = 0) ∧
      (∀ (α : Fin 14) (p₀ : Fin N), (∀ p, chan p = α ↔ p = p₀) →
        impIdx α = p₀ ∧ ∀ j : Fin N, j ≠ p₀ → h_quad p₀ j = 0) := by
  let S : Fin 14 → Finset (Fin N) := fun α => Finset.univ.filter fun p => chan p = α
  have hS_pos : ∀ α, 0 < (S α).card := fun α => by
    obtain ⟨p, hp⟩ := hnonempty α
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let m : Fin 14 → ℕ := fun α => (S α).card - 1
  have hm_eq : ∀ α, m α + 1 = (S α).card := fun α => Nat.sub_add_cancel (hS_pos α)
  have hbij : ∀ α, Nonempty (Fin (m α + 1) ≃ {p : Fin N // p ∈ S α}) := fun α =>
    ⟨(Fintype.equivFinOfCardEq (by simp [hm_eq α])).symm⟩
  let e : ∀ α : Fin 14, Fin (m α + 1) ≃ {p : Fin N // p ∈ S α} := fun α => Classical.choice (hbij α)
  have he_chan : ∀ α (k : Fin (m α + 1)), chan (e α k).1 = α := fun α k =>
    (Finset.mem_filter.mp (e α k).2).2
  have hchan_star : ∀ α : Fin 14,
      ∃ (Wα : Matrix (Fin (m α + 1)) (Fin (m α + 1)) ℂ) (hα : Matrix (Fin (m α + 1)) (Fin (m α + 1)) ℂ),
        Wα * Wαᴴ = 1 ∧ Wαᴴ * Wα = 1 ∧
        hα = Wα * Matrix.diagonal (fun k => (ε (e α k).1 : ℂ)) * Wαᴴ ∧
        (∀ k, Wα 0 k = (η α (e α k).1 : ℂ)) ∧
        (∀ i j : Fin (m α), i ≠ j → hα i.succ j.succ = 0) := by
    intro α
    have hunitα : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = 1 := by
      have h1 : ∑ k : Fin (m α + 1), (η α (e α k).1) ^ 2 = ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 :=
        Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => (η α p.1) ^ 2)
      have h2 : ∑ p : {p : Fin N // p ∈ S α}, (η α p.1) ^ 2 = ∑ p ∈ S α, (η α p) ^ 2 :=
        Finset.sum_coe_sort (S α) (fun p => (η α p) ^ 2)
      rw [h1, h2, ← hunit α]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hne : chan p ≠ α := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      simp [hsupp α p hne]
    obtain ⟨Wα, hα, hW2, hW1, _, hdiag, hrow0, hbath0⟩ :=
      exists_star_graph_channel (fun k => ε (e α k).1) (fun k => η α (e α k).1) hunitα
    exact ⟨Wα, hα, hW2, hW1, hdiag, hrow0, hbath0⟩
  choose Wα hα hW2 hW1 hdiag hrow0 hbath0 using hchan_star
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    ∑ α : Fin 14,
      if hi : i ∈ S α then
        if hj : j ∈ S α then Wα α ((e α).symm ⟨i, hi⟩) ((e α).symm ⟨j, hj⟩) else 0
      else 0
  have hW_block : ∀ α (k1 k2 : Fin (m α + 1)), W (e α k1).1 (e α k2).1 = Wα α k1 k2 := by
    intro α k1 k2
    dsimp only [W, Matrix.of_apply]
    rw [Finset.sum_eq_single α]
    · rw [dif_pos (e α k1).2, dif_pos (e α k2).2]; simp
    · intro β _ hβα
      have hnot : (e α k1).1 ∉ S β := by
        intro h; exact hβα ((Finset.mem_filter.mp h).2.symm.trans (he_chan α k1))
      rw [dif_neg hnot]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hW_off : ∀ i j : Fin N, chan i ≠ chan j → W i j = 0 := by
    intro i j hne
    dsimp only [W, Matrix.of_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hi : i ∈ S α
    · rw [dif_pos hi]
      have hj : j ∉ S α := fun h => hne ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp h).2.symm)
      rw [dif_neg hj]
    · rw [dif_neg hi]
  have hsum_split : ∀ (α : Fin 14) (f : Fin N → ℂ),
      (∀ p, chan p ≠ α → f p = 0) →
      ∑ p : Fin N, f p = ∑ k : Fin (m α + 1), f (e α k).1 := by
    intro α f hf
    have h1 : ∑ p : Fin N, f p = ∑ p ∈ S α, f p := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hf p (fun h =>
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩))
    rw [h1, ← Finset.sum_coe_sort (S α) f, ← Equiv.sum_comp (e α) (fun p : {p : Fin N // p ∈ S α} => f p.1)]
  have hWHW : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      rw [hsum_split α _ (fun p hp => by rw [hW_off p i hp, star_zero, zero_mul])]
      have hterm : ∀ k : Fin (m α + 1), star (W (e α k).1 i) * W (e α k).1 j =
          star (Wα α k ki) * Wα α k kj := fun k => by rw [hi_eq, hj_eq, hW_block, hW_block]
      simp_rw [hterm]
      have hmul : ∑ k : Fin (m α + 1), star (Wα α k ki) * Wα α k kj = ((Wα α)ᴴ * Wα α) ki kj := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hW1 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hne : ki ≠ kj := fun h => hij (by rw [hi_eq, hj_eq, h])
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hch (congrArg chan h)
      rw [if_neg hij]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hpi : chan p = chan i
      · rw [hW_off p j (by rw [hpi]; exact hch), mul_zero]
      · rw [hW_off p i hpi, star_zero, zero_mul]
  have hWWH : W * Wᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      rw [hsum_split α _ (fun p hp => by rw [hW_off i p (Ne.symm hp), zero_mul])]
      have hterm : ∀ k : Fin (m α + 1), W i (e α k).1 * star (W j (e α k).1) =
          Wα α ki k * star (Wα α kj k) := fun k => by rw [hi_eq, hj_eq, hW_block, hW_block]
      simp_rw [hterm]
      have hmul : ∑ k : Fin (m α + 1), Wα α ki k * star (Wα α kj k) = (Wα α * (Wα α)ᴴ) ki kj := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmul, hW2 α, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ki, kj]
      · have hne : ki ≠ kj := fun h => hij (by rw [hi_eq, hj_eq, h])
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hch (congrArg chan h)
      rw [if_neg hij]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hpi : chan i = chan p
      · rw [hW_off j p (by rw [← hpi]; exact Ne.symm hch), star_zero, mul_zero]
      · rw [hW_off i p hpi, zero_mul]
  let h_quad : Matrix (Fin N) (Fin N) ℂ := W * Matrix.diagonal (fun p => (ε p : ℂ)) * Wᴴ
  have hh_herm : h_quad.IsHermitian := by
    show h_quadᴴ = h_quad
    dsimp only [h_quad]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag_star : Matrix.diagonal (star fun p => (ε p : ℂ)) = Matrix.diagonal (fun p => (ε p : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply]
    rw [hdiag_star]
  have hh_block : ∀ α (k1 k2 : Fin (m α + 1)), h_quad (e α k1).1 (e α k2).1 = hα α k1 k2 := by
    intro α k1 k2
    dsimp only [h_quad]
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hsum_split α _ (fun p hp => by
      rw [hW_off (e α k1).1 p (by rw [he_chan]; exact Ne.symm hp), zero_mul, zero_mul])]
    have hterm : ∀ k : Fin (m α + 1), W (e α k1).1 (e α k).1 * (ε (e α k).1 : ℂ) * star (W (e α k2).1 (e α k).1) =
        Wα α k1 k * (ε (e α k).1 : ℂ) * star (Wα α k2 k) := fun k => by rw [hW_block, hW_block]
    simp_rw [hterm]
    rw [hdiag α, Matrix.mul_apply]; simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hh_off : ∀ i j : Fin N, chan i ≠ chan j → h_quad i j = 0 := by
    intro i j hch
    dsimp only [h_quad]
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpi : chan i = chan p
    · rw [hW_off j p (by rw [← hpi]; exact Ne.symm hch), star_zero, mul_zero]
    · rw [hW_off i p hpi, zero_mul, zero_mul]
  let impIdx : Fin 14 → Fin N := fun α => (e α 0).1
  have himp_inj : Function.Injective impIdx := fun α β h => by
    have := congrArg chan h; rwa [he_chan, he_chan] at this
  refine ⟨impIdx, W, h_quad, himp_inj, hWHW, hWWH, rfl, hh_herm, ?_, fun α => he_chan α 0, ?_, ?_, ?_⟩
  · intro α p
    by_cases hch : chan p = α
    · have hpS : p ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hch⟩
      let kp := (e α).symm ⟨p, hpS⟩
      have hp_eq : p = (e α kp).1 := by simp [kp]
      dsimp only [impIdx]; rw [hp_eq, hW_block, hrow0 α]
    · rw [hW_off (impIdx α) p (by rw [he_chan]; exact Ne.symm hch), hsupp α p hch]; simp
  · intro i j hij hi_bath hj_bath
    by_cases hch : chan i = chan j
    · let α := chan i
      have hiS : i ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hjS : j ∈ S α := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hch.symm⟩
      let ki := (e α).symm ⟨i, hiS⟩
      let kj := (e α).symm ⟨j, hjS⟩
      have hi_eq : i = (e α ki).1 := by simp [ki]
      have hj_eq : j = (e α kj).1 := by simp [kj]
      have hli0 : ki ≠ 0 := by intro h; apply hi_bath α; rw [hi_eq, h]
      have hlj0 : kj ≠ 0 := by intro h; apply hj_bath α; rw [hj_eq, h]
      obtain ⟨ki', hki⟩ := Fin.eq_succ_of_ne_zero hli0
      obtain ⟨kj', hkj⟩ := Fin.eq_succ_of_ne_zero hlj0
      have hne_k : ki' ≠ kj' := fun h => hij (by rw [hi_eq, hj_eq, hki, hkj, h])
      rw [hi_eq, hj_eq, hki, hkj, hh_block, hbath0 α ki' kj' hne_k]
    · exact hh_off i j hch
  · intro α β hαβ
    exact hh_off (impIdx α) (impIdx β) (by rw [he_chan, he_chan]; exact hαβ)
  · intro α p₀ hsing
    have himp_eq : impIdx α = p₀ := (hsing (impIdx α)).mp (he_chan α 0)
    refine ⟨himp_eq, fun j hj => hh_off p₀ j ?_⟩
    rw [(hsing p₀).mpr rfl]
    intro hcj; exact hj ((hsing j).mp hcj.symm)

/-! ## Part 3: 3-Stage Circuit Hypotheses, Contiguous Mode Layout, Fermi Sea & Mirror Clock -/

/-- A banked universal circuit `C : ValidBankedCircuit n L_circ` prepared for the full 14-mode
    3-stage protocol (`n` initialization steps, `L_circ` circuit steps, `n` symmetrized
    un-initialization steps; total `M = 2*n + L_circ` steps, odd):
    - `hn_pos`: at least one qubit (`0 < n`);
    - `hn_even`: `n` is even so circuit step `n + t` has the same parity as `t`;
    - `hL_odd`: `L_circ` is odd so `M = 2*n + L_circ` is odd (blocking the `a_0 ↔ a_{M-1}`
      even-`M` resonance short-circuit);
    - `hinit_A`, `hfin_A`: all qubits enter and exit the circuit in Bank A;
    - `hinit_circ_sep`: boundary 3-step distinctness between Stage 1 (init) and Stage 2 (circuit);
    - `hcirc_uninit_sep`: boundary 3-step distinctness between Stage 2 (circuit) and Stage 3 (un-init). -/
structure ValidFourteenModeCircuit (n L_circ : ℕ) where
  circ : ValidBankedCircuit n L_circ
  hn_pos : 0 < n
  hn_even : n % 2 = 0
  hL_odd : L_circ % 2 = 1
  hinit_A : ∀ j : Fin n, circ.initBank j = QBank.A
  hfin_A : ∀ j : Fin n, circ.bankOf (Fin.last L_circ) j = QBank.A
  hinit_circ_sep : ∀ t : Fin (L_circ + 1), 2 ≤ t.val →
    ∃ j : Fin n, j.val + 1 < n ∧ (circ.genOf t j).val ≠ 0
  hcirc_uninit_sep : ∀ t : Fin (L_circ + 1), t.val + 2 ≤ L_circ →
    ∃ j : Fin n, 0 < j.val ∧ circ.genOf t j ≠ circ.genOf (Fin.last L_circ) j

/-- Total number of Krawtchouk chain steps `M = 2 * n + L_circ` (always odd). -/
def totalSteps14 (n L_circ : ℕ) : ℕ := 2 * n + L_circ

/-- Size of each contiguous per-qubit mode block: `h_j`, `h_{j'}`, and `2 * (L_circ + 1)`
    generational dual-rail modes `q_{j, rail}^{(m)}`. -/
def qBlockSize14 (L_circ : ℕ) : ℕ := 2 * (L_circ + 1) + 2

/-- Total number of single-particle modes in the 14-mode model:
    `n * qBlockSize14 L_circ` qubit/reservoir modes
    + `(totalSteps14 n L_circ + 1)` main clock modes (`a_0 = d_in, ..., a_{M,0} = d_out`)
    + `n * n` mirror clock modes (`a_{n + L_circ + 1 + k, w + 1}`)
    + `12` localized eigenmodes for the 12 hybridized impurity channels `0..11`. -/
def modes14 (n L_circ : ℕ) : ℕ :=
  n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n + 12

/-- Reservoir mode `h_j` (negative energy, channel `10 = d_0`) at offset `0` in qubit `j`'s block. -/
def resMode14 {n L_circ : ℕ} (j : Fin n) : Fin (modes14 n L_circ) :=
  ⟨j.val * qBlockSize14 L_circ, by
    unfold modes14 qBlockSize14
    have hj : j.val + 1 ≤ n := j.isLt
    have hmul : j.val * (2 * (L_circ + 1) + 2) < n * (2 * (L_circ + 1) + 2) :=
      Nat.mul_lt_mul_of_pos_right j.isLt (by omega)
    omega⟩

/-- Mirror reservoir mode `h_{j'}` (positive energy, channel `11 = d_{0'}`) at offset `1` in qubit `j`'s block. -/
def mirMode14 {n L_circ : ℕ} (j : Fin n) : Fin (modes14 n L_circ) :=
  ⟨j.val * qBlockSize14 L_circ + 1, by
    unfold modes14 qBlockSize14
    have hj : j.val + 1 ≤ n := j.isLt
    have h1 : (j.val + 1) * (2 * (L_circ + 1) + 2) ≤ n * (2 * (L_circ + 1) + 2) :=
      Nat.mul_le_mul_right _ hj
    nlinarith⟩

/-- Generational dual-rail qubit mode `q_{j, rail}^{(m)}` at offset `2 + 2*m + rail` in qubit `j`'s block. -/
def qMode14 {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) : Fin (modes14 n L_circ) :=
  ⟨j.val * qBlockSize14 L_circ + 2 + 2 * m.val + if rail then 1 else 0, by
    unfold modes14 qBlockSize14
    have hj : j.val + 1 ≤ n := j.isLt
    have hm : m.val < L_circ + 1 := m.isLt
    have h1 : (j.val + 1) * (2 * (L_circ + 1) + 2) ≤ n * (2 * (L_circ + 1) + 2) :=
      Nat.mul_le_mul_right _ hj
    cases rail <;> simp <;> nlinarith⟩

/-- Main (`w = 0`) clock mode `a_r` (`a_0 = d_in`, `a_{M,0} = d_out`). -/
def mainClkMode14 {n L_circ : ℕ} (r : Fin (totalSteps14 n L_circ + 1)) : Fin (modes14 n L_circ) :=
  ⟨n * qBlockSize14 L_circ + r.val, by unfold modes14; omega⟩

/-- Mirror clock mode `a_{n + L_circ + 1 + k, w + 1}` for `k, w : Fin n`. -/
def mirClkMode14 {n L_circ : ℕ} (k w : Fin n) : Fin (modes14 n L_circ) :=
  ⟨n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + (k.val * n + w.val), by
    unfold modes14
    have hk : k.val + 1 ≤ n := k.isLt
    have hw : w.val < n := w.isLt
    have h1 : k.val * n + w.val < n * n := by nlinarith
    omega⟩

/-- Localized eigenmode for hybridized impurity channel `α : Fin 12` (`d_1..d_10, d_0, d_{0'}`). -/
def locMode14 {n L_circ : ℕ} (α : Fin 12) : Fin (modes14 n L_circ) :=
  ⟨n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n + α.val, by unfold modes14; omega⟩

lemma resMode14_lt {n L_circ : ℕ} (j : Fin n) :
    (resMode14 (L_circ := L_circ) j).val < n * qBlockSize14 L_circ := by
  simp only [resMode14]; exact Nat.mul_lt_mul_of_pos_right j.isLt (by unfold qBlockSize14; omega)

lemma mirMode14_lt {n L_circ : ℕ} (j : Fin n) :
    (mirMode14 (L_circ := L_circ) j).val < n * qBlockSize14 L_circ := by
  simp only [mirMode14]; unfold qBlockSize14
  have hj : j.val + 1 ≤ n := j.isLt
  have h1 : (j.val + 1) * (2 * (L_circ + 1) + 2) ≤ n * (2 * (L_circ + 1) + 2) :=
    Nat.mul_le_mul_right _ hj
  nlinarith

lemma qMode14_lt {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    (qMode14 j m rail).val < n * qBlockSize14 L_circ := by
  simp only [qMode14]; unfold qBlockSize14
  have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
  have h1 : (j.val + 1) * (2 * (L_circ + 1) + 2) ≤ n * (2 * (L_circ + 1) + 2) :=
    Nat.mul_le_mul_right _ hj
  cases rail <;> simp <;> nlinarith

lemma resMode14_inj {n L_circ : ℕ} : Function.Injective (@resMode14 n L_circ) := by
  intro j1 j2 h; apply Fin.ext
  have hv := congrArg Fin.val h; simp only [resMode14] at hv
  exact Nat.eq_of_mul_eq_mul_right (by unfold qBlockSize14; omega) hv

lemma mirMode14_inj {n L_circ : ℕ} : Function.Injective (@mirMode14 n L_circ) := by
  intro j1 j2 h; apply Fin.ext
  have hv := congrArg Fin.val h; simp only [mirMode14] at hv
  have hmul : j1.val * qBlockSize14 L_circ = j2.val * qBlockSize14 L_circ := by omega
  exact Nat.eq_of_mul_eq_mul_right (by unfold qBlockSize14; omega) hmul

/-- Complete disjoint case classification of any mode `p : Fin (modes14 n L_circ)`. -/
lemma mode14_cases {n L_circ : ℕ} (p : Fin (modes14 n L_circ)) :
    (∃ j : Fin n, p = resMode14 j) ∨
    (∃ j : Fin n, p = mirMode14 j) ∨
    (∃ j : Fin n, ∃ m : Fin (L_circ + 1), ∃ rail : Bool, p = qMode14 j m rail) ∨
    (∃ r : Fin (totalSteps14 n L_circ + 1), p = mainClkMode14 r) ∨
    (∃ k w : Fin n, p = mirClkMode14 k w) ∨
    (∃ α : Fin 12, p = locMode14 α) := by
  by_cases h1 : p.val < n * qBlockSize14 L_circ
  · have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
    have hj : p.val / qBlockSize14 L_circ < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
    let j : Fin n := ⟨p.val / qBlockSize14 L_circ, hj⟩
    have hoff_lt : p.val % qBlockSize14 L_circ < qBlockSize14 L_circ := Nat.mod_lt _ hpos
    have hdm : qBlockSize14 L_circ * (p.val / qBlockSize14 L_circ) + p.val % qBlockSize14 L_circ = p.val :=
      Nat.div_add_mod p.val (qBlockSize14 L_circ)
    have hmul_comm : j.val * qBlockSize14 L_circ = qBlockSize14 L_circ * (p.val / qBlockSize14 L_circ) :=
      mul_comm _ _
    by_cases h0 : p.val % qBlockSize14 L_circ = 0
    · left; exact ⟨j, Fin.ext (by simp only [resMode14]; omega)⟩
    · by_cases h1' : p.val % qBlockSize14 L_circ = 1
      · right; left; exact ⟨j, Fin.ext (by simp only [mirMode14]; omega)⟩
      · right; right; left
        have hmval : (p.val % qBlockSize14 L_circ - 2) / 2 < L_circ + 1 := by
          unfold qBlockSize14 at hoff_lt ⊢; omega
        let m : Fin (L_circ + 1) := ⟨(p.val % qBlockSize14 L_circ - 2) / 2, hmval⟩
        let rail : Bool := decide ((p.val % qBlockSize14 L_circ - 2) % 2 = 1)
        have hdm2 : 2 * ((p.val % qBlockSize14 L_circ - 2) / 2) + (p.val % qBlockSize14 L_circ - 2) % 2 =
            p.val % qBlockSize14 L_circ - 2 := Nat.div_add_mod _ 2
        refine ⟨j, m, rail, Fin.ext ?_⟩
        simp only [qMode14, m, rail]
        by_cases hpar : (p.val % qBlockSize14 L_circ - 2) % 2 = 1
        · simp only [hpar, decide_true, ↓reduceIte]; omega
        · have hmod2 : (p.val % qBlockSize14 L_circ - 2) % 2 = 0 := by omega
          simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases h2 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)
    · right; right; right; left
      exact ⟨⟨p.val - n * qBlockSize14 L_circ, by omega⟩, Fin.ext (by simp [mainClkMode14]; omega)⟩
    · by_cases h3 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n
      · right; right; right; right; left
        have hn : 0 < n := by
          by_contra h0; have hn0 : n = 0 := by omega
          subst hn0; simp at h2 h3; omega
        let idx := p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))
        have hidx_lt : idx < n * n := by omega
        let k0 : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul (by omega)⟩
        let w0 : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
        have hdm : n * (idx / n) + idx % n = idx := Nat.div_add_mod idx n
        have hmc : k0.val * n = n * (idx / n) := mul_comm _ _
        refine ⟨k0, w0, Fin.ext ?_⟩
        simp only [mirClkMode14, w0]; omega
      · right; right; right; right; right
        have hp := p.isLt; unfold modes14 at hp
        exact ⟨⟨p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n), by omega⟩,
          Fin.ext (by simp [locMode14]; omega)⟩

lemma qMode14_inj {n L_circ : ℕ} {j1 j2 : Fin n} {m1 m2 : Fin (L_circ + 1)} {r1 r2 : Bool}
    (h : qMode14 j1 m1 r1 = qMode14 j2 m2 r2) : j1 = j2 ∧ m1 = m2 ∧ r1 = r2 := by
  have hv := congrArg Fin.val h; simp only [qMode14] at hv
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  have hoff1 : 2 + 2 * m1.val + (if r1 then 1 else 0) < qBlockSize14 L_circ := by
    unfold qBlockSize14; cases r1 <;> simp <;> omega
  have hoff2 : 2 + 2 * m2.val + (if r2 then 1 else 0) < qBlockSize14 L_circ := by
    unfold qBlockSize14; cases r2 <;> simp <;> omega
  have hdiv1 : (j1.val * qBlockSize14 L_circ + (2 + 2 * m1.val + if r1 then 1 else 0)) / qBlockSize14 L_circ = j1.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff1, add_zero]
  have hdiv2 : (j2.val * qBlockSize14 L_circ + (2 + 2 * m2.val + if r2 then 1 else 0)) / qBlockSize14 L_circ = j2.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff2, add_zero]
  have hj : j1 = j2 := Fin.ext (by
    have hv' : j1.val * qBlockSize14 L_circ + (2 + 2 * m1.val + if r1 then 1 else 0) =
        j2.val * qBlockSize14 L_circ + (2 + 2 * m2.val + if r2 then 1 else 0) := by omega
    rw [← hdiv1, ← hdiv2, hv'])
  subst hj
  have hm : m1 = m2 := Fin.ext (by cases r1 <;> cases r2 <;> simp at hv <;> omega)
  subst hm
  have hr : r1 = r2 := by cases r1 <;> cases r2 <;> simp at hv ⊢
  exact ⟨rfl, rfl, hr⟩

lemma mainClkMode14_inj {n L_circ : ℕ} : Function.Injective (@mainClkMode14 n L_circ) := by
  intro r1 r2 h; apply Fin.ext; have := congrArg Fin.val h; simp only [mainClkMode14] at this; omega

lemma mirClkMode14_inj {n L_circ : ℕ} {k1 k2 w1 w2 : Fin n}
    (h : mirClkMode14 (L_circ := L_circ) k1 w1 = mirClkMode14 k2 w2) : k1 = k2 ∧ w1 = w2 := by
  have hv := congrArg Fin.val h; simp only [mirClkMode14] at hv
  have hsum : k1.val * n + w1.val = k2.val * n + w2.val := by omega
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k1.elim0)
  have hk : k1 = k2 := Fin.ext (by
    have h1 : (k1.val * n + w1.val) / n = k1.val := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w1.isLt, add_zero]
    have h2 : (k2.val * n + w2.val) / n = k2.val := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w2.isLt, add_zero]
    rw [← h1, ← h2, hsum])
  subst hk; exact ⟨rfl, Fin.ext (by omega)⟩

/-- Hamming weight of the first `k` bits of `x : Fin n → Bool`. -/
def hammingPrefix {n : ℕ} (k : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < k ∧ x j = true).card

lemma hammingPrefix_le_k {n : ℕ} (k : ℕ) (x : Fin n → Bool) : hammingPrefix k x ≤ k := by
  unfold hammingPrefix
  have hsub : (Finset.univ.filter fun j : Fin n => j.val < k ∧ x j = true).image Fin.val ⊆
      Finset.range k := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
  calc (Finset.univ.filter fun j : Fin n => j.val < k ∧ x j = true).card
      = ((Finset.univ.filter fun j : Fin n => j.val < k ∧ x j = true).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

lemma hammingPrefix_le_n {n : ℕ} (k : ℕ) (x : Fin n → Bool) : hammingPrefix k x ≤ n := by
  unfold hammingPrefix
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma hammingPrefix_zero {n : ℕ} (x : Fin n → Bool) : hammingPrefix 0 x = 0 := by
  simp [hammingPrefix]

lemma hammingPrefix_succ {n : ℕ} (k : Fin n) (x : Fin n → Bool) :
    hammingPrefix (k.val + 1) x = hammingPrefix k.val x + if x k = true then 1 else 0 := by
  unfold hammingPrefix
  by_cases hxk : x k = true
  · have hset : (Finset.univ.filter fun j : Fin n => j.val < k.val + 1 ∧ x j = true) =
        insert k (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ x j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hj, hxj⟩
        by_cases hjk : j.val = k.val
        · exact Or.inl (Fin.ext hjk)
        · exact Or.inr ⟨by omega, hxj⟩
      · rintro (rfl | ⟨hj, hxj⟩)
        · exact ⟨by omega, hxk⟩
        · exact ⟨by omega, hxj⟩
    have hnot : k ∉ (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ x j = true) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnot, if_pos hxk]
  · have hset : (Finset.univ.filter fun j : Fin n => j.val < k.val + 1 ∧ x j = true) =
        (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ x j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hj, hxj⟩
        refine ⟨?_, hxj⟩
        by_contra hge
        have hjk : j = k := Fin.ext (by omega)
        subst hjk; exact hxk hxj
      · intro ⟨hj, hxj⟩; exact ⟨by omega, hxj⟩
    rw [hset, if_neg hxk, add_zero]

lemma hammingPrefix_n_eq_zero_iff {n : ℕ} (x : Fin n → Bool) :
    hammingPrefix n x = 0 ↔ x = fun _ => false := by
  unfold hammingPrefix
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext j
    have hj := h (Finset.mem_univ j)
    cases hxj : x j
    · rfl
    · exfalso; exact hj ⟨j.isLt, hxj⟩
  · intro h; subst h; intro j _; simp

/-- Mode occupied by qubit `j` at step `r : Fin (totalSteps14 n L_circ + 1)` on computational
    basis string `x : Fin n → Bool`. -/
def regMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n) : Fin (modes14 n L_circ) :=
  if r.val < n then
    if j.val < r.val then qMode14 j 0 false else resMode14 j
  else if h2 : r.val ≤ n + L_circ then
    qMode14 j (C.genOf ⟨r.val - n, by omega⟩ j) (x j)
  else
    if j.val < r.val - (n + L_circ) then
      if x j then mirMode14 j else resMode14 j
    else
      qMode14 j (C.genOf (Fin.last L_circ) j) (x j)

/-- Clock mode occupied at step `r : Fin (totalSteps14 n L_circ + 1)` on string `x : Fin n → Bool`. -/
def clkModeOf14 {n L_circ : ℕ} (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    Fin (modes14 n L_circ) :=
  if h3 : n + L_circ < r.val then
    let k := r.val - (n + L_circ)
    let w := hammingPrefix k x
    if hw : 0 < w then
      mirClkMode14 ⟨k - 1, by have hr := r.isLt; unfold totalSteps14 at hr; omega⟩
                   ⟨w - 1, by have := hammingPrefix_le_n k x; omega⟩
    else mainClkMode14 r
  else mainClkMode14 r

/-- The filled `n`-particle reservoir Fermi sea `|FS⟩ = ∏_{j=0}^{n-1} c̃_{h_j}† |0⟩`:
    only `resMode14 0, ..., resMode14 (n - 1)` are occupied. -/
def fermiSea14 (n L_circ : ℕ) : Fin (modes14 n L_circ) → Bool :=
  fun p =>
    if p.val < n * qBlockSize14 L_circ then
      p.val % qBlockSize14 L_circ == 0
    else false

lemma fermiSea14_resMode14 {n L_circ : ℕ} (j : Fin n) :
    fermiSea14 n L_circ (resMode14 j) = true := by
  unfold fermiSea14
  rw [if_pos (resMode14_lt j)]
  simp [resMode14]

lemma fermiSea14_mirMode14 {n L_circ : ℕ} (j : Fin n) :
    fermiSea14 n L_circ (mirMode14 j) = false := by
  unfold fermiSea14
  rw [if_pos (mirMode14_lt j)]
  simp only [mirMode14]
  have h1 : (j.val * qBlockSize14 L_circ + 1) % qBlockSize14 L_circ = 1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold qBlockSize14; omega)]
  rw [h1]; decide

lemma fermiSea14_qMode14 {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    fermiSea14 n L_circ (qMode14 j m rail) = false := by
  unfold fermiSea14
  rw [if_pos (qMode14_lt j m rail)]
  simp only [qMode14]
  have hoff_lt : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
    unfold qBlockSize14; cases rail <;> simp <;> omega
  have hmod : (j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rail then 1 else 0)) % qBlockSize14 L_circ =
      2 + 2 * m.val + (if rail then 1 else 0) := by
    have : j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rail then 1 else 0) =
        qBlockSize14 L_circ * j.val + (2 + 2 * m.val + (if rail then 1 else 0)) := by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  rw [hmod]
  simp only [beq_eq_false_iff_ne, ne_eq]; omega

lemma fermiSea14_ge_false {n L_circ : ℕ} (p : Fin (modes14 n L_circ))
    (hp : n * qBlockSize14 L_circ ≤ p.val) : fermiSea14 n L_circ p = false := by
  unfold fermiSea14; rw [if_neg (not_lt.mpr hp)]

/-- The `(n + 1)`-fermion encoded trajectory state `|enc14State C r x⟩`:
    qubit `j` occupies `regMode14 C r x j` and the clock occupies `clkModeOf14 r x`. -/
def enc14State {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) : Fin (modes14 n L_circ) → Bool :=
  fun p =>
    if h1 : p.val < n * qBlockSize14 L_circ then
      let jVal := p.val / qBlockSize14 L_circ
      if hj : jVal < n then
        p == regMode14 C r x ⟨jVal, hj⟩
      else false
    else
      p == clkModeOf14 r x

lemma regMode14_div {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n) :
    (regMode14 C r x j).val / qBlockSize14 L_circ = j.val := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  have hres : (resMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [resMode14]; exact Nat.mul_div_cancel j.val hpos
  have hmir : (mirMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [mirMode14]
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by unfold qBlockSize14; omega), add_zero]
  have hq : ∀ m rail, (qMode14 (L_circ := L_circ) j m rail).val / qBlockSize14 L_circ = j.val := by
    intro m rail; simp only [qMode14]
    have hoff : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
      unfold qBlockSize14; cases rail <;> simp <;> omega
    have heq : j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rail then 1 else 0) =
        qBlockSize14 L_circ * j.val + (2 + 2 * m.val + (if rail then 1 else 0)) := by ring
    rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero]
  unfold regMode14; split_ifs <;> simp [hres, hmir, hq]

lemma regMode14_lt {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n) :
    (regMode14 C r x j).val < n * qBlockSize14 L_circ := by
  unfold regMode14; split_ifs
  · exact qMode14_lt j 0 false
  · exact resMode14_lt j
  · exact qMode14_lt j _ _
  · exact mirMode14_lt j
  · exact resMode14_lt j
  · exact qMode14_lt j _ _

lemma clkModeOf14_ge {n L_circ : ℕ} (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    n * qBlockSize14 L_circ ≤ (clkModeOf14 r x).val := by
  unfold clkModeOf14
  by_cases h3 : n + L_circ < r.val
  · rw [dif_pos h3]
    by_cases hw : 0 < hammingPrefix (r.val - (n + L_circ)) x
    · rw [dif_pos hw]; dsimp only [mirClkMode14]; omega
    · rw [dif_neg hw]; dsimp only [mainClkMode14]; omega
  · rw [dif_neg h3]; dsimp only [mainClkMode14]; omega

lemma enc14State_iff_true {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (p : Fin (modes14 n L_circ)) :
    enc14State C r x p = true ↔ p = clkModeOf14 r x ∨ ∃ j : Fin n, p = regMode14 C r x j := by
  unfold enc14State
  by_cases h1 : p.val < n * qBlockSize14 L_circ
  · rw [dif_pos h1]
    have hj : p.val / qBlockSize14 L_circ < n :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
    rw [dif_pos hj, beq_iff_eq]
    constructor
    · intro hp; exact Or.inr ⟨⟨p.val / qBlockSize14 L_circ, hj⟩, hp⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact absurd h1 (not_lt.mpr (clkModeOf14_ge r x))
      · have hdiv := regMode14_div C r x j
        have hjeq : (⟨(regMode14 C r x j).val / qBlockSize14 L_circ, hj⟩ : Fin n) = j := Fin.ext hdiv
        rw [hjeq]
  · rw [dif_neg h1, beq_iff_eq]
    constructor
    · intro hp; exact Or.inl hp
    · rintro (hp | ⟨j, rfl⟩)
      · exact hp
      · exact absurd (regMode14_lt C r x j) h1

lemma enc14State_zero_eq_update_fermiSea {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (x : Fin n → Bool) :
    enc14State C 0 x = Function.update (fermiSea14 n L_circ) (mainClkMode14 0) true := by
  funext p
  by_cases hp : p = mainClkMode14 0
  · subst hp
    rw [Function.update_self]
    exact (enc14State_iff_true C 0 x _).mpr (Or.inl (by simp [clkModeOf14]))
  · rw [Function.update_of_ne hp]
    cases h : enc14State C 0 x p
    · symm; by_contra hf
      have hf' : fermiSea14 n L_circ p = true := by cases h1 : fermiSea14 n L_circ p <;> simp_all
      unfold fermiSea14 at hf'
      split_ifs at hf' with hlt
      · have hmod : p.val % qBlockSize14 L_circ = 0 := eq_of_beq hf'
        have hj : p.val / qBlockSize14 L_circ < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        let j : Fin n := ⟨p.val / qBlockSize14 L_circ, hj⟩
        have hpeq : p = resMode14 j := by
          apply Fin.ext; simp only [resMode14, j]
          have := Nat.div_add_mod p.val (qBlockSize14 L_circ)
          rw [hmod, add_zero, mul_comm] at this; exact this.symm
        have htrue : enc14State C 0 x p = true := by
          rw [hpeq, enc14State_iff_true]; right; refine ⟨j, ?_⟩
          unfold regMode14
          have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
          simp [hn]
        rw [htrue] at h; cases h
    · rw [enc14State_iff_true] at h
      rcases h with hclk | ⟨j, rfl⟩
      · simp [clkModeOf14] at hclk; exact absurd hclk hp
      · unfold regMode14
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
        simp [hn, fermiSea14_resMode14]

lemma enc14State_last_zero_eq_update_fermiSea {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    enc14State C (Fin.last (totalSteps14 n L_circ)) (fun _ => false) =
      Function.update (fermiSea14 n L_circ) (mainClkMode14 (Fin.last (totalSteps14 n L_circ))) true := by
  have hclk_last : clkModeOf14 (Fin.last (totalSteps14 n L_circ)) (fun _ : Fin n => false) =
      mainClkMode14 (Fin.last (totalSteps14 n L_circ)) := by
    unfold clkModeOf14
    by_cases h3 : n + L_circ < (Fin.last (totalSteps14 n L_circ)).val
    · rw [dif_pos h3]
      have h0 : ¬ (0 < hammingPrefix ((Fin.last (totalSteps14 n L_circ)).val - (n + L_circ)) (fun _ : Fin n => false)) := by
        simp [hammingPrefix]
      rw [dif_neg h0]
    · rw [dif_neg h3]
  funext p
  by_cases hp : p = mainClkMode14 (Fin.last (totalSteps14 n L_circ))
  · subst hp
    rw [Function.update_self]
    exact (enc14State_iff_true C _ _ _).mpr (Or.inl hclk_last.symm)
  · rw [Function.update_of_ne hp]
    cases h : enc14State C (Fin.last (totalSteps14 n L_circ)) (fun _ => false) p
    · symm; by_contra hf
      have hf' : fermiSea14 n L_circ p = true := by cases h1 : fermiSea14 n L_circ p <;> simp_all
      unfold fermiSea14 at hf'
      split_ifs at hf' with hlt
      · have hmod : p.val % qBlockSize14 L_circ = 0 := eq_of_beq hf'
        have hj : p.val / qBlockSize14 L_circ < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        let j : Fin n := ⟨p.val / qBlockSize14 L_circ, hj⟩
        have hpeq : p = resMode14 j := by
          apply Fin.ext; simp only [resMode14, j]
          have := Nat.div_add_mod p.val (qBlockSize14 L_circ)
          rw [hmod, add_zero, mul_comm] at this; exact this.symm
        have htrue : enc14State C (Fin.last (totalSteps14 n L_circ)) (fun _ => false) p = true := by
          rw [hpeq, enc14State_iff_true]; right; refine ⟨j, ?_⟩
          unfold regMode14
          have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
          have h1' : ¬ ((Fin.last (totalSteps14 n L_circ)).val < n) := by unfold totalSteps14; simp; omega
          have h2' : ¬ ((Fin.last (totalSteps14 n L_circ)).val ≤ n + L_circ) := by unfold totalSteps14; simp; omega
          have hsub : (Fin.last (totalSteps14 n L_circ)).val - (n + L_circ) = n := by unfold totalSteps14; simp; omega
          rw [if_neg h1', dif_neg h2', hsub, if_pos j.isLt]; simp
        rw [htrue] at h; cases h
    · rw [enc14State_iff_true] at h
      rcases h with hclk | ⟨j, rfl⟩
      · rw [hclk_last] at hclk; exact absurd hclk hp
      · unfold regMode14
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
        have h1' : ¬ ((Fin.last (totalSteps14 n L_circ)).val < n) := by unfold totalSteps14; simp; omega
        have h2' : ¬ ((Fin.last (totalSteps14 n L_circ)).val ≤ n + L_circ) := by unfold totalSteps14; simp; omega
        have hsub : (Fin.last (totalSteps14 n L_circ)).val - (n + L_circ) = n := by unfold totalSteps14; simp; omega
        rw [if_neg h1', dif_neg h2', hsub, if_pos j.isLt]; simp [fermiSea14_resMode14]

/-- 3-stage logical data-state amplitude `dataState14 C r x`:
    - Stage 1 (`r ≤ n`): `|0^n⟩` (`if x = 0^n then 1 else 0`);
    - Stage 2 (`n ≤ r ≤ n + L_circ`): `U_prefix(r - n) |0^n⟩`;
    - Stage 3 (`n + L_circ ≤ r ≤ M`): `U_C |0^n⟩` (constant across un-initialization). -/
noncomputable def dataState14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) : ℂ :=
  if r.val < n then
    if x = fun _ => false then 1 else 0
  else if h2 : r.val ≤ n + L_circ then
    circuitPrefixU C ⟨r.val - n, by omega⟩ x (fun _ => false)
  else
    circuitPrefixU C (Fin.last L_circ) x (fun _ => false)

/-! ## Part 4: Non-Resonant Signed Integer Spectrum (Negative Reservoir `h_j`, Positive Everything Else) -/

/-- Shifted greedy non-resonant integer assignment: given lower bounds `lo : Fin V → ℤ` and
    a finite set `F` of nonzero linear forms, there exists `v : Fin V → ℤ` with
    `lo i ≤ v i ≤ lo i + F.card` for all `i` such that `∑ i, c i * v i ≠ 0` for all `c ∈ F`. -/
theorem exists_nonresonant_int_assignment_in_box :
    ∀ (V : ℕ) (lo : Fin V → ℤ) (F : Finset (Fin V → ℤ)),
      (∀ c ∈ F, ∃ i : Fin V, c i ≠ 0) →
      ∃ v : Fin V → ℤ,
        (∀ i : Fin V, lo i ≤ v i ∧ v i ≤ lo i + (F.card : ℤ)) ∧
        (∀ c ∈ F, ∑ i : Fin V, c i * v i ≠ 0)
  | 0, _, F, hF => by
    refine ⟨Fin.elim0, fun i => i.elim0, fun c hc => ?_⟩
    obtain ⟨i, _⟩ := hF c hc; exact i.elim0
  | V + 1, lo, F, hF => by
    classical
    let F0 := F.filter (fun c => c (Fin.last V) = 0)
    let F1 := F.filter (fun c => c (Fin.last V) ≠ 0)
    let F0' : Finset (Fin V → ℤ) := F0.image Fin.init
    have hF0' : ∀ c' ∈ F0', ∃ i : Fin V, c' i ≠ 0 := by
      intro c' hc'
      obtain ⟨c, hc0, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hcF, hclast⟩ := Finset.mem_filter.mp hc0
      obtain ⟨j, hj⟩ := hF c hcF
      refine Fin.lastCases ?_ (fun i hi => ⟨i, hi⟩) j hj
      intro hlast; exact absurd hclast hlast
    obtain ⟨v_init, hv_bnd, hv_nz⟩ := exists_nonresonant_int_assignment_in_box V (Fin.init lo) F0' hF0'
    have hF0'_le : F0'.card ≤ F.card := le_trans Finset.card_image_le (Finset.card_filter_le F _)
    let U : Finset ℤ := Finset.Icc (lo (Fin.last V)) (lo (Fin.last V) + (F.card : ℤ))
    let bad : (Fin (V + 1) → ℤ) → Finset ℤ := fun c =>
      U.filter (fun x => (∑ i : Fin V, c i.castSucc * v_init i) + c (Fin.last V) * x = 0)
    have hbad_le_one : ∀ c ∈ F1, (bad c).card ≤ 1 := by
      intro c hc1
      have hclast : c (Fin.last V) ≠ 0 := (Finset.mem_filter.mp hc1).2
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hmul : c (Fin.last V) * (x₁ - x₂) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hzero | hdiff
      · exact absurd hzero hclast
      · linarith
    have hU_card : U.card = F.card + 1 := by
      dsimp only [U]
      rw [Int.card_Icc]
      have : lo (Fin.last V) + (F.card : ℤ) + 1 - lo (Fin.last V) = ((F.card + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this]; exact Int.toNat_natCast (F.card + 1)
    have hbad_lt : (F1.biUnion bad).card < U.card := by
      have h1 : (F1.biUnion bad).card ≤ ∑ c ∈ F1, (bad c).card := Finset.card_biUnion_le
      have h2 : ∑ c ∈ F1, (bad c).card ≤ ∑ _c ∈ F1, 1 := Finset.sum_le_sum hbad_le_one
      have h3 : F1.card ≤ F.card := Finset.card_filter_le F _
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      omega
    have hne : (U \ F1.biUnion bad).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_sdiff_add_card_inter U (F1.biUnion bad)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := F1.biUnion bad))
      omega
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxU, hxnot⟩ := Finset.mem_sdiff.mp hx
    let v : Fin (V + 1) → ℤ := Fin.snoc v_init x
    refine ⟨v, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [v, Fin.snoc_last]; exact Finset.mem_Icc.mp hxU
      · simp only [v, Fin.snoc_castSucc]
        obtain ⟨h1, h2⟩ := hv_bnd j
        simp only [Fin.init_def] at h1 h2
        have hle : (F0'.card : ℤ) ≤ (F.card : ℤ) := Nat.cast_le.mpr hF0'_le
        exact ⟨h1, by linarith⟩
    · intro c hcF
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hclast : c (Fin.last V) = 0
      · rw [hclast, zero_mul, add_zero]
        have hc0 : c ∈ F0 := Finset.mem_filter.mpr ⟨hcF, hclast⟩
        have hc0' : Fin.init c ∈ F0' := Finset.mem_image_of_mem Fin.init hc0
        exact hv_nz (Fin.init c) hc0'
      · intro hzero
        apply hxnot
        rw [Finset.mem_biUnion]
        refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hclast⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hxU, hzero⟩

/-- Number of independent frequency variables in the 14-mode model:
    `n` reservoir (`hVar`) + `n * (L_circ + 1)` qubit generations (`qVar14`)
    + `12` localized modes (`locVar14`) + `1` mirror shift (`shiftVar14`). -/
def numIndep14 (n L_circ : ℕ) : ℕ := n + n * (L_circ + 1) + 12 + 1

def hVar14 {n L_circ : ℕ} (j : Fin n) : Fin (numIndep14 n L_circ) :=
  ⟨j.val, by unfold numIndep14; omega⟩

def qVar14 {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) : Fin (numIndep14 n L_circ) :=
  ⟨n + j.val * (L_circ + 1) + m.val, by
    unfold numIndep14
    have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
    have h1 : j.val * (L_circ + 1) + m.val < n * (L_circ + 1) := by nlinarith
    omega⟩

def locVar14 {n L_circ : ℕ} (α : Fin 12) : Fin (numIndep14 n L_circ) :=
  ⟨n + n * (L_circ + 1) + α.val, by unfold numIndep14; omega⟩

def shiftVar14 (n L_circ : ℕ) : Fin (numIndep14 n L_circ) :=
  ⟨n + n * (L_circ + 1) + 12, by unfold numIndep14; omega⟩

lemma hVar14_inj {n L_circ : ℕ} : Function.Injective (@hVar14 n L_circ) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp only [hVar14] at this; omega

lemma qVar14_inj {n L_circ : ℕ} :
    Function.Injective (fun p : Fin n × Fin (L_circ + 1) => qVar14 p.1 p.2) := by
  rintro ⟨j1, m1⟩ ⟨j2, m2⟩ h
  have hv := congrArg Fin.val h; simp only [qVar14] at hv
  have hsum : j1.val * (L_circ + 1) + m1.val = j2.val * (L_circ + 1) + m2.val := by omega
  have hj : j1 = j2 := Fin.ext (by
    have h1 : (j1.val * (L_circ + 1) + m1.val) / (L_circ + 1) = j1.val := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m1.isLt, add_zero]
    have h2 : (j2.val * (L_circ + 1) + m2.val) / (L_circ + 1) = j2.val := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos L_circ), Nat.div_eq_of_lt m2.isLt, add_zero]
    rw [← h1, ← h2, hsum])
  subst hj; exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hsum))

lemma locVar14_inj {n L_circ : ℕ} : Function.Injective (@locVar14 n L_circ) := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; simp only [locVar14] at this; omega

lemma hVar14_ne_qVar14 {n L_circ : ℕ} (j1 j2 : Fin n) (m : Fin (L_circ + 1)) :
    hVar14 j1 ≠ qVar14 j2 m := by
  intro h; have := congrArg Fin.val h; simp only [hVar14, qVar14] at this; omega

lemma hVar14_ne_locVar14 {n L_circ : ℕ} (j : Fin n) (α : Fin 12) :
    hVar14 (L_circ := L_circ) j ≠ locVar14 α := by
  intro h; have := congrArg Fin.val h; simp only [hVar14, locVar14] at this; omega

lemma hVar14_ne_shiftVar14 {n L_circ : ℕ} (j : Fin n) :
    hVar14 (L_circ := L_circ) j ≠ shiftVar14 n L_circ := by
  intro h; have := congrArg Fin.val h; simp only [hVar14, shiftVar14] at this; omega

lemma qVar14_ne_locVar14 {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) (α : Fin 12) :
    qVar14 j m ≠ locVar14 α := by
  intro h; have := congrArg Fin.val h; simp only [qVar14, locVar14] at this
  have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
  have h1 : j.val * (L_circ + 1) + m.val < n * (L_circ + 1) := by nlinarith
  omega

lemma qVar14_ne_shiftVar14 {n L_circ : ℕ} (j : Fin n) (m : Fin (L_circ + 1)) :
    qVar14 j m ≠ shiftVar14 n L_circ := by
  intro h; have := congrArg Fin.val h; simp only [qVar14, shiftVar14] at this
  have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
  have h1 : j.val * (L_circ + 1) + m.val < n * (L_circ + 1) := by nlinarith
  omega

lemma locVar14_ne_shiftVar14 {n L_circ : ℕ} (α : Fin 12) :
    locVar14 (n := n) (L_circ := L_circ) α ≠ shiftVar14 n L_circ := by
  intro h; have := congrArg Fin.val h; simp only [locVar14, shiftVar14] at this; omega

/-- Base independent variable associated with qubit `j` at step `r` along the `w = 0` trajectory. -/
def regVar14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (j : Fin n) : Fin (numIndep14 n L_circ) :=
  if r.val < n then
    if j.val < r.val then qVar14 j 0 else hVar14 j
  else if h2 : r.val ≤ n + L_circ then
    qVar14 j (C.genOf ⟨r.val - n, by omega⟩ j)
  else
    if j.val < r.val - (n + L_circ) then hVar14 j
    else qVar14 j (C.genOf (Fin.last L_circ) j)

/-- Formal integer linear form of clock mode `(r, w)`. -/
def clkLinForm14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (w : ℕ) : Fin (numIndep14 n L_circ) → ℤ :=
  fun i => -(∑ j : Fin n, unitVec (regVar14 C r j) i) - (w : ℤ) * unitVec (shiftVar14 n L_circ) i

/-- Formal integer linear form of every single-particle mode `p : Fin (modes14 n L_circ)`. -/
def modeLinForm14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modes14 n L_circ)) : Fin (numIndep14 n L_circ) → ℤ :=
  if h1 : p.val < n * qBlockSize14 L_circ then
    let jVal := p.val / qBlockSize14 L_circ
    let off := p.val % qBlockSize14 L_circ
    if hj : jVal < n then
      let j : Fin n := ⟨jVal, hj⟩
      if off = 0 then unitVec (hVar14 j)
      else if off = 1 then fun i => unitVec (hVar14 j) i + unitVec (shiftVar14 n L_circ) i
      else
        let mVal := (off - 2) / 2
        if hm : mVal < L_circ + 1 then unitVec (qVar14 j ⟨mVal, hm⟩) else 0
    else 0
  else if h2 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) then
    clkLinForm14 C ⟨p.val - n * qBlockSize14 L_circ, by omega⟩ 0
  else if h3 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n then
    let idx := p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))
    if hn : 0 < n then
      let kVal := idx / n
      let wVal := idx % n
      if hk : kVal < n then
        clkLinForm14 C ⟨n + L_circ + 1 + kVal, by unfold totalSteps14; omega⟩ (wVal + 1)
      else 0
    else 0
  else
    unitVec (locVar14 ⟨p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n), by
      have hp := p.isLt; unfold modes14 at hp; omega⟩)

lemma modeLinForm14_resMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    modeLinForm14 C (resMode14 j) = unitVec (hVar14 j) := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  unfold modeLinForm14; rw [dif_pos (resMode14_lt j)]
  have hdiv : (resMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [resMode14]; exact Nat.mul_div_cancel j.val hpos
  have hmod : (resMode14 (L_circ := L_circ) j).val % qBlockSize14 L_circ = 0 := by
    simp only [resMode14]; exact Nat.mul_mod_left j.val _
  have hj : (resMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  rw [dif_pos hj, if_pos hmod]
  congr 2; exact Fin.ext hdiv

lemma modeLinForm14_mirMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    modeLinForm14 C (mirMode14 j) = fun i => unitVec (hVar14 j) i + unitVec (shiftVar14 n L_circ) i := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  unfold modeLinForm14; rw [dif_pos (mirMode14_lt j)]
  have hdiv : (mirMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [mirMode14]
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by unfold qBlockSize14; omega), add_zero]
  have hmod : (mirMode14 (L_circ := L_circ) j).val % qBlockSize14 L_circ = 1 := by
    simp only [mirMode14]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold qBlockSize14; omega)]
  have hj : (mirMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  rw [dif_pos hj, if_neg (by omega), if_pos hmod]
  funext i; congr 3; exact Fin.ext hdiv

lemma modeLinForm14_qMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    modeLinForm14 C (qMode14 j m rail) = unitVec (qVar14 j m) := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  have hoff : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
    unfold qBlockSize14; cases rail <;> simp <;> omega
  unfold modeLinForm14; rw [dif_pos (qMode14_lt j m rail)]
  have heq : (qMode14 j m rail).val =
      qBlockSize14 L_circ * j.val + (2 + 2 * m.val + if rail then 1 else 0) := by
    simp only [qMode14]; ring
  have hdiv : (qMode14 j m rail).val / qBlockSize14 L_circ = j.val := by
    rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero]
  have hmod : (qMode14 j m rail).val % qBlockSize14 L_circ = 2 + 2 * m.val + if rail then 1 else 0 := by
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have hj : (qMode14 j m rail).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  have hmval : ((qMode14 j m rail).val % qBlockSize14 L_circ - 2) / 2 = m.val := by
    rw [hmod]; cases rail <;> simp <;> omega
  have hm : ((qMode14 j m rail).val % qBlockSize14 L_circ - 2) / 2 < L_circ + 1 := by
    rw [hmval]; exact m.isLt
  rw [dif_pos hj, if_neg (by rw [hmod]; omega), if_neg (by rw [hmod]; omega), dif_pos hm]
  congr 1; congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmval

lemma modeLinForm14_mainClkMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) :
    modeLinForm14 C (mainClkMode14 r) = clkLinForm14 C r 0 := by
  unfold modeLinForm14
  have h1 : ¬ (mainClkMode14 (n := n) (L_circ := L_circ) r).val < n * qBlockSize14 L_circ := by
    simp [mainClkMode14]
  have h2 : (mainClkMode14 (n := n) (L_circ := L_circ) r).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mainClkMode14]; have := r.isLt; omega
  rw [dif_neg h1, dif_pos h2]
  congr 1; apply Fin.ext; simp [mainClkMode14]

lemma modeLinForm14_mirClkMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k w : Fin n) :
    modeLinForm14 C (mirClkMode14 k w) =
      clkLinForm14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩ (w.val + 1) := by
  unfold modeLinForm14
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k.elim0)
  have h1 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val < n * qBlockSize14 L_circ := by
    simp only [mirClkMode14]; omega
  have h2 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mirClkMode14]; omega
  have h3 : (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [mirClkMode14]
    have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
    have : k.val * n + w.val < n * n := by nlinarith
    omega
  rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_pos hn]
  have hidx : (mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)) = k.val * n + w.val := by
    simp [mirClkMode14]
  have hdiv : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n = k.val := by
    rw [hidx, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, add_zero]
  have hmod : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) % n = w.val := by
    rw [hidx, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
  have hk_lt : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n < n := by
    rw [hdiv]; exact k.isLt
  rw [dif_pos hk_lt]
  congr 1
  · exact Fin.ext (by simp [hdiv])
  · rw [hmod]

lemma modeLinForm14_locMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 12) :
    modeLinForm14 C (locMode14 α) = unitVec (locVar14 α) := by
  unfold modeLinForm14
  have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by
    simp only [locMode14]; omega
  have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [locMode14]; omega
  have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [locMode14]; omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3]
  congr 2; apply Fin.ext; simp [locMode14]

/-- Indicator of whether mode `p` belongs to a clock channel (`4, 5, 12, 13`, including
    `locMode14 4` and `locMode14 5`). Adding a constant shift `E_tot` to every clock-channel mode
    leaves all clock differences `k p1 - k q1` invariant while making every clock mode positive. -/
def isClkChannelMode14 {n L_circ : ℕ} (p : Fin (modes14 n L_circ)) : Bool :=
  (n * qBlockSize14 L_circ ≤ p.val &&
    p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n) ||
  p == locMode14 4 || p == locMode14 5

/-- **Polynomial Non-Resonant Signed Integer Energy Assignment for the 14-Mode Model**:
    Produces signed integers `k : Fin (modes14 n L_circ) → ℤ` and a constant trajectory energy
    `E_tot : ℤ` such that:
    1. Every reservoir mode `resMode14 j` has negative energy `k (resMode14 j) ≤ -1`.
    2. Every other mode `p` (mirror reservoir `h_{j'}`, all generational qubit modes, all main
       and mirror clock modes, and all 12 localized modes) has positive energy `1 ≤ k p`.
    3. Explicit polynomial bound `|k p| ≤ (3 * n + 4) * (modes14^4 + modes14^6 + 2)`.
    4. Every encoded 3-stage trajectory state `enc14State C r x` has total energy `E_tot`.
    5. For any clock-channel pair `(p1, q1)` and non-clock-channel pairs `(p2, q2)`, `(p3, q3)`,
       the 2-body or 3-body energy difference vanishes over `ℤ` iff the formal linear form
       difference vanishes identically on all `numIndep14 n L_circ` independent variables! -/
theorem exists_nonresonant_14mode_int_energies {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    let N := modes14 n L_circ
    ∃ (k : Fin N → ℤ) (E_tot : ℤ),
      (∀ j : Fin n, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin n, p ≠ resMode14 j) → 1 ≤ k p) ∧
      (∀ p : Fin N, |k p| ≤ ((4 * n + 4 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ)) ∧
      (∀ r x, (∑ p : Fin N, if enc14State C r x p then k p else 0) = E_tot) ∧
      (∀ p1 q1 p2 q2 : Fin N,
        isClkChannelMode14 p1 = true → isClkChannelMode14 q1 = true →
        isClkChannelMode14 p2 = false → isClkChannelMode14 q2 = false →
        ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
         ∀ i, (modeLinForm14 C p1 i - modeLinForm14 C q1 i) +
              (modeLinForm14 C p2 i - modeLinForm14 C q2 i) = 0)) ∧
      (∀ p1 q1 p2 q2 p3 q3 : Fin N,
        isClkChannelMode14 p1 = true → isClkChannelMode14 q1 = true →
        isClkChannelMode14 p2 = false → isClkChannelMode14 q2 = false →
        isClkChannelMode14 p3 = false → isClkChannelMode14 q3 = false →
        ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
         ∀ i, (modeLinForm14 C p1 i - modeLinForm14 C q1 i) +
              ((modeLinForm14 C p2 i - modeLinForm14 C q2 i) +
               (modeLinForm14 C p3 i - modeLinForm14 C q3 i)) = 0)) := by
  intro N
  let D2 : Finset (Fin (numIndep14 n L_circ) → ℤ) :=
    (Finset.univ.product (Finset.univ.product (Finset.univ.product Finset.univ))).image
      (fun t : Fin N × Fin N × Fin N × Fin N =>
        fun i => (modeLinForm14 C t.1 i - modeLinForm14 C t.2.1 i) +
                 (modeLinForm14 C t.2.2.1 i - modeLinForm14 C t.2.2.2 i))
  let D3 : Finset (Fin (numIndep14 n L_circ) → ℤ) :=
    (Finset.univ.product (Finset.univ.product (Finset.univ.product
      (Finset.univ.product (Finset.univ.product Finset.univ))))).image
      (fun t : Fin N × Fin N × Fin N × Fin N × Fin N × Fin N =>
        fun i => (modeLinForm14 C t.1 i - modeLinForm14 C t.2.1 i) +
                 ((modeLinForm14 C t.2.2.1 i - modeLinForm14 C t.2.2.2.1 i) +
                  (modeLinForm14 C t.2.2.2.2.1 i - modeLinForm14 C t.2.2.2.2.2 i)))
  let F : Finset (Fin (numIndep14 n L_circ) → ℤ) := (D2 ∪ D3).filter (fun c => c ≠ 0)
  have hF : ∀ c ∈ F, ∃ i : Fin (numIndep14 n L_circ), c i ≠ 0 := by
    intro c hc; by_contra h; push_neg at h; exact (Finset.mem_filter.mp hc).2 (funext h)
  have hF_le : F.card ≤ N ^ 4 + N ^ 6 := by
    calc F.card ≤ (D2 ∪ D3).card := Finset.card_filter_le _ _
      _ ≤ D2.card + D3.card := Finset.card_union_le _ _
      _ ≤ N ^ 4 + N ^ 6 := by
        have hD2 : D2.card ≤ N ^ 4 := by
          calc D2.card ≤ (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ : Finset (Fin N))))).card :=
                Finset.card_image_le
            _ = N ^ 4 := by simp [pow_succ, mul_assoc]
        have hD3 : D3.card ≤ N ^ 6 := by
          calc D3.card ≤ (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ.product (Finset.univ : Finset (Fin N))))))).card :=
                Finset.card_image_le
            _ = N ^ 6 := by simp [pow_succ, mul_assoc]
        omega
  set B : ℤ := (F.card : ℤ) + 1 with hB_def
  have hB_pos : 1 ≤ B := by rw [hB_def]; omega
  let lo : Fin (numIndep14 n L_circ) → ℤ := fun i =>
    if i.val < n then -(B + 1)
    else if i.val < n + n * (L_circ + 1) + 12 then 1
    else B + 2
  obtain ⟨v, hv_bnd, hv_nonres⟩ := exists_nonresonant_int_assignment_in_box (numIndep14 n L_circ) lo F hF
  have hv_h : ∀ j : Fin n, -(B + 1) ≤ v (hVar14 j) ∧ v (hVar14 j) ≤ -2 := by
    intro j; have h := hv_bnd (hVar14 j); dsimp only [lo] at h
    have hlt : (hVar14 (L_circ := L_circ) j).val < n := j.isLt
    rw [if_pos hlt] at h; exact ⟨h.1, by linarith [h.2, hB_def]⟩
  have hv_q : ∀ j m, 1 ≤ v (qVar14 j m) ∧ v (qVar14 j m) ≤ B := by
    intro j m; have h := hv_bnd (qVar14 j m); dsimp only [lo] at h
    have hj : j.val + 1 ≤ n := j.isLt; have hm := m.isLt
    have hlt : j.val * (L_circ + 1) + m.val < n * (L_circ + 1) := by nlinarith
    have hge : ¬ (qVar14 j m).val < n := by simp only [qVar14]; omega
    have hlt2 : (qVar14 j m).val < n + n * (L_circ + 1) + 12 := by simp only [qVar14]; omega
    rw [if_neg hge, if_pos hlt2] at h
    exact ⟨h.1, by linarith [h.2, hB_def]⟩
  have hv_loc : ∀ α : Fin 12, 1 ≤ v (locVar14 (n := n) (L_circ := L_circ) α) ∧
      v (locVar14 (n := n) (L_circ := L_circ) α) ≤ B := by
    intro α; have h := hv_bnd (locVar14 α); dsimp only [lo] at h
    have hge : ¬ (locVar14 (n := n) (L_circ := L_circ) α).val < n := by simp only [locVar14]; omega
    have hlt2 : (locVar14 (n := n) (L_circ := L_circ) α).val < n + n * (L_circ + 1) + 12 := by
      simp only [locVar14]; omega
    rw [if_neg hge, if_pos hlt2] at h
    exact ⟨h.1, by linarith [h.2, hB_def]⟩
  have hv_shift : B + 2 ≤ v (shiftVar14 n L_circ) ∧ v (shiftVar14 n L_circ) ≤ 2 * B + 1 := by
    have h := hv_bnd (shiftVar14 n L_circ); dsimp only [lo] at h
    have hge1 : ¬ (shiftVar14 n L_circ).val < n := by simp only [shiftVar14]; omega
    have hge2 : ¬ (shiftVar14 n L_circ).val < n + n * (L_circ + 1) + 12 := by simp only [shiftVar14]; omega
    rw [if_neg hge1, if_neg hge2] at h
    exact ⟨h.1, by linarith [h.2, hB_def]⟩
  let rawE : Fin N → ℤ := fun p => ∑ i : Fin (numIndep14 n L_circ), modeLinForm14 C p i * v i
  have hraw_unit : ∀ u : Fin (numIndep14 n L_circ),
      ∑ i : Fin (numIndep14 n L_circ), unitVec u i * v i = v u := by
    intro u; rw [Finset.sum_eq_single u]
    · simp [unitVec]
    · intro i _ hi; simp [unitVec, hi]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hraw_res : ∀ j : Fin n, rawE (resMode14 j) = v (hVar14 j) := fun j => by
    dsimp only [rawE]; rw [modeLinForm14_resMode14, hraw_unit]
  have hraw_mir : ∀ j : Fin n, rawE (mirMode14 j) = v (hVar14 j) + v (shiftVar14 n L_circ) := fun j => by
    dsimp only [rawE]; rw [modeLinForm14_mirMode14]
    simp_rw [add_mul, Finset.sum_add_distrib, hraw_unit]
  have hraw_q : ∀ j m rail, rawE (qMode14 j m rail) = v (qVar14 j m) := fun j m rail => by
    dsimp only [rawE]; rw [modeLinForm14_qMode14, hraw_unit]
  have hraw_loc : ∀ α : Fin 12, rawE (locMode14 α) = v (locVar14 α) := fun α => by
    dsimp only [rawE]; rw [modeLinForm14_locMode14, hraw_unit]
  have hraw_clkForm : ∀ (r : Fin (totalSteps14 n L_circ + 1)) (w : ℕ),
      ∑ i : Fin (numIndep14 n L_circ), clkLinForm14 C r w i * v i =
        -(∑ j : Fin n, v (regVar14 C r j)) - (w : ℤ) * v (shiftVar14 n L_circ) := by
    intro r w; unfold clkLinForm14
    simp_rw [sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul, mul_assoc, ← Finset.mul_sum, hraw_unit]
    rw [Finset.sum_comm]
    simp_rw [hraw_unit]
  have hraw_mainClk : ∀ r, rawE (mainClkMode14 r) = -(∑ j : Fin n, v (regVar14 C r j)) := fun r => by
    dsimp only [rawE]; rw [modeLinForm14_mainClkMode14, hraw_clkForm]; simp
  have hraw_mirClk : ∀ k w : Fin n,
      rawE (mirClkMode14 k w) =
        -(∑ j : Fin n, v (regVar14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩ j)) -
        ((w.val + 1 : ℕ) : ℤ) * v (shiftVar14 n L_circ) := fun k w => by
    dsimp only [rawE]; rw [modeLinForm14_mirClkMode14, hraw_clkForm]
  have hv_reg_bnd : ∀ (r : Fin (totalSteps14 n L_circ + 1)) (j : Fin n),
      -(B + 1) ≤ v (regVar14 C r j) ∧ v (regVar14 C r j) ≤ B := by
    intro r j; unfold regVar14; split_ifs with h1 h2 h3
    · exact ⟨by linarith [(hv_q j 0).1], (hv_q j 0).2⟩
    · exact ⟨(hv_h j).1, by linarith [(hv_h j).2]⟩
    · have hq := hv_q j (C.genOf ⟨r.val - n, by omega⟩ j); exact ⟨by linarith [hq.1], hq.2⟩
    · exact ⟨(hv_h j).1, by linarith [(hv_h j).2]⟩
    · have hq := hv_q j (C.genOf (Fin.last L_circ) j); exact ⟨by linarith [hq.1], hq.2⟩
  set E_tot : ℤ := (n : ℤ) * (3 * B + 1) + 1
  let k : Fin N → ℤ := fun p => rawE p + if isClkChannelMode14 p then E_tot else 0
  have hclk_main : ∀ r, isClkChannelMode14 (mainClkMode14 (n := n) (L_circ := L_circ) r) = true := by
    intro r; unfold isClkChannelMode14
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; dsimp only [mainClkMode14]; exact ⟨by omega, by have := r.isLt; omega⟩
  have hclk_mir : ∀ k0 w0 : Fin n, isClkChannelMode14 (mirClkMode14 (L_circ := L_circ) k0 w0) = true := by
    intro k0 w0; unfold isClkChannelMode14
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; dsimp only [mirClkMode14]
    have hk : k0.val + 1 ≤ n := k0.isLt; have hw := w0.isLt
    have : k0.val * n + w0.val < n * n := by nlinarith
    exact ⟨by omega, by omega⟩
  have hclk_q_false : ∀ p : Fin N, p.val < n * qBlockSize14 L_circ → isClkChannelMode14 p = false := by
    intro p hp; unfold isClkChannelMode14
    have hne4 : p ≠ locMode14 4 := fun h => by subst h; simp [locMode14] at hp; omega
    have hne5 : p ≠ locMode14 5 := fun h => by subst h; simp [locMode14] at hp; omega
    simp [not_le.mpr hp, hne4, hne5]
  have hnonres_ge1 : ∀ p : Fin N, (∀ j : Fin n, p ≠ resMode14 j) → 1 ≤ k p := by
    intro p hnotres
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · exact absurd rfl (hnotres j)
    · dsimp only [k]; rw [hclk_q_false _ (mirMode14_lt j), if_neg (by decide), add_zero, hraw_mir]
      linarith [(hv_h j).1, hv_shift.1]
    · dsimp only [k]; rw [hclk_q_false _ (qMode14_lt j m rail), if_neg (by decide), add_zero, hraw_q]
      exact (hv_q j m).1
    · dsimp only [k]; rw [hclk_main r, if_pos rfl, hraw_mainClk]
      have hsum_le : ∑ j : Fin n, v (regVar14 C r j) ≤ (n : ℤ) * B := by
        calc _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => (hv_reg_bnd r j).2
          _ = (n : ℤ) * B := by simp
      have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
      dsimp only [E_tot]; nlinarith
    · dsimp only [k]; rw [hclk_mir k0 w0, if_pos rfl, hraw_mirClk]
      have hsum_le : ∑ j : Fin n, v (regVar14 C ⟨n + L_circ + 1 + k0.val, by unfold totalSteps14; omega⟩ j) ≤
          (n : ℤ) * B := by
        calc _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => (hv_reg_bnd _ j).2
          _ = (n : ℤ) * B := by simp
      have hw_le : ((w0.val + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast w0.isLt
      have hshift_mul : ((w0.val + 1 : ℕ) : ℤ) * v (shiftVar14 n L_circ) ≤ (n : ℤ) * (2 * B + 1) := by
        have hv0 : 0 ≤ v (shiftVar14 n L_circ) := by linarith [hv_shift.1]
        have hw0 : (0 : ℤ) ≤ ((w0.val + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
        nlinarith [hv_shift.2]
      dsimp only [E_tot]; linarith
    · dsimp only [k]; rw [hraw_loc]
      have hEtot_nn : 0 ≤ E_tot := by
        have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
        dsimp only [E_tot]; nlinarith
      split_ifs <;> linarith [(hv_loc α).1]
  refine ⟨k, E_tot, ?_, hnonres_ge1, ?_, ?_, ?_, ?_⟩
  · -- 1. k (resMode14 j) ≤ -1
    intro j
    have hcf : isClkChannelMode14 (resMode14 (L_circ := L_circ) j) = false :=
      hclk_q_false _ (resMode14_lt j)
    dsimp only [k]; rw [hcf, if_neg (by decide), add_zero, hraw_res]
    linarith [(hv_h j).2]
  · -- 3. Explicit polynomial bound on |k p|
    intro p
    have hB_le : B ≤ ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ) := by
      dsimp only [B]; exact_mod_cast (by omega : F.card + 1 ≤ N ^ 4 + N ^ 6 + 2)
    have hM_ge2 : (2 : ℤ) ≤ ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : 2 ≤ N ^ 4 + N ^ 6 + 2)
    have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    have hEtot_bnd : 0 ≤ E_tot ∧ E_tot ≤ ((3 * n + 2 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ) := by
      dsimp only [E_tot]; constructor
      · nlinarith
      · push_cast; nlinarith
    rw [abs_le]
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · dsimp only [k]; rw [hclk_q_false _ (resMode14_lt j), if_neg (by decide), add_zero, hraw_res]
      push_cast; constructor <;> nlinarith [(hv_h j).1, (hv_h j).2]
    · have hge1 : 1 ≤ k (mirMode14 j) := hnonres_ge1 _ (fun j' h => by
        have := congrArg Fin.val h; simp only [mirMode14, resMode14] at this
        have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
        have hmod := congrArg (· % qBlockSize14 L_circ) this
        rw [mul_comm j.val, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold qBlockSize14; omega),
            Nat.mul_mod_left] at hmod; omega)
      dsimp only [k] at hge1 ⊢; rw [hclk_q_false _ (mirMode14_lt j), if_neg (by decide), add_zero, hraw_mir] at hge1 ⊢
      push_cast; constructor <;> nlinarith [(hv_h j).2, hv_shift.2]
    · have hge1 : 1 ≤ k (qMode14 j m rail) := hnonres_ge1 _ (fun j' h => by
        have := congrArg Fin.val h; simp only [qMode14, resMode14] at this
        have hoff : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
          unfold qBlockSize14; cases rail <;> simp <;> omega
        have hmod := congrArg (· % qBlockSize14 L_circ) this
        have heq : j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rail then 1 else 0) =
            qBlockSize14 L_circ * j.val + (2 + 2 * m.val + (if rail then 1 else 0)) := by ring
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff, Nat.mul_mod_left] at hmod; omega)
      dsimp only [k] at hge1 ⊢; rw [hclk_q_false _ (qMode14_lt j m rail), if_neg (by decide), add_zero, hraw_q] at hge1 ⊢
      push_cast; constructor <;> nlinarith [(hv_q j m).2]
    · have hge1 : 1 ≤ k (mainClkMode14 r) := hnonres_ge1 _ (fun j' h => by
        have h1 := resMode14_lt (L_circ := L_circ) j'; rw [← h] at h1; simp [mainClkMode14] at h1)
      dsimp only [k] at hge1 ⊢; rw [hclk_main r, if_pos rfl, hraw_mainClk] at hge1 ⊢
      have hsum_ge : -((n : ℤ) * (B + 1)) ≤ ∑ j : Fin n, v (regVar14 C r j) := by
        calc -((n : ℤ) * (B + 1)) = ∑ _j : Fin n, -(B + 1) := by simp; ring
          _ ≤ ∑ j : Fin n, v (regVar14 C r j) := Finset.sum_le_sum fun j _ => (hv_reg_bnd r j).1
      dsimp only [E_tot] at hge1 ⊢; push_cast; constructor <;> nlinarith
    · have hge1 : 1 ≤ k (mirClkMode14 k0 w0) := hnonres_ge1 _ (fun j' h => by
        have h1 := resMode14_lt (L_circ := L_circ) j'; rw [← h] at h1; simp [mirClkMode14] at h1; omega)
      dsimp only [k] at hge1 ⊢; rw [hclk_mir k0 w0, if_pos rfl, hraw_mirClk] at hge1 ⊢
      have hsum_ge : -((n : ℤ) * (B + 1)) ≤
          ∑ j : Fin n, v (regVar14 C ⟨n + L_circ + 1 + k0.val, by unfold totalSteps14; omega⟩ j) := by
        calc -((n : ℤ) * (B + 1)) = ∑ _j : Fin n, -(B + 1) := by simp; ring
          _ ≤ _ := Finset.sum_le_sum fun j _ => (hv_reg_bnd _ j).1
      have hshift_nn : 0 ≤ ((w0.val + 1 : ℕ) : ℤ) * v (shiftVar14 n L_circ) := by
        have hv0 : 0 ≤ v (shiftVar14 n L_circ) := by linarith [hv_shift.1, hB_pos]
        have hw0 : (0 : ℤ) ≤ ((w0.val + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
        nlinarith
      constructor
      · have hrhs_nn : (0 : ℤ) ≤ ((4 * n + 4 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ) := by positivity
        linarith [hge1, hrhs_nn]
      · dsimp only [E_tot]; push_cast; nlinarith
    · have hge1 : 1 ≤ k (locMode14 α) := hnonres_ge1 _ (fun j' h => by
        have h1 := resMode14_lt (L_circ := L_circ) j'; rw [← h] at h1; simp [locMode14] at h1; omega)
      dsimp only [k] at hge1 ⊢; rw [hraw_loc] at hge1 ⊢
      split_ifs at hge1 ⊢ <;> (push_cast; constructor <;> nlinarith [(hv_loc α).2, hEtot_bnd.2])
  · -- 4. Constant trajectory energy E_tot on every enc14State C r x
    intro r x
    have hocc : (Finset.univ.filter fun p : Fin N => enc14State C r x p = true) =
        insert (clkModeOf14 r x) (Finset.univ.image fun j : Fin n => regMode14 C r x j) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      rw [enc14State_iff_true]; constructor
      · rintro (h | ⟨j, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, h.symm⟩
      · rintro (h | ⟨j, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, h.symm⟩
    rw [← Finset.sum_filter, hocc]
    have hnotmem : clkModeOf14 r x ∉ Finset.univ.image (fun j : Fin n => regMode14 C r x j) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j heq
      have h1 := clkModeOf14_ge r x; have h2 := regMode14_lt C r x j
      rw [← heq] at h1; omega
    rw [Finset.sum_insert hnotmem]
    have hinj : Set.InjOn (fun j : Fin n => regMode14 C r x j) (Finset.univ : Finset (Fin n)) := by
      intro j1 _ j2 _ heq
      have h1 := regMode14_div C r x j1; have h2 := regMode14_div C r x j2
      dsimp only at heq; rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
    rw [Finset.sum_image hinj]
    have hreg_sum : ∑ j : Fin n, k (regMode14 C r x j) =
        (∑ j : Fin n, v (regVar14 C r j)) +
          (if n + L_circ < r.val then (hammingPrefix (r.val - (n + L_circ)) x : ℤ) * v (shiftVar14 n L_circ) else 0) := by
      have hterm : ∀ j : Fin n, k (regMode14 C r x j) =
          v (regVar14 C r j) +
            if n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true then v (shiftVar14 n L_circ) else 0 := by
        intro j
        have hcf := hclk_q_false (regMode14 C r x j) (regMode14_lt C r x j)
        dsimp only [k]; rw [hcf, if_neg (by decide), add_zero]
        unfold regMode14 regVar14
        by_cases hr1 : r.val < n
        · have hnot3 : ¬ (n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true) := by omega
          rw [if_pos hr1, if_pos hr1, if_neg hnot3, add_zero]
          split_ifs
          · exact hraw_q j 0 false
          · exact hraw_res j
        · rw [if_neg hr1, if_neg hr1]
          by_cases hr2 : r.val ≤ n + L_circ
          · have hnot3 : ¬ (n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true) := by omega
            rw [dif_pos hr2, dif_pos hr2, if_neg hnot3, add_zero]; exact hraw_q j _ _
          · rw [dif_neg hr2, dif_neg hr2]
            have h3 : n + L_circ < r.val := by omega
            by_cases hjk : j.val < r.val - (n + L_circ)
            · rw [if_pos hjk, if_pos hjk]
              cases hxj : x j
              · simp [hraw_res]
              · simp [h3, hjk, hraw_mir]
            · rw [if_neg hjk, if_neg hjk, if_neg (by intro h; exact hjk h.2.1), add_zero]
              exact hraw_q j _ _
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      by_cases h3 : n + L_circ < r.val
      · rw [if_pos h3]
        have heq : (∑ j : Fin n, if n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true
            then v (shiftVar14 n L_circ) else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r.val - (n + L_circ) ∧ x j = true),
              v (shiftVar14 n L_circ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by simp [h3]
        rw [heq, Finset.sum_const, nsmul_eq_mul]; rfl
      · rw [if_neg h3]; exact Finset.sum_eq_zero fun j _ => by simp [h3]
    have hclk_val : k (clkModeOf14 r x) =
        E_tot - (∑ j : Fin n, v (regVar14 C r j)) -
          (if n + L_circ < r.val then (hammingPrefix (r.val - (n + L_circ)) x : ℤ) * v (shiftVar14 n L_circ) else 0) := by
      unfold clkModeOf14
      by_cases h3 : n + L_circ < r.val
      · rw [dif_pos h3, if_pos h3]
        by_cases hw : 0 < hammingPrefix (r.val - (n + L_circ)) x
        · rw [dif_pos hw]; dsimp only [k]; rw [hclk_mir, if_pos rfl, hraw_mirClk]
          have hr_lt : r.val < 2 * n + L_circ + 1 := r.isLt
          have hr_eq : (⟨n + L_circ + 1 + (r.val - (n + L_circ) - 1), by unfold totalSteps14; omega⟩ :
              Fin (totalSteps14 n L_circ + 1)) = r := Fin.ext (by simp only; omega)
          have hw_eq : ((hammingPrefix (r.val - (n + L_circ)) x - 1 + 1 : ℕ) : ℤ) =
              (hammingPrefix (r.val - (n + L_circ)) x : ℤ) := by exact_mod_cast (by omega : hammingPrefix (r.val - (n + L_circ)) x - 1 + 1 = hammingPrefix (r.val - (n + L_circ)) x)
          rw [hr_eq, hw_eq]; ring
        · rw [dif_neg hw]; dsimp only [k]; rw [hclk_main, if_pos rfl, hraw_mainClk]
          have hw0 : hammingPrefix (r.val - (n + L_circ)) x = 0 := by omega
          rw [hw0]; simp; ring
      · rw [dif_neg h3, if_neg h3]; dsimp only [k]; rw [hclk_main, if_pos rfl, hraw_mainClk]; ring
    rw [hclk_val, hreg_sum]; ring
  · -- 5. 2-body non-resonance equivalence
    intro p1 q1 p2 q2 hp1 hq1 hp2 hq2
    have hdiff : (k p1 - k q1) + (k p2 - k q2) =
        ∑ i : Fin (numIndep14 n L_circ),
          ((modeLinForm14 C p1 i - modeLinForm14 C q1 i) +
           (modeLinForm14 C p2 i - modeLinForm14 C q2 i)) * v i := by
      dsimp only [k]; rw [hp1, hq1, hp2, hq2]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      have hcancel : (rawE p1 + E_tot - (rawE q1 + E_tot)) + (rawE p2 - rawE q2) =
          (rawE p1 - rawE q1) + (rawE p2 - rawE q2) := by ring
      rw [hcancel]; dsimp only [rawE]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    constructor
    · intro h0; by_contra hne
      let c : Fin (numIndep14 n L_circ) → ℤ := fun i =>
        (modeLinForm14 C p1 i - modeLinForm14 C q1 i) + (modeLinForm14 C p2 i - modeLinForm14 C q2 i)
      have hc_ne : c ≠ 0 := fun h => hne (fun i => congrFun h i)
      have hc_mem : c ∈ F := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_union_left _ ?_, hc_ne⟩
        rw [Finset.mem_image]
        exact ⟨(p1, q1, p2, q2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩, rfl⟩
      exact hv_nonres c hc_mem h0
    · intro h0; exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
  · -- 6. 3-body non-resonance equivalence
    intro p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
    have hdiff : (k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) =
        ∑ i : Fin (numIndep14 n L_circ),
          ((modeLinForm14 C p1 i - modeLinForm14 C q1 i) +
           ((modeLinForm14 C p2 i - modeLinForm14 C q2 i) +
            (modeLinForm14 C p3 i - modeLinForm14 C q3 i))) * v i := by
      dsimp only [k]; rw [hp1, hq1, hp2, hq2, hp3, hq3]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      have hcancel : (rawE p1 + E_tot - (rawE q1 + E_tot)) + ((rawE p2 - rawE q2) + (rawE p3 - rawE q3)) =
          (rawE p1 - rawE q1) + ((rawE p2 - rawE q2) + (rawE p3 - rawE q3)) := by ring
      rw [hcancel]; dsimp only [rawE]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    constructor
    · intro h0; by_contra hne
      let c : Fin (numIndep14 n L_circ) → ℤ := fun i =>
        (modeLinForm14 C p1 i - modeLinForm14 C q1 i) +
        ((modeLinForm14 C p2 i - modeLinForm14 C q2 i) + (modeLinForm14 C p3 i - modeLinForm14 C q3 i))
      have hc_ne : c ≠ 0 := fun h => hne (fun i => congrFun h i)
      have hc_mem : c ∈ F := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_union_right _ ?_, hc_ne⟩
        rw [Finset.mem_image]
        exact ⟨(p1, q1, p2, q2, p3, q3),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩⟩⟩, rfl⟩
      exact hv_nonres c hc_mem h0
    · intro h0; exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]

/-! ## Part 5: 14-Mode Channel Map, Overlaps, Krawtchouk Weights & Balanced Polynomial Bound -/

/-- Lift `bankOrb : QBank → Bool → Fin 10` into `Fin 14` (`{0, 1, 2, 3, 6, 7, 8, 9}`). -/
def bankOrb14 (b : QBank) (rail : Bool) : Fin 14 :=
  ⟨(bankOrb b rail).val, by have := (bankOrb b rail).isLt; omega⟩

lemma bankOrb14_inj : Function.Injective (fun p : QBank × Bool => bankOrb14 p.1 p.2) := by
  rintro ⟨b1, r1⟩ ⟨b2, r2⟩ h
  cases b1 <;> cases r1 <;> cases b2 <;> cases r2 <;> simp [bankOrb14, bankOrb] at h ⊢

lemma bankOrb14_not_clk (b : QBank) (r : Bool) :
    bankOrb14 b r ≠ 4 ∧ bankOrb14 b r ≠ 5 ∧ bankOrb14 b r ≠ 10 ∧
    bankOrb14 b r ≠ 11 ∧ bankOrb14 b r ≠ 12 ∧ bankOrb14 b r ≠ 13 := by
  cases b <;> cases r <;> decide

/-- Disjoint 14-channel assignment partitioning all `modes14 n L_circ` modes:
    - `resMode14 j` → `10` (`d_0`)
    - `mirMode14 j` → `11` (`d_{0'}`)
    - `qMode14 j m rail` → `bankOrb14 (C.genBank j m) rail ∈ {0,1,2,3,6,7,8,9}`
    - `mainClkMode14 0` → `12` (`d_in`, singleton!)
    - `mainClkMode14 (Fin.last M)` → `13` (`d_out`, singleton!)
    - `mainClkMode14 r` (`0 < r < M`) → `4` (even `r`) or `5` (odd `r`)
    - `mirClkMode14 k w` → `4` (even `n + L_circ + 1 + k`) or `5` (odd)
    - `locMode14 α` (`α : Fin 12`) → `α.castLE (by omega) ∈ {0..11}` -/
def chan14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modes14 n L_circ)) : Fin 14 :=
  if h1 : p.val < n * qBlockSize14 L_circ then
    let jVal := p.val / qBlockSize14 L_circ
    let off := p.val % qBlockSize14 L_circ
    if hj : jVal < n then
      let j : Fin n := ⟨jVal, hj⟩
      if off = 0 then 10
      else if off = 1 then 11
      else
        let mVal := (off - 2) / 2
        let rail := decide ((off - 2) % 2 = 1)
        if hm : mVal < L_circ + 1 then bankOrb14 (C.genBank j ⟨mVal, hm⟩) rail else 0
    else 0
  else if h2 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) then
    let rVal := p.val - n * qBlockSize14 L_circ
    if rVal = 0 then 12
    else if rVal = totalSteps14 n L_circ then 13
    else if rVal % 2 = 0 then 4 else 5
  else if h3 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n then
    let idx := p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))
    if 0 < n then
      let kVal := idx / n
      if (n + L_circ + 1 + kVal) % 2 = 0 then 4 else 5
    else 4
  else
    ⟨p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n), by
      have hp := p.isLt; unfold modes14 at hp; omega⟩

lemma chan14_resMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    chan14 C (resMode14 j) = 10 := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  unfold chan14; rw [dif_pos (resMode14_lt j)]
  have hdiv : (resMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [resMode14]; exact Nat.mul_div_cancel j.val hpos
  have hmod : (resMode14 (L_circ := L_circ) j).val % qBlockSize14 L_circ = 0 := by
    simp only [resMode14]; exact Nat.mul_mod_left j.val _
  have hj : (resMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  rw [dif_pos hj, if_pos hmod]

lemma chan14_mirMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    chan14 C (mirMode14 j) = 11 := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  unfold chan14; rw [dif_pos (mirMode14_lt j)]
  have hdiv : (mirMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ = j.val := by
    simp only [mirMode14]
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by unfold qBlockSize14; omega), add_zero]
  have hmod : (mirMode14 (L_circ := L_circ) j).val % qBlockSize14 L_circ = 1 := by
    simp only [mirMode14]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold qBlockSize14; omega)]
  have hj : (mirMode14 (L_circ := L_circ) j).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  rw [dif_pos hj, if_neg (by omega), if_pos hmod]

lemma chan14_qMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    chan14 C (qMode14 j m rail) = bankOrb14 (C.genBank j m) rail := by
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  have hoff : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
    unfold qBlockSize14; cases rail <;> simp <;> omega
  unfold chan14; rw [dif_pos (qMode14_lt j m rail)]
  have heq : (qMode14 j m rail).val =
      qBlockSize14 L_circ * j.val + (2 + 2 * m.val + if rail then 1 else 0) := by
    simp only [qMode14]; ring
  have hdiv : (qMode14 j m rail).val / qBlockSize14 L_circ = j.val := by
    rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero]
  have hmod : (qMode14 j m rail).val % qBlockSize14 L_circ = 2 + 2 * m.val + if rail then 1 else 0 := by
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have hj : (qMode14 j m rail).val / qBlockSize14 L_circ < n := by rw [hdiv]; exact j.isLt
  have hmval : ((qMode14 j m rail).val % qBlockSize14 L_circ - 2) / 2 = m.val := by
    rw [hmod]; cases rail <;> simp <;> omega
  have hm : ((qMode14 j m rail).val % qBlockSize14 L_circ - 2) / 2 < L_circ + 1 := by
    rw [hmval]; exact m.isLt
  have hrail : decide (((qMode14 j m rail).val % qBlockSize14 L_circ - 2) % 2 = 1) = rail := by
    rw [hmod]; cases rail <;> simp <;> omega
  rw [dif_pos hj, if_neg (by rw [hmod]; omega), if_neg (by rw [hmod]; omega), dif_pos hm, hrail]
  congr 1; congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmval

lemma chan14_mainClkMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) :
    chan14 C (mainClkMode14 r) =
      if r.val = 0 then 12
      else if r.val = totalSteps14 n L_circ then 13
      else if r.val % 2 = 0 then 4 else 5 := by
  unfold chan14
  have h1 : ¬ (mainClkMode14 (n := n) (L_circ := L_circ) r).val < n * qBlockSize14 L_circ := by
    simp [mainClkMode14]
  have h2 : (mainClkMode14 (n := n) (L_circ := L_circ) r).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mainClkMode14]; have := r.isLt; omega
  rw [dif_neg h1, dif_pos h2]
  have hsub : (mainClkMode14 (n := n) (L_circ := L_circ) r).val - n * qBlockSize14 L_circ = r.val := by
    simp [mainClkMode14]
  rw [hsub]

lemma chan14_mirClkMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k w : Fin n) :
    chan14 C (mirClkMode14 k w) = if (n + L_circ + 1 + k.val) % 2 = 0 then 4 else 5 := by
  unfold chan14
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k.elim0)
  have h1 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val < n * qBlockSize14 L_circ := by
    simp only [mirClkMode14]; omega
  have h2 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mirClkMode14]; omega
  have h3 : (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [mirClkMode14]
    have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
    have : k.val * n + w.val < n * n := by nlinarith
    omega
  rw [dif_neg h1, dif_neg h2, dif_pos h3, if_pos hn]
  have hidx : (mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)) = k.val * n + w.val := by
    simp [mirClkMode14]
  have hdiv : (k.val * n + w.val) / n = k.val := by
    rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, add_zero]
  rw [hidx, hdiv]

lemma chan14_locMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 12) :
    chan14 C (locMode14 α) = α.castLE (by omega) := by
  unfold chan14
  have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by
    simp only [locMode14]; omega
  have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [locMode14]; omega
  have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [locMode14]; omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3]
  apply Fin.ext; simp [locMode14]

lemma chan14_eq_12_iff {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (p : Fin (modes14 n L_circ)) :
    chan14 C p = 12 ↔ p = mainClkMode14 0 := by
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨α, rfl⟩
  · rw [chan14_resMode14]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; exfalso; have h1 := resMode14_lt (L_circ := L_circ) j; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_mirMode14]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; exfalso; have h1 := mirMode14_lt (L_circ := L_circ) j; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_qMode14]; constructor
    · intro h; exact absurd h (bankOrb14_not_clk _ _).2.2.2.2.1
    · intro h; exfalso; have h1 := qMode14_lt j m rail; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_mainClkMode14]
    by_cases h0 : r.val = 0
    · rw [if_pos h0]; exact ⟨fun _ => congrArg mainClkMode14 (Fin.ext h0), fun _ => rfl⟩
    · rw [if_neg h0]; constructor
      · intro h; split_ifs at h <;> exact absurd h (by decide)
      · intro h; exfalso; exact h0 (congrArg Fin.val (mainClkMode14_inj h))
  · rw [chan14_mirClkMode14]; constructor
    · intro h; split_ifs at h <;> exact absurd h (by decide)
    · intro h; exfalso; have := congrArg Fin.val h; simp [mirClkMode14, mainClkMode14] at this; omega
  · rw [chan14_locMode14]; constructor
    · intro h; exfalso; have := congrArg Fin.val h; simp at this; omega
    · intro h; exfalso; have := congrArg Fin.val h; simp [locMode14, mainClkMode14] at this; omega

lemma chan14_eq_13_iff {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalSteps14 n L_circ) (p : Fin (modes14 n L_circ)) :
    chan14 C p = 13 ↔ p = mainClkMode14 (Fin.last (totalSteps14 n L_circ)) := by
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨α, rfl⟩
  · rw [chan14_resMode14]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; exfalso; have h1 := resMode14_lt (L_circ := L_circ) j; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_mirMode14]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; exfalso; have h1 := mirMode14_lt (L_circ := L_circ) j; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_qMode14]; constructor
    · intro h; exact absurd h (bankOrb14_not_clk _ _).2.2.2.2.2
    · intro h; exfalso; have h1 := qMode14_lt j m rail; rw [h] at h1; dsimp only [mainClkMode14] at h1; omega
  · rw [chan14_mainClkMode14]
    by_cases h0 : r.val = 0
    · rw [if_pos h0]; constructor
      · intro h; exact absurd h (by decide)
      · intro h; exfalso; have := congrArg Fin.val (mainClkMode14_inj h); simp at this; omega
    · rw [if_neg h0]
      by_cases hlast : r.val = totalSteps14 n L_circ
      · rw [if_pos hlast]; exact ⟨fun _ => congrArg mainClkMode14 (Fin.ext hlast), fun _ => rfl⟩
      · rw [if_neg hlast]; constructor
        · intro h; split_ifs at h <;> exact absurd h (by decide)
        · intro h; exfalso; exact hlast (congrArg Fin.val (mainClkMode14_inj h))
  · rw [chan14_mirClkMode14]; constructor
    · intro h; split_ifs at h <;> exact absurd h (by decide)
    · intro h; exfalso; have := congrArg Fin.val h; simp [mirClkMode14, mainClkMode14] at this; omega
  · rw [chan14_locMode14]; constructor
    · intro h; exfalso; have := congrArg Fin.val h; simp at this; omega
    · intro h; exfalso; have := congrArg Fin.val h; simp [locMode14, mainClkMode14] at this; omega

lemma isClkChannelMode14_iff_chan14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (p : Fin (modes14 n L_circ)) :
    isClkChannelMode14 p = true ↔
      chan14 C p = 4 ∨ chan14 C p = 5 ∨ chan14 C p = 12 ∨ chan14 C p = 13 := by
  have hq_f : ∀ q : Fin (modes14 n L_circ), q.val < n * qBlockSize14 L_circ → isClkChannelMode14 q = false := by
    intro q hq; unfold isClkChannelMode14
    have hne4 : q ≠ locMode14 4 := fun h => by subst h; simp only [locMode14] at hq; omega
    have hne5 : q ≠ locMode14 5 := fun h => by subst h; simp only [locMode14] at hq; omega
    simp [not_le.mpr hq, hne4, hne5]
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨α, rfl⟩
  · rw [hq_f _ (resMode14_lt j), chan14_resMode14]; decide
  · rw [hq_f _ (mirMode14_lt j), chan14_mirMode14]; decide
  · rw [hq_f _ (qMode14_lt j m rail), chan14_qMode14]
    have h := bankOrb14_not_clk (C.genBank j m) rail
    simp [h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  · rw [chan14_mainClkMode14]
    have ht : isClkChannelMode14 (mainClkMode14 (n := n) (L_circ := L_circ) r) = true := by
      unfold isClkChannelMode14; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; left; dsimp only [mainClkMode14]; exact ⟨by omega, by have := r.isLt; omega⟩
    rw [ht]; split_ifs <;> simp
  · rw [chan14_mirClkMode14]
    have ht : isClkChannelMode14 (mirClkMode14 (L_circ := L_circ) k w) = true := by
      unfold isClkChannelMode14; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; left; dsimp only [mirClkMode14]
      have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
      have : k.val * n + w.val < n * n := by nlinarith
      exact ⟨by omega, by omega⟩
    rw [ht]; split_ifs <;> simp
  · rw [chan14_locMode14]
    unfold isClkChannelMode14
    have hge : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val <
        n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
      simp only [locMode14]; omega
    simp only [hge, decide_false, Bool.and_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq]
    have hinj : ∀ a b : Fin 12, locMode14 (n := n) (L_circ := L_circ) a = locMode14 b ↔ a = b := by
      intro a b; constructor
      · intro h; apply Fin.ext; have := congrArg Fin.val h; simp only [locMode14] at this; omega
      · intro h; subst h; rfl
    rw [hinj, hinj]
    fin_cases α <;> decide

/-- Uniform qubit/reservoir overlap amplitude `qubitEta14 n L_circ = 1 / √(8n(L_circ+1) + 8n + 4) > 0`. -/
noncomputable def qubitEta14 (n L_circ : ℕ) : ℝ :=
  1 / Real.sqrt ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ)

lemma qubitEta14_pos (n L_circ : ℕ) : 0 < qubitEta14 n L_circ := by
  unfold qubitEta14; positivity

/-- Effective qubit/reservoir overlap factor at step `r : Fin (totalSteps14 n L_circ)`
    (`η^2` for init, 1-qubit circuit gates, and un-init; `η^4` for 2-qubit `CZ`). -/
noncomputable def stepAlpha14 {n L_circ : ℕ} (η : ℝ) (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ)) : ℝ :=
  if h1 : r.val < n then η ^ 2
  else if h2 : r.val < n + L_circ then stepAlpha η (C.steps ⟨r.val - n, by omega⟩)
  else η ^ 2

lemma stepAlpha14_pos {n L_circ : ℕ} {η : ℝ} (hη : 0 < η) (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ)) : 0 < stepAlpha14 η C r := by
  unfold stepAlpha14; split_ifs
  · positivity
  · exact stepAlpha_pos hη _
  · positivity

/-- Unnormalized clock overlaps `clkEtaRaw14 C r` defined recursively for exact Krawtchouk weights. -/
noncomputable def clkEtaRaw14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    Fin (totalSteps14 n L_circ + 1) → ℝ :=
  fun r => Nat.rec (1 : ℝ)
    (fun m prev =>
      if hm : m < totalSteps14 n L_circ then
        Real.sqrt (((m + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - m : ℕ) : ℝ)) /
          (prev * stepAlpha14 (qubitEta14 n L_circ) C ⟨m, hm⟩)
      else 1)
    r.val

lemma clkEtaRaw14_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) : 0 < clkEtaRaw14 C r := by
  rcases r with ⟨v, hv⟩
  induction v with
  | zero => dsimp [clkEtaRaw14]; norm_num
  | succ m ih =>
    dsimp [clkEtaRaw14]
    have hm : m < totalSteps14 n L_circ := by omega
    rw [dif_pos hm]
    have hprev : 0 < clkEtaRaw14 C ⟨m, by omega⟩ := ih (by omega)
    have hnum : 0 < Real.sqrt (((m + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - m : ℕ) : ℝ)) := by
      apply Real.sqrt_pos.mpr; apply mul_pos <;> exact_mod_cast (by omega : 0 < _)
    have hden : 0 < clkEtaRaw14 C ⟨m, by omega⟩ * stepAlpha14 (qubitEta14 n L_circ) C ⟨m, hm⟩ :=
      mul_pos hprev (stepAlpha14_pos (qubitEta14_pos n L_circ) C _)
    exact div_pos hnum hden

lemma clkEtaRaw14_sq_sum_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C r) ^ 2 := by
  have h0 : 0 < (clkEtaRaw14 C 0) ^ 2 := sq_pos_of_pos (clkEtaRaw14_pos C 0)
  have hle : (clkEtaRaw14 C 0) ^ 2 ≤ ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C r) ^ 2 :=
    Finset.single_le_sum (fun r _ => sq_nonneg (clkEtaRaw14 C r)) (Finset.mem_univ 0)
  linarith

/-- Normalized clock overlaps `clkEta14 C r` satisfying `(n + 1) * ∑ r, (clkEta14 C r)^2 = 1/4`. -/
noncomputable def clkEta14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) : ℝ :=
  clkEtaRaw14 C r /
    (2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2))

/-- Effective Krawtchouk coupling scale for the 14-mode model. -/
noncomputable def effKrawtchoukScale14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  1 / (4 * ((n + 1 : ℕ) : ℝ) * ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2)

lemma effKrawtchoukScale14_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < effKrawtchoukScale14 C := by
  unfold effKrawtchoukScale14; have := clkEtaRaw14_sq_sum_pos C; positivity

lemma clkEta14_pos {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) : 0 < clkEta14 C r := by
  unfold clkEta14
  have h1 := clkEtaRaw14_pos C r; have h2 := clkEtaRaw14_sq_sum_pos C; positivity

lemma clkEta14_sq_sum {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    ((n + 1 : ℕ) : ℝ) * ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEta14 C r) ^ 2 = 1 / 4 := by
  unfold clkEta14
  have hpos := clkEtaRaw14_sq_sum_pos C
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  simp_rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * _),
    ← Finset.sum_div]
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1
  have hne2 : ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2 ≠ 0 := ne_of_gt hpos
  field_simp [hne1, hne2]; norm_num

lemma clkEta14_le_half {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) : clkEta14 C r ≤ 1 / 2 := by
  have hsq : (clkEta14 C r) ^ 2 ≤ 1 / 4 := by
    have h1 : (clkEta14 C r) ^ 2 ≤ ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEta14 C s) ^ 2 :=
      Finset.single_le_sum (fun s _ => sq_nonneg _) (Finset.mem_univ r)
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have h3 : 0 ≤ ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEta14 C s) ^ 2 :=
      Finset.sum_nonneg fun s _ => sq_nonneg _
    nlinarith [clkEta14_sq_sum C]
  nlinarith [clkEta14_pos C r]

lemma clkEta14_step_prod {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ)) :
    clkEta14 C r.succ * clkEta14 C r.castSucc * stepAlpha14 (qubitEta14 n L_circ) C r =
    effKrawtchoukScale14 C *
      Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r.val : ℕ) : ℝ)) := by
  have hsum_pos := clkEtaRaw14_sq_sum_pos C
  have hraw_pos := clkEtaRaw14_pos C r.castSucc
  have halpha_pos := stepAlpha14_pos (qubitEta14_pos n L_circ) C r
  have hrec : clkEtaRaw14 C r.succ =
      Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r.val : ℕ) : ℝ)) /
        (clkEtaRaw14 C r.castSucc * stepAlpha14 (qubitEta14 n L_circ) C r) := by
    dsimp only [clkEtaRaw14, Fin.val_succ, Fin.val_castSucc]
    rw [dif_pos r.isLt]
  unfold clkEta14 effKrawtchoukScale14
  have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ) * ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2) ^ 2 =
      ((n + 1 : ℕ) : ℝ) * ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hden_ne : Real.sqrt (((n + 1 : ℕ) : ℝ) * ∑ s : Fin (totalSteps14 n L_circ + 1), (clkEtaRaw14 C s) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [hrec]
  have h1 : clkEtaRaw14 C r.castSucc ≠ 0 := ne_of_gt hraw_pos
  have h2 : stepAlpha14 (qubitEta14 n L_circ) C r ≠ 0 := ne_of_gt halpha_pos
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, hden_ne, hn1]
  rw [hsq]; ring

/-- Endpoint couplings `u_in, u_out ∈ (0, 1/2]` matching the unhybridized endpoints `d_in, d_out`
    to the hybridized clock chain and mirror branches. -/
noncomputable def uIn14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ := clkEta14 C 0
noncomputable def uOut14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) : ℝ :=
  clkEta14 C (Fin.last (totalSteps14 n L_circ))

lemma uIn14_bounds {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < uIn14 C ∧ uIn14 C ≤ 1 / 2 := ⟨clkEta14_pos C 0, clkEta14_le_half C 0⟩

lemma uOut14_bounds {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    0 < uOut14 C ∧ uOut14 C ≤ 1 / 2 :=
  ⟨clkEta14_pos C (Fin.last _), clkEta14_le_half C (Fin.last _)⟩

/-- Bath overlap component `bathEta14 C α p` for the 12 hybridized channels `α : Fin 14` (`α.val < 12`). -/
noncomputable def bathEta14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 14) (p : Fin (modes14 n L_circ)) : ℝ :=
  if chan14 C p = α then
    if p.val < n * qBlockSize14 L_circ then qubitEta14 n L_circ
    else if h2 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) then
      clkEta14 C ⟨p.val - n * qBlockSize14 L_circ, by omega⟩
    else if h3 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n then
      if hn : 0 < n then
        let idx := p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))
        if hk : idx / n < n then
          clkEta14 C ⟨n + L_circ + 1 + idx / n, by unfold totalSteps14; omega⟩
        else 0
      else 0
    else 0
  else 0

lemma bathEta14_sq_sum_le_quarter {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 14) (hα : α.val < 12) :
    ∑ p : Fin (modes14 n L_circ), (bathEta14 C α p) ^ 2 ≤ 1 / 4 := by
  by_cases hclk : α = 4 ∨ α = 5
  · -- Clock channel 4 or 5: only mainClkMode14 and mirClkMode14 modes contribute.
    have hq_zero : ∀ p : Fin (modes14 n L_circ), p.val < n * qBlockSize14 L_circ → bathEta14 C α p = 0 := by
      intro p hp
      unfold bathEta14
      have hne : chan14 C p ≠ α := by
        rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨β, rfl⟩
        · rw [chan14_resMode14]; rcases hclk with rfl | rfl <;> decide
        · rw [chan14_mirMode14]; rcases hclk with rfl | rfl <;> decide
        · rw [chan14_qMode14]; rcases hclk with rfl | rfl
          · exact (bankOrb14_not_clk _ _).1
          · exact (bankOrb14_not_clk _ _).2.1
        · exfalso; simp only [mainClkMode14] at hp; omega
        · exfalso; simp only [mirClkMode14] at hp; omega
        · exfalso; simp only [locMode14] at hp; omega
      simp [hne]
    have hloc_zero : ∀ β : Fin 12, bathEta14 C α (locMode14 β) = 0 := by
      intro β; unfold bathEta14
      have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) β).val < n * qBlockSize14 L_circ := by
        simp only [locMode14]; omega
      have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) β).val <
          n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
        simp only [locMode14]; omega
      have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) β).val <
          n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
        simp only [locMode14]; omega
      simp [h1, h2, h3]
    let S_main := Finset.univ.image (mainClkMode14 (n := n) (L_circ := L_circ))
    let S_mir := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).image
      (fun kw : Fin n × Fin n => mirClkMode14 (L_circ := L_circ) kw.1 kw.2)
    have hdisj : Disjoint S_main S_mir := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨⟨k, w⟩, _, h2⟩ := Finset.mem_image.mp hp2
      have hv := congrArg Fin.val h2; simp only [mirClkMode14, mainClkMode14] at hv
      have hr := r.isLt; omega
    have hsub : ∑ p : Fin (modes14 n L_circ), (bathEta14 C α p) ^ 2 =
        ∑ p ∈ S_main ∪ S_mir, (bathEta14 C α p) ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨β, rfl⟩
      · simp [hq_zero _ (resMode14_lt j)]
      · simp [hq_zero _ (mirMode14_lt j)]
      · simp [hq_zero _ (qMode14_lt j m rail)]
      · exfalso; exact hp (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      · exfalso; exact hp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, w), Finset.mem_univ _, rfl⟩))
      · simp [hloc_zero β]
    rw [hsub, Finset.sum_union hdisj]
    have hmain_le : ∑ p ∈ S_main, (bathEta14 C α p) ^ 2 ≤
        ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEta14 C r) ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => mainClkMode14_inj h)]
      refine Finset.sum_le_sum fun r _ => ?_
      unfold bathEta14
      have h1 : ¬ (mainClkMode14 (n := n) (L_circ := L_circ) r).val < n * qBlockSize14 L_circ := by
        simp [mainClkMode14]
      have h2 : (mainClkMode14 (n := n) (L_circ := L_circ) r).val <
          n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
        simp only [mainClkMode14]; have := r.isLt; omega
      by_cases hch : chan14 C (mainClkMode14 r) = α
      · rw [if_pos hch, if_neg h1, dif_pos h2]
        have hr_eq : (⟨(mainClkMode14 (n := n) (L_circ := L_circ) r).val - n * qBlockSize14 L_circ, by omega⟩ :
            Fin (totalSteps14 n L_circ + 1)) = r := Fin.ext (by simp [mainClkMode14])
        rw [hr_eq]
      · rw [if_neg hch, zero_pow two_ne_zero]; exact sq_nonneg _
    have hmir_le : ∑ p ∈ S_mir, (bathEta14 C α p) ^ 2 ≤
        (n : ℝ) * ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEta14 C r) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => by
        have := mirClkMode14_inj h; exact Prod.ext this.1 this.2)]
      rw [Finset.sum_product]
      have hterm : ∀ k w : Fin n,
          (bathEta14 C α (mirClkMode14 k w)) ^ 2 ≤
            (clkEta14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩) ^ 2 := by
        intro k w; unfold bathEta14
        have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k.elim0)
        have h1 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val < n * qBlockSize14 L_circ := by
          simp only [mirClkMode14]; omega
        have h2 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val <
            n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
          simp only [mirClkMode14]; omega
        have h3 : (mirClkMode14 (L_circ := L_circ) k w).val <
            n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
          simp only [mirClkMode14]
          have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
          have : k.val * n + w.val < n * n := by nlinarith
          omega
        by_cases hch : chan14 C (mirClkMode14 k w) = α
        · rw [if_pos hch, if_neg h1, dif_neg h2, dif_pos h3, dif_pos hn]
          have hidx : (mirClkMode14 (L_circ := L_circ) k w).val -
              (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)) = k.val * n + w.val := by
            simp [mirClkMode14]
          have hdiv : ((mirClkMode14 (L_circ := L_circ) k w).val -
              (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n = k.val := by
            rw [hidx, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, add_zero]
          have hk_lt : ((mirClkMode14 (L_circ := L_circ) k w).val -
              (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n < n := by
            rw [hdiv]; exact k.isLt
          rw [dif_pos hk_lt]
          have hfeq : (⟨n + L_circ + 1 + ((mirClkMode14 (L_circ := L_circ) k w).val -
              (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n,
              by rw [hdiv]; unfold totalSteps14; omega⟩ :
              Fin (totalSteps14 n L_circ + 1)) = ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩ :=
            Fin.ext (by dsimp only; rw [hdiv])
          rw [hfeq]
        · rw [if_neg hch, zero_pow two_ne_zero]; exact sq_nonneg _
      have h1 : ∑ k : Fin n, ∑ w : Fin n, (bathEta14 C α (mirClkMode14 k w)) ^ 2 ≤
          ∑ k : Fin n, (n : ℝ) * (clkEta14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc ∑ w : Fin n, (bathEta14 C α (mirClkMode14 k w)) ^ 2
            ≤ ∑ _w : Fin n, (clkEta14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩) ^ 2 :=
              Finset.sum_le_sum fun w _ => hterm k w
          _ = (n : ℝ) * (clkEta14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩) ^ 2 := by
              simp [nsmul_eq_mul]
      rw [← Finset.mul_sum] at h1
      let g_k : Fin n → Fin (totalSteps14 n L_circ + 1) :=
        fun k => ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩
      have hinj_k : Function.Injective g_k := by
        intro k1 k2 h; apply Fin.ext; have := congrArg Fin.val h; simp [g_k] at this; omega
      have hsub_sum : ∑ k : Fin n, (clkEta14 C (g_k k)) ^ 2 ≤
          ∑ r : Fin (totalSteps14 n L_circ + 1), (clkEta14 C r) ^ 2 := by
        rw [← Finset.sum_image (f := fun r => (clkEta14 C r) ^ 2) (fun a _ b _ h => hinj_k h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg _
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg n))
    have htot := clkEta14_sq_sum C
    push_cast at htot
    linarith
  · -- Non-clock channel α ∈ {0..3, 6..11}: at most n * qBlockSize14 L_circ modes contribute (qubitEta14)^2.
    have hle_q : ∑ p : Fin (modes14 n L_circ), (bathEta14 C α p) ^ 2 ≤
        ∑ p : Fin (modes14 n L_circ), if p.val < n * qBlockSize14 L_circ then (qubitEta14 n L_circ) ^ 2 else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h1 : p.val < n * qBlockSize14 L_circ
      · rw [if_pos h1]; unfold bathEta14; split_ifs <;> simp [sq_nonneg]
      · rw [if_neg h1]; unfold bathEta14
        rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨β, rfl⟩
        · exact absurd (resMode14_lt j) h1
        · exact absurd (mirMode14_lt j) h1
        · exact absurd (qMode14_lt j m rail) h1
        · have hne : chan14 C (mainClkMode14 r) ≠ α := by
            rw [chan14_mainClkMode14]; split_ifs
            · intro h; subst h; omega
            · intro h; subst h; omega
            · intro h; exact hclk (Or.inl h.symm)
            · intro h; exact hclk (Or.inr h.symm)
          simp [hne]
        · have hne : chan14 C (mirClkMode14 k w) ≠ α := by
            rw [chan14_mirClkMode14]; split_ifs
            · intro h; exact hclk (Or.inl h.symm)
            · intro h; exact hclk (Or.inr h.symm)
          simp [hne]
        · have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) β).val <
              n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
          have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) β).val <
              n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
          simp [h1, h2, h3]
    have hcard : (Finset.univ.filter fun p : Fin (modes14 n L_circ) => p.val < n * qBlockSize14 L_circ).card ≤
        n * qBlockSize14 L_circ := by
      let f : Fin (n * qBlockSize14 L_circ) → Fin (modes14 n L_circ) := fun k =>
        ⟨k.val, by unfold modes14; omega⟩
      have hsub : (Finset.univ.filter fun p : Fin (modes14 n L_circ) => p.val < n * qBlockSize14 L_circ) ⊆
          Finset.univ.image f := by
        intro p hp; rw [Finset.mem_image]
        exact ⟨⟨p.val, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (n * qBlockSize14 L_circ))).card := Finset.card_image_le
        _ = n * qBlockSize14 L_circ := by simp
    have hsum_eq : (∑ p : Fin (modes14 n L_circ), if p.val < n * qBlockSize14 L_circ then (qubitEta14 n L_circ) ^ 2 else 0) =
        ((Finset.univ.filter fun p : Fin (modes14 n L_circ) => p.val < n * qBlockSize14 L_circ).card : ℝ) *
          (qubitEta14 n L_circ) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq] at hle_q
    have hq_sq : (qubitEta14 n L_circ) ^ 2 = 1 / ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ) := by
      unfold qubitEta14; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hcardR : ((Finset.univ.filter fun p : Fin (modes14 n L_circ) => p.val < n * qBlockSize14 L_circ).card : ℝ) ≤
        ((2 * n * (L_circ + 1) + 2 * n : ℕ) : ℝ) := by
      have hle : (Finset.univ.filter fun p : Fin (modes14 n L_circ) => p.val < n * qBlockSize14 L_circ).card ≤
          2 * n * (L_circ + 1) + 2 * n := by
        have hmul : n * qBlockSize14 L_circ = 2 * n * (L_circ + 1) + 2 * n := by unfold qBlockSize14; ring
        omega
      exact Nat.cast_le.mpr hle
    have hden_pos : (0 : ℝ) < ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ) := by positivity
    calc ∑ p, (bathEta14 C α p) ^ 2
        ≤ ((2 * n * (L_circ + 1) + 2 * n : ℕ) : ℝ) * (1 / ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ)) := by
          rw [← hq_sq]; exact le_trans hle_q (mul_le_mul_of_nonneg_right hcardR (sq_nonneg _))
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num)]
          push_cast; linarith

/-- Complete unit-norm overlap matrix `eta14 C : Fin 14 → Fin (modes14 n L_circ) → ℝ`:
    - Channels `12` (`d_in`) and `13` (`d_out`) are strictly unhybridized unit deltas at
      `mainClkMode14 0` and `mainClkMode14 (Fin.last M)`;
    - Channels `0..11` use `bathEta14` on bath modes and `√(1 - ∑ bathEta14^2)` on `locMode14`. -/
noncomputable def eta14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 14) (p : Fin (modes14 n L_circ)) : ℝ :=
  if α = 12 then if p = mainClkMode14 0 then 1 else 0
  else if α = 13 then if p = mainClkMode14 (Fin.last (totalSteps14 n L_circ)) then 1 else 0
  else if hα : α.val < 12 then
    if p = locMode14 ⟨α.val, hα⟩ then
      Real.sqrt (1 - ∑ q : Fin (modes14 n L_circ), (bathEta14 C α q) ^ 2)
    else bathEta14 C α p
  else 0

noncomputable def eta14C {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (α : Fin 14) (p : Fin (modes14 n L_circ)) : ℂ := (eta14 C α p : ℂ)

lemma eta14_supp {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalSteps14 n L_circ) (α : Fin 14) (p : Fin (modes14 n L_circ))
    (hne : chan14 C p ≠ α) : eta14 C α p = 0 := by
  unfold eta14
  by_cases h12 : α = 12
  · rw [if_pos h12]; subst h12
    have hp : p ≠ mainClkMode14 0 := fun h => hne ((chan14_eq_12_iff C p).mpr h)
    rw [if_neg hp]
  · rw [if_neg h12]
    by_cases h13 : α = 13
    · rw [if_pos h13]; subst h13
      have hp : p ≠ mainClkMode14 (Fin.last (totalSteps14 n L_circ)) :=
        fun h => hne ((chan14_eq_13_iff C hM p).mpr h)
      rw [if_neg hp]
    · rw [if_neg h13]
      have hα : α.val < 12 := by
        have hlt := α.isLt
        have h12' : α.val ≠ 12 := fun h => h12 (Fin.ext h)
        have h13' : α.val ≠ 13 := fun h => h13 (Fin.ext h)
        omega
      rw [dif_pos hα]
      have hne_loc : p ≠ locMode14 ⟨α.val, hα⟩ := by
        intro h; subst h; apply hne; rw [chan14_locMode14]; exact Fin.ext rfl
      rw [if_neg hne_loc]; unfold bathEta14; rw [if_neg hne]

lemma eta14_unit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (α : Fin 14) :
    ∑ p : Fin (modes14 n L_circ), (eta14 C α p) ^ 2 = 1 := by
  by_cases h12 : α = 12
  · subst h12
    rw [Finset.sum_eq_single (mainClkMode14 0)]
    · simp [eta14]
    · intro p _ hp; simp [eta14, hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h13 : α = 13
    · subst h13
      rw [Finset.sum_eq_single (mainClkMode14 (Fin.last (totalSteps14 n L_circ)))]
      · simp [eta14]
      · intro p _ hp; simp [eta14, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hα : α.val < 12 := by
        have hlt := α.isLt
        have h12' : α.val ≠ 12 := fun h => h12 (Fin.ext h)
        have h13' : α.val ≠ 13 := fun h => h13 (Fin.ext h)
        omega
      let p_loc : Fin (modes14 n L_circ) := locMode14 ⟨α.val, hα⟩
      have hbath_loc : bathEta14 C α p_loc = 0 := by
        unfold bathEta14 p_loc
        have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) ⟨α.val, hα⟩).val < n * qBlockSize14 L_circ := by
          simp only [locMode14]; omega
        have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) ⟨α.val, hα⟩).val <
            n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
          simp only [locMode14]; omega
        have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) ⟨α.val, hα⟩).val <
            n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
          simp only [locMode14]; omega
        simp [h1, h2, h3]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_loc)]
      have hloc_val : (eta14 C α p_loc) ^ 2 = 1 - ∑ q : Fin (modes14 n L_circ), (bathEta14 C α q) ^ 2 := by
        unfold eta14; rw [if_neg h12, if_neg h13, dif_pos hα, if_pos rfl]
        exact Real.sq_sqrt (by linarith [bathEta14_sq_sum_le_quarter C α hα])
      have hrest_val : ∑ p ∈ Finset.univ.erase p_loc, (eta14 C α p) ^ 2 =
          ∑ q : Fin (modes14 n L_circ), (bathEta14 C α q) ^ 2 := by
        calc ∑ p ∈ Finset.univ.erase p_loc, (eta14 C α p) ^ 2
            = ∑ p ∈ Finset.univ.erase p_loc, (bathEta14 C α p) ^ 2 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hne : p ≠ p_loc := Finset.ne_of_mem_erase hp
              unfold eta14; rw [if_neg h12, if_neg h13, dif_pos hα, if_neg hne]
          _ = (bathEta14 C α p_loc) ^ 2 + ∑ p ∈ Finset.univ.erase p_loc, (bathEta14 C α p) ^ 2 := by
              rw [hbath_loc, zero_pow two_ne_zero, zero_add]
          _ = ∑ q : Fin (modes14 n L_circ), (bathEta14 C α q) ^ 2 :=
              Finset.add_sum_erase _ _ (Finset.mem_univ p_loc)
      rw [hloc_val, hrest_val]; ring

lemma chan14_nonempty {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hM : 0 < totalSteps14 n L_circ) (α : Fin 14) : ∃ p : Fin (modes14 n L_circ), chan14 C p = α := by
  by_cases h12 : α = 12
  · subst h12; exact ⟨mainClkMode14 0, (chan14_eq_12_iff C _).mpr rfl⟩
  · by_cases h13 : α = 13
    · subst h13; exact ⟨mainClkMode14 (Fin.last (totalSteps14 n L_circ)), (chan14_eq_13_iff C hM _).mpr rfl⟩
    · have hα : α.val < 12 := by
        have hlt := α.isLt
        have h12' : α.val ≠ 12 := fun h => h12 (Fin.ext h)
        have h13' : α.val ≠ 13 := fun h => h13 (Fin.ext h)
        omega
      refine ⟨locMode14 ⟨α.val, hα⟩, ?_⟩
      rw [chan14_locMode14]; exact Fin.ext rfl

/-- Explicit `eta14` value lemmas on each mode family. -/
lemma eta14_resMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    eta14 C 10 (resMode14 j) = qubitEta14 n L_circ := by
  unfold eta14
  have h12 : (10 : Fin 14) ≠ 12 := by decide
  have h13 : (10 : Fin 14) ≠ 13 := by decide
  have hlt : (10 : Fin 14).val < 12 := by decide
  have hneloc : resMode14 (L_circ := L_circ) j ≠ locMode14 ⟨(10 : Fin 14).val, hlt⟩ := by
    intro h; have h1 := resMode14_lt (L_circ := L_circ) j; rw [h] at h1; simp only [locMode14] at h1; omega
  rw [if_neg h12, if_neg h13, dif_pos hlt, if_neg hneloc]
  unfold bathEta14; rw [if_pos (chan14_resMode14 C j), if_pos (resMode14_lt j)]

lemma eta14_mirMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (j : Fin n) :
    eta14 C 11 (mirMode14 j) = qubitEta14 n L_circ := by
  unfold eta14
  have h12 : (11 : Fin 14) ≠ 12 := by decide
  have h13 : (11 : Fin 14) ≠ 13 := by decide
  have hlt : (11 : Fin 14).val < 12 := by decide
  have hneloc : mirMode14 (L_circ := L_circ) j ≠ locMode14 ⟨(11 : Fin 14).val, hlt⟩ := by
    intro h; have h1 := mirMode14_lt (L_circ := L_circ) j; rw [h] at h1; simp only [locMode14] at h1; omega
  rw [if_neg h12, if_neg h13, dif_pos hlt, if_neg hneloc]
  unfold bathEta14; rw [if_pos (chan14_mirMode14 C j), if_pos (mirMode14_lt j)]

lemma eta14_qMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (j : Fin n) (m : Fin (L_circ + 1)) (rail : Bool) :
    eta14 C (bankOrb14 (C.genBank j m) rail) (qMode14 j m rail) = qubitEta14 n L_circ := by
  unfold eta14
  have hnot := bankOrb14_not_clk (C.genBank j m) rail
  have hlt : (bankOrb14 (C.genBank j m) rail).val < 12 := by
    cases C.genBank j m <;> cases rail <;> decide
  have hneloc : qMode14 j m rail ≠ locMode14 ⟨(bankOrb14 (C.genBank j m) rail).val, hlt⟩ := by
    intro h; have h1 := qMode14_lt j m rail; rw [h] at h1; simp only [locMode14] at h1; omega
  rw [if_neg hnot.2.2.2.2.1, if_neg hnot.2.2.2.2.2, dif_pos hlt, if_neg hneloc]
  unfold bathEta14; rw [if_pos (chan14_qMode14 C j m rail), if_pos (qMode14_lt j m rail)]

lemma eta14_mainClkMode14_mid {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (hr0 : 0 < r.val) (hrM : r.val < totalSteps14 n L_circ) :
    eta14 C (if r.val % 2 = 0 then 4 else 5) (mainClkMode14 r) = clkEta14 C r := by
  set α : Fin 14 := if r.val % 2 = 0 then 4 else 5
  have h12 : α ≠ 12 := by dsimp only [α]; split_ifs <;> decide
  have h13 : α ≠ 13 := by dsimp only [α]; split_ifs <;> decide
  have hlt : α.val < 12 := by dsimp only [α]; split_ifs <;> decide
  have hch : chan14 C (mainClkMode14 r) = α := by
    rw [chan14_mainClkMode14, if_neg (by omega), if_neg (by omega)]
  have hneloc : mainClkMode14 (n := n) (L_circ := L_circ) r ≠ locMode14 ⟨α.val, hlt⟩ := by
    intro h; have := congrArg Fin.val h; simp only [mainClkMode14, locMode14] at this
    have hr := r.isLt; omega
  unfold eta14; rw [if_neg h12, if_neg h13, dif_pos hlt, if_neg hneloc]
  unfold bathEta14
  have h1 : ¬ (mainClkMode14 (n := n) (L_circ := L_circ) r).val < n * qBlockSize14 L_circ := by
    simp [mainClkMode14]
  have h2 : (mainClkMode14 (n := n) (L_circ := L_circ) r).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mainClkMode14]; have := r.isLt; omega
  rw [if_pos hch, if_neg h1, dif_pos h2]
  congr 1; exact Fin.ext (by simp [mainClkMode14])

lemma eta14_mirClkMode14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k w : Fin n) :
    eta14 C (if (n + L_circ + 1 + k.val) % 2 = 0 then 4 else 5) (mirClkMode14 k w) =
      clkEta14 C ⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩ := by
  set α : Fin 14 := if (n + L_circ + 1 + k.val) % 2 = 0 then 4 else 5
  have h12 : α ≠ 12 := by dsimp only [α]; split_ifs <;> decide
  have h13 : α ≠ 13 := by dsimp only [α]; split_ifs <;> decide
  have hlt : α.val < 12 := by dsimp only [α]; split_ifs <;> decide
  have hch : chan14 C (mirClkMode14 k w) = α := chan14_mirClkMode14 C k w
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k.elim0)
  have h3 : (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [mirClkMode14]
    have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
    have : k.val * n + w.val < n * n := by nlinarith
    omega
  have hneloc : mirClkMode14 (L_circ := L_circ) k w ≠ locMode14 ⟨α.val, hlt⟩ := by
    intro h; rw [h] at h3; simp only [locMode14] at h3; omega
  unfold eta14; rw [if_neg h12, if_neg h13, dif_pos hlt, if_neg hneloc]
  unfold bathEta14
  have h1 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val < n * qBlockSize14 L_circ := by
    simp only [mirClkMode14]; omega
  have h2 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mirClkMode14]; omega
  rw [if_pos hch, if_neg h1, dif_neg h2, dif_pos h3, dif_pos hn]
  have hidx : (mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)) = k.val * n + w.val := by
    simp [mirClkMode14]
  have hdiv : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n = k.val := by
    rw [hidx, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, add_zero]
  have hk_lt : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n < n := by
    rw [hdiv]; exact k.isLt
  rw [dif_pos hk_lt]
  congr 1; exact Fin.ext (by simp [hdiv])

/-- Step-indicator for `CZ` steps across the full 3-stage `M`-step protocol. -/
def isCZStep14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (r : Fin (totalSteps14 n L_circ)) : ℤ :=
  if h1 : r.val < n then 0
  else if h2 : r.val < n + L_circ then isCZStep (C.steps ⟨r.val - n, by omega⟩)
  else 0

/-- Running even–odd `CZ` imbalance over the full `M`-step protocol. -/
def czImbalance14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (k : ℕ) : ℤ :=
  ∑ j : Fin k,
    if hj : 2 * j.val + 1 < totalSteps14 n L_circ then
      isCZStep14 C ⟨2 * j.val, by omega⟩ - isCZStep14 C ⟨2 * j.val + 1, hj⟩
    else 0

/-- For any `V : ValidFourteenModeCircuit n L_circ`, the last circuit step `L_circ - 1` (which is even,
    since `L_circ` is odd) cannot be a `CZ` gate because all qubits end in Bank A (`hfin_A`),
    whereas an even-step `CZ` places qubits in Banks C and D. -/
lemma last_step_not_cz {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ) :
    isCZStep (V.circ.steps ⟨L_circ - 1, by have := V.hL_odd; omega⟩) = 0 := by
  have hLpos : 0 < L_circ := by have := V.hL_odd; omega
  let r_last : Fin L_circ := ⟨L_circ - 1, by omega⟩
  cases hstep : V.circ.steps r_last with
  | H _ => rfl
  | T _ => rfl
  | Xfer _ _ _ => rfl
  | CZ j k hne =>
    exfalso
    have hbank := V.circ.hbank_step r_last j
    have hsucc : r_last.succ = Fin.last L_circ := Fin.ext (by simp [r_last]; omega)
    have heven : (r_last.val % 2 == 0) = true := by
      have := V.hL_odd; simp [r_last]; omega
    rw [hsucc, hstep, heven, V.hfin_A j] at hbank
    simp [BankedGate.nextBank] at hbank

/-- If the inner circuit `V.circ` is CZ-balanced (`|czImbalance V.circ k| ≤ 1` for all `2*k ≤ L_circ`),
    then the full 3-stage protocol is automatically CZ-balanced (`|czImbalance14 V.circ k| ≤ 1`
    for all `2*k ≤ totalSteps14 n L_circ`). -/
lemma czImbalance14_le_one_of_balanced {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (hbal : ∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V.circ k| ≤ 1) :
    ∀ k : ℕ, 2 * k ≤ totalSteps14 n L_circ → |czImbalance14 V.circ k| ≤ 1 := by
  intro k hk
  have hn_even := V.hn_even
  have hL_odd := V.hL_odd
  let n2 := n / 2
  have hn_eq : n = 2 * n2 := by omega
  let L2 := (L_circ - 1) / 2
  have hL_eq : L_circ = 2 * L2 + 1 := by omega
  have hterm_eq : ∀ j : Fin k,
      (if hj : 2 * j.val + 1 < totalSteps14 n L_circ then
        isCZStep14 V.circ ⟨2 * j.val, by omega⟩ - isCZStep14 V.circ ⟨2 * j.val + 1, hj⟩
       else 0) =
      if hj : n2 ≤ j.val ∧ j.val < n2 + L2 then
        isCZStep (V.circ.steps ⟨2 * (j.val - n2), by omega⟩) -
        isCZStep (V.circ.steps ⟨2 * (j.val - n2) + 1, by omega⟩)
      else 0 := by
    intro j
    have hjM : 2 * j.val + 1 < totalSteps14 n L_circ := by omega
    rw [dif_pos hjM]
    by_cases h1 : j.val < n2
    · rw [dif_neg (by omega)]
      simp only [isCZStep14]; rw [dif_pos (by omega), dif_pos (by omega), sub_self]
    · by_cases h2 : j.val < n2 + L2
      · rw [dif_pos ⟨by omega, h2⟩]
        simp only [isCZStep14]
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        congr 1
        · congr 2; exact Fin.ext (by dsimp only; omega)
        · congr 2; exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg (by omega)]
        by_cases h3 : j.val = n2 + L2
        · simp only [isCZStep14]
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), sub_zero]
          have hlast_eq : (⟨2 * j.val - n, by omega⟩ : Fin L_circ) = ⟨L_circ - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hlast_eq]; exact last_step_not_cz V
        · simp only [isCZStep14]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), sub_self]
  unfold czImbalance14
  simp_rw [hterm_eq]
  by_cases hk1 : k ≤ n2
  · have h0 : ∑ j : Fin k, (if hj : n2 ≤ j.val ∧ j.val < n2 + L2 then
        isCZStep (V.circ.steps ⟨2 * (j.val - n2), by omega⟩) -
        isCZStep (V.circ.steps ⟨2 * (j.val - n2) + 1, by omega⟩)
      else 0) = 0 := Finset.sum_eq_zero fun j _ => dif_neg (by omega)
    rw [h0]; simp
  · let m := min (k - n2) L2
    have hm_le : 2 * m ≤ L_circ := by omega
    have hsum_eq : ∑ j : Fin k, (if hj : n2 ≤ j.val ∧ j.val < n2 + L2 then
        isCZStep (V.circ.steps ⟨2 * (j.val - n2), by omega⟩) -
        isCZStep (V.circ.steps ⟨2 * (j.val - n2) + 1, by omega⟩)
      else 0) = czImbalance V.circ m := by
      let f : Fin m → Fin k := fun j => ⟨n2 + j.val, by omega⟩
      have hfinj : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [f] at this; omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
        unfold czImbalance
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcond1 : n2 ≤ (f j).val ∧ (f j).val < n2 + L2 := by dsimp [f]; omega
        have hcond2 : 2 * j.val + 1 < L_circ := by omega
        rw [dif_pos hcond1, dif_pos hcond2]
        congr 1
        · congr 2; exact Fin.ext (by dsimp only [f]; omega)
        · congr 2; exact Fin.ext (by dsimp only [f]; omega)
      · intro j _ hjnot
        have hnot : ¬ (n2 ≤ j.val ∧ j.val < n2 + L2) := by
          intro h; apply hjnot; rw [Finset.mem_image]
          refine ⟨⟨j.val - n2, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [f]; omega)⟩
        rw [dif_neg hnot]
    rw [hsum_eq]; exact hbal m hm_le

/-- **Explicit Polynomial Bound on `1 / effKrawtchoukScale14 V.circ` for Balanced Circuits**:
    Whenever the inner circuit `V.circ` has `|czImbalance V.circ k| ≤ 1` for all `2*k ≤ L_circ`,
    `1 / effKrawtchoukScale14 V.circ ≤ 4 * (n+1) * (M+1)^4 * (8n(L_circ+1) + 8n + 4)^6`. -/
theorem effKrawtchoukScale14_inv_poly_of_balanced {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (hbal : ∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V.circ k| ≤ 1) :
    1 / effKrawtchoukScale14 V.circ ≤
      4 * ((n + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ + 1 : ℕ) : ℝ) ^ 4 *
        ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ) ^ 6 := by
  have hbal14 := czImbalance14_le_one_of_balanced V hbal
  set L := totalSteps14 n L_circ
  set M : ℝ := ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by
    show (1 : ℝ) ≤ ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ 8 * n * (L_circ + 1) + 8 * n + 4)
  have hη2 : (qubitEta14 n L_circ) ^ 2 = M⁻¹ := by
    unfold qubitEta14; rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hM_pos)]
  have hstep_sq : ∀ r : Fin L,
      (stepAlpha14 (qubitEta14 n L_circ) V.circ r) ^ 2 = M ^ (-(2 * (1 + isCZStep14 V.circ r))) := by
    intro r; unfold stepAlpha14 isCZStep14
    split_ifs with h1 h2
    · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · cases h : V.circ.steps ⟨r.val - n, by omega⟩ <;> simp only [stepAlpha, isCZStep]
      · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
      · rw [← pow_mul, show 4 * 2 = 2 * 4 from rfl, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
    · rw [← pow_mul, pow_mul, hη2, inv_pow]; norm_num [_root_.zpow_neg]
  have heven_rec : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      (clkEtaRaw14 V.circ ⟨2 * k, by omega⟩) ^ 2 =
        (∏ j : Fin k,
          (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
          (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
        M ^ (-(2 * czImbalance14 V.circ k)) := by
    intro k hk
    induction k with
    | zero => simp [clkEtaRaw14, czImbalance14]
    | succ k ih =>
      have hk_prev : 2 * k ≤ L := by omega
      have h2k_lt : 2 * k < L := by omega
      have h2k1_lt : 2 * k + 1 < L := by omega
      have hstep1 : clkEtaRaw14 V.circ ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            (clkEtaRaw14 V.circ ⟨2 * k, by omega⟩ * stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k, h2k_lt⟩) := by
        dsimp only [clkEtaRaw14]; rw [dif_pos h2k_lt]
      have hstep2 : clkEtaRaw14 V.circ ⟨2 * (k + 1), by omega⟩ =
          Real.sqrt (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
            (clkEtaRaw14 V.circ ⟨2 * k + 1, by omega⟩ * stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k + 1, h2k1_lt⟩) := by
        have heq : (⟨2 * (k + 1), by omega⟩ : Fin (L + 1)) = ⟨(2 * k + 1) + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]; dsimp only [clkEtaRaw14]; rw [dif_pos h2k1_lt]
      have hsq2 : (clkEtaRaw14 V.circ ⟨2 * (k + 1), by omega⟩) ^ 2 =
          ((((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
            (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ))) *
          ((stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k, h2k_lt⟩) ^ 2 /
            (stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k + 1, h2k1_lt⟩) ^ 2) *
          (clkEtaRaw14 V.circ ⟨2 * k, by omega⟩) ^ 2 := by
        rw [hstep2, div_pow, Real.sq_sqrt (by positivity), mul_pow, hstep1, div_pow,
            Real.sq_sqrt (by positivity), mul_pow]
        have h1 : (clkEtaRaw14 V.circ ⟨2 * k, by omega⟩) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (clkEtaRaw14_pos V.circ _))
        have h2 : (stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k, h2k_lt⟩) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (ne_of_gt (stepAlpha14_pos (qubitEta14_pos n L_circ) V.circ _))
        have h3 : (stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k + 1, h2k1_lt⟩) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (ne_of_gt (stepAlpha14_pos (qubitEta14_pos n L_circ) V.circ _))
        have h4 : (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≠ 0 := by
          have h4a : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h4b : ((L - 2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : L - 2 * k ≠ 0)
          exact mul_ne_zero h4a h4b
        field_simp
      rw [hsq2, ih hk_prev, hstep_sq ⟨2 * k, h2k_lt⟩, hstep_sq ⟨2 * k + 1, h2k1_lt⟩,
          ← zpow_sub₀ (ne_of_gt hM_pos), Fin.prod_univ_castSucc]
      have himb : czImbalance14 V.circ (k + 1) = czImbalance14 V.circ k +
          (isCZStep14 V.circ ⟨2 * k, h2k_lt⟩ - isCZStep14 V.circ ⟨2 * k + 1, h2k1_lt⟩) := by
        unfold czImbalance14; rw [Fin.sum_univ_castSucc]
        have h2k1_lt' : 2 * k + 1 < totalSteps14 n L_circ := h2k1_lt
        simp only [Fin.val_last, Fin.val_castSucc, dif_pos h2k1_lt']
      have hpow_rhs : M ^ (-(2 * czImbalance14 V.circ (k + 1))) =
          M ^ (-(2 * czImbalance14 V.circ k)) *
          M ^ (-(2 * (isCZStep14 V.circ ⟨2 * k, h2k_lt⟩ - isCZStep14 V.circ ⟨2 * k + 1, h2k1_lt⟩))) := by
        rw [himb, mul_add, neg_add, zpow_add₀ (ne_of_gt hM_pos)]
      have hexp_eq : -(2 * (1 + isCZStep14 V.circ ⟨2 * k, h2k_lt⟩)) -
          -(2 * (1 + isCZStep14 V.circ ⟨2 * k + 1, h2k1_lt⟩)) =
          -(2 * (isCZStep14 V.circ ⟨2 * k, h2k_lt⟩ - isCZStep14 V.circ ⟨2 * k + 1, h2k1_lt⟩)) := by ring
      rw [hpow_rhs, hexp_eq]; simp only [Fin.val_last, Fin.val_castSucc]; ring
  have hprod_upper : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      (∏ j : Fin k,
        (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hprev := ih (by omega)
      have hfactor : (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≤
          ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((L - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 2 * k)
        rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos1]
        have hle1 : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (k + 1) + 1)
        have hle2 : ((L - (2 * k + 1) : ℕ) : ℝ) ≤ ((L - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : L - (2 * k + 1) ≤ L - 2 * k)
        have hprod : ((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ) ≤
            ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) := mul_le_mul hle1 hle2 (by positivity) (by positivity)
        nlinarith
      calc _ ≤ ((2 * k + 1 : ℕ) : ℝ) * (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul hprev hfactor (by positivity) (by positivity)
        _ = ((2 * (k + 1) + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ (by positivity)
  have hprod_lower : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      ((L - 2 * k + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
      (∏ j : Fin k,
        (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
        (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) := by
    intro k hk; induction k with
    | zero => simp; rw [div_self (by positivity)]
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      have hprev := ih (by omega)
      have hfactor : ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L - 2 * k + 1 : ℕ) : ℝ) ≤
          (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) /
          (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) := by
        have hpos1 : (0 : ℝ) < ((L - 2 * k + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) := by
          apply mul_pos <;> exact_mod_cast (by omega : 0 < _)
        rw [div_le_div_iff₀ hpos1 hpos2]
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
        have h2 : ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ) ≤
            ((L - (2 * k + 1) : ℕ) : ℝ) * ((L - 2 * k + 1 : ℕ) : ℝ) := by
          have ha : L - 2 * (k + 1) + 1 = L - (2 * k + 1) := by omega
          rw [ha]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : L - 2 * k ≤ L - 2 * k + 1)) (by positivity)
        calc ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ))
            = ((2 * k + 1 : ℕ) : ℝ) * (((L - 2 * (k + 1) + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) := by ring
          _ ≤ ((2 * k + 2 : ℕ) : ℝ) * (((L - (2 * k + 1) : ℕ) : ℝ) * ((L - 2 * k + 1 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (((2 * k + 2 : ℕ) : ℝ) * ((L - (2 * k + 1) : ℕ) : ℝ)) * ((L - 2 * k + 1 : ℕ) : ℝ) := by ring
      calc ((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
          = (((L - 2 * k + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) *
            (((L - 2 * (k + 1) + 1 : ℕ) : ℝ) / ((L - 2 * k + 1 : ℕ) : ℝ)) := by
            have hne : ((L - 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ _ := mul_le_mul hprev hfactor (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
  have hM_zpow_bounds : ∀ (k : ℕ) (hk : 2 * k ≤ L),
      M ^ (-2 : ℤ) ≤ M ^ (-(2 * czImbalance14 V.circ k)) ∧ M ^ (-(2 * czImbalance14 V.circ k)) ≤ M ^ (2 : ℤ) := by
    intro k hk; have h1 := abs_le.mp (hbal14 k hk)
    exact ⟨zpow_le_zpow_right₀ hM_ge1 (by omega), zpow_le_zpow_right₀ hM_ge1 (by omega)⟩
  have hterm_le : ∀ r : Fin (L + 1), (clkEtaRaw14 V.circ r) ^ 2 ≤ ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
    intro r
    by_cases heven : r.val % 2 = 0
    · let k := r.val / 2
      have hr_eq : r = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hr_eq, heven_rec k (by omega)]
      have hp_le : _ ≤ ((L + 1 : ℕ) : ℝ) :=
        le_trans (hprod_upper k (by omega)) (by exact_mod_cast (by omega : 2 * k + 1 ≤ L + 1))
      have hL1_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
      calc _ ≤ ((L + 1 : ℕ) : ℝ) * M ^ (2 : ℤ) :=
            mul_le_mul hp_le (hM_zpow_bounds k (by omega)).2 (by positivity) (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) * M ^ 2 := by norm_cast
        _ ≤ ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
            have hL3 : ((L + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 3 := by
              calc ((L + 1 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ ((L + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hL1_ge1 (by norm_num)
            exact mul_le_mul hL3 (pow_le_pow_right₀ hM_ge1 (by norm_num)) (by positivity) (by positivity)
    · let k := r.val / 2
      have h2k_lt : 2 * k < L := by omega
      have hr_eq : r = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hr_eq]
      have hstep1 : clkEtaRaw14 V.circ ⟨2 * k + 1, by omega⟩ =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            (clkEtaRaw14 V.circ ⟨2 * k, by omega⟩ * stepAlpha14 (qubitEta14 n L_circ) V.circ ⟨2 * k, h2k_lt⟩) := by
        dsimp only [clkEtaRaw14]; rw [dif_pos h2k_lt]
      rw [hstep1, div_pow, Real.sq_sqrt (by positivity), mul_pow, heven_rec k (by omega), hstep_sq ⟨2 * k, h2k_lt⟩]
      have hnum_le : (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) ≤ ((L + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ L + 1)
        have h2 : ((L - 2 * k : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L - 2 * k ≤ L + 1)
        nlinarith
      have hprod_ge : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ _ :=
        le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ L - 2 * k + 1)) (by positivity))
          (hprod_lower k (by omega))
      have hstep_ge : M ^ (-4 : ℤ) ≤ M ^ (-(2 * (1 + isCZStep14 V.circ ⟨2 * k, h2k_lt⟩))) := by
        apply zpow_le_zpow_right₀ hM_ge1
        unfold isCZStep14; split_ifs with h1 h2
        · omega
        · cases V.circ.steps ⟨2 * k - n, by dsimp only at h1 h2; omega⟩ <;> simp [isCZStep]
        · omega
      have hden_ge : (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ) ≤
          (∏ j : Fin k,
            (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
            (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
          M ^ (-(2 * czImbalance14 V.circ k)) * M ^ (-(2 * (1 + isCZStep14 V.circ ⟨2 * k, h2k_lt⟩))) := by
        have h1 : (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-2 : ℤ) ≤
            (∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
            M ^ (-(2 * czImbalance14 V.circ k)) :=
          mul_le_mul hprod_ge (hM_zpow_bounds k (by omega)).1 (by positivity)
            (Finset.prod_nonneg fun j _ => by positivity)
        have h2 := mul_le_mul h1 hstep_ge (by positivity) (by positivity)
        have h3 : (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-2 : ℤ) * M ^ (-4 : ℤ) =
            (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ) := by
          rw [mul_assoc, ← zpow_add₀ (ne_of_gt hM_pos)]; norm_num
        rwa [h3] at h2
      have hden_pos : 0 < (1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ) := by positivity
      calc (((2 * k + 1 : ℕ) : ℝ) * ((L - 2 * k : ℕ) : ℝ)) /
            ((∏ j : Fin k,
              (((2 * j.val + 2 : ℕ) : ℝ) * ((L - (2 * j.val + 1) : ℕ) : ℝ)) /
              (((2 * j.val + 1 : ℕ) : ℝ) * ((L - 2 * j.val : ℕ) : ℝ))) *
            M ^ (-(2 * czImbalance14 V.circ k)) * M ^ (-(2 * (1 + isCZStep14 V.circ ⟨2 * k, h2k_lt⟩))))
          ≤ ((L + 1 : ℕ) : ℝ) ^ 2 / ((1 / ((L + 1 : ℕ) : ℝ)) * M ^ (-6 : ℤ)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = ((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6 := by
            rw [_root_.zpow_neg, show (6 : ℤ) = (6 : ℕ) from rfl, zpow_natCast]
            have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hM6 : M ^ 6 ≠ 0 := by positivity
            field_simp
  unfold effKrawtchoukScale14
  rw [one_div_one_div]
  have hsum_le : ∑ s : Fin (L + 1), (clkEtaRaw14 V.circ s) ^ 2 ≤ ((L + 1 : ℕ) : ℝ) ^ 4 * M ^ 6 := by
    calc ∑ s : Fin (L + 1), (clkEtaRaw14 V.circ s) ^ 2
        ≤ ∑ _s : Fin (L + 1), (((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6) := Finset.sum_le_sum fun s _ => hterm_le s
      _ = ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) ^ 3 * M ^ 6) := by simp [nsmul_eq_mul]
      _ = ((L + 1 : ℕ) : ℝ) ^ 4 * M ^ 6 := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ))
  calc 4 * ((n + 1 : ℕ) : ℝ) * ∑ s : Fin (L + 1), (clkEtaRaw14 V.circ s) ^ 2
      ≤ 4 * ((n + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) ^ 4 * M ^ 6) := hmul
    _ = 4 * ((n + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 4 * M ^ 6 := by ring

/-! ## Part 6A: Left-Ordered Expansion of `fixedImpurity14`, 3-Stage Resonance Uniqueness & Exact JW Hopping -/

/-- Exact left-ordered form of `fixedImpurity14 u_in u_out η` whenever the 4 clock channels
    `{4, 5, 12, 13}` have supports disjoint from the 10 data/reservoir channels `{0..3, 6..11}`
    and Banks A/C `{0,1,6,7}` have supports disjoint from Banks B/D `{2,3,8,9}`. -/
lemma fixedImpurity14_left_form {N : ℕ} (u_in u_out : ℝ) (η : Fin 14 → Fin N → ℂ)
    (hdisj : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ (q : Fin 14), (q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 12 ∧ q ≠ 13) →
      ∀ p : Fin N, η c p ≠ 0 → η q p = 0)
    (hAC_BD : ∀ (a : Fin 14), (a = 0 ∨ a = 1 ∨ a = 6 ∨ a = 7) →
      ∀ (b : Fin 14), (b = 2 ∨ b = 3 ∨ b = 8 ∨ b = 9) →
      ∀ p : Fin N, η a p ≠ 0 → η b p = 0) :
    let d1   := dressedAnnihilate (η 0)
    let d2   := dressedAnnihilate (η 1)
    let d3   := dressedAnnihilate (η 2)
    let d4   := dressedAnnihilate (η 3)
    let d5   := dressedAnnihilate (η 4)
    let d6   := dressedAnnihilate (η 5)
    let d7   := dressedAnnihilate (η 6)
    let d8   := dressedAnnihilate (η 7)
    let d9   := dressedAnnihilate (η 8)
    let d10  := dressedAnnihilate (η 9)
    let d0   := dressedAnnihilate (η 10)
    let d0'  := dressedAnnihilate (η 11)
    let din  := dressedAnnihilate (η 12)
    let dout := dressedAnnihilate (η 13)
    let opInit := d1ᴴ * d0 + d0ᴴ * d1 + d2ᴴ * d0' + d0'ᴴ * d2
    let opH  := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (d1ᴴ * d1 - d2ᴴ * d2 + d1ᴴ * d2 + d2ᴴ * d1)
    let opT  := d3ᴴ * d3 + Complex.exp (I * (Real.pi / 4 : ℂ)) • (d4ᴴ * d4)
    let opTd := d3ᴴ * d3 + Complex.exp (-(I * (Real.pi / 4 : ℂ))) • (d4ᴴ * d4)
    let opXf := (d3ᴴ * d1 + d4ᴴ * d2 + d1ᴴ * d3 + d2ᴴ * d4) +
                (d7ᴴ * d1 + d8ᴴ * d2 + d1ᴴ * d7 + d2ᴴ * d8) +
                (d9ᴴ * d3 + d10ᴴ * d4 + d3ᴴ * d9 + d4ᴴ * d10)
    let opCZ  := d7ᴴ * d1 * (d9ᴴ * d3 + d10ᴴ * d4) + d8ᴴ * d2 * (d9ᴴ * d3 - d10ᴴ * d4)
    let opCZd := d1ᴴ * d7 * (d3ᴴ * d9 + d4ᴴ * d10) + d2ᴴ * d8 * (d3ᴴ * d9 - d4ᴴ * d10)
    fixedImpurity14 u_in u_out η =
      (d6ᴴ * d5 * (opInit + opH + opT + opXf + opCZ) +
       d5ᴴ * d6 * (opInit + opH + opTd + opXf + opCZd)) +
      ((u_in : ℂ) • (d6ᴴ * din * opInit) + (u_out : ℂ) • (doutᴴ * d5 * opInit) +
       ((u_in : ℂ) • (dinᴴ * d6 * opInit) + (u_out : ℂ) • (d5ᴴ * dout * opInit))) := by
  intro d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d0 d0' din dout opInit opH opT opTd opXf opCZ opCZd
  have hcomm_clk : ∀ (c1 c2 : Fin 14),
      (c1 = 4 ∨ c1 = 5 ∨ c1 = 12 ∨ c1 = 13) → (c2 = 4 ∨ c2 = 5 ∨ c2 = 12 ∨ c2 = 13) →
      ∀ (a b : Fin 14), (a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 12 ∧ a ≠ 13) → (b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 12 ∧ b ≠ 13) →
      ((dressedAnnihilate (η a))ᴴ * dressedAnnihilate (η b)) *
        ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2)) =
      ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2)) *
        ((dressedAnnihilate (η a))ᴴ * dressedAnnihilate (η b)) :=
    fun c1 c2 hc1 hc2 a b ha hb => (dressedHop_comm_of_disjoint (η c1) (η c2) (η a) (η b)
      (fun p hp => ⟨hdisj c1 hc1 a ha p hp, hdisj c1 hc1 b hb p hp⟩)
      (fun p hp => ⟨hdisj c2 hc2 a ha p hp, hdisj c2 hc2 b hb p hp⟩)).symm
  have hcomm_add : ∀ {C A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      A * C = C * A → B * C = C * B → (A + B) * C = C * (A + B) := by
    intro C A B hA hB; rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  have hcomm_sub : ∀ {C A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      A * C = C * A → B * C = C * B → (A - B) * C = C * (A - B) := by
    intro C A B hA hB; rw [Matrix.sub_mul, Matrix.mul_sub, hA, hB]
  have hcomm_smul : ∀ {C A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (s : ℂ),
      A * C = C * A → (s • A) * C = C * (s • A) := by
    intro C A s hA; rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  have hcomm_mul : ∀ {C A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ},
      A * C = C * A → B * C = C * B → (A * B) * C = C * (A * B) := by
    intro C A B hA hB; rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hop_adj : ∀ (a b : Fin 14),
      ((dressedAnnihilate (η a))ᴴ * dressedAnnihilate (η b))ᴴ =
      (dressedAnnihilate (η b))ᴴ * dressedAnnihilate (η a) := fun a b => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hopInit_adj : opInitᴴ = opInit := by
    have h4 : ∀ (a b c d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        b + a + d + c = a + b + c + d := fun a b c d => by abel
    dsimp only [opInit, d0, d0', d1, d2]
    simp only [Matrix.conjTranspose_add, hop_adj]
    exact h4 _ _ _ _
  have hopH_adj : opHᴴ = opH := by
    have h4 : ∀ (a b c d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        a - b + d + c = a - b + c + d := fun a b c d => by abel
    dsimp only [opH, d1, d2]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    apply congrArg (((1 / Real.sqrt 2 : ℝ) : ℂ) • ·)
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hop_adj]
    exact h4 _ _ _ _
  have hopT_adj : opTᴴ = opTd := by
    dsimp only [opT, opTd, d3, d4]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hop_adj, hop_adj,
        Complex.star_def, ← Complex.exp_conj]
    congr 2; simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  have hopXf_adj : opXfᴴ = opXf := by
    have h4 : ∀ (a b c d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
        b + d + a + c = a + c + b + d := fun a b c d => by abel
    dsimp only [opXf, d1, d2, d3, d4, d7, d8, d9, d10]
    simp only [Matrix.conjTranspose_add, hop_adj]
    rw [h4 ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 0))
           ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 2))
           ((dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 1))
           ((dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 3)),
        h4 ((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0))
           ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6))
           ((dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1))
           ((dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)),
        h4 ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2))
           ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8))
           ((dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3))
           ((dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9))]
  have hopCZ_adj : opCZᴴ = opCZd := by
    have hAB : ∀ (a1 a2 b1 b2 : Fin 14),
        (a1 = 0 ∨ a1 = 1 ∨ a1 = 6 ∨ a1 = 7) → (a2 = 0 ∨ a2 = 1 ∨ a2 = 6 ∨ a2 = 7) →
        (b1 = 2 ∨ b1 = 3 ∨ b1 = 8 ∨ b1 = 9) → (b2 = 2 ∨ b2 = 3 ∨ b2 = 8 ∨ b2 = 9) →
        ((dressedAnnihilate (η b1))ᴴ * dressedAnnihilate (η b2)) *
          ((dressedAnnihilate (η a1))ᴴ * dressedAnnihilate (η a2)) =
        ((dressedAnnihilate (η a1))ᴴ * dressedAnnihilate (η a2)) *
          ((dressedAnnihilate (η b1))ᴴ * dressedAnnihilate (η b2)) :=
      fun a1 a2 b1 b2 ha1 ha2 hb1 hb2 => (dressedHop_comm_of_disjoint (η a1) (η a2) (η b1) (η b2)
        (fun p hp => ⟨hAC_BD a1 ha1 b1 hb1 p hp, hAC_BD a1 ha1 b2 hb2 p hp⟩)
        (fun p hp => ⟨hAC_BD a2 ha2 b1 hb1 p hp, hAC_BD a2 ha2 b2 hb2 p hp⟩)).symm
    have hterm1 : (((dressedAnnihilate (η 6))ᴴ * dressedAnnihilate (η 0)) *
        ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) +
         (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)))ᴴ =
        ((dressedAnnihilate (η 0))ᴴ * dressedAnnihilate (η 6)) *
        ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) +
         (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, hop_adj, hop_adj, hop_adj,
          Matrix.add_mul, Matrix.mul_add,
          hAB 0 6 2 8 (by decide) (by decide) (by decide) (by decide),
          hAB 0 6 3 9 (by decide) (by decide) (by decide) (by decide)]
    have hterm2 : (((dressedAnnihilate (η 7))ᴴ * dressedAnnihilate (η 1)) *
        ((dressedAnnihilate (η 8))ᴴ * dressedAnnihilate (η 2) -
         (dressedAnnihilate (η 9))ᴴ * dressedAnnihilate (η 3)))ᴴ =
        ((dressedAnnihilate (η 1))ᴴ * dressedAnnihilate (η 7)) *
        ((dressedAnnihilate (η 2))ᴴ * dressedAnnihilate (η 8) -
         (dressedAnnihilate (η 3))ᴴ * dressedAnnihilate (η 9)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hop_adj, hop_adj, hop_adj,
          Matrix.sub_mul, Matrix.mul_sub,
          hAB 1 7 2 8 (by decide) (by decide) (by decide) (by decide),
          hAB 1 7 3 9 (by decide) (by decide) (by decide) (by decide)]
    dsimp only [opCZ, opCZd, d1, d2, d3, d4, d7, d8, d9, d10]
    rw [Matrix.conjTranspose_add, hterm1, hterm2]
  have hcomm_opInit : ∀ (c1 c2 : Fin 14),
      (c1 = 4 ∨ c1 = 5 ∨ c1 = 12 ∨ c1 = 13) → (c2 = 4 ∨ c2 = 5 ∨ c2 = 12 ∨ c2 = 13) →
      opInit * ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2)) =
        ((dressedAnnihilate (η c1))ᴴ * dressedAnnihilate (η c2)) * opInit := fun c1 c2 hc1 hc2 =>
    hcomm_add (hcomm_add (hcomm_add
      (hcomm_clk c1 c2 hc1 hc2 0 10 (by decide) (by decide))
      (hcomm_clk c1 c2 hc1 hc2 10 0 (by decide) (by decide)))
      (hcomm_clk c1 c2 hc1 hc2 1 11 (by decide) (by decide)))
      (hcomm_clk c1 c2 hc1 hc2 11 1 (by decide) (by decide))
  have hcomm_bulk : (opInit + opH + opTd + opXf + opCZd) * (d5ᴴ * d6) =
      (d5ᴴ * d6) * (opInit + opH + opTd + opXf + opCZd) := by
    have h4 : (4 : Fin 14) = 4 ∨ (4 : Fin 14) = 5 ∨ (4 : Fin 14) = 12 ∨ (4 : Fin 14) = 13 := by decide
    have h5 : (5 : Fin 14) = 4 ∨ (5 : Fin 14) = 5 ∨ (5 : Fin 14) = 12 ∨ (5 : Fin 14) = 13 := by decide
    refine hcomm_add (hcomm_add (hcomm_add (hcomm_add (hcomm_opInit 4 5 h4 h5) ?_) ?_) ?_) ?_
    · exact hcomm_smul _ (hcomm_add (hcomm_add (hcomm_sub
        (hcomm_clk 4 5 h4 h5 0 0 (by decide) (by decide))
        (hcomm_clk 4 5 h4 h5 1 1 (by decide) (by decide)))
        (hcomm_clk 4 5 h4 h5 0 1 (by decide) (by decide)))
        (hcomm_clk 4 5 h4 h5 1 0 (by decide) (by decide)))
    · exact hcomm_add (hcomm_clk 4 5 h4 h5 2 2 (by decide) (by decide))
        (hcomm_smul _ (hcomm_clk 4 5 h4 h5 3 3 (by decide) (by decide)))
    · exact hcomm_add (hcomm_add
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_clk 4 5 h4 h5 2 0 (by decide) (by decide))
          (hcomm_clk 4 5 h4 h5 3 1 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 0 2 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 1 3 (by decide) (by decide)))
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_clk 4 5 h4 h5 6 0 (by decide) (by decide))
          (hcomm_clk 4 5 h4 h5 7 1 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 0 6 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 1 7 (by decide) (by decide))))
        (hcomm_add (hcomm_add (hcomm_add
          (hcomm_clk 4 5 h4 h5 8 2 (by decide) (by decide))
          (hcomm_clk 4 5 h4 h5 9 3 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 2 8 (by decide) (by decide)))
          (hcomm_clk 4 5 h4 h5 3 9 (by decide) (by decide)))
    · exact hcomm_add
        (hcomm_mul (hcomm_clk 4 5 h4 h5 0 6 (by decide) (by decide))
          (hcomm_add (hcomm_clk 4 5 h4 h5 2 8 (by decide) (by decide))
                     (hcomm_clk 4 5 h4 h5 3 9 (by decide) (by decide))))
        (hcomm_mul (hcomm_clk 4 5 h4 h5 1 7 (by decide) (by decide))
          (hcomm_sub (hcomm_clk 4 5 h4 h5 2 8 (by decide) (by decide))
                     (hcomm_clk 4 5 h4 h5 3 9 (by decide) (by decide))))
  have hbulk_adj : (d6ᴴ * d5 * (opInit + opH + opT + opXf + opCZ))ᴴ =
      d5ᴴ * d6 * (opInit + opH + opTd + opXf + opCZd) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        hopInit_adj, hopH_adj, hopT_adj, hopXf_adj, hopCZ_adj, hop_adj, hcomm_bulk]
  have hend_adj : ((u_in : ℂ) • (d6ᴴ * din * opInit) + (u_out : ℂ) • (doutᴴ * d5 * opInit))ᴴ =
      (u_in : ℂ) • (dinᴴ * d6 * opInit) + (u_out : ℂ) • (d5ᴴ * dout * opInit) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        Matrix.conjTranspose_mul (d6ᴴ * din) opInit, Matrix.conjTranspose_mul (doutᴴ * d5) opInit,
        hopInit_adj, hop_adj 5 12, hop_adj 13 4,
        hcomm_opInit 12 5 (by decide) (by decide),
        hcomm_opInit 4 13 (by decide) (by decide)]
  unfold fixedImpurity14
  exact congrArg₂ (· + ·)
    (congrArg (d6ᴴ * d5 * (opInit + opH + opT + opXf + opCZ) + ·) hbulk_adj)
    (congrArg (((u_in : ℂ) • (d6ᴴ * din * opInit) + (u_out : ℂ) • (doutᴴ * d5 * opInit)) + ·) hend_adj)

/-! ### 3-Stage Opposite-Parity Step-Difference Uniqueness Lemmas -/

/-- **2-Body Step-Difference Uniqueness**: For any opposite-parity pair of steps `(r, s)`
    not equal to `(0, M)` or `(M, 0)`, if at most 1 qubit has `regVar14 V.circ r l ≠ regVar14 V.circ s l`,
    then `r` and `s` are strictly adjacent (`s = r + 1 ∨ r = s + 1`). -/
lemma step_diff_card_2body {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1))
    (hpar : r.val % 2 ≠ s.val % 2)
    (hnot0M : ¬ (r.val = 0 ∧ s.val = totalSteps14 n L_circ))
    (hnotM0 : ¬ (r.val = totalSteps14 n L_circ ∧ s.val = 0))
    (hcard : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l).card ≤ 1) :
    s.val = r.val + 1 ∨ r.val = s.val + 1 := by
  have hmain : ∀ a b : Fin (totalSteps14 n L_circ + 1),
      a.val % 2 ≠ b.val % 2 → a.val < b.val →
      ¬ (a.val = 0 ∧ b.val = totalSteps14 n L_circ) →
      (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l).card ≤ 1 →
      b.val = a.val + 1 := by
    intro a b hab_par hab_lt hnot_end hle1
    by_contra hne
    have hdist : a.val + 3 ≤ b.val := by omega
    have hge2 : 2 ≤ (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l).card := by
      have hpair : ∀ (l1 l2 : Fin n), l1 ≠ l2 →
          regVar14 V.circ a l1 ≠ regVar14 V.circ b l1 →
          regVar14 V.circ a l2 ≠ regVar14 V.circ b l2 →
          2 ≤ (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l).card := by
        intro l1 l2 h12 hd1 hd2
        have hsub : ({l1, l2} : Finset (Fin n)) ⊆
            Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l := by
          intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hl with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair h12] at hc; exact hc
      by_cases ha1 : a.val < n
      · by_cases hb1 : b.val ≤ n
        · -- Stage 1 to Stage 1: a + 3 ≤ b ≤ n, so l1 = a and l2 = a + 1 both differ
          let l1 : Fin n := ⟨a.val, ha1⟩
          let l2 : Fin n := ⟨a.val + 1, by omega⟩
          refine hpair l1 l2 (fun h => by have := congrArg Fin.val h; simp [l1, l2] at this) ?_ ?_
          · unfold regVar14
            by_cases hbn : b.val < n
            · rw [if_pos ha1, if_neg (by simp [l1]), if_pos hbn, if_pos (by simp [l1]; omega)]
              exact hVar14_ne_qVar14 _ _ _
            · have hb_eq : b.val = n := by omega
              rw [if_pos ha1, if_neg (by simp [l1]), if_neg hbn, dif_pos (by omega)]
              exact hVar14_ne_qVar14 _ _ _
          · unfold regVar14
            by_cases hbn : b.val < n
            · rw [if_pos ha1, if_neg (by simp [l2]), if_pos hbn, if_pos (by simp [l2]; omega)]
              exact hVar14_ne_qVar14 _ _ _
            · have hb_eq : b.val = n := by omega
              rw [if_pos ha1, if_neg (by simp [l2]), if_neg hbn, dif_pos (by omega)]
              exact hVar14_ne_qVar14 _ _ _
        · by_cases hb2 : b.val ≤ n + L_circ
          · -- Stage 1 to Stage 2
            by_cases han : a.val + 1 < n
            · let l1 : Fin n := ⟨a.val, ha1⟩
              let l2 : Fin n := ⟨a.val + 1, han⟩
              refine hpair l1 l2 (fun h => by have := congrArg Fin.val h; simp [l1, l2] at this) ?_ ?_
              · unfold regVar14
                rw [if_pos ha1, if_neg (by simp [l1]), if_neg (by omega), dif_pos hb2]
                exact hVar14_ne_qVar14 _ _ _
              · unfold regVar14
                rw [if_pos ha1, if_neg (by simp [l2]), if_neg (by omega), dif_pos hb2]
                exact hVar14_ne_qVar14 _ _ _
            · -- a = n - 1, b = n + t with t ≥ 2: use V.hinit_circ_sep!
              have ha_eq : a.val = n - 1 := by omega
              let t : Fin (L_circ + 1) := ⟨b.val - n, by omega⟩
              obtain ⟨j, hj_lt, hj_ne⟩ := V.hinit_circ_sep t (by dsimp [t]; omega)
              let l2 : Fin n := ⟨a.val, ha1⟩
              refine hpair j l2 (fun h => by have := congrArg Fin.val h; simp [l2] at this; omega) ?_ ?_
              · unfold regVar14
                rw [if_pos ha1, if_pos (by omega), if_neg (by omega), dif_pos hb2]
                intro h
                have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (j, 0) (j, V.circ.genOf t j) h)).2
                exact hj_ne (congrArg Fin.val hm.symm)
              · unfold regVar14
                rw [if_pos ha1, if_neg (by simp [l2]), if_neg (by omega), dif_pos hb2]
                exact hVar14_ne_qVar14 _ _ _
          · -- Stage 1 to Stage 3: a < n, n + L_circ < b
            let k := b.val - (n + L_circ)
            have hk_pos : 1 ≤ k := by omega
            have hk_le : k ≤ n := by have := b.isLt; unfold totalSteps14 at this; omega
            have hdiff_lt : ∀ l : Fin n, l.val < min a.val k →
                regVar14 V.circ a l ≠ regVar14 V.circ b l := by
              intro l hl; unfold regVar14
              rw [if_pos ha1, if_pos (by omega), if_neg (by omega), dif_neg hb2, if_pos (by omega)]
              exact (hVar14_ne_qVar14 _ _ _).symm
            have hdiff_ge : ∀ l : Fin n, max a.val k ≤ l.val →
                regVar14 V.circ a l ≠ regVar14 V.circ b l := by
              intro l hl; unfold regVar14
              rw [if_pos ha1, if_neg (by omega), if_neg (by omega), dif_neg hb2, if_neg (by omega)]
              exact hVar14_ne_qVar14 _ _ _
            have htot_ge2 : 2 ≤ min a.val k + (n - max a.val k) := by
              by_cases hak : a.val ≤ k
              · have hM_odd : totalSteps14 n L_circ % 2 = 1 := by
                  unfold totalSteps14; have := V.hL_odd; omega
                by_contra hlt2
                have hcases : (a.val = 0 ∧ k = n) ∨ (a.val = 0 ∧ k = n - 1) ∨ (a.val = 1 ∧ k = n) := by omega
                rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hnot_end ⟨h1, by unfold totalSteps14; omega⟩
                · apply hab_par; have hb_eq : b.val = totalSteps14 n L_circ - 1 := by unfold totalSteps14; omega
                  omega
                · apply hab_par; have hb_eq : b.val = totalSteps14 n L_circ := by unfold totalSteps14; omega
                  omega
              · omega
            by_cases h1 : 2 ≤ min a.val k
            · refine hpair ⟨0, by omega⟩ ⟨1, by omega⟩
                (fun h => by have := congrArg Fin.val h; simp at this)
                (hdiff_lt _ (by dsimp only; omega)) (hdiff_lt _ (by dsimp only; omega))
            · by_cases h2 : 1 ≤ min a.val k
              · refine hpair ⟨0, by omega⟩ ⟨max a.val k, by omega⟩
                  (fun h => by have := congrArg Fin.val h; simp at this; omega)
                  (hdiff_lt _ (by dsimp only; omega)) (hdiff_ge _ (by dsimp only; omega))
              · refine hpair ⟨max a.val k, by omega⟩ ⟨max a.val k + 1, by omega⟩
                  (fun h => by have := congrArg Fin.val h; simp at this)
                  (hdiff_ge _ (by dsimp only; omega)) (hdiff_ge _ (by dsimp only; omega))
      · by_cases ha2 : a.val ≤ n + L_circ
        · by_cases hb2 : b.val ≤ n + L_circ
          · -- Stage 2 to Stage 2: use V.circ.hthree_step!
            let t1 : Fin (L_circ + 1) := ⟨a.val - n, by omega⟩
            let t2 : Fin (L_circ + 1) := ⟨b.val - n, by omega⟩
            have h3 := V.circ.hthree_step t1 t2 (by dsimp [t1, t2]; omega)
            have hsub : (Finset.univ.filter fun j : Fin n => V.circ.genOf t1 j ≠ V.circ.genOf t2 j) ⊆
                (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l) := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              unfold regVar14
              rw [if_neg ha1, dif_pos ha2, if_neg (by omega), dif_pos hb2]
              intro heq; exact hj (Prod.ext_iff.mp (@qVar14_inj n L_circ (j, V.circ.genOf t1 j) (j, V.circ.genOf t2 j) heq)).2
            have := Finset.card_le_card hsub; omega
          · -- Stage 2 to Stage 3: n ≤ a ≤ n + L_circ < b
            let k := b.val - (n + L_circ)
            have hk_pos : 1 ≤ k := by omega
            have hk_le : k ≤ n := by have := b.isLt; unfold totalSteps14 at this; omega
            by_cases hk2 : 2 ≤ k
            · refine hpair ⟨0, by omega⟩ ⟨1, by omega⟩
                (fun h => by have := congrArg Fin.val h; simp at this) ?_ ?_
              · unfold regVar14
                rw [if_neg ha1, dif_pos ha2, if_neg (by omega), dif_neg hb2, if_pos (by simp; omega)]
                exact (hVar14_ne_qVar14 _ _ _).symm
              · unfold regVar14
                rw [if_neg ha1, dif_pos ha2, if_neg (by omega), dif_neg hb2, if_pos (by simp; omega)]
                exact (hVar14_ne_qVar14 _ _ _).symm
            · -- k = 1, so a + 2 ≤ n + L_circ, use V.hcirc_uninit_sep!
              have hk1 : k = 1 := by omega
              let t : Fin (L_circ + 1) := ⟨a.val - n, by omega⟩
              obtain ⟨j, hj_pos, hj_ne⟩ := V.hcirc_uninit_sep t (by dsimp [t]; omega)
              refine hpair ⟨0, V.hn_pos⟩ j (fun h => by have := congrArg Fin.val h; simp at this; omega) ?_ ?_
              · unfold regVar14
                rw [if_neg ha1, dif_pos ha2, if_neg (by omega), dif_neg hb2, if_pos (by simp; omega)]
                exact (hVar14_ne_qVar14 _ _ _).symm
              · unfold regVar14
                rw [if_neg ha1, dif_pos ha2, if_neg (by omega), dif_neg hb2, if_neg (by omega)]
                intro heq; exact hj_ne (Prod.ext_iff.mp (@qVar14_inj n L_circ (j, V.circ.genOf t j) (j, V.circ.genOf (Fin.last L_circ) j) heq)).2
        · -- Stage 3 to Stage 3: n + L_circ < a, a + 3 ≤ b
          let k1 := a.val - (n + L_circ)
          let k2 := b.val - (n + L_circ)
          have hk2_le : k2 ≤ n := by have := b.isLt; unfold totalSteps14 at this; omega
          refine hpair ⟨k1, by omega⟩ ⟨k1 + 1, by omega⟩
            (fun h => by have := congrArg Fin.val h; simp at this) ?_ ?_
          · unfold regVar14
            rw [if_neg ha1, dif_neg ha2, if_neg (by simp; omega),
                if_neg (by omega), dif_neg (by omega), if_pos (by simp; omega)]
            exact (hVar14_ne_qVar14 _ _ _).symm
          · unfold regVar14
            rw [if_neg ha1, dif_neg ha2, if_neg (by simp; omega),
                if_neg (by omega), dif_neg (by omega), if_pos (by simp; omega)]
            exact (hVar14_ne_qVar14 _ _ _).symm
    omega
  rcases lt_trichotomy r.val s.val with hlt | heq | hgt
  · exact Or.inl (hmain r s hpar hlt hnot0M hcard)
  · exfalso; exact hpar (by rw [heq])
  · have hcard' : (Finset.univ.filter fun l : Fin n => regVar14 V.circ s l ≠ regVar14 V.circ r l).card ≤ 1 := by
      have heqS : (Finset.univ.filter fun l : Fin n => regVar14 V.circ s l ≠ regVar14 V.circ r l) =
          (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l) := by
        ext l; simp [ne_comm]
      rwa [heqS]
    exact Or.inr (hmain s r hpar.symm hgt (fun h => hnotM0 ⟨h.2, h.1⟩) hcard')

/-- Helper: `∑ j : Fin n, unitVec (regVar14 C r j) (hVar14 l)` equals `1` iff `regVar14 C r l = hVar14 l`. -/
lemma sum_regVar14_hVar14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (l : Fin n) :
    (∑ j : Fin n, unitVec (regVar14 C r j) (hVar14 l)) =
      if regVar14 C r l = hVar14 l then 1 else 0 := by
  rw [Finset.sum_eq_single l]
  · unfold unitVec; by_cases h : regVar14 C r l = hVar14 l
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro j _ hjl
    unfold unitVec
    have hne : hVar14 (L_circ := L_circ) l ≠ regVar14 C r j := by
      unfold regVar14; split_ifs
      · exact hVar14_ne_qVar14 _ _ _
      · intro h; exact hjl (hVar14_inj h).symm
      · exact hVar14_ne_qVar14 _ _ _
      · intro h; exact hjl (hVar14_inj h).symm
      · exact hVar14_ne_qVar14 _ _ _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- **3-Body (`CZ`) Step-Difference Uniqueness**: For any opposite-parity pair `(r, s)` not equal
    to `(0, M)` or `(M, 0)`, if no `hVar14` variable appears in `regSum(r) - regSum(s)` and at most
    2 qubits differ between `r` and `s`, then BOTH `r` and `s` lie in Stage 2 (`n ≤ r, s ≤ n + L_circ`)
    and are strictly adjacent (`s = r + 1 ∨ r = s + 1`). -/
lemma step_diff_card_3body {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1))
    (hpar : r.val % 2 ≠ s.val % 2)
    (hnot0M : ¬ (r.val = 0 ∧ s.val = totalSteps14 n L_circ))
    (hnotM0 : ¬ (r.val = totalSteps14 n L_circ ∧ s.val = 0))
    (hno_h : ∀ l : Fin n, (regVar14 V.circ r l = hVar14 l) ↔ (regVar14 V.circ s l = hVar14 l))
    (hcard : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l).card ≤ 2) :
    n ≤ r.val ∧ r.val ≤ n + L_circ ∧ n ≤ s.val ∧ s.val ≤ n + L_circ ∧
      (s.val = r.val + 1 ∨ r.val = s.val + 1) := by
  have hmain : ∀ a b : Fin (totalSteps14 n L_circ + 1),
      a.val % 2 ≠ b.val % 2 → a.val < b.val →
      ¬ (a.val = 0 ∧ b.val = totalSteps14 n L_circ) →
      (∀ l : Fin n, (regVar14 V.circ a l = hVar14 l) ↔ (regVar14 V.circ b l = hVar14 l)) →
      (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l).card ≤ 2 →
      n ≤ a.val ∧ b.val ≤ n + L_circ ∧ b.val = a.val + 1 := by
    intro a b hab_par hab_lt hnot_end hno_h' hle2
    have hreg_h : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (l : Fin n),
        regVar14 V.circ t l = hVar14 l ↔
          (t.val < n ∧ t.val ≤ l.val) ∨ (n + L_circ < t.val ∧ l.val < t.val - (n + L_circ)) := by
      intro t l; unfold regVar14
      by_cases h1 : t.val < n
      · rw [if_pos h1]
        by_cases hl : l.val < t.val
        · rw [if_pos hl]; simp [h1, (hVar14_ne_qVar14 _ _ _).symm]; omega
        · rw [if_neg hl]; simp [h1]; omega
      · rw [if_neg h1]
        by_cases h2 : t.val ≤ n + L_circ
        · rw [dif_pos h2]; simp [h1, (hVar14_ne_qVar14 _ _ _).symm]; omega
        · rw [dif_neg h2]
          by_cases hl : l.val < t.val - (n + L_circ)
          · rw [if_pos hl]; simp [h1]; omega
          · rw [if_neg hl]; simp [h1, (hVar14_ne_qVar14 _ _ _).symm]; omega
    have ha_ge : n ≤ a.val := by
      by_contra ha_lt; push Not at ha_lt
      by_cases hb2 : b.val ≤ n + L_circ
      · -- At l = a: regVar a l = hVar l, but regVar b l ≠ hVar l (since b > a and b ≤ n + L_circ)
        let l : Fin n := ⟨a.val, ha_lt⟩
        have h1 : regVar14 V.circ a l = hVar14 l := (hreg_h a l).mpr (Or.inl ⟨ha_lt, le_refl _⟩)
        have h2 := (hreg_h b l).mp ((hno_h' l).mp h1)
        rcases h2 with ⟨_, hle⟩ | ⟨hgt, _⟩ <;> (dsimp [l] at *; omega)
      · -- b > n + L_circ: let k = b - (n + L_circ) ∈ [1, n]
        let k := b.val - (n + L_circ)
        have hk_pos : 1 ≤ k := by omega
        have hk_le : k ≤ n := by have := b.isLt; unfold totalSteps14 at this; omega
        by_cases ha0 : a.val = 0
        · by_cases hkn : k = n
          · exact hnot_end ⟨ha0, by unfold totalSteps14; omega⟩
          · let l : Fin n := ⟨k, by omega⟩
            have h1 : regVar14 V.circ a l = hVar14 l := (hreg_h a l).mpr (Or.inl ⟨ha_lt, by dsimp [l]; omega⟩)
            have h2 := (hreg_h b l).mp ((hno_h' l).mp h1)
            rcases h2 with ⟨hbn, _⟩ | ⟨_, hlk⟩ <;> (dsimp [l] at *; omega)
        · -- a ≥ 1: at l = 0, regVar a 0 ≠ hVar 0, but regVar b 0 = hVar 0!
          let l : Fin n := ⟨0, V.hn_pos⟩
          have h2 : regVar14 V.circ b l = hVar14 l := (hreg_h b l).mpr (Or.inr ⟨by omega, by dsimp [l]; omega⟩)
          have h1 := (hreg_h a l).mp ((hno_h' l).mpr h2)
          rcases h1 with ⟨_, hle⟩ | ⟨hgt, _⟩ <;> (dsimp [l] at *; omega)
    have hb_le : b.val ≤ n + L_circ := by
      by_contra hb_gt; push Not at hb_gt
      by_cases ha2 : a.val ≤ n + L_circ
      · let l : Fin n := ⟨0, V.hn_pos⟩
        have h2 : regVar14 V.circ b l = hVar14 l := (hreg_h b l).mpr (Or.inr ⟨hb_gt, by dsimp [l]; omega⟩)
        have h1 := (hreg_h a l).mp ((hno_h' l).mpr h2)
        rcases h1 with ⟨hlt, _⟩ | ⟨hgt, _⟩ <;> omega
      · let k1 := a.val - (n + L_circ)
        have hk1_lt : k1 < n := by have := b.isLt; unfold totalSteps14 at this; omega
        let l : Fin n := ⟨k1, hk1_lt⟩
        have h2 : regVar14 V.circ b l = hVar14 l := (hreg_h b l).mpr (Or.inr ⟨hb_gt, by dsimp [l]; omega⟩)
        have h1 := (hreg_h a l).mp ((hno_h' l).mpr h2)
        rcases h1 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> (dsimp [l, k1] at *; omega)
    refine ⟨ha_ge, hb_le, ?_⟩
    by_contra hne
    have hdist : a.val + 3 ≤ b.val := by omega
    let t1 : Fin (L_circ + 1) := ⟨a.val - n, by omega⟩
    let t2 : Fin (L_circ + 1) := ⟨b.val - n, by omega⟩
    have h3 := V.circ.hthree_step t1 t2 (by dsimp [t1, t2]; omega)
    have hsub : (Finset.univ.filter fun j : Fin n => V.circ.genOf t1 j ≠ V.circ.genOf t2 j) ⊆
        (Finset.univ.filter fun l : Fin n => regVar14 V.circ a l ≠ regVar14 V.circ b l) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      unfold regVar14
      rw [if_neg (by omega), dif_pos (by omega), if_neg (by omega), dif_pos hb_le]
      intro heq; exact hj (Prod.ext_iff.mp (@qVar14_inj n L_circ (j, V.circ.genOf t1 j) (j, V.circ.genOf t2 j) heq)).2
    have := Finset.card_le_card hsub; omega
  rcases lt_trichotomy r.val s.val with hlt | heq | hgt
  · obtain ⟨h1, h2, h3⟩ := hmain r s hpar hlt hnot0M hno_h hcard
    exact ⟨h1, by omega, by omega, h2, Or.inl h3⟩
  · exfalso; exact hpar (by rw [heq])
  · have hcard' : (Finset.univ.filter fun l : Fin n => regVar14 V.circ s l ≠ regVar14 V.circ r l).card ≤ 2 := by
      have heqS : (Finset.univ.filter fun l : Fin n => regVar14 V.circ s l ≠ regVar14 V.circ r l) =
          (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l) := by
        ext l; simp [ne_comm]
      rwa [heqS]
    obtain ⟨h1, h2, h3⟩ := hmain s r hpar.symm hgt (fun h => hnotM0 ⟨h.2, h.1⟩) (fun l => (hno_h l).symm) hcard'
    exact ⟨by omega, h2, h1, by omega, Or.inr h3⟩

/-! ### Exact Jordan–Wigner Hopping and Sign Lemmas on `enc14State` and `fermiSea14` -/

lemma enc14State_false_between_same_qubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n)
    (p q : Fin (modes14 n L_circ))
    (hp_lt : p.val < n * qBlockSize14 L_circ) (hq_lt : q.val < n * qBlockSize14 L_circ)
    (hp_div : p.val / qBlockSize14 L_circ = j.val) (hq_div : q.val / qBlockSize14 L_circ = j.val)
    (hq_eq : q = regMode14 C r x j) :
    ∀ k : Fin (modes14 n L_circ), (p < k ∧ k < q) ∨ (q < k ∧ k < p) → enc14State C r x k = false := by
  intro k hk
  have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
  have hk_lt : k.val < n * qBlockSize14 L_circ := by
    rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact lt_trans h2 (by assumption)
  have hk_div : k.val / qBlockSize14 L_circ = j.val := by
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlo : j.val ≤ k.val / qBlockSize14 L_circ := hp_div ▸ Nat.div_le_div_right (le_of_lt h1)
      have hhi : k.val / qBlockSize14 L_circ ≤ j.val := hq_div ▸ Nat.div_le_div_right (le_of_lt h2)
      omega
    · have hlo : j.val ≤ k.val / qBlockSize14 L_circ := hq_div ▸ Nat.div_le_div_right (le_of_lt h1)
      have hhi : k.val / qBlockSize14 L_circ ≤ j.val := hp_div ▸ Nat.div_le_div_right (le_of_lt h2)
      omega
  have hk_ne_q : k ≠ q := by
    rcases hk with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ne_of_lt h2
    · exact ne_of_gt h1
  unfold enc14State; rw [dif_pos hk_lt]
  have hj : k.val / qBlockSize14 L_circ < n := by rw [hk_div]; exact j.isLt
  rw [dif_pos hj, beq_eq_false_iff_ne]
  have hjeq : (⟨k.val / qBlockSize14 L_circ, hj⟩ : Fin n) = j := Fin.ext hk_div
  rw [hjeq, ← hq_eq]; exact hk_ne_q

lemma enc14State_false_between_clk {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (p q : Fin (modes14 n L_circ))
    (hp_ge : n * qBlockSize14 L_circ ≤ p.val) (hq_eq : q = clkModeOf14 r x) :
    ∀ k : Fin (modes14 n L_circ), (p < k ∧ k < q) ∨ (q < k ∧ k < p) → enc14State C r x k = false := by
  intro k hk
  have hq_ge : n * qBlockSize14 L_circ ≤ q.val := hq_eq ▸ clkModeOf14_ge r x
  have hk_ge : n * qBlockSize14 L_circ ≤ k.val := by
    rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans hp_ge (le_of_lt h1)
    · exact le_trans hq_ge (le_of_lt h1)
  have hk_ne_q : k ≠ q := by
    rcases hk with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ne_of_lt h2
    · exact ne_of_gt h1
  unfold enc14State; rw [dif_neg (not_lt.mpr hk_ge), beq_eq_false_iff_ne, ← hq_eq]
  exact hk_ne_q

/-- Exact JW sign of `c_{a}† |FS⟩` and `c_{a} |FS ∪ {a}⟩` for ANY mode `a` with
    `n * qBlockSize14 L_circ ≤ a.val` (in particular `a_0 = d_in` and `a_{M,0} = d_out`):
    both equal `(-1)^n` because all `n` occupied reservoir modes `resMode14 0 .. resMode14 (n-1)`
    lie strictly below `a`! -/
lemma jwSign_fermiSea14_ge {n L_circ : ℕ} (a : Fin (modes14 n L_circ))
    (ha : n * qBlockSize14 L_circ ≤ a.val) :
    jwSign a (fermiSea14 n L_circ) = (-1 : ℂ) ^ n := by
  unfold jwSign
  congr 1
  have hset : (Finset.univ.filter fun q : Fin (modes14 n L_circ) => q < a ∧ fermiSea14 n L_circ q = true) =
      Finset.univ.image (resMode14 (n := n) (L_circ := L_circ)) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨_, hfq⟩
      rcases mode14_cases q with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w, rfl⟩ | ⟨α, rfl⟩
      · exact ⟨j, rfl⟩
      · rw [fermiSea14_mirMode14] at hfq; cases hfq
      · rw [fermiSea14_qMode14] at hfq; cases hfq
      · rw [fermiSea14_ge_false _ (by simp [mainClkMode14])] at hfq; cases hfq
      · rw [fermiSea14_ge_false _ (by simp only [mirClkMode14]; omega)] at hfq; cases hfq
      · rw [fermiSea14_ge_false _ (by simp only [locMode14]; omega)] at hfq; cases hfq
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.lt_def.mpr (lt_of_lt_of_le (resMode14_lt j) ha), fermiSea14_resMode14 j⟩
  rw [hset, Finset.card_image_of_injective _ resMode14_inj, Finset.card_univ, Fintype.card_fin]

/-- Exact action of `d_in† = (jwAnnihilate (mainClkMode14 0))ᴴ` on `|FS⟩`:
    produces `(-1)^n • |enc14State C 0 (fun _ => false)⟩`. -/
lemma d_in_create_mulVec_fermiSea14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    (jwAnnihilate (mainClkMode14 (n := n) (L_circ := L_circ) 0))ᴴ *ᵥ
      (fockBasisVec (fermiSea14 n L_circ)).ofLp =
    ((-1 : ℂ) ^ n) • (fockBasisVec (enc14State C 0 (fun _ => false))).ofLp := by
  let a0 := mainClkMode14 (n := n) (L_circ := L_circ) 0
  have ha0_f : fermiSea14 n L_circ a0 = false := fermiSea14_ge_false a0 (by simp [a0, mainClkMode14])
  have hsign : jwSign a0 (Function.update (fermiSea14 n L_circ) a0 true) = (-1 : ℂ) ^ n := by
    have hsame : jwSign a0 (Function.update (fermiSea14 n L_circ) a0 true) = jwSign a0 (fermiSea14 n L_circ) := by
      unfold jwSign; congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hka, hk⟩
      · exact ⟨hka, by simpa [Function.update_of_ne (ne_of_lt hka)] using hk⟩
      · exact ⟨hka, by simpa [Function.update_of_ne (ne_of_lt hka)] using hk⟩
    rw [hsame]; exact jwSign_fermiSea14_ge a0 (by simp [a0, mainClkMode14])
  rw [enc14State_zero_eq_update_fermiSea C (fun _ => false)]
  ext cfg
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, jwAnnihilate, Matrix.of_apply,
    fockBasisVec, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (fermiSea14 n L_circ)]
  · simp only [↓reduceIte, mul_one]
    by_cases hcfg : cfg = Function.update (fermiSea14 n L_circ) a0 true
    · subst hcfg
      have h1 : Function.update (fermiSea14 n L_circ) a0 true a0 = true := Function.update_self _ _ _
      have h2 : fermiSea14 n L_circ = Function.update (Function.update (fermiSea14 n L_circ) a0 true) a0 false := by
        funext p; by_cases hp : p = a0
        · subst hp; simp [ha0_f]
        · simp [Function.update_of_ne hp]
      rw [if_pos ⟨h1, h2⟩, star_jwSign, hsign, if_pos rfl, mul_one]
    · have hnot : ¬ (cfg a0 = true ∧ fermiSea14 n L_circ = Function.update cfg a0 false) := by
        rintro ⟨h1, h2⟩; apply hcfg; funext p; by_cases hp : p = a0
        · subst hp; simp [h1]
        · have := congrFun h2 p; simpa [Function.update_of_ne hp] using this.symm
      rw [if_neg hnot, if_neg hcfg, star_zero, mul_zero]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact action of `d_out = jwAnnihilate (mainClkMode14 (Fin.last M))` on `|enc14State C (Fin.last M) x⟩`:
    - If `x = fun _ => false`: yields `(-1)^n • |FS⟩` (matching `d_in†`, so `(-1)^n * (-1)^n = +1`!).
    - If `x ≠ fun _ => false`: yields `0` identically (annihilating all `w ≥ 1` mirror branches!). -/
lemma d_out_mulVec_enc14State_last {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (hn : 0 < n) (x : Fin n → Bool) :
    jwAnnihilate (mainClkMode14 (Fin.last (totalSteps14 n L_circ))) *ᵥ
      (fockBasisVec (enc14State C (Fin.last (totalSteps14 n L_circ)) x)).ofLp =
    if x = fun _ => false then
      ((-1 : ℂ) ^ n) • (fockBasisVec (fermiSea14 n L_circ)).ofLp
    else 0 := by
  let aM := mainClkMode14 (Fin.last (totalSteps14 n L_circ))
  by_cases hx : x = fun _ => false
  · subst hx; rw [if_pos rfl, enc14State_last_zero_eq_update_fermiSea C]
    have haM_f : fermiSea14 n L_circ aM = false := fermiSea14_ge_false aM (by simp [aM, mainClkMode14])
    have hsign : jwSign aM (Function.update (fermiSea14 n L_circ) aM true) = (-1 : ℂ) ^ n := by
      have hsame : jwSign aM (Function.update (fermiSea14 n L_circ) aM true) = jwSign aM (fermiSea14 n L_circ) := by
        unfold jwSign; congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hka, hk⟩
        · exact ⟨hka, by simpa [Function.update_of_ne (ne_of_lt hka)] using hk⟩
        · exact ⟨hka, by simpa [Function.update_of_ne (ne_of_lt hka)] using hk⟩
      rw [hsame]; exact jwSign_fermiSea14_ge aM (by simp [aM, mainClkMode14])
    ext cfg
    simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply, fockBasisVec,
      WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Function.update (fermiSea14 n L_circ) aM true)]
    · have h1 : Function.update (fermiSea14 n L_circ) aM true aM = true := Function.update_self _ _ _
      have h2 : Function.update (Function.update (fermiSea14 n L_circ) aM true) aM false = fermiSea14 n L_circ := by
        funext p; by_cases hp : p = aM
        · subst hp; simp [haM_f]
        · simp [Function.update_of_ne hp]
      simp only [aM, h1, h2, true_and, ↓reduceIte, mul_one, hsign]
      split_ifs <;> simp
    · intro b _ hb; dsimp only [aM] at hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    have haM_false : enc14State C (Fin.last (totalSteps14 n L_circ)) x aM = false := by
      have hw_pos : 0 < hammingPrefix n x := by
        by_contra h0; exact hx ((hammingPrefix_n_eq_zero_iff x).mp (by omega))
      have hclk_ne : clkModeOf14 (Fin.last (totalSteps14 n L_circ)) x ≠ aM := by
        unfold clkModeOf14
        have h3 : n + L_circ < (Fin.last (totalSteps14 n L_circ)).val := by unfold totalSteps14; simp; omega
        rw [dif_pos h3]
        have hw_pos' : 0 < hammingPrefix ((Fin.last (totalSteps14 n L_circ)).val - (n + L_circ)) x := by
          have hsub : (Fin.last (totalSteps14 n L_circ)).val - (n + L_circ) = n := by unfold totalSteps14; simp; omega
          rwa [hsub]
        rw [dif_pos hw_pos']
        intro h; have hv := congrArg Fin.val h; simp only [aM, mirClkMode14, mainClkMode14, Fin.val_last] at hv
        omega
      cases h : enc14State C (Fin.last (totalSteps14 n L_circ)) x aM
      · rfl
      · exfalso
        rcases (enc14State_iff_true C _ x aM).mp h with hclk | ⟨j, hj⟩
        · exact hclk_ne hclk.symm
        · have h1 := regMode14_lt C (Fin.last (totalSteps14 n L_circ)) x j
          rw [← hj] at h1; dsimp only [aM, mainClkMode14] at h1; omega
    ext cfg
    simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply, fockBasisVec,
      WithLp.ofLp_toLp, Pi.zero_apply]
    rw [Finset.sum_eq_single (enc14State C (Fin.last (totalSteps14 n L_circ)) x)]
    · dsimp only [aM] at haM_false; simp [haM_false]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Also `d_out` annihilates EVERY earlier clock step `r < M` identically! -/
lemma d_out_mulVec_enc14State_lt {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (hr : r.val < totalSteps14 n L_circ) (x : Fin n → Bool) :
    jwAnnihilate (mainClkMode14 (Fin.last (totalSteps14 n L_circ))) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp = 0 := by
  let aM := mainClkMode14 (Fin.last (totalSteps14 n L_circ))
  have haM_false : enc14State C r x aM = false := by
    cases h : enc14State C r x aM
    · rfl
    · exfalso
      rcases (enc14State_iff_true C r x aM).mp h with hclk | ⟨j, hj⟩
      · unfold clkModeOf14 at hclk
        by_cases h3 : n + L_circ < r.val
        · rw [dif_pos h3] at hclk
          by_cases hw : 0 < hammingPrefix (r.val - (n + L_circ)) x
          · rw [dif_pos hw] at hclk
            have hv := congrArg Fin.val hclk; simp only [aM, mainClkMode14, mirClkMode14, Fin.val_last] at hv; omega
          · rw [dif_neg hw] at hclk
            have hv := congrArg Fin.val hclk; simp only [aM, mainClkMode14, Fin.val_last] at hv; omega
        · rw [dif_neg h3] at hclk
          have hv := congrArg Fin.val hclk; simp only [aM, mainClkMode14, Fin.val_last] at hv; omega
      · have h1 := regMode14_lt C r x j; rw [← hj] at h1; dsimp only [aM, mainClkMode14] at h1; omega
  ext cfg
  simp only [Matrix.mulVec, dotProduct, jwAnnihilate, Matrix.of_apply, fockBasisVec,
    WithLp.ofLp_toLp, Pi.zero_apply]
  rw [Finset.sum_eq_single (enc14State C r x)]
  · dsimp only [aM] at haM_false; simp [haM_false]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Part 6B: Resonant 2-Body & 3-Body Classification Across All 3 Stages -/

/-- Canonical `(step, weight)` parameters of a non-localized clock mode (`mainClkMode14` or `mirClkMode14`). -/
def clkParamsOf14 {n L_circ : ℕ} (p : Fin (modes14 n L_circ)) :
    Option (Fin (totalSteps14 n L_circ + 1) × ℕ) :=
  if h1 : p.val < n * qBlockSize14 L_circ then none
  else if h2 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) then
    some (⟨p.val - n * qBlockSize14 L_circ, by omega⟩, 0)
  else if h3 : p.val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n then
    if hn : 0 < n then
      let idx := p.val - (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))
      if hk : idx / n < n then
        some (⟨n + L_circ + 1 + idx / n, by unfold totalSteps14; omega⟩, idx % n + 1)
      else none
    else none
  else none

lemma clkParamsOf14_mainClkMode14 {n L_circ : ℕ} (r : Fin (totalSteps14 n L_circ + 1)) :
    clkParamsOf14 (mainClkMode14 (n := n) (L_circ := L_circ) r) = some (r, 0) := by
  unfold clkParamsOf14
  have h1 : ¬ (mainClkMode14 (n := n) (L_circ := L_circ) r).val < n * qBlockSize14 L_circ := by
    simp [mainClkMode14]
  have h2 : (mainClkMode14 (n := n) (L_circ := L_circ) r).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mainClkMode14]; have := r.isLt; omega
  rw [dif_neg h1, dif_pos h2]
  congr 1; exact Prod.ext (Fin.ext (by simp [mainClkMode14])) rfl

lemma clkParamsOf14_mirClkMode14 {n L_circ : ℕ} (k w : Fin n) :
    clkParamsOf14 (mirClkMode14 (L_circ := L_circ) k w) =
      some (⟨n + L_circ + 1 + k.val, by unfold totalSteps14; omega⟩, w.val + 1) := by
  unfold clkParamsOf14
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact k.elim0)
  have h1 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val < n * qBlockSize14 L_circ := by
    simp only [mirClkMode14]; omega
  have h2 : ¬ (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by
    simp only [mirClkMode14]; omega
  have h3 : (mirClkMode14 (L_circ := L_circ) k w).val <
      n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by
    simp only [mirClkMode14]
    have hk : k.val + 1 ≤ n := k.isLt; have hw := w.isLt
    have : k.val * n + w.val < n * n := by nlinarith
    omega
  rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_pos hn]
  have hidx : (mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1)) = k.val * n + w.val := by
    simp [mirClkMode14]
  have hdiv : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n = k.val := by
    rw [hidx, mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, add_zero]
  have hmod : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) % n = w.val := by
    rw [hidx, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
  have hk_lt : ((mirClkMode14 (L_circ := L_circ) k w).val -
      (n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1))) / n < n := by
    rw [hdiv]; exact k.isLt
  rw [dif_pos hk_lt]
  congr 1; exact Prod.ext (Fin.ext (by dsimp only; rw [hdiv])) (by rw [hmod])

/-- Weight of clock mode at step `r` and string `x`. -/
def weightOf14 {n L_circ : ℕ} (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) : ℕ :=
  if n + L_circ < r.val then hammingPrefix (r.val - (n + L_circ)) x else 0

lemma clkParamsOf14_clkModeOf14 {n L_circ : ℕ}
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    clkParamsOf14 (clkModeOf14 r x) = some (r, weightOf14 r x) := by
  unfold clkModeOf14 weightOf14
  by_cases h3 : n + L_circ < r.val
  · rw [dif_pos h3, if_pos h3]
    by_cases hw : 0 < hammingPrefix (r.val - (n + L_circ)) x
    · rw [dif_pos hw, clkParamsOf14_mirClkMode14]
      congr 1; apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · dsimp only; omega
    · rw [dif_neg hw, clkParamsOf14_mainClkMode14]
      congr 1; exact Prod.ext rfl (by omega)
  · rw [dif_neg h3, if_neg h3, clkParamsOf14_mainClkMode14]

lemma clkParamsOf14_inj {n L_circ : ℕ} {p1 p2 : Fin (modes14 n L_circ)}
    {r : Fin (totalSteps14 n L_circ + 1)} {w : ℕ}
    (h1 : clkParamsOf14 p1 = some (r, w)) (h2 : clkParamsOf14 p2 = some (r, w)) : p1 = p2 := by
  rcases mode14_cases p1 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r1, rfl⟩ | ⟨k1, w1, rfl⟩ | ⟨α, rfl⟩
  · unfold clkParamsOf14 at h1; rw [dif_pos (resMode14_lt j)] at h1; cases h1
  · unfold clkParamsOf14 at h1; rw [dif_pos (mirMode14_lt j)] at h1; cases h1
  · unfold clkParamsOf14 at h1; rw [dif_pos (qMode14_lt j m rl)] at h1; cases h1
  · rw [clkParamsOf14_mainClkMode14] at h1
    rcases mode14_cases p2 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r2, rfl⟩ | ⟨k2, w2, rfl⟩ | ⟨α, rfl⟩
    · unfold clkParamsOf14 at h2; rw [dif_pos (resMode14_lt j)] at h2; cases h2
    · unfold clkParamsOf14 at h2; rw [dif_pos (mirMode14_lt j)] at h2; cases h2
    · unfold clkParamsOf14 at h2; rw [dif_pos (qMode14_lt j m rl)] at h2; cases h2
    · rw [clkParamsOf14_mainClkMode14] at h2
      have := Option.some.inj (h1.trans h2.symm); exact congrArg mainClkMode14 (Prod.ext_iff.mp this).1
    · rw [clkParamsOf14_mirClkMode14] at h2
      have := Option.some.inj (h1.trans h2.symm); have := (Prod.ext_iff.mp this).2; omega
    · unfold clkParamsOf14 at h2
      have ha : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
      have hb : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
      have hc : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
      rw [dif_neg ha, dif_neg hb, dif_neg hc] at h2; cases h2
  · rw [clkParamsOf14_mirClkMode14] at h1
    rcases mode14_cases p2 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r2, rfl⟩ | ⟨k2, w2, rfl⟩ | ⟨α, rfl⟩
    · unfold clkParamsOf14 at h2; rw [dif_pos (resMode14_lt j)] at h2; cases h2
    · unfold clkParamsOf14 at h2; rw [dif_pos (mirMode14_lt j)] at h2; cases h2
    · unfold clkParamsOf14 at h2; rw [dif_pos (qMode14_lt j m rl)] at h2; cases h2
    · rw [clkParamsOf14_mainClkMode14] at h2
      have := Option.some.inj (h1.trans h2.symm); have := (Prod.ext_iff.mp this).2; omega
    · rw [clkParamsOf14_mirClkMode14] at h2
      have hpair := Option.some.inj (h1.trans h2.symm)
      have hk : k1 = k2 := Fin.ext (by have := congrArg Fin.val (Prod.ext_iff.mp hpair).1; simp at this; omega)
      have hw : w1 = w2 := Fin.ext (by have := (Prod.ext_iff.mp hpair).2; omega)
      rw [hk, hw]
    · unfold clkParamsOf14 at h2
      have ha : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
      have hb : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
      have hc : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
      rw [dif_neg ha, dif_neg hb, dif_neg hc] at h2; cases h2
  · unfold clkParamsOf14 at h1
    have ha : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
    have hb : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
    have hc : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
    rw [dif_neg ha, dif_neg hb, dif_neg hc] at h1; cases h1

lemma clkMode_parity_of_chan14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    {p : Fin (modes14 n L_circ)} {s : Fin (totalSteps14 n L_circ + 1)} {w : ℕ}
    (hp : clkParamsOf14 p = some (s, w)) :
    (chan14 V.circ p = 4 ∨ chan14 V.circ p = 12 → s.val % 2 = 0) ∧
    (chan14 V.circ p = 5 ∨ chan14 V.circ p = 13 → s.val % 2 = 1) := by
  have hM_odd : totalSteps14 n L_circ % 2 = 1 := by unfold totalSteps14; have := V.hL_odd; omega
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w0, rfl⟩ | ⟨α, rfl⟩
  · unfold clkParamsOf14 at hp; rw [dif_pos (resMode14_lt j)] at hp; cases hp
  · unfold clkParamsOf14 at hp; rw [dif_pos (mirMode14_lt j)] at hp; cases hp
  · unfold clkParamsOf14 at hp; rw [dif_pos (qMode14_lt j m rl)] at hp; cases hp
  · rw [clkParamsOf14_mainClkMode14] at hp
    have hrs : r = s := (Prod.ext_iff.mp (Option.some.inj hp)).1
    subst hrs; rw [chan14_mainClkMode14]
    constructor
    · intro h; split_ifs at h with h0 hM hpar
      · omega
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
      · exact hpar
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
    · intro h; split_ifs at h with h0 hM hpar
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
      · omega
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
      · omega
  · rw [clkParamsOf14_mirClkMode14] at hp
    have hs : s.val = n + L_circ + 1 + k.val := congrArg Fin.val (Prod.ext_iff.mp (Option.some.inj hp)).1.symm
    rw [chan14_mirClkMode14, hs]
    constructor
    · intro h; split_ifs at h with hpar
      · exact hpar
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
    · intro h; split_ifs at h with hpar
      · exfalso; rcases h with h | h <;> exact absurd h (by decide)
      · omega
  · unfold clkParamsOf14 at hp
    have ha : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
    have hb : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
    have hc : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
    rw [dif_neg ha, dif_neg hb, dif_neg hc] at hp; cases hp

lemma modeLinForm14_of_clkParamsOf14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {p : Fin (modes14 n L_circ)} {s : Fin (totalSteps14 n L_circ + 1)} {w : ℕ}
    (hp : clkParamsOf14 p = some (s, w)) :
    modeLinForm14 C p = clkLinForm14 C s w := by
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r, rfl⟩ | ⟨k, w0, rfl⟩ | ⟨α, rfl⟩
  · unfold clkParamsOf14 at hp; rw [dif_pos (resMode14_lt j)] at hp; cases hp
  · unfold clkParamsOf14 at hp; rw [dif_pos (mirMode14_lt j)] at hp; cases hp
  · unfold clkParamsOf14 at hp; rw [dif_pos (qMode14_lt j m rl)] at hp; cases hp
  · rw [clkParamsOf14_mainClkMode14] at hp
    rcases Prod.ext_iff.mp (Option.some.inj hp) with ⟨rfl, rfl⟩
    exact modeLinForm14_mainClkMode14 C r
  · rw [clkParamsOf14_mirClkMode14] at hp
    rcases Prod.ext_iff.mp (Option.some.inj hp) with ⟨rfl, rfl⟩
    exact modeLinForm14_mirClkMode14 C k w0
  · unfold clkParamsOf14 at hp
    have ha : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
    have hb : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
    have hc : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
    rw [dif_neg ha, dif_neg hb, dif_neg hc] at hp; cases hp

/-- Helper: qubit owner of any data/reservoir variable `hVar14 j` or `qVar14 j m`. -/
lemma regVar14_eq_iff_same_qubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (j1 j2 : Fin n)
    (h : regVar14 C r j1 = regVar14 C s j2) : j1 = j2 := by
  unfold regVar14 at h
  split_ifs at h
  all_goals
    first
    | exact (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
    | exact hVar14_inj h
    | exact absurd h (hVar14_ne_qVar14 _ _ _)
    | exact absurd h.symm (hVar14_ne_qVar14 _ _ _)

lemma sum_regVar14_apply_regVar14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (l : Fin n) :
    (∑ j : Fin n, unitVec (regVar14 C r j) (regVar14 C s l)) =
      if regVar14 C r l = regVar14 C s l then 1 else 0 := by
  rw [Finset.sum_eq_single l]
  · unfold unitVec; by_cases h : regVar14 C r l = regVar14 C s l
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro j _ hjl; unfold unitVec
    have hne : regVar14 C s l ≠ regVar14 C r j := fun h => hjl (regVar14_eq_iff_same_qubit C s r l j h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ l) h

lemma clkLinForm14_apply_locVar14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (w : ℕ) (α : Fin 12) :
    clkLinForm14 C r w (locVar14 α) = 0 := by
  unfold clkLinForm14
  have h1 : ∑ j : Fin n, unitVec (regVar14 C r j) (locVar14 α) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold unitVec; have hne : locVar14 (n := n) (L_circ := L_circ) α ≠ regVar14 C r j := by
      unfold regVar14; split_ifs
      · exact (qVar14_ne_locVar14 _ _ _).symm
      · exact (hVar14_ne_locVar14 _ _).symm
      · exact (qVar14_ne_locVar14 _ _ _).symm
      · exact (hVar14_ne_locVar14 _ _).symm
      · exact (qVar14_ne_locVar14 _ _ _).symm
    simp [hne]
  have h2 : unitVec (shiftVar14 n L_circ) (locVar14 α) = 0 := by
    unfold unitVec; simp [locVar14_ne_shiftVar14]
  rw [h1, h2]; simp

lemma clkLinForm14_apply_shiftVar14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (w : ℕ) :
    clkLinForm14 C r w (shiftVar14 n L_circ) = -(w : ℤ) := by
  unfold clkLinForm14
  have h1 : ∑ j : Fin n, unitVec (regVar14 C r j) (shiftVar14 n L_circ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold unitVec; have hne : shiftVar14 n L_circ ≠ regVar14 C r j := by
      unfold regVar14; split_ifs
      · exact (qVar14_ne_shiftVar14 _ _).symm
      · exact (hVar14_ne_shiftVar14 _).symm
      · exact (qVar14_ne_shiftVar14 _ _).symm
      · exact (hVar14_ne_shiftVar14 _).symm
      · exact (qVar14_ne_shiftVar14 _ _).symm
    simp [hne]
  have h2 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
  rw [h1, h2]; ring

/-- Indicator of whether `p` is a valid opposite-parity coupled clock channel pair `(c1, c2)`
    appearing in `fixedImpurity14`. -/
def validClkPair14 (c1 c2 : Fin 14) : Prop :=
  (c1 = 5 ∧ c2 = 4) ∨ (c1 = 4 ∧ c2 = 5) ∨
  (c1 = 5 ∧ c2 = 12) ∨ (c1 = 12 ∧ c2 = 5) ∨
  (c1 = 13 ∧ c2 = 4) ∨ (c1 = 4 ∧ c2 = 13)

/-- **Master 2-Body Resonance Classification Lemma**:
    For any valid clock pair `(c1, c2)` and non-clock channels `(a, b)`, any resonant tuple
    `(p1, q1, p2, q2)` with `q1, q2` occupied in `enc14State V.circ r x` satisfies:
    - `q1 = clkModeOf14 r x` and `q2 = regMode14 V.circ r x j` for some `j : Fin n`;
    - `p1` is a clock mode at an **adjacent** step `s` (`s.val = r.val + 1 ∨ r.val = s.val + 1`)
      with weight `w'`;
    - `p2` is a non-localized mode in qubit `j`'s block (`p2.val < n * qBlockSize14 L_circ`,
      `p2.val / qBlockSize14 L_circ = j.val`) whose base variable is `regVar14 V.circ s j` and
      whose mirror bit satisfies `(w' : ℤ) - weightOf14 r x = δ_p2 - δ_q2`;
    - every other qubit `l ≠ j` has `regVar14 V.circ r l = regVar14 V.circ s l`. -/
lemma resonant_2body14_classify {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    {c1 c2 a b : Fin 14} (hclk : validClkPair14 c1 c2)
    (ha : a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 12 ∧ a ≠ 13) (hb : b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 12 ∧ b ≠ 13)
    (hno_00' : ¬ (a = 11 ∧ b = 10) ∧ ¬ (a = 10 ∧ b = 11))
    {p1 q1 p2 q2 : Fin (modes14 n L_circ)}
    (hp1_ch : chan14 V.circ p1 = c1) (hq1_ch : chan14 V.circ q1 = c2)
    (hp2_ch : chan14 V.circ p2 = a) (hq2_ch : chan14 V.circ q2 = b)
    (hq1_occ : enc14State V.circ r x q1 = true) (hq2_occ : enc14State V.circ r x q2 = true)
    (hres : ∀ i : Fin (numIndep14 n L_circ),
      (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
      (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0) :
    q1 = clkModeOf14 r x ∧
    ∃ (j : Fin n) (s : Fin (totalSteps14 n L_circ + 1)) (w' : ℕ),
      q2 = regMode14 V.circ r x j ∧
      clkParamsOf14 p1 = some (s, w') ∧
      (s.val = r.val + 1 ∨ r.val = s.val + 1) ∧
      (∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l) ∧
      p2.val < n * qBlockSize14 L_circ ∧
      p2.val / qBlockSize14 L_circ = j.val ∧
      (∀ i : Fin (numIndep14 n L_circ),
        modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i =
          (unitVec (regVar14 V.circ s j) i - unitVec (regVar14 V.circ r j) i) +
          ((w' : ℤ) - (weightOf14 r x : ℤ)) * unitVec (shiftVar14 n L_circ) i) := by
  have hM_pos : 0 < totalSteps14 n L_circ := by unfold totalSteps14; have := V.hn_pos; omega
  have hc1_clk : c1 = 4 ∨ c1 = 5 ∨ c1 = 12 ∨ c1 = 13 := by rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hc2_clk : c2 = 4 ∨ c2 = 5 ∨ c2 = 12 ∨ c2 = 13 := by rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- 1. q1 = clkModeOf14 r x
  have hq1_eq : q1 = clkModeOf14 r x := by
    rcases (enc14State_iff_true V.circ r x q1).mp hq1_occ with h | ⟨j, rfl⟩
    · exact h
    · exfalso
      have hf : isClkChannelMode14 (regMode14 V.circ r x j) = false := by
        unfold isClkChannelMode14
        have hlt := regMode14_lt V.circ r x j
        have hne4 : regMode14 V.circ r x j ≠ locMode14 4 := fun h => by rw [h] at hlt; simp only [locMode14] at hlt; omega
        have hne5 : regMode14 V.circ r x j ≠ locMode14 5 := fun h => by rw [h] at hlt; simp only [locMode14] at hlt; omega
        simp [not_le.mpr hlt, hne4, hne5]
      have ht := (isClkChannelMode14_iff_chan14 V.circ (regMode14 V.circ r x j)).mpr (hq1_ch ▸ hc2_clk)
      rw [hf] at ht; cases ht
  -- 2. q2 = regMode14 V.circ r x j for some j
  have hq2_ex : ∃ j : Fin n, q2 = regMode14 V.circ r x j := by
    rcases (enc14State_iff_true V.circ r x q2).mp hq2_occ with rfl | ⟨j, hj⟩
    · exfalso
      have ht : isClkChannelMode14 (clkModeOf14 r x) = true := by
        have hp := clkParamsOf14_clkModeOf14 r x
        rcases mode14_cases (clkModeOf14 r x) with ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, m, rl, h⟩ | ⟨r0, h⟩ | ⟨k0, w0, h⟩ | ⟨α, h⟩
        · have := clkModeOf14_ge r x; rw [h] at this; have := resMode14_lt (L_circ := L_circ) j; omega
        · have := clkModeOf14_ge r x; rw [h] at this; have := mirMode14_lt (L_circ := L_circ) j; omega
        · have := clkModeOf14_ge r x; rw [h] at this; have := qMode14_lt j m rl; omega
        · rw [h]; unfold isClkChannelMode14; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; left; dsimp only [mainClkMode14]; exact ⟨by omega, by have := r0.isLt; omega⟩
        · rw [h]; unfold isClkChannelMode14; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; left; dsimp only [mirClkMode14]; have hk := k0.isLt; have hw := w0.isLt; have : k0.val * n + w0.val < n * n := by nlinarith
          exact ⟨by omega, by omega⟩
        · rw [h] at hp; unfold clkParamsOf14 at hp
          have ha1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
          have ha2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
          have ha3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
          rw [dif_neg ha1, dif_neg ha2, dif_neg ha3] at hp; cases hp
      have hch := (isClkChannelMode14_iff_chan14 V.circ (clkModeOf14 r x)).mp ht
      rw [hq2_ch] at hch
      rcases hch with h | h | h | h
      · exact hb.1 h
      · exact hb.2.1 h
      · exact hb.2.2.1 h
      · exact hb.2.2.2 h
    · exact ⟨j, hj⟩
  obtain ⟨j, hq2_eq⟩ := hq2_ex
  -- Helper: modeLinForm14 of q2 at locVar14 is 0
  have hq2_loc : ∀ α : Fin 12, modeLinForm14 V.circ q2 (locVar14 α) = 0 := by
    intro α; rw [hq2_eq]; unfold regMode14; split_ifs
    · rw [modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    · rw [modeLinForm14_resMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm]
    · rw [modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    · rw [modeLinForm14_mirMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm, locVar14_ne_shiftVar14]
    · rw [modeLinForm14_resMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm]
    · rw [modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
  have hq1_form : modeLinForm14 V.circ q1 = clkLinForm14 V.circ r (weightOf14 r x) := by
    rw [hq1_eq]; exact modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 r x)
  -- 3. p1 cannot be localized, so clkParamsOf14 p1 = some (s, w')
  have hp1_params : ∃ s w', clkParamsOf14 p1 = some (s, w') := by
    rcases mode14_cases p1 with ⟨j1, rfl⟩ | ⟨j1, rfl⟩ | ⟨j1, m1, rl1, rfl⟩ | ⟨r1, rfl⟩ | ⟨k1, w1, rfl⟩ | ⟨α, rfl⟩
    · rw [chan14_resMode14] at hp1_ch; exfalso; rcases hc1_clk with rfl | rfl | rfl | rfl <;> exact absurd hp1_ch (by decide)
    · rw [chan14_mirMode14] at hp1_ch; exfalso; rcases hc1_clk with rfl | rfl | rfl | rfl <;> exact absurd hp1_ch (by decide)
    · rw [chan14_qMode14] at hp1_ch; exfalso
      have hn := bankOrb14_not_clk (V.circ.genBank j1 m1) rl1
      rcases hc1_clk with rfl | rfl | rfl | rfl
      · exact hn.1 hp1_ch
      · exact hn.2.1 hp1_ch
      · exact hn.2.2.2.2.1 hp1_ch
      · exact hn.2.2.2.2.2 hp1_ch
    · exact ⟨r1, 0, clkParamsOf14_mainClkMode14 r1⟩
    · exact ⟨⟨n + L_circ + 1 + k1.val, by unfold totalSteps14; omega⟩, w1.val + 1, clkParamsOf14_mirClkMode14 k1 w1⟩
    · exfalso
      have hα_val : α.castLE (by omega : 12 ≤ 14) = c1 := by rw [← chan14_locMode14 V.circ α, hp1_ch]
      have hi := hres (locVar14 α)
      rw [modeLinForm14_locMode14, hq1_form, clkLinForm14_apply_locVar14, hq2_loc] at hi
      have hp2_loc : modeLinForm14 V.circ p2 (locVar14 α) = 0 := by
        rcases mode14_cases p2 with ⟨j2, rfl⟩ | ⟨j2, rfl⟩ | ⟨j2, m2, rl2, rfl⟩ | ⟨r2, rfl⟩ | ⟨k2, w2, rfl⟩ | ⟨β, rfl⟩
        · rw [modeLinForm14_resMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm]
        · rw [modeLinForm14_mirMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm, locVar14_ne_shiftVar14]
        · rw [modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
        · rw [modeLinForm14_mainClkMode14, clkLinForm14_apply_locVar14]
        · rw [modeLinForm14_mirClkMode14, clkLinForm14_apply_locVar14]
        · rw [chan14_locMode14] at hp2_ch
          have hne : β ≠ α := by
            intro h; subst h
            have hca : c1 = a := hα_val.symm.trans hp2_ch
            rcases hc1_clk with rfl | rfl | rfl | rfl
            · exact ha.1 hca.symm
            · exact ha.2.1 hca.symm
            · exact ha.2.2.1 hca.symm
            · exact ha.2.2.2 hca.symm
          have hne_loc : locVar14 (n := n) (L_circ := L_circ) α ≠ locVar14 β :=
            fun h => hne (locVar14_inj h).symm
          rw [modeLinForm14_locMode14]; unfold unitVec; simp [hne_loc]
      rw [hp2_loc] at hi; simp [unitVec] at hi
  obtain ⟨s, w', hp1_par⟩ := hp1_params
  have hp1_form : modeLinForm14 V.circ p1 = clkLinForm14 V.circ s w' :=
    modeLinForm14_of_clkParamsOf14 V.circ hp1_par
  -- 4. p2 is a non-localized data/reservoir mode (p2.val < n * qBlockSize14 L_circ)
  have hp2_lt : p2.val < n * qBlockSize14 L_circ := by
    rcases mode14_cases p2 with ⟨j2, rfl⟩ | ⟨j2, rfl⟩ | ⟨j2, m2, rl2, rfl⟩ | ⟨r2, rfl⟩ | ⟨k2, w2, rfl⟩ | ⟨β, rfl⟩
    · exact resMode14_lt j2
    · exact mirMode14_lt j2
    · exact qMode14_lt j2 m2 rl2
    · exfalso; rw [chan14_mainClkMode14] at hp2_ch; split_ifs at hp2_ch
      · exact ha.2.2.1 hp2_ch.symm
      · exact ha.2.2.2 hp2_ch.symm
      · exact ha.1 hp2_ch.symm
      · exact ha.2.1 hp2_ch.symm
    · exfalso; rw [chan14_mirClkMode14] at hp2_ch; split_ifs at hp2_ch
      · exact ha.1 hp2_ch.symm
      · exact ha.2.1 hp2_ch.symm
    · exfalso
      have hi := hres (locVar14 β)
      rw [hp1_form, hq1_form, clkLinForm14_apply_locVar14, clkLinForm14_apply_locVar14,
          modeLinForm14_locMode14, hq2_loc] at hi
      simp [unitVec] at hi
  -- 5. Characterize modeLinForm14 of p2 and q2 via their qubit blocks j2 and j
  let j2 : Fin n := ⟨p2.val / qBlockSize14 L_circ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp2_lt)⟩
  have hp2_base : ∃ u2 : Fin (numIndep14 n L_circ), ∃ δ2 : ℕ,
      (u2 = hVar14 j2 ∨ ∃ m2 : Fin (L_circ + 1), u2 = qVar14 j2 m2) ∧
      ∀ i, modeLinForm14 V.circ p2 i = unitVec u2 i + (δ2 : ℤ) * unitVec (shiftVar14 n L_circ) i := by
    rcases mode14_cases p2 with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨j', m', rl', rfl⟩ | ⟨r', rfl⟩ | ⟨k', w', rfl⟩ | ⟨α', rfl⟩
    · have hj' : j' = j2 := Fin.ext (by
        have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
        simp only [j2, resMode14]; exact (Nat.mul_div_cancel j'.val hpos).symm)
      rw [← hj']; exact ⟨hVar14 j', 0, Or.inl rfl, fun i => by rw [modeLinForm14_resMode14]; simp⟩
    · have hj' : j' = j2 := Fin.ext (by
        have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
        simp only [j2, mirMode14]
        rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by unfold qBlockSize14; omega), add_zero])
      rw [← hj']; exact ⟨hVar14 j', 1, Or.inl rfl, fun i => by rw [modeLinForm14_mirMode14]; simp⟩
    · have hj' : j' = j2 := Fin.ext (by
        have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
        have hoff : 2 + 2 * m'.val + (if rl' then 1 else 0) < qBlockSize14 L_circ := by
          unfold qBlockSize14; cases rl' <;> simp <;> omega
        simp only [j2, qMode14]
        have heq : j'.val * qBlockSize14 L_circ + 2 + 2 * m'.val + (if rl' then 1 else 0) =
            qBlockSize14 L_circ * j'.val + (2 + 2 * m'.val + (if rl' then 1 else 0)) := by ring
        rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero])
      rw [← hj']; exact ⟨qVar14 j' m', 0, Or.inr ⟨m', rfl⟩, fun i => by rw [modeLinForm14_qMode14]; simp⟩
    · exfalso; simp only [mainClkMode14] at hp2_lt; omega
    · exfalso; simp only [mirClkMode14] at hp2_lt; omega
    · exfalso; simp only [locMode14] at hp2_lt; omega
  obtain ⟨u2, δ2, hu2_blk, hp2_form⟩ := hp2_base
  have hq2_base : ∃ δ1 : ℕ, ∀ i,
      modeLinForm14 V.circ q2 i = unitVec (regVar14 V.circ r j) i + (δ1 : ℤ) * unitVec (shiftVar14 n L_circ) i := by
    rw [hq2_eq]; unfold regMode14 regVar14
    by_cases h1 : r.val < n
    · rw [if_pos h1, if_pos h1]; split_ifs
      · exact ⟨0, fun i => by rw [modeLinForm14_qMode14]; simp⟩
      · exact ⟨0, fun i => by rw [modeLinForm14_resMode14]; simp⟩
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : r.val ≤ n + L_circ
      · rw [dif_pos h2, dif_pos h2]; exact ⟨0, fun i => by rw [modeLinForm14_qMode14]; simp⟩
      · rw [dif_neg h2, dif_neg h2]
        by_cases hjk : j.val < r.val - (n + L_circ)
        · rw [if_pos hjk, if_pos hjk]; cases x j
          · exact ⟨0, fun i => by simp [modeLinForm14_resMode14]⟩
          · exact ⟨1, fun i => by simp [modeLinForm14_mirMode14]⟩
        · rw [if_neg hjk, if_neg hjk]; exact ⟨0, fun i => by rw [modeLinForm14_qMode14]; simp⟩
  obtain ⟨δ1, hq2_form⟩ := hq2_base
  -- Helper: u2 is disjoint from regVar14 of any qubit l ≠ j2, and regVar14 r j is disjoint from any l ≠ j
  have hu2_ne_reg : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (l : Fin n), l ≠ j2 →
      regVar14 V.circ t l ≠ u2 := by
    intro t l hlj heq
    rcases hu2_blk with rfl | ⟨m2, rfl⟩
    · unfold regVar14 at heq; split_ifs at heq
      all_goals first | exact absurd heq.symm (hVar14_ne_qVar14 _ _ _) | exact hlj (hVar14_inj heq)
    · unfold regVar14 at heq; split_ifs at heq
      all_goals
        first
        | exact absurd heq (hVar14_ne_qVar14 _ _ _)
        | exact hlj (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) heq)).1
  have hshift_ne_reg : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (l : Fin n),
      regVar14 V.circ t l ≠ shiftVar14 n L_circ := by
    intro t l; unfold regVar14; split_ifs
    · exact qVar14_ne_shiftVar14 _ _
    · exact hVar14_ne_shiftVar14 _
    · exact qVar14_ne_shiftVar14 _ _
    · exact hVar14_ne_shiftVar14 _
    · exact qVar14_ne_shiftVar14 _ _
  -- 6. Show j2 = j by evaluating hres at regVar14 V.circ s j (if j2 ≠ j, contradiction!)
  have hj2_eq : j2 = j := by
    by_contra hne
    have hi := hres (regVar14 V.circ s j)
    rw [hp1_form, hq1_form, hp2_form, hq2_form] at hi
    unfold clkLinForm14 at hi
    rw [sum_regVar14_apply_regVar14, sum_regVar14_apply_regVar14, if_pos rfl] at hi
    have hs_shift : unitVec (shiftVar14 n L_circ) (regVar14 V.circ s j) = 0 := by
      unfold unitVec; simp [hshift_ne_reg]
    have hs_u2 : unitVec u2 (regVar14 V.circ s j) = 0 := by
      unfold unitVec; simp [hu2_ne_reg s j (Ne.symm hne)]
    rw [hs_shift, hs_u2] at hi
    unfold unitVec at hi
    by_cases hsame : regVar14 V.circ r j = regVar14 V.circ s j
    · rw [if_pos hsame, if_pos hsame.symm] at hi; omega
    · rw [if_neg hsame, if_neg (Ne.symm hsame)] at hi; omega
  -- 7. For every l ≠ j, regVar14 V.circ r l = regVar14 V.circ s l
  have hother_eq : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l := by
    intro l hlj
    by_contra hne
    have hi := hres (regVar14 V.circ s l)
    rw [hp1_form, hq1_form, hp2_form, hq2_form] at hi
    unfold clkLinForm14 at hi
    rw [sum_regVar14_apply_regVar14, sum_regVar14_apply_regVar14, if_pos rfl, if_neg hne] at hi
    have hs_shift : unitVec (shiftVar14 n L_circ) (regVar14 V.circ s l) = 0 := by
      unfold unitVec; simp [hshift_ne_reg]
    have hs_u2 : unitVec u2 (regVar14 V.circ s l) = 0 := by
      unfold unitVec; simp [hu2_ne_reg s l (hj2_eq ▸ hlj)]
    have hs_rj : unitVec (regVar14 V.circ r j) (regVar14 V.circ s l) = 0 := by
      have hne_rj : regVar14 V.circ s l ≠ regVar14 V.circ r j :=
        fun h => hlj (regVar14_eq_iff_same_qubit V.circ s r l j h)
      unfold unitVec; simp [hne_rj]
    rw [hs_shift, hs_u2, hs_rj] at hi; omega
  -- 8. Exact identity for u2 and δ2 - δ1, then exclude (0, M) and (M, 0), then step_diff_card_2body!
  have hres_simp : ∀ i : Fin (numIndep14 n L_circ),
      (unitVec u2 i - unitVec (regVar14 V.circ s j) i) +
      (((δ2 : ℤ) - (δ1 : ℤ)) - ((w' : ℤ) - (weightOf14 r x : ℤ))) *
        unitVec (shiftVar14 n L_circ) i = 0 := by
    intro i
    have hi := hres i
    rw [hp1_form, hq1_form, hp2_form, hq2_form] at hi
    have hclk_diff : clkLinForm14 V.circ s w' i - clkLinForm14 V.circ r (weightOf14 r x) i =
        (unitVec (regVar14 V.circ r j) i - unitVec (regVar14 V.circ s j) i) -
        ((w' : ℤ) - (weightOf14 r x : ℤ)) * unitVec (shiftVar14 n L_circ) i := by
      unfold clkLinForm14
      have hsum_diff : ∑ l : Fin n, unitVec (regVar14 V.circ r l) i -
          ∑ l : Fin n, unitVec (regVar14 V.circ s l) i =
          unitVec (regVar14 V.circ r j) i - unitVec (regVar14 V.circ s j) i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro l _ hlj; rw [hother_eq l hlj, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    linarith
  have hu2_ne_shift : u2 ≠ shiftVar14 n L_circ := by
    rcases hu2_blk with rfl | ⟨m2, rfl⟩
    · exact hVar14_ne_shiftVar14 _
    · exact qVar14_ne_shiftVar14 _ _
  have hu2_eq : u2 = regVar14 V.circ s j := by
    have hi := hres_simp u2
    have hs0 : unitVec (shiftVar14 n L_circ) u2 = 0 := by unfold unitVec; simp [hu2_ne_shift]
    have hu1 : unitVec u2 u2 = 1 := by simp [unitVec]
    rw [hs0, hu1] at hi
    by_contra hne
    have h0 : unitVec (regVar14 V.circ s j) u2 = 0 := by unfold unitVec; simp [hne]
    rw [h0] at hi; omega
  have hdelta_eq : (δ2 : ℤ) - (δ1 : ℤ) = (w' : ℤ) - (weightOf14 r x : ℤ) := by
    have hi := hres_simp (shiftVar14 n L_circ)
    have h1 : unitVec u2 (shiftVar14 n L_circ) = 0 := by unfold unitVec; simp [hu2_ne_shift.symm]
    have h2 : unitVec (regVar14 V.circ s j) (shiftVar14 n L_circ) = 0 := by
      unfold unitVec; simp [(hshift_ne_reg s j).symm]
    have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
    rw [h1, h2, h3] at hi; linarith
  -- Helper: if u2 = hVar14 j, then p2 is resMode14 j (δ2=0, a=10) or mirMode14 j (δ2=1, a=11)
  have hp2_of_hVar : u2 = hVar14 j → (a = 10 ∧ δ2 = 0) ∨ (a = 11 ∧ δ2 = 1) := by
    intro huh
    rcases mode14_cases p2 with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨j', m', rl', rfl⟩ | ⟨r', rfl⟩ | ⟨k', w'', rfl⟩ | ⟨α', rfl⟩
    · left
      have ha10 : a = 10 := by rw [← hp2_ch, chan14_resMode14]
      have hd0 : δ2 = 0 := by
        have hsh := hp2_form (shiftVar14 n L_circ)
        rw [modeLinForm14_resMode14] at hsh
        have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j') (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hVar14_ne_shiftVar14 j').symm]
        have h2 : unitVec u2 (shiftVar14 n L_circ) = 0 := by unfold unitVec; simp [hu2_ne_shift.symm]
        have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
        rw [h1, h2, h3] at hsh; omega
      exact ⟨ha10, hd0⟩
    · right
      have ha11 : a = 11 := by rw [← hp2_ch, chan14_mirMode14]
      have hd1 : δ2 = 1 := by
        have hsh := hp2_form (shiftVar14 n L_circ)
        rw [modeLinForm14_mirMode14] at hsh; dsimp only at hsh
        have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j') (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hVar14_ne_shiftVar14 j').symm]
        have h2 : unitVec u2 (shiftVar14 n L_circ) = 0 := by unfold unitVec; simp [hu2_ne_shift.symm]
        have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
        rw [h1, h2, h3] at hsh; omega
      exact ⟨ha11, hd1⟩
    · exfalso
      have hsh := hp2_form (qVar14 j' m')
      rw [modeLinForm14_qMode14, huh] at hsh
      have h1 : unitVec (qVar14 j' m') (qVar14 j' m') = 1 := by simp [unitVec]
      have h2 : unitVec (hVar14 j) (qVar14 j' m') = 0 := by unfold unitVec; simp [(hVar14_ne_qVar14 j j' m').symm]
      have h3 : unitVec (shiftVar14 n L_circ) (qVar14 j' m') = 0 := by unfold unitVec; simp [qVar14_ne_shiftVar14]
      rw [h1, h2, h3] at hsh; omega
    · exfalso; simp only [mainClkMode14] at hp2_lt; omega
    · exfalso; simp only [mirClkMode14] at hp2_lt; omega
    · exfalso; simp only [locMode14] at hp2_lt; omega
  have hpar_rs : r.val % 2 ≠ s.val % 2 := by
    have hp1_par' := clkMode_parity_of_chan14 V hp1_par
    have hq1_par' := clkMode_parity_of_chan14 V (hq1_eq ▸ clkParamsOf14_clkModeOf14 r x)
    rw [hp1_ch] at hp1_par'; rw [hq1_ch] at hq1_par'
    rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := hp1_par'.2 (Or.inl rfl); have h2 := hq1_par'.1 (Or.inl rfl); omega
    · have h1 := hp1_par'.1 (Or.inl rfl); have h2 := hq1_par'.2 (Or.inl rfl); omega
    · have h1 := hp1_par'.2 (Or.inl rfl); have h2 := hq1_par'.1 (Or.inr rfl); omega
    · have h1 := hp1_par'.1 (Or.inr rfl); have h2 := hq1_par'.2 (Or.inl rfl); omega
    · have h1 := hp1_par'.2 (Or.inr rfl); have h2 := hq1_par'.1 (Or.inl rfl); omega
    · have h1 := hp1_par'.1 (Or.inl rfl); have h2 := hq1_par'.2 (Or.inr rfl); omega
  have hnot0M : ¬ (r.val = 0 ∧ s.val = totalSteps14 n L_circ) := by
    rintro ⟨hr0, hsM⟩
    have hq1_0 : q1 = mainClkMode14 0 := by
      rw [hq1_eq]; unfold clkModeOf14; rw [dif_neg (by omega)]; exact congrArg mainClkMode14 (Fin.ext hr0)
    have hc2_12 : c2 = 12 := by rw [← hq1_ch, hq1_0, chan14_mainClkMode14]; simp
    have hq2_res : q2 = resMode14 j := by
      rw [hq2_eq]; unfold regMode14; rw [if_pos (by have := V.hn_pos; omega), if_neg (by omega)]
    have hb10 : b = 10 := by rw [← hq2_ch, hq2_res, chan14_resMode14]
    have hd1 : δ1 = 0 := by
      have hsh := hq2_form (shiftVar14 n L_circ)
      rw [hq2_res, modeLinForm14_resMode14] at hsh
      have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
        unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
      have h2 : unitVec (regVar14 V.circ r j) (shiftVar14 n L_circ) = 0 := by
        unfold unitVec; simp [(hshift_ne_reg r j).symm]
      have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
      rw [h1, h2, h3] at hsh; omega
    have hu2_h : u2 = hVar14 j := by
      rw [hu2_eq]; unfold regVar14
      rw [if_neg (by unfold totalSteps14 at hsM; omega),
          dif_neg (by unfold totalSteps14 at hsM; have := V.hn_pos; omega),
          if_pos (by unfold totalSteps14 at hsM; omega)]
    have hd2 : δ2 = 0 := by
      rcases hp2_of_hVar hu2_h with ⟨_, h0⟩ | ⟨ha11, _⟩
      · exact h0
      · exact absurd ⟨ha11, hb10⟩ hno_00'.1
    have hwr : weightOf14 r x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
    have hw'0 : w' = 0 := by omega
    have hp1_M : p1 = mainClkMode14 s := clkParamsOf14_inj hp1_par (hw'0 ▸ clkParamsOf14_mainClkMode14 s)
    have hc1_13 : c1 = 13 := by
      rw [← hp1_ch, hp1_M, chan14_mainClkMode14]
      rw [if_neg (by omega), if_pos hsM]
    rcases hclk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [hc1_13] at h1 <;> rw [hc2_12] at h2 <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  have hnotM0 : ¬ (r.val = totalSteps14 n L_circ ∧ s.val = 0) := by
    rintro ⟨hrM, hs0⟩
    have hw'0 : w' = 0 := by
      rcases mode14_cases p1 with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨j', m', rl', rfl⟩ | ⟨r', rfl⟩ | ⟨k', w'', rfl⟩ | ⟨α', rfl⟩
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (resMode14_lt j')] at hp1_par; cases hp1_par
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (mirMode14_lt j')] at hp1_par; cases hp1_par
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (qMode14_lt j' m' rl')] at hp1_par; cases hp1_par
      · rw [clkParamsOf14_mainClkMode14] at hp1_par; exact (Prod.ext_iff.mp (Option.some.inj hp1_par)).2.symm
      · rw [clkParamsOf14_mirClkMode14] at hp1_par
        have hsv : s.val = n + L_circ + 1 + k'.val := congrArg Fin.val (Prod.ext_iff.mp (Option.some.inj hp1_par)).1.symm
        omega
      · unfold clkParamsOf14 at hp1_par
        have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α').val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
        have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α').val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
        have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α').val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3] at hp1_par; cases hp1_par
    have hu2_h : u2 = hVar14 j := by
      rw [hu2_eq]; unfold regVar14; rw [if_pos (by have := V.hn_pos; omega), if_neg (by omega)]
    have hq2_cases : (b = 10 ∧ δ1 = 0) ∨ (b = 11 ∧ δ1 = 1) := by
      have hq2_m : q2 = if x j then mirMode14 j else resMode14 j := by
        rw [hq2_eq]; unfold regMode14
        rw [if_neg (by unfold totalSteps14 at hrM; omega),
            dif_neg (by unfold totalSteps14 at hrM; have := V.hn_pos; omega),
            if_pos (by unfold totalSteps14 at hrM; omega)]
      cases hxj : x j
      · rw [hxj, if_neg Bool.false_ne_true] at hq2_m
        left; refine ⟨by rw [← hq2_ch, hq2_m, chan14_resMode14], ?_⟩
        have hsh := hq2_form (shiftVar14 n L_circ)
        rw [hq2_m, modeLinForm14_resMode14] at hsh
        have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
        have h2 : unitVec (regVar14 V.circ r j) (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hshift_ne_reg r j).symm]
        have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
        rw [h1, h2, h3] at hsh; omega
      · rw [hxj, if_pos rfl] at hq2_m
        right; refine ⟨by rw [← hq2_ch, hq2_m, chan14_mirMode14], ?_⟩
        have hsh := hq2_form (shiftVar14 n L_circ)
        rw [hq2_m, modeLinForm14_mirMode14] at hsh; dsimp only at hsh
        have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
        have h2 : unitVec (regVar14 V.circ r j) (shiftVar14 n L_circ) = 0 := by
          unfold unitVec; simp [(hshift_ne_reg r j).symm]
        have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
        rw [h1, h2, h3] at hsh; omega
    have hdeq : δ2 = δ1 := by
      rcases hp2_of_hVar hu2_h with ⟨ha10, hd2⟩ | ⟨ha11, hd2⟩ <;>
        rcases hq2_cases with ⟨hb10, hd1⟩ | ⟨hb11, hd1⟩
      · omega
      · exact absurd ⟨ha10, hb11⟩ hno_00'.2
      · exact absurd ⟨ha11, hb10⟩ hno_00'.1
      · omega
    have hwr : weightOf14 r x = 0 := by omega
    have hp1_0 : p1 = mainClkMode14 s := clkParamsOf14_inj hp1_par (hw'0 ▸ clkParamsOf14_mainClkMode14 s)
    have hq1_M : q1 = mainClkMode14 r :=
      clkParamsOf14_inj (hq1_eq ▸ clkParamsOf14_clkModeOf14 r x) (hwr ▸ clkParamsOf14_mainClkMode14 r)
    have hc1_12 : c1 = 12 := by rw [← hp1_ch, hp1_0, chan14_mainClkMode14, if_pos hs0]
    have hc2_13 : c2 = 13 := by rw [← hq1_ch, hq1_M, chan14_mainClkMode14, if_neg (by omega), if_pos hrM]
    rcases hclk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [hc1_12] at h1 <;> rw [hc2_13] at h2 <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  have hcard_le1 : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l) ⊆ {j} := by
      intro l hl; rw [Finset.mem_singleton]; by_contra hne
      exact (Finset.mem_filter.mp hl).2 (hother_eq l hne)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hadj := step_diff_card_2body V r s hpar_rs hnot0M hnotM0 hcard_le1
  refine ⟨hq1_eq, j, s, w', hq2_eq, hp1_par, hadj, hother_eq, hp2_lt, ?_, ?_⟩
  · exact congrArg Fin.val hj2_eq
  · intro i
    have hi := hres i
    rw [hp1_form, hq1_form] at hi
    have hclk_diff : clkLinForm14 V.circ s w' i - clkLinForm14 V.circ r (weightOf14 r x) i =
        (unitVec (regVar14 V.circ r j) i - unitVec (regVar14 V.circ s j) i) -
        ((w' : ℤ) - (weightOf14 r x : ℤ)) * unitVec (shiftVar14 n L_circ) i := by
      unfold clkLinForm14
      have hsum_diff : ∑ l : Fin n, unitVec (regVar14 V.circ r l) i -
          ∑ l : Fin n, unitVec (regVar14 V.circ s l) i =
          unitVec (regVar14 V.circ r j) i - unitVec (regVar14 V.circ s j) i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro l _ hlj; rw [hother_eq l hlj, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith
    linarith

/-- Non-clock data/reservoir channel pairs `(a, b)` permitted in `fixedImpurity14` 2-body terms. -/
@[reducible] def validDataPair14 (a b : Fin 14) : Prop :=
  (a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 12 ∧ a ≠ 13) ∧
  (b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 12 ∧ b ≠ 13) ∧
  ¬ (a = 11 ∧ b = 10) ∧ ¬ (a = 10 ∧ b = 11) ∧
  ¬ (a = 1 ∧ b = 10) ∧ ¬ (a = 0 ∧ b = 11) ∧
  ¬ (a = 10 ∧ b = 1) ∧ ¬ (a = 11 ∧ b = 0)

lemma enc14State_clkModeOf14_self {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    enc14State C r x (clkModeOf14 r x) = true :=
  (enc14State_iff_true C r x (clkModeOf14 r x)).mpr (Or.inl rfl)

lemma enc14State_regMode14_self {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n) :
    enc14State C r x (regMode14 C r x j) = true :=
  (enc14State_iff_true C r x (regMode14 C r x j)).mpr (Or.inr ⟨j, rfl⟩)

lemma eta14_mainClkMode14_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    eta14 C 12 (mainClkMode14 0) = 1 := by
  unfold eta14; simp

lemma eta14_mainClkMode14_last {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    eta14 C 13 (mainClkMode14 (Fin.last (totalSteps14 n L_circ))) = 1 := by
  unfold eta14; simp

lemma qMode14_inj_m {n L_circ : ℕ} {j : Fin n} {m1 m2 : Fin (L_circ + 1)} {rl1 rl2 : Bool}
    (h : qMode14 j m1 rl1 = qMode14 j m2 rl2) : m1 = m2 ∧ rl1 = rl2 := by
  have hv := congrArg Fin.val h; simp only [qMode14] at hv
  cases rl1 <;> cases rl2 <;> simp at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- Helper: `enc14State` is injective in `r` (the step index). -/
lemma enc14State_inj_step {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r1 r2 : Fin (totalSteps14 n L_circ + 1)} {x1 x2 : Fin n → Bool}
    (h : enc14State C r1 x1 = enc14State C r2 x2) : r1 = r2 := by
  have hc := congrFun h (clkModeOf14 r1 x1)
  rw [enc14State_clkModeOf14_self] at hc
  rcases (enc14State_iff_true C r2 x2 (clkModeOf14 r1 x1)).mp hc.symm with hclk | ⟨j, hreg⟩
  · have h1 := clkParamsOf14_clkModeOf14 r1 x1
    have h2 := clkParamsOf14_clkModeOf14 r2 x2
    rw [hclk] at h1
    exact (Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))).1
  · exfalso
    have hge := clkModeOf14_ge r1 x1
    have hlt := regMode14_lt C r2 x2 j
    omega

lemma clkModeOf14_ne_of_step_ne {n L_circ : ℕ}
    {r s : Fin (totalSteps14 n L_circ + 1)} {x y : Fin n → Bool} (hrs : r ≠ s) :
    clkModeOf14 s y ≠ clkModeOf14 r x := by
  intro h
  have h1 := clkParamsOf14_clkModeOf14 s y
  have h2 := clkParamsOf14_clkModeOf14 r x
  rw [h] at h1
  exact hrs (Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))).1.symm

lemma regMode14_ne_of_regVar14_ne {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r s : Fin (totalSteps14 n L_circ + 1)} {x y : Fin n → Bool} {j : Fin n}
    (h : regVar14 C r j ≠ regVar14 C s j) :
    regMode14 C r x j ≠ regMode14 C s y j := by
  have hq_ne_r : ∀ (m : Fin (L_circ + 1)) (rl : Bool), qMode14 j m rl ≠ resMode14 j := fun m rl heq => by
    have := congrArg Fin.val heq; simp only [qMode14, resMode14] at this; omega
  have hq_ne_m : ∀ (m : Fin (L_circ + 1)) (rl : Bool), qMode14 j m rl ≠ mirMode14 j := fun m rl heq => by
    have := congrArg Fin.val heq; simp only [qMode14, mirMode14] at this; omega
  have hq_ne_if : ∀ (m : Fin (L_circ + 1)) (rl b : Bool), qMode14 j m rl ≠ (if b then mirMode14 j else resMode14 j) := by
    intro m rl b; cases b <;> simp [hq_ne_r, hq_ne_m]
  intro heq; apply h
  unfold regMode14 at heq; unfold regVar14
  by_cases h1r : r.val < n <;> by_cases h1s : s.val < n
  · rw [if_pos h1r, if_pos h1s] at heq ⊢
    by_cases hjr : j.val < r.val <;> by_cases hjs : j.val < s.val
    · rw [if_pos hjr, if_pos hjs]
    · rw [if_pos hjr, if_neg hjs] at heq; exact absurd heq (hq_ne_r _ _)
    · rw [if_neg hjr, if_pos hjs] at heq; exact absurd heq.symm (hq_ne_r _ _)
    · rw [if_neg hjr, if_neg hjs]
  · rw [if_pos h1r, if_neg h1s] at heq ⊢
    by_cases h2s : s.val ≤ n + L_circ
    · rw [dif_pos h2s] at heq ⊢
      by_cases hjr : j.val < r.val
      · rw [if_pos hjr] at heq ⊢; rw [(qMode14_inj_m heq).1]
      · rw [if_neg hjr] at heq; exact absurd heq.symm (hq_ne_r _ _)
    · rw [dif_neg h2s] at heq ⊢
      by_cases hjr : j.val < r.val <;> by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjr, if_pos hjs] at heq; exact absurd heq (hq_ne_if _ _ _)
      · rw [if_pos hjr, if_neg hjs] at heq ⊢; rw [(qMode14_inj_m heq).1]
      · rw [if_neg hjr, if_pos hjs]
      · rw [if_neg hjr, if_neg hjs] at heq; exact absurd heq.symm (hq_ne_r _ _)
  · rw [if_neg h1r, if_pos h1s] at heq ⊢
    by_cases h2r : r.val ≤ n + L_circ
    · rw [dif_pos h2r] at heq ⊢
      by_cases hjs : j.val < s.val
      · rw [if_pos hjs] at heq ⊢; rw [(qMode14_inj_m heq).1]
      · rw [if_neg hjs] at heq; exact absurd heq (hq_ne_r _ _)
    · rw [dif_neg h2r] at heq ⊢
      by_cases hjr : j.val < r.val - (n + L_circ) <;> by_cases hjs : j.val < s.val
      · rw [if_pos hjr, if_pos hjs] at heq; exact absurd heq.symm (hq_ne_if _ _ _)
      · rw [if_pos hjr, if_neg hjs]
      · rw [if_neg hjr, if_pos hjs] at heq ⊢; rw [(qMode14_inj_m heq).1]
      · rw [if_neg hjr, if_neg hjs] at heq; exact absurd heq (hq_ne_r _ _)
  · rw [if_neg h1r, if_neg h1s] at heq ⊢
    by_cases h2r : r.val ≤ n + L_circ <;> by_cases h2s : s.val ≤ n + L_circ
    · rw [dif_pos h2r, dif_pos h2s] at heq ⊢; rw [(qMode14_inj_m heq).1]
    · rw [dif_pos h2r, dif_neg h2s] at heq ⊢
      by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjs] at heq; exact absurd heq (hq_ne_if _ _ _)
      · rw [if_neg hjs] at heq ⊢; rw [(qMode14_inj_m heq).1]
    · rw [dif_neg h2r, dif_pos h2s] at heq ⊢
      by_cases hjr : j.val < r.val - (n + L_circ)
      · rw [if_pos hjr] at heq; exact absurd heq.symm (hq_ne_if _ _ _)
      · rw [if_neg hjr] at heq ⊢; rw [(qMode14_inj_m heq).1]
    · rw [dif_neg h2r, dif_neg h2s] at heq ⊢
      by_cases hjr : j.val < r.val - (n + L_circ) <;> by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjr, if_pos hjs]
      · rw [if_pos hjr, if_neg hjs] at heq; exact absurd heq.symm (hq_ne_if _ _ _)
      · rw [if_neg hjr, if_pos hjs] at heq; exact absurd heq (hq_ne_if _ _ _)
      · rw [if_neg hjr, if_neg hjs]

lemma regMode14_eq_of_regVar14_eq {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    {r s : Fin (totalSteps14 n L_circ + 1)} {x y : Fin n → Bool} {j : Fin n}
    (hxy : x j = y j)
    (hzero : (r.val < n ∨ s.val < n) → x j = false ∧ y j = false)
    (hvar : regVar14 C r j = regVar14 C s j) :
    regMode14 C r x j = regMode14 C s y j := by
  have hqv : ∀ {m1 m2 : Fin (L_circ + 1)}, qVar14 j m1 = qVar14 j m2 → m1 = m2 := fun h =>
    (Prod.ext_iff.mp (@qVar14_inj n L_circ (j, _) (j, _) h)).2
  unfold regVar14 at hvar; unfold regMode14
  by_cases h1r : r.val < n <;> by_cases h1s : s.val < n
  · rw [if_pos h1r, if_pos h1s] at hvar ⊢
    by_cases hjr : j.val < r.val <;> by_cases hjs : j.val < s.val
    · rw [if_pos hjr, if_pos hjs]
    · rw [if_pos hjr, if_neg hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
    · rw [if_neg hjr, if_pos hjs] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
    · rw [if_neg hjr, if_neg hjs]
  · rw [if_pos h1r, if_neg h1s] at hvar ⊢
    obtain ⟨_, hy0⟩ := hzero (Or.inl h1r)
    by_cases h2s : s.val ≤ n + L_circ
    · rw [dif_pos h2s] at hvar ⊢
      by_cases hjr : j.val < r.val
      · rw [if_pos hjr] at hvar ⊢; rw [← hqv hvar, hy0]
      · rw [if_neg hjr] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
    · rw [dif_neg h2s] at hvar ⊢
      by_cases hjr : j.val < r.val <;> by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjr, if_pos hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
      · rw [if_pos hjr, if_neg hjs] at hvar ⊢; rw [← hqv hvar, hy0]
      · rw [if_neg hjr, if_pos hjs, hy0]; rfl
      · rw [if_neg hjr, if_neg hjs] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
  · rw [if_neg h1r, if_pos h1s] at hvar ⊢
    obtain ⟨hx0, _⟩ := hzero (Or.inr h1s)
    by_cases h2r : r.val ≤ n + L_circ
    · rw [dif_pos h2r] at hvar ⊢
      by_cases hjs : j.val < s.val
      · rw [if_pos hjs] at hvar ⊢; rw [hqv hvar, hx0]
      · rw [if_neg hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
    · rw [dif_neg h2r] at hvar ⊢
      by_cases hjr : j.val < r.val - (n + L_circ) <;> by_cases hjs : j.val < s.val
      · rw [if_pos hjr, if_pos hjs] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
      · rw [if_pos hjr, if_neg hjs, hx0]; rfl
      · rw [if_neg hjr, if_pos hjs] at hvar ⊢; rw [hqv hvar, hx0]
      · rw [if_neg hjr, if_neg hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
  · rw [if_neg h1r, if_neg h1s] at hvar ⊢
    by_cases h2r : r.val ≤ n + L_circ <;> by_cases h2s : s.val ≤ n + L_circ
    · rw [dif_pos h2r, dif_pos h2s] at hvar ⊢; rw [hqv hvar, hxy]
    · rw [dif_pos h2r, dif_neg h2s] at hvar ⊢
      by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
      · rw [if_neg hjs] at hvar ⊢; rw [hqv hvar, hxy]
    · rw [dif_neg h2r, dif_pos h2s] at hvar ⊢
      by_cases hjr : j.val < r.val - (n + L_circ)
      · rw [if_pos hjr] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
      · rw [if_neg hjr] at hvar ⊢; rw [hqv hvar, hxy]
    · rw [dif_neg h2r, dif_neg h2s] at hvar ⊢
      by_cases hjr : j.val < r.val - (n + L_circ) <;> by_cases hjs : j.val < s.val - (n + L_circ)
      · rw [if_pos hjr, if_pos hjs, hxy]
      · rw [if_pos hjr, if_neg hjs] at hvar; exact absurd hvar (hVar14_ne_qVar14 _ _ _)
      · rw [if_neg hjr, if_pos hjs] at hvar; exact absurd hvar.symm (hVar14_ne_qVar14 _ _ _)
      · rw [if_neg hjr, if_neg hjs, hxy]

lemma enc14State_update_1qubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x y : Fin n → Bool) (j : Fin n)
    (hother : ∀ l : Fin n, l ≠ j → regMode14 C r x l = regMode14 C s y l) :
    Function.update
      (Function.update
        (Function.update
          (Function.update (enc14State C r x) (regMode14 C r x j) false)
          (regMode14 C s y j) true)
        (clkModeOf14 r x) false)
      (clkModeOf14 s y) true =
    enc14State C s y := by
  funext p
  by_cases hp_cs : p = clkModeOf14 s y
  · rw [hp_cs, Function.update_self, enc14State_clkModeOf14_self]
  · rw [Function.update_of_ne hp_cs]
    by_cases hp_cr : p = clkModeOf14 r x
    · rw [hp_cr, Function.update_self]
      symm; rw [Bool.eq_false_iff]; intro ht
      rcases (enc14State_iff_true C s y (clkModeOf14 r x)).mp ht with heq | ⟨l, heq⟩
      · exact hp_cs (hp_cr.trans heq)
      · have := clkModeOf14_ge r x; rw [heq] at this; have := regMode14_lt C s y l; omega
    · rw [Function.update_of_ne hp_cr]
      by_cases hp_qs : p = regMode14 C s y j
      · rw [hp_qs, Function.update_self, enc14State_regMode14_self]
      · rw [Function.update_of_ne hp_qs]
        by_cases hp_qr : p = regMode14 C r x j
        · rw [hp_qr, Function.update_self]
          symm; rw [Bool.eq_false_iff]; intro ht
          rcases (enc14State_iff_true C s y (regMode14 C r x j)).mp ht with heq | ⟨l, heq⟩
          · have := clkModeOf14_ge s y; rw [← heq] at this; have := regMode14_lt C r x j; omega
          · by_cases hlj : l = j
            · subst hlj; exact hp_qs (hp_qr.trans heq)
            · have hblk1 := regMode14_div C r x j
              have hblk2 := regMode14_div C s y l
              rw [heq] at hblk1; exact hlj (Fin.ext (hblk2.symm.trans hblk1))
        · rw [Function.update_of_ne hp_qr]
          cases hL : enc14State C r x p
          · symm; rw [Bool.eq_false_iff]; intro ht
            rcases (enc14State_iff_true C s y p).mp ht with heq | ⟨l, heq⟩
            · exact hp_cs heq
            · by_cases hlj : l = j
              · subst hlj; exact hp_qs heq
              · have := enc14State_regMode14_self C r x l
                rw [hother l hlj, ← heq, hL] at this; cases this
          · rcases (enc14State_iff_true C r x p).mp hL with heq | ⟨l, heq⟩
            · exact absurd heq hp_cr
            · by_cases hlj : l = j
              · subst hlj; exact absurd heq hp_qr
              · rw [heq, hother l hlj, enc14State_regMode14_self]

lemma jwHop_2body14_enc14State {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x y : Fin n → Bool) (j : Fin n)
    (hrs : r ≠ s) (hj_ne : regMode14 C r x j ≠ regMode14 C s y j)
    (hother : ∀ l : Fin n, l ≠ j → regMode14 C r x l = regMode14 C s y l) :
    (((jwAnnihilate (clkModeOf14 s y))ᴴ * jwAnnihilate (clkModeOf14 r x)) *
     ((jwAnnihilate (regMode14 C s y j))ᴴ * jwAnnihilate (regMode14 C r x j))) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp =
    (fockBasisVec (enc14State C s y)).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hq_hop : ((jwAnnihilate (regMode14 C s y j))ᴴ * jwAnnihilate (regMode14 C r x j)) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (enc14State C r x)
        (regMode14 C r x j) false) (regMode14 C s y j) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · exact enc14State_regMode14_self C r x j
    · intro _; rw [Bool.eq_false_iff]; intro ht
      rcases (enc14State_iff_true C r x (regMode14 C s y j)).mp ht with heq | ⟨l, heq⟩
      · have := clkModeOf14_ge r x; rw [← heq] at this; have := regMode14_lt C s y j; omega
      · have hlj : l = j := Fin.ext (by
          have h1 := regMode14_div C s y j; have h2 := regMode14_div C r x l
          rw [heq] at h1; exact h2.symm.trans h1)
        subst hlj; exact hj_ne heq.symm
    · intro k hbet
      exact enc14State_false_between_same_qubit C r x j (regMode14 C s y j) (regMode14 C r x j)
        (regMode14_lt C s y j) (regMode14_lt C r x j) (regMode14_div C s y j) (regMode14_div C r x j)
        rfl k hbet
  rw [hq_hop, ← enc14State_update_1qubit C r s x y j hother]
  apply jwHop_mulVec_zero_sign
  · have hne1 : clkModeOf14 r x ≠ regMode14 C s y j := fun h => by
      have := clkModeOf14_ge r x; rw [h] at this; have := regMode14_lt C s y j; omega
    have hne2 : clkModeOf14 r x ≠ regMode14 C r x j := fun h => by
      have := clkModeOf14_ge r x; rw [h] at this; have := regMode14_lt C r x j; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, enc14State_clkModeOf14_self]
  · intro _
    have hne1 : clkModeOf14 s y ≠ regMode14 C s y j := fun h => by
      have := clkModeOf14_ge s y; rw [h] at this; have := regMode14_lt C s y j; omega
    have hne2 : clkModeOf14 s y ≠ regMode14 C r x j := fun h => by
      have := clkModeOf14_ge s y; rw [h] at this; have := regMode14_lt C r x j; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Bool.eq_false_iff]
    intro ht
    rcases (enc14State_iff_true C r x (clkModeOf14 s y)).mp ht with heq | ⟨l, heq⟩
    · exact clkModeOf14_ne_of_step_ne hrs heq
    · have := clkModeOf14_ge s y; rw [heq] at this; have := regMode14_lt C r x l; omega
  · intro k hbet
    have hk_ge : n * qBlockSize14 L_circ ≤ k.val := by
      have h1 := clkModeOf14_ge s y; have h2 := clkModeOf14_ge r x
      rcases hbet with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [Fin.lt_def] at h <;> omega
    have hne1 : k ≠ regMode14 C s y j := fun h => by rw [h] at hk_ge; have := regMode14_lt C s y j; omega
    have hne2 : k ≠ regMode14 C r x j := fun h => by rw [h] at hk_ge; have := regMode14_lt C r x j; omega
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact enc14State_false_between_clk C r x (clkModeOf14 s y) (clkModeOf14 r x)
      (clkModeOf14_ge s y) rfl k hbet

lemma enc14State_update_2qubit {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j k : Fin n) (hjk : j ≠ k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → regMode14 C r x l = regMode14 C s x l) :
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update (enc14State C r x) (regMode14 C r x k) false)
              (regMode14 C s x k) true)
            (regMode14 C r x j) false)
          (regMode14 C s x j) true)
        (clkModeOf14 r x) false)
      (clkModeOf14 s x) true =
    enc14State C s x := by
  funext p
  by_cases hp_cs : p = clkModeOf14 s x
  · rw [hp_cs, Function.update_self, enc14State_clkModeOf14_self]
  · rw [Function.update_of_ne hp_cs]
    by_cases hp_cr : p = clkModeOf14 r x
    · rw [hp_cr, Function.update_self]
      symm; rw [Bool.eq_false_iff]; intro ht
      rcases (enc14State_iff_true C s x (clkModeOf14 r x)).mp ht with heq | ⟨l, heq⟩
      · exact hp_cs (hp_cr.trans heq)
      · have := clkModeOf14_ge r x; rw [heq] at this; have := regMode14_lt C s x l; omega
    · rw [Function.update_of_ne hp_cr]
      by_cases hp_js : p = regMode14 C s x j
      · rw [hp_js, Function.update_self, enc14State_regMode14_self]
      · rw [Function.update_of_ne hp_js]
        by_cases hp_jr : p = regMode14 C r x j
        · rw [hp_jr, Function.update_self]
          symm; rw [Bool.eq_false_iff]; intro ht
          rcases (enc14State_iff_true C s x (regMode14 C r x j)).mp ht with heq | ⟨l, heq⟩
          · have := clkModeOf14_ge s x; rw [← heq] at this; have := regMode14_lt C r x j; omega
          · have hlj : l = j := Fin.ext (by
              have h1 := regMode14_div C r x j; have h2 := regMode14_div C s x l
              rw [heq] at h1; exact h2.symm.trans h1)
            subst hlj; exact hp_js (hp_jr.trans heq)
        · rw [Function.update_of_ne hp_jr]
          by_cases hp_ks : p = regMode14 C s x k
          · rw [hp_ks, Function.update_self, enc14State_regMode14_self]
          · rw [Function.update_of_ne hp_ks]
            by_cases hp_kr : p = regMode14 C r x k
            · rw [hp_kr, Function.update_self]
              symm; rw [Bool.eq_false_iff]; intro ht
              rcases (enc14State_iff_true C s x (regMode14 C r x k)).mp ht with heq | ⟨l, heq⟩
              · have := clkModeOf14_ge s x; rw [← heq] at this; have := regMode14_lt C r x k; omega
              · have hlk : l = k := Fin.ext (by
                  have h1 := regMode14_div C r x k; have h2 := regMode14_div C s x l
                  rw [heq] at h1; exact h2.symm.trans h1)
                subst hlk; exact hp_ks (hp_kr.trans heq)
            · rw [Function.update_of_ne hp_kr]
              cases hL : enc14State C r x p
              · symm; rw [Bool.eq_false_iff]; intro ht
                rcases (enc14State_iff_true C s x p).mp ht with heq | ⟨l, heq⟩
                · exact hp_cs heq
                · by_cases hlj : l = j
                  · subst hlj; exact hp_js heq
                  · by_cases hlk : l = k
                    · subst hlk; exact hp_ks heq
                    · have := enc14State_regMode14_self C r x l
                      rw [hother l hlj hlk, ← heq, hL] at this; cases this
              · rcases (enc14State_iff_true C r x p).mp hL with heq | ⟨l, heq⟩
                · exact absurd heq hp_cr
                · by_cases hlj : l = j
                  · subst hlj; exact absurd heq hp_jr
                  · by_cases hlk : l = k
                    · subst hlk; exact absurd heq hp_kr
                    · rw [heq, hother l hlj hlk, enc14State_regMode14_self]

lemma jwHop_3body14_enc14State {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j k : Fin n) (hjk : j ≠ k)
    (hrs : r ≠ s) (hj_ne : regMode14 C r x j ≠ regMode14 C s x j)
    (hk_ne : regMode14 C r x k ≠ regMode14 C s x k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → regMode14 C r x l = regMode14 C s x l) :
    (((jwAnnihilate (clkModeOf14 s x))ᴴ * jwAnnihilate (clkModeOf14 r x)) *
     (((jwAnnihilate (regMode14 C s x j))ᴴ * jwAnnihilate (regMode14 C r x j)) *
      ((jwAnnihilate (regMode14 C s x k))ᴴ * jwAnnihilate (regMode14 C r x k)))) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp =
    (fockBasisVec (enc14State C s x)).ofLp := by
  rw [← Matrix.mulVec_mulVec]
  have hinner : (((jwAnnihilate (regMode14 C s x j))ᴴ * jwAnnihilate (regMode14 C r x j)) *
      ((jwAnnihilate (regMode14 C s x k))ᴴ * jwAnnihilate (regMode14 C r x k))) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp =
      ((jwAnnihilate (regMode14 C s x j))ᴴ * jwAnnihilate (regMode14 C r x j)) *ᵥ
      (((jwAnnihilate (regMode14 C s x k))ᴴ * jwAnnihilate (regMode14 C r x k)) *ᵥ
        (fockBasisVec (enc14State C r x)).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [hinner]
  have hblk_ne : ∀ (t1 t2 : Fin (totalSteps14 n L_circ + 1)) (a b : Fin n),
      a ≠ b → regMode14 C t1 x a ≠ regMode14 C t2 x b := by
    intro t1 t2 a b hab h
    have h1 := regMode14_div C t1 x a; have h2 := regMode14_div C t2 x b
    rw [h] at h1; exact hab (Fin.ext (h1.symm.trans h2))
  have hk_hop : ((jwAnnihilate (regMode14 C s x k))ᴴ * jwAnnihilate (regMode14 C r x k)) *ᵥ
      (fockBasisVec (enc14State C r x)).ofLp =
      (fockBasisVec (Function.update (Function.update (enc14State C r x)
        (regMode14 C r x k) false) (regMode14 C s x k) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · exact enc14State_regMode14_self C r x k
    · intro _; rw [Bool.eq_false_iff]; intro ht
      rcases (enc14State_iff_true C r x (regMode14 C s x k)).mp ht with heq | ⟨l, heq⟩
      · have := clkModeOf14_ge r x; rw [← heq] at this; have := regMode14_lt C s x k; omega
      · have hlk : l = k := Fin.ext (by
          have h1 := regMode14_div C s x k; have h2 := regMode14_div C r x l
          rw [heq] at h1; exact h2.symm.trans h1)
        subst hlk; exact hk_ne heq.symm
    · intro p hbet
      exact enc14State_false_between_same_qubit C r x k (regMode14 C s x k) (regMode14 C r x k)
        (regMode14_lt C s x k) (regMode14_lt C r x k) (regMode14_div C s x k) (regMode14_div C r x k)
        rfl p hbet
  rw [hk_hop]
  have hj_hop : ((jwAnnihilate (regMode14 C s x j))ᴴ * jwAnnihilate (regMode14 C r x j)) *ᵥ
      (fockBasisVec (Function.update (Function.update (enc14State C r x)
        (regMode14 C r x k) false) (regMode14 C s x k) true)).ofLp =
      (fockBasisVec (Function.update (Function.update
        (Function.update (Function.update (enc14State C r x)
          (regMode14 C r x k) false) (regMode14 C s x k) true)
        (regMode14 C r x j) false) (regMode14 C s x j) true)).ofLp := by
    apply jwHop_mulVec_zero_sign
    · rw [Function.update_of_ne (hblk_ne _ _ _ _ hjk), Function.update_of_ne (hblk_ne _ _ _ _ hjk),
          enc14State_regMode14_self]
    · intro _
      rw [Function.update_of_ne (hblk_ne _ _ _ _ hjk), Function.update_of_ne (hblk_ne _ _ _ _ hjk),
          Bool.eq_false_iff]
      intro ht
      rcases (enc14State_iff_true C r x (regMode14 C s x j)).mp ht with heq | ⟨l, heq⟩
      · have := clkModeOf14_ge r x; rw [← heq] at this; have := regMode14_lt C s x j; omega
      · have hlj : l = j := Fin.ext (by
          have h1 := regMode14_div C s x j; have h2 := regMode14_div C r x l
          rw [heq] at h1; exact h2.symm.trans h1)
        subst hlj; exact hj_ne heq.symm
    · intro p hbet
      have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
      have hdiv_s := regMode14_div C s x j
      have hdiv_r := regMode14_div C r x j
      have hp_lo : j.val * qBlockSize14 L_circ ≤ p.val := by
        have h1 : j.val * qBlockSize14 L_circ ≤ (regMode14 C s x j).val := by
          rw [← hdiv_s]; exact Nat.div_mul_le_self _ _
        have h2 : j.val * qBlockSize14 L_circ ≤ (regMode14 C r x j).val := by
          rw [← hdiv_r]; exact Nat.div_mul_le_self _ _
        rcases hbet with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [Fin.lt_def] at h <;> omega
      have hp_hi : p.val < (j.val + 1) * qBlockSize14 L_circ := by
        have h1 : (regMode14 C s x j).val < (j.val + 1) * qBlockSize14 L_circ := by
          have := (Nat.div_lt_iff_lt_mul hpos).mp (by omega : (regMode14 C s x j).val / qBlockSize14 L_circ < j.val + 1)
          exact this
        have h2 : (regMode14 C r x j).val < (j.val + 1) * qBlockSize14 L_circ := by
          have := (Nat.div_lt_iff_lt_mul hpos).mp (by omega : (regMode14 C r x j).val / qBlockSize14 L_circ < j.val + 1)
          exact this
        rcases hbet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [Fin.lt_def] at h <;> omega
      have hp_div : p.val / qBlockSize14 L_circ = j.val := by
        have hle := (Nat.le_div_iff_mul_le hpos).mpr hp_lo
        have hlt := (Nat.div_lt_iff_lt_mul hpos).mpr hp_hi
        omega
      have hp_ne_ks : p ≠ regMode14 C s x k := fun h => by
        rw [h, regMode14_div] at hp_div; exact hjk (Fin.ext hp_div.symm)
      have hp_ne_kr : p ≠ regMode14 C r x k := fun h => by
        rw [h, regMode14_div] at hp_div; exact hjk (Fin.ext hp_div.symm)
      rw [Function.update_of_ne hp_ne_ks, Function.update_of_ne hp_ne_kr]
      exact enc14State_false_between_same_qubit C r x j (regMode14 C s x j) (regMode14 C r x j)
        (regMode14_lt C s x j) (regMode14_lt C r x j) (regMode14_div C s x j) (regMode14_div C r x j)
        rfl p hbet
  rw [hj_hop, ← enc14State_update_2qubit C r s x j k hjk hother]
  apply jwHop_mulVec_zero_sign
  · have hc_ne : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (a : Fin n), clkModeOf14 r x ≠ regMode14 C t x a := fun t a h => by
      have := clkModeOf14_ge r x; rw [h] at this; have := regMode14_lt C t x a; omega
    rw [Function.update_of_ne (hc_ne _ _), Function.update_of_ne (hc_ne _ _),
        Function.update_of_ne (hc_ne _ _), Function.update_of_ne (hc_ne _ _),
        enc14State_clkModeOf14_self]
  · intro _
    have hc_ne : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (a : Fin n), clkModeOf14 s x ≠ regMode14 C t x a := fun t a h => by
      have := clkModeOf14_ge s x; rw [h] at this; have := regMode14_lt C t x a; omega
    rw [Function.update_of_ne (hc_ne _ _), Function.update_of_ne (hc_ne _ _),
        Function.update_of_ne (hc_ne _ _), Function.update_of_ne (hc_ne _ _), Bool.eq_false_iff]
    intro ht
    rcases (enc14State_iff_true C r x (clkModeOf14 s x)).mp ht with heq | ⟨l, heq⟩
    · exact clkModeOf14_ne_of_step_ne hrs heq
    · have := clkModeOf14_ge s x; rw [heq] at this; have := regMode14_lt C r x l; omega
  · intro p hbet
    have hp_ge : n * qBlockSize14 L_circ ≤ p.val := by
      have h1 := clkModeOf14_ge s x; have h2 := clkModeOf14_ge r x
      rcases hbet with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [Fin.lt_def] at h <;> omega
    have hp_ne : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (a : Fin n), p ≠ regMode14 C t x a := fun t a h => by
      rw [h] at hp_ge; have := regMode14_lt C t x a; omega
    rw [Function.update_of_ne (hp_ne _ _), Function.update_of_ne (hp_ne _ _),
        Function.update_of_ne (hp_ne _ _), Function.update_of_ne (hp_ne _ _)]
    exact enc14State_false_between_clk C r x (clkModeOf14 s x) (clkModeOf14 r x)
      (clkModeOf14_ge s x) rfl p hbet

/-- Clock coupling prefactor in `fixedImpurity14 (uIn14 C) (uOut14 C) (eta14C C)` for clock pair `(c1, c2)`. -/
noncomputable def clkCoupling14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (c1 c2 : Fin 14) : ℝ :=
  if (c1 = 5 ∧ c2 = 12) ∨ (c1 = 12 ∧ c2 = 5) then uIn14 C
  else if (c1 = 13 ∧ c2 = 4) ∨ (c1 = 4 ∧ c2 = 13) then uOut14 C
  else 1

lemma clkCoupling14_mul_eta14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    {c1 c2 : Fin 14} (hclk : validClkPair14 c1 c2)
    {p1 q1 : Fin (modes14 n L_circ)} {s r : Fin (totalSteps14 n L_circ + 1)} {w' w : ℕ}
    (hp1_par : clkParamsOf14 p1 = some (s, w')) (hq1_par : clkParamsOf14 q1 = some (r, w))
    (hp1_ch : chan14 V.circ p1 = c1) (hq1_ch : chan14 V.circ q1 = c2) :
    clkCoupling14 V.circ c1 c2 * (eta14 V.circ c1 p1 * eta14 V.circ c2 q1) =
      clkEta14 V.circ s * clkEta14 V.circ r := by
  have hM_pos : 0 < totalSteps14 n L_circ := by unfold totalSteps14; have := V.hn_pos; omega
  have heta_clk : ∀ (p : Fin (modes14 n L_circ)) (t : Fin (totalSteps14 n L_circ + 1)) (wt : ℕ) (c : Fin 14),
      clkParamsOf14 p = some (t, wt) → chan14 V.circ p = c →
      ((c = 4 ∨ c = 5) → eta14 V.circ c p = clkEta14 V.circ t) ∧
      (c = 12 → t = 0 ∧ eta14 V.circ c p = 1) ∧
      (c = 13 → t = Fin.last (totalSteps14 n L_circ) ∧ eta14 V.circ c p = 1) := by
    intro p t wt c hp hch
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨t0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · unfold clkParamsOf14 at hp; rw [dif_pos (resMode14_lt j)] at hp; cases hp
    · unfold clkParamsOf14 at hp; rw [dif_pos (mirMode14_lt j)] at hp; cases hp
    · unfold clkParamsOf14 at hp; rw [dif_pos (qMode14_lt j m rl)] at hp; cases hp
    · rw [clkParamsOf14_mainClkMode14] at hp
      have ht : t0 = t := (Prod.ext_iff.mp (Option.some.inj hp)).1
      subst ht; rw [chan14_mainClkMode14] at hch
      refine ⟨?_, ?_, ?_⟩
      · intro hc45
        by_cases h0 : t0.val = 0
        · rw [if_pos h0] at hch; rcases hc45 with rfl | rfl <;> exact absurd hch (by decide)
        · by_cases hM : t0.val = totalSteps14 n L_circ
          · rw [if_neg h0, if_pos hM] at hch; rcases hc45 with rfl | rfl <;> exact absurd hch (by decide)
          · rw [if_neg h0, if_neg hM] at hch
            rw [← hch]; exact eta14_mainClkMode14_mid V.circ t0 (by omega) (by have := t0.isLt; omega)
      · intro hc12; subst hc12
        have ht0 : t0.val = 0 := by
          by_contra hne; rw [if_neg hne] at hch; split_ifs at hch <;> exact absurd hch (by decide)
        have ht_eq : t0 = 0 := Fin.ext ht0
        rw [ht_eq]; exact ⟨rfl, eta14_mainClkMode14_zero V.circ⟩
      · intro hc13; subst hc13
        have ht0 : t0.val ≠ 0 := by intro h0; rw [if_pos h0] at hch; exact absurd hch (by decide)
        have htM : t0.val = totalSteps14 n L_circ := by
          by_contra hne; rw [if_neg ht0, if_neg hne] at hch; split_ifs at hch <;> exact absurd hch (by decide)
        have ht_eq : t0 = Fin.last (totalSteps14 n L_circ) := Fin.ext htM
        rw [ht_eq]; exact ⟨rfl, eta14_mainClkMode14_last V.circ⟩
    · rw [clkParamsOf14_mirClkMode14] at hp
      have ht : (⟨n + L_circ + 1 + k0.val, by unfold totalSteps14; omega⟩ : Fin (totalSteps14 n L_circ + 1)) = t :=
        (Prod.ext_iff.mp (Option.some.inj hp)).1
      subst ht; rw [chan14_mirClkMode14] at hch
      refine ⟨?_, ?_, ?_⟩
      · intro _; rw [← hch]; exact eta14_mirClkMode14 V.circ k0 w0
      · intro hc12; subst hc12; split_ifs at hch <;> exact absurd hch (by decide)
      · intro hc13; subst hc13; split_ifs at hch <;> exact absurd hch (by decide)
    · unfold clkParamsOf14 at hp
      have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
      have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
      have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
      rw [dif_neg h1, dif_neg h2, dif_neg h3] at hp; cases hp
  have hp := heta_clk p1 s w' c1 hp1_par hp1_ch
  have hq := heta_clk q1 r w c2 hq1_par hq1_ch
  unfold clkCoupling14
  rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hp.1 (Or.inr rfl), hq.1 (Or.inl rfl)]
  · simp [hp.1 (Or.inl rfl), hq.1 (Or.inr rfl)]
  · obtain ⟨hr0, hq1⟩ := hq.2.1 rfl; rw [hr0, hp.1 (Or.inr rfl), hq1]; simp [uIn14]; ring
  · obtain ⟨hs0, hp1⟩ := hp.2.1 rfl; rw [hs0, hq.1 (Or.inr rfl), hp1]; simp [uIn14]
  · obtain ⟨hsM, hp1⟩ := hp.2.2 rfl; rw [hsM, hq.1 (Or.inl rfl), hp1]; simp [uOut14]
  · obtain ⟨hrM, hq1⟩ := hq.2.2 rfl; rw [hrM, hp.1 (Or.inl rfl), hq1]; simp [uOut14]; ring

/-- **Master 3-Body Resonance Classification Lemma**:
    For any CZ channel tuple `(c1, c2, a1, b1, a2, b2)` appearing in `fixedImpurity14` (`opCZ` or `opCZd`),
    any resonant tuple `(p1, q1, p2, q2, p3, q3)` with `q1, q2, q3` occupied in `enc14State V.circ r x`
    occurs strictly inside Stage 2 (`n ≤ r, s ≤ n + L_circ`), at an adjacent step (`s = r + 1 ∨ r = s + 1`),
    with `q1 = mainClkMode14 r`, `p1 = mainClkMode14 s`, two distinct qubits `j2 ≠ j3` both changing
    generation (`regVar14 r j2 ≠ regVar14 s j2`, `regVar14 r j3 ≠ regVar14 s j3`), all other qubits
    unchanged, and `p2 = regMode14 V.circ s x j2`, `p3 = regMode14 V.circ s x j3`! -/
lemma resonant_3body14_classify {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    {rev : Bool} {c1 c2 a1 b1 a2 b2 : Fin 14}
    (hc : if rev then c1 = 4 ∧ c2 = 5 else c1 = 5 ∧ c2 = 4)
    (ha1 : if rev then a1 = 0 ∨ a1 = 1 else a1 = 6 ∨ a1 = 7)
    (hb1 : if rev then b1 = 6 ∨ b1 = 7 else b1 = 0 ∨ b1 = 1)
    (ha2 : if rev then a2 = 2 ∨ a2 = 3 else a2 = 8 ∨ a2 = 9)
    (hb2 : if rev then b2 = 8 ∨ b2 = 9 else b2 = 2 ∨ b2 = 3)
    (hrail1 : ∀ bk1 bk2 rl1 rl2, bankOrb14 bk1 rl1 = b1 → bankOrb14 bk2 rl2 = a1 → rl2 = rl1)
    (hrail2 : ∀ bk1 bk2 rl1 rl2, bankOrb14 bk1 rl1 = b2 → bankOrb14 bk2 rl2 = a2 → rl2 = rl1)
    {p1 q1 p2 q2 p3 q3 : Fin (modes14 n L_circ)}
    (hp1_ch : chan14 V.circ p1 = c1) (hq1_ch : chan14 V.circ q1 = c2)
    (hp2_ch : chan14 V.circ p2 = a1) (hq2_ch : chan14 V.circ q2 = b1)
    (hp3_ch : chan14 V.circ p3 = a2) (hq3_ch : chan14 V.circ q3 = b2)
    (hq1_occ : enc14State V.circ r x q1 = true) (hq2_occ : enc14State V.circ r x q2 = true)
    (hq3_occ : enc14State V.circ r x q3 = true)
    (hres : ∀ i : Fin (numIndep14 n L_circ),
      (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
      ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
       (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0) :
    q1 = clkModeOf14 r x ∧
    ∃ (j2 j3 : Fin n) (s : Fin (totalSteps14 n L_circ + 1)),
      j2 ≠ j3 ∧
      n ≤ r.val ∧ r.val ≤ n + L_circ ∧ n ≤ s.val ∧ s.val ≤ n + L_circ ∧
      (s.val = r.val + 1 ∨ r.val = s.val + 1) ∧
      regVar14 V.circ r j2 ≠ regVar14 V.circ s j2 ∧
      regVar14 V.circ r j3 ≠ regVar14 V.circ s j3 ∧
      (∀ l : Fin n, l ≠ j2 → l ≠ j3 → regVar14 V.circ r l = regVar14 V.circ s l) ∧
      p1 = clkModeOf14 s x ∧
      q2 = regMode14 V.circ r x j2 ∧ p2 = regMode14 V.circ s x j2 ∧
      q3 = regMode14 V.circ r x j3 ∧ p3 = regMode14 V.circ s x j3 := by
  have hc_clk : (c1 = 4 ∨ c1 = 5) ∧ (c2 = 4 ∨ c2 = 5) ∧ c1 ≠ c2 := by
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hc <;> rcases hc with ⟨rfl, rfl⟩ <;> decide
  have hbank_ch : ∀ (ch : Fin 14),
      (ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 ∨ ch = 6 ∨ ch = 7 ∨ ch = 8 ∨ ch = 9) →
      ch ≠ 4 ∧ ch ≠ 5 ∧ ch ≠ 10 ∧ ch ≠ 11 ∧ ch ≠ 12 ∧ ch ≠ 13 := by
    intro ch h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ha1_d : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 6 ∨ a1 = 7 ∨ a1 = 8 ∨ a1 = 9 := by
    cases rev <;> simp at ha1 <;> rcases ha1 with rfl | rfl <;> simp
  have hb1_d : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 ∨ b1 = 6 ∨ b1 = 7 ∨ b1 = 8 ∨ b1 = 9 := by
    cases rev <;> simp at hb1 <;> rcases hb1 with rfl | rfl <;> simp
  have ha2_d : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ a2 = 3 ∨ a2 = 6 ∨ a2 = 7 ∨ a2 = 8 ∨ a2 = 9 := by
    cases rev <;> simp at ha2 <;> rcases ha2 with rfl | rfl <;> simp
  have hb2_d : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 ∨ b2 = 6 ∨ b2 = 7 ∨ b2 = 8 ∨ b2 = 9 := by
    cases rev <;> simp at hb2 <;> rcases hb2 with rfl | rfl <;> simp
  have ha1_ne_a2 : a1 ≠ a2 := by
    cases rev <;> simp at ha1 ha2 <;> rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> decide
  have hb1_ne_b2 : b1 ≠ b2 := by
    cases rev <;> simp at hb1 hb2 <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide
  -- Helper: any mode with channel in {0..3, 6..9} is either qMode14 or locMode14
  have hmode_of_bankCh : ∀ (p : Fin (modes14 n L_circ)) (ch : Fin 14),
      chan14 V.circ p = ch →
      (ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 ∨ ch = 6 ∨ ch = 7 ∨ ch = 8 ∨ ch = 9) →
      (∃ j m rl, p = qMode14 j m rl) ∨ (∃ α : Fin 12, p = locMode14 α) := by
    intro p ch hp hch
    have hne := hbank_ch ch hch
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · rw [chan14_resMode14] at hp; exact absurd hp.symm hne.2.2.1
    · rw [chan14_mirMode14] at hp; exact absurd hp.symm hne.2.2.2.1
    · exact Or.inl ⟨j, m, rl, rfl⟩
    · rw [chan14_mainClkMode14] at hp; split_ifs at hp
      · exact absurd hp.symm hne.2.2.2.2.1
      · exact absurd hp.symm hne.2.2.2.2.2
      · exact absurd hp.symm hne.1
      · exact absurd hp.symm hne.2.1
    · rw [chan14_mirClkMode14] at hp; split_ifs at hp
      · exact absurd hp.symm hne.1
      · exact absurd hp.symm hne.2.1
    · exact Or.inr ⟨α, rfl⟩
  -- 1. Identify q1, q2, q3
  have hq1_eq : q1 = clkModeOf14 r x := by
    rcases (enc14State_iff_true V.circ r x q1).mp hq1_occ with h | ⟨j, rfl⟩
    · exact h
    · exfalso
      have hf : isClkChannelMode14 (regMode14 V.circ r x j) = false := by
        unfold isClkChannelMode14
        have hlt := regMode14_lt V.circ r x j
        have hne4 : regMode14 V.circ r x j ≠ locMode14 4 := fun h => by rw [h] at hlt; simp only [locMode14] at hlt; omega
        have hne5 : regMode14 V.circ r x j ≠ locMode14 5 := fun h => by rw [h] at hlt; simp only [locMode14] at hlt; omega
        simp [not_le.mpr hlt, hne4, hne5]
      have ht := (isClkChannelMode14_iff_chan14 V.circ (regMode14 V.circ r x j)).mpr (by
        rw [hq1_ch]; rcases hc_clk.2.1 with h | h <;> simp [h])
      rw [hf] at ht; cases ht
  have hq_reg : ∀ (q : Fin (modes14 n L_circ)) (ch : Fin 14),
      chan14 V.circ q = ch →
      (ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 ∨ ch = 6 ∨ ch = 7 ∨ ch = 8 ∨ ch = 9) →
      enc14State V.circ r x q = true →
      ∃ (j : Fin n) (m : Fin (L_circ + 1)) (rl : Bool),
        q = regMode14 V.circ r x j ∧ q = qMode14 j m rl ∧ regVar14 V.circ r j = qVar14 j m := by
    intro q ch hch hd hocc
    rcases hmode_of_bankCh q ch hch hd with ⟨j, m, rl, rfl⟩ | ⟨α, rfl⟩
    · rcases (enc14State_iff_true V.circ r x (qMode14 j m rl)).mp hocc with heq | ⟨j', heq⟩
      · exfalso; have := clkModeOf14_ge r x; rw [← heq] at this; have := qMode14_lt j m rl; omega
      · have hj' : j' = j := Fin.ext (by
          have h1 := regMode14_div V.circ r x j'
          have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
          have hoff : 2 + 2 * m.val + (if rl then 1 else 0) < qBlockSize14 L_circ := by
            unfold qBlockSize14; cases rl <;> simp <;> omega
          have h2 : (qMode14 j m rl).val / qBlockSize14 L_circ = j.val := by
            simp only [qMode14]
            have : j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rl then 1 else 0) =
                qBlockSize14 L_circ * j.val + (2 + 2 * m.val + (if rl then 1 else 0)) := by ring
            rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero]
          rw [← heq, h2] at h1; exact h1.symm)
        subst hj'
        have hvar : regVar14 V.circ r j' = qVar14 j' m := by
          have h2 : regMode14 V.circ r x j' = qMode14 j' m rl := heq.symm
          unfold regMode14 at h2; unfold regVar14
          by_cases h1 : r.val < n
          · rw [if_pos h1] at h2 ⊢
            by_cases hjr : j'.val < r.val
            · rw [if_pos hjr] at h2 ⊢; rw [(qMode14_inj_m h2).1]
            · rw [if_neg hjr] at h2; exfalso; have := congrArg Fin.val h2; simp only [qMode14, resMode14] at this; omega
          · rw [if_neg h1] at h2 ⊢
            by_cases h2' : r.val ≤ n + L_circ
            · rw [dif_pos h2'] at h2 ⊢; rw [(qMode14_inj_m h2).1]
            · rw [dif_neg h2'] at h2 ⊢
              by_cases hjk : j'.val < r.val - (n + L_circ)
              · rw [if_pos hjk] at h2; exfalso
                have hv := congrArg Fin.val h2; cases hx : x j' <;> simp only [hx, qMode14, resMode14, mirMode14, ↓reduceIte, Bool.false_eq_true] at hv <;> omega
              · rw [if_neg hjk] at h2 ⊢; rw [(qMode14_inj_m h2).1]
        exact ⟨j', m, rl, heq, rfl, hvar⟩
    · exfalso
      rcases (enc14State_iff_true V.circ r x (locMode14 α)).mp hocc with heq | ⟨j', heq⟩
      · have hp := clkParamsOf14_clkModeOf14 r x; rw [← heq] at hp; unfold clkParamsOf14 at hp
        have ha1' : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
        have ha2' : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
        have ha3' : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
        rw [dif_neg ha1', dif_neg ha2', dif_neg ha3'] at hp; cases hp
      · have hlt := regMode14_lt V.circ r x j'; rw [← heq] at hlt; simp only [locMode14] at hlt; omega
  obtain ⟨j2, mr2, rlr2, hq2_reg, hq2_qm, hvar2⟩ := hq_reg q2 b1 hq2_ch hb1_d hq2_occ
  obtain ⟨j3, mr3, rlr3, hq3_reg, hq3_qm, hvar3⟩ := hq_reg q3 b2 hq3_ch hb2_d hq3_occ
  have hj23 : j2 ≠ j3 := by
    intro h; subst h; exact hb1_ne_b2 (hq2_ch.symm.trans ((hq2_reg.trans hq3_reg.symm) ▸ hq3_ch))
  have hq1_form : modeLinForm14 V.circ q1 = clkLinForm14 V.circ r (weightOf14 r x) := by
    rw [hq1_eq]; exact modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 r x)
  have hq_loc0 : ∀ (p : Fin (modes14 n L_circ)) (α : Fin 12),
      chan14 V.circ p ≠ α.castLE (by omega : 12 ≤ 14) →
      modeLinForm14 V.circ p (locVar14 α) = 0 := by
    intro p α hne
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨β, rfl⟩
    · rw [modeLinForm14_resMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm]
    · rw [modeLinForm14_mirMode14]; unfold unitVec; simp [(hVar14_ne_locVar14 _ _).symm, locVar14_ne_shiftVar14]
    · rw [modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    · rw [modeLinForm14_mainClkMode14, clkLinForm14_apply_locVar14]
    · rw [modeLinForm14_mirClkMode14, clkLinForm14_apply_locVar14]
    · rw [chan14_locMode14] at hne
      have hβα : locVar14 (n := n) (L_circ := L_circ) α ≠ locVar14 β := fun h => hne (by rw [locVar14_inj h])
      rw [modeLinForm14_locMode14]; unfold unitVec; simp [hβα]
  -- 2. None of p1, p2, p3 is locMode14 (their channels c1, a1, a2 are pairwise distinct!)
  have hp1_not_loc : ∀ α : Fin 12, p1 ≠ locMode14 α := by
    intro α h; subst h
    have hα : α.castLE (by omega : 12 ≤ 14) = c1 := by rw [← chan14_locMode14 V.circ α, hp1_ch]
    have hi := hres (locVar14 α)
    have hq1_0 : modeLinForm14 V.circ q1 (locVar14 α) = 0 := by rw [hq1_form, clkLinForm14_apply_locVar14]
    have hq2_0 : modeLinForm14 V.circ q2 (locVar14 α) = 0 := by rw [hq2_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hq3_0 : modeLinForm14 V.circ q3 (locVar14 α) = 0 := by rw [hq3_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hp2_0 : modeLinForm14 V.circ p2 (locVar14 α) = 0 := hq_loc0 p2 α (by
      rw [hp2_ch, hα]; rcases hc_clk.1 with h1 | h1 <;> rw [h1]
      · exact (hbank_ch a1 ha1_d).1
      · exact (hbank_ch a1 ha1_d).2.1)
    have hp3_0 : modeLinForm14 V.circ p3 (locVar14 α) = 0 := hq_loc0 p3 α (by
      rw [hp3_ch, hα]; rcases hc_clk.1 with h1 | h1 <;> rw [h1]
      · exact (hbank_ch a2 ha2_d).1
      · exact (hbank_ch a2 ha2_d).2.1)
    rw [modeLinForm14_locMode14, hq1_0, hq2_0, hq3_0, hp2_0, hp3_0] at hi; simp [unitVec] at hi
  have hp2_not_loc : ∀ α : Fin 12, p2 ≠ locMode14 α := by
    intro α h; subst h
    have hα : α.castLE (by omega : 12 ≤ 14) = a1 := by rw [← chan14_locMode14 V.circ α, hp2_ch]
    have hi := hres (locVar14 α)
    have hq1_0 : modeLinForm14 V.circ q1 (locVar14 α) = 0 := by rw [hq1_form, clkLinForm14_apply_locVar14]
    have hq2_0 : modeLinForm14 V.circ q2 (locVar14 α) = 0 := by rw [hq2_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hq3_0 : modeLinForm14 V.circ q3 (locVar14 α) = 0 := by rw [hq3_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hp1_0 : modeLinForm14 V.circ p1 (locVar14 α) = 0 := hq_loc0 p1 α (by
      rw [hp1_ch, hα]; rcases hc_clk.1 with h1 | h1 <;> rw [h1]
      · exact (hbank_ch a1 ha1_d).1.symm
      · exact (hbank_ch a1 ha1_d).2.1.symm)
    have hp3_0 : modeLinForm14 V.circ p3 (locVar14 α) = 0 := hq_loc0 p3 α (by rw [hp3_ch, hα]; exact ha1_ne_a2.symm)
    rw [modeLinForm14_locMode14, hq1_0, hq2_0, hq3_0, hp1_0, hp3_0] at hi; simp [unitVec] at hi
  have hp3_not_loc : ∀ α : Fin 12, p3 ≠ locMode14 α := by
    intro α h; subst h
    have hα : α.castLE (by omega : 12 ≤ 14) = a2 := by rw [← chan14_locMode14 V.circ α, hp3_ch]
    have hi := hres (locVar14 α)
    have hq1_0 : modeLinForm14 V.circ q1 (locVar14 α) = 0 := by rw [hq1_form, clkLinForm14_apply_locVar14]
    have hq2_0 : modeLinForm14 V.circ q2 (locVar14 α) = 0 := by rw [hq2_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hq3_0 : modeLinForm14 V.circ q3 (locVar14 α) = 0 := by rw [hq3_qm, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_locVar14 _ _ _).symm]
    have hp1_0 : modeLinForm14 V.circ p1 (locVar14 α) = 0 := hq_loc0 p1 α (by
      rw [hp1_ch, hα]; rcases hc_clk.1 with h1 | h1 <;> rw [h1]
      · exact (hbank_ch a2 ha2_d).1.symm
      · exact (hbank_ch a2 ha2_d).2.1.symm)
    have hp2_0 : modeLinForm14 V.circ p2 (locVar14 α) = 0 := hq_loc0 p2 α (by rw [hp2_ch, hα]; exact ha1_ne_a2)
    rw [modeLinForm14_locMode14, hq1_0, hq2_0, hq3_0, hp1_0, hp2_0] at hi; simp [unitVec] at hi
  -- 3. Identify p1 as clock mode (s, w') and p2, p3 as qMode14
  have hp1_params : ∃ s w', clkParamsOf14 p1 = some (s, w') := by
    rcases mode14_cases p1 with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · rw [chan14_resMode14] at hp1_ch; rcases hc_clk.1 with h | h <;> rw [h] at hp1_ch <;> exact absurd hp1_ch (by decide)
    · rw [chan14_mirMode14] at hp1_ch; rcases hc_clk.1 with h | h <;> rw [h] at hp1_ch <;> exact absurd hp1_ch (by decide)
    · rw [chan14_qMode14] at hp1_ch; exfalso
      have hn := bankOrb14_not_clk (V.circ.genBank j m) rl
      rcases hc_clk.1 with h | h <;> rw [h] at hp1_ch
      · exact hn.1 hp1_ch
      · exact hn.2.1 hp1_ch
    · exact ⟨r0, 0, clkParamsOf14_mainClkMode14 r0⟩
    · exact ⟨⟨n + L_circ + 1 + k0.val, by unfold totalSteps14; omega⟩, w0.val + 1, clkParamsOf14_mirClkMode14 k0 w0⟩
    · exact absurd rfl (hp1_not_loc α)
  obtain ⟨s, w', hp1_par⟩ := hp1_params
  obtain ⟨j2', m2', rl2', hp2_qm⟩ : ∃ j m rl, p2 = qMode14 j m rl := by
    rcases hmode_of_bankCh p2 a1 hp2_ch ha1_d with h | ⟨α, h⟩
    · exact h
    · exact absurd h (hp2_not_loc α)
  obtain ⟨j3', m3', rl3', hp3_qm⟩ : ∃ j m rl, p3 = qMode14 j m rl := by
    rcases hmode_of_bankCh p3 a2 hp3_ch ha2_d with h | ⟨α, h⟩
    · exact h
    · exact absurd h (hp3_not_loc α)
  have hp1_form : modeLinForm14 V.circ p1 = clkLinForm14 V.circ s w' := modeLinForm14_of_clkParamsOf14 V.circ hp1_par
  -- 4. w' = weightOf14 r x from shiftVar14
  have hw'_eq : w' = weightOf14 r x := by
    have hi := hres (shiftVar14 n L_circ)
    rw [hp1_form, hq1_form, hp2_qm, hq2_qm, hp3_qm, hq3_qm,
        clkLinForm14_apply_shiftVar14, clkLinForm14_apply_shiftVar14,
        modeLinForm14_qMode14, modeLinForm14_qMode14, modeLinForm14_qMode14, modeLinForm14_qMode14] at hi
    have h0 : ∀ j m, unitVec (qVar14 (n := n) (L_circ := L_circ) j m) (shiftVar14 n L_circ) = 0 := fun j m => by
      unfold unitVec; simp [(qVar14_ne_shiftVar14 j m).symm]
    rw [h0, h0, h0, h0] at hi; omega
  -- Rewrite hres cleanly on any non-shift variable!
  have hres_var : ∀ i : Fin (numIndep14 n L_circ), i ≠ shiftVar14 n L_circ →
      (∑ l : Fin n, unitVec (regVar14 V.circ r l) i) - (∑ l : Fin n, unitVec (regVar14 V.circ s l) i) +
      ((unitVec (qVar14 j2' m2') i - unitVec (regVar14 V.circ r j2) i) +
       (unitVec (qVar14 j3' m3') i - unitVec (regVar14 V.circ r j3) i)) = 0 := by
    intro i hne
    have hi := hres i
    rw [hp1_form, hq1_form, hp2_qm, hq2_qm, hp3_qm, hq3_qm,
        modeLinForm14_qMode14, modeLinForm14_qMode14, modeLinForm14_qMode14, modeLinForm14_qMode14,
        ← hvar2, ← hvar3] at hi
    unfold clkLinForm14 at hi
    have hsh : unitVec (shiftVar14 n L_circ) i = 0 := by unfold unitVec; simp [hne]
    rw [hsh] at hi; linarith
  have hreg_ne_shift : ∀ t l, regVar14 V.circ t l ≠ shiftVar14 n L_circ := by
    intro t l; unfold regVar14; split_ifs
    · exact qVar14_ne_shiftVar14 _ _
    · exact hVar14_ne_shiftVar14 _
    · exact qVar14_ne_shiftVar14 _ _
    · exact hVar14_ne_shiftVar14 _
    · exact qVar14_ne_shiftVar14 _ _
  -- 5. For any l ∉ {j2', j3'}, regVar14 r l = regVar14 s l
  have hother' : ∀ l : Fin n, l ≠ j2' → l ≠ j3' → regVar14 V.circ r l = regVar14 V.circ s l := by
    intro l hl2 hl3
    by_contra hne
    have hi := hres_var (regVar14 V.circ s l) (hreg_ne_shift s l)
    rw [sum_regVar14_apply_regVar14, sum_regVar14_apply_regVar14, if_pos rfl, if_neg hne] at hi
    have hq2' : unitVec (qVar14 j2' m2') (regVar14 V.circ s l) = 0 := by
      have hne' : regVar14 V.circ s l ≠ qVar14 j2' m2' := by
        intro h; unfold regVar14 at h; split_ifs at h
        all_goals first | exact absurd h (hVar14_ne_qVar14 _ _ _) | exact hl2 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have hq3' : unitVec (qVar14 j3' m3') (regVar14 V.circ s l) = 0 := by
      have hne' : regVar14 V.circ s l ≠ qVar14 j3' m3' := by
        intro h; unfold regVar14 at h; split_ifs at h
        all_goals first | exact absurd h (hVar14_ne_qVar14 _ _ _) | exact hl3 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have hle1 : 0 ≤ unitVec (regVar14 V.circ r j2) (regVar14 V.circ s l) := by unfold unitVec; split_ifs <;> omega
    have hle2 : 0 ≤ unitVec (regVar14 V.circ r j3) (regVar14 V.circ s l) := by unfold unitVec; split_ifs <;> omega
    rw [hq2', hq3'] at hi; omega
  -- 6. Show {j2, j3} = {j2', j3'}!
  have hj2_mem : j2 = j2' ∨ j2 = j3' := by
    by_contra hnot; push_neg at hnot
    have heq_j2 := hother' j2 hnot.1 hnot.2
    have hi := hres_var (regVar14 V.circ r j2) (hreg_ne_shift r j2)
    rw [sum_regVar14_apply_regVar14, sum_regVar14_apply_regVar14, if_pos rfl, if_pos heq_j2.symm] at hi
    have hq2' : unitVec (qVar14 j2' m2') (regVar14 V.circ r j2) = 0 := by
      have hne' : regVar14 V.circ r j2 ≠ qVar14 j2' m2' := by
        intro h; rw [hvar2] at h; exact hnot.1 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have hq3' : unitVec (qVar14 j3' m3') (regVar14 V.circ r j2) = 0 := by
      have hne' : regVar14 V.circ r j2 ≠ qVar14 j3' m3' := by
        intro h; rw [hvar2] at h; exact hnot.2 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have h3 : unitVec (regVar14 V.circ r j3) (regVar14 V.circ r j2) = 0 := by
      have hne' : regVar14 V.circ r j2 ≠ regVar14 V.circ r j3 := fun h => hj23 (regVar14_eq_iff_same_qubit V.circ r r j2 j3 h)
      unfold unitVec; simp [hne']
    have h2 : unitVec (regVar14 V.circ r j2) (regVar14 V.circ r j2) = 1 := by simp [unitVec]
    rw [hq2', hq3', h2, h3] at hi; omega
  have hj3_mem : j3 = j2' ∨ j3 = j3' := by
    by_contra hnot; push_neg at hnot
    have heq_j3 := hother' j3 hnot.1 hnot.2
    have hi := hres_var (regVar14 V.circ r j3) (hreg_ne_shift r j3)
    rw [sum_regVar14_apply_regVar14, sum_regVar14_apply_regVar14, if_pos rfl, if_pos heq_j3.symm] at hi
    have hq2' : unitVec (qVar14 j2' m2') (regVar14 V.circ r j3) = 0 := by
      have hne' : regVar14 V.circ r j3 ≠ qVar14 j2' m2' := by
        intro h; rw [hvar3] at h; exact hnot.1 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have hq3' : unitVec (qVar14 j3' m3') (regVar14 V.circ r j3) = 0 := by
      have hne' : regVar14 V.circ r j3 ≠ qVar14 j3' m3' := by
        intro h; rw [hvar3] at h; exact hnot.2 (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    have h2 : unitVec (regVar14 V.circ r j2) (regVar14 V.circ r j3) = 0 := by
      have hne' : regVar14 V.circ r j3 ≠ regVar14 V.circ r j2 := fun h => hj23 (regVar14_eq_iff_same_qubit V.circ r r j3 j2 h).symm
      unfold unitVec; simp [hne']
    have h3 : unitVec (regVar14 V.circ r j3) (regVar14 V.circ r j3) = 1 := by simp [unitVec]
    rw [hq2', hq3', h2, h3] at hi; omega
  have hpair_eq : (j2' = j2 ∧ j3' = j3) ∨ (j2' = j3 ∧ j3' = j2) := by
    rcases hj2_mem with h1 | h1 <;> rcases hj3_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hj23
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h1.trans h2.symm) hj23
  have hother : ∀ l : Fin n, l ≠ j2 → l ≠ j3 → regVar14 V.circ r l = regVar14 V.circ s l := by
    intro l hl2 hl3
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hother' l hl2 hl3
    · exact hother' l hl3 hl2
  -- 7. Identify qVar14 j2' m2' = regVar14 s j2' and qVar14 j3' m3' = regVar14 s j3'
  have hres_pair : ∀ i : Fin (numIndep14 n L_circ), i ≠ shiftVar14 n L_circ →
      unitVec (qVar14 j2' m2') i + unitVec (qVar14 j3' m3') i =
      unitVec (regVar14 V.circ s j2) i + unitVec (regVar14 V.circ s j3) i := by
    intro i hne
    have hi := hres_var i hne
    have hsum_diff : (∑ l : Fin n, unitVec (regVar14 V.circ r l) i) -
        (∑ l : Fin n, unitVec (regVar14 V.circ s l) i) =
        (unitVec (regVar14 V.circ r j2) i - unitVec (regVar14 V.circ s j2) i) +
        (unitVec (regVar14 V.circ r j3) i - unitVec (regVar14 V.circ s j3) i) := by
      rw [← Finset.sum_sub_distrib]
      have hsub : (Finset.univ : Finset (Fin n)) = {j2, j3} ∪ (Finset.univ \ {j2, j3}) := by
        ext l; simp [em]
      rw [hsub, Finset.sum_union (Finset.disjoint_sdiff)]
      have hrest : ∑ l ∈ (Finset.univ \ {j2, j3}),
          (unitVec (regVar14 V.circ r l) i - unitVec (regVar14 V.circ s l) i) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rw [hother l hl.2.1 hl.2.2, sub_self]
      rw [hrest, add_zero, Finset.sum_pair hj23]
    linarith
  have hq2'_eq : qVar14 j2' m2' = regVar14 V.circ s j2' := by
    have hi := hres_pair (qVar14 j2' m2') (qVar14_ne_shiftVar14 j2' m2')
    have h1 : unitVec (qVar14 j2' m2') (qVar14 j2' m2') = 1 := by simp [unitVec]
    have h2' : unitVec (qVar14 j3' m3') (qVar14 j2' m2') = 0 := by
      have hjne : j2' ≠ j3' := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hj23; exact hj23.symm
      have hne' : qVar14 j2' m2' ≠ qVar14 j3' m3' := fun h => hjne (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    rw [h1, h2'] at hi
    have hother_s : ∀ l : Fin n, l ≠ j2' → unitVec (regVar14 V.circ s l) (qVar14 j2' m2') = 0 := by
      intro l hlj; unfold unitVec
      have hne' : qVar14 j2' m2' ≠ regVar14 V.circ s l := fun h => by
        unfold regVar14 at h; split_ifs at h
        all_goals first | exact absurd h.symm (hVar14_ne_qVar14 _ _ _) | exact hlj (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1.symm
      simp [hne']
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hother_s j3' hj23.symm] at hi; unfold unitVec at hi; by_contra hne; simp [hne] at hi
    · rw [hother_s j3' hj23] at hi; unfold unitVec at hi; by_contra hne; simp [hne] at hi
  have hq3'_eq : qVar14 j3' m3' = regVar14 V.circ s j3' := by
    have hi := hres_pair (qVar14 j3' m3') (qVar14_ne_shiftVar14 j3' m3')
    have h1 : unitVec (qVar14 j3' m3') (qVar14 j3' m3') = 1 := by simp [unitVec]
    have h2' : unitVec (qVar14 j2' m2') (qVar14 j3' m3') = 0 := by
      have hjne : j3' ≠ j2' := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hj23.symm; exact hj23
      have hne' : qVar14 j3' m3' ≠ qVar14 j2' m2' := fun h => hjne (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1
      unfold unitVec; simp [hne']
    rw [h1, h2'] at hi
    have hother_s : ∀ l : Fin n, l ≠ j3' → unitVec (regVar14 V.circ s l) (qVar14 j3' m3') = 0 := by
      intro l hlj; unfold unitVec
      have hne' : qVar14 j3' m3' ≠ regVar14 V.circ s l := fun h => by
        unfold regVar14 at h; split_ifs at h
        all_goals first | exact absurd h.symm (hVar14_ne_qVar14 _ _ _) | exact hlj (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) h)).1.symm
      simp [hne']
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hother_s j2' hj23] at hi; unfold unitVec at hi; by_contra hne; simp [hne] at hi
    · rw [hother_s j2' hj23.symm] at hi; unfold unitVec at hi; by_contra hne; simp [hne] at hi
  -- 8. Show regVar14 r j2 ≠ regVar14 s j2 and regVar14 r j3 ≠ regVar14 s j3 (banks {A,B} vs {C,D}!)
  have hbank_r2 : V.circ.genBank j2 mr2 = (if rev then .C else .A) := by
    rw [hq2_qm, chan14_qMode14] at hq2_ch
    cases rev <;> cases hbk : V.circ.genBank j2 mr2 <;> cases rlr2 <;>
      simp [bankOrb14, bankOrb, hbk] at hq2_ch hb1 ⊢ <;> rcases hb1 with rfl | rfl <;> exact absurd hq2_ch (by decide)
  have hbank_r3 : V.circ.genBank j3 mr3 = (if rev then .D else .B) := by
    rw [hq3_qm, chan14_qMode14] at hq3_ch
    cases rev <;> cases hbk : V.circ.genBank j3 mr3 <;> cases rlr3 <;>
      simp [bankOrb14, bankOrb, hbk] at hq3_ch hb2 ⊢ <;> rcases hb2 with rfl | rfl <;> exact absurd hq3_ch (by decide)
  have hbank_p2 : V.circ.genBank j2' m2' = (if rev then .A else .C) := by
    rw [hp2_qm, chan14_qMode14] at hp2_ch
    cases rev <;> cases hbk : V.circ.genBank j2' m2' <;> cases rl2' <;>
      simp [bankOrb14, bankOrb, hbk] at hp2_ch ha1 ⊢ <;> rcases ha1 with rfl | rfl <;> exact absurd hp2_ch (by decide)
  have hbank_p3 : V.circ.genBank j3' m3' = (if rev then .B else .D) := by
    rw [hp3_qm, chan14_qMode14] at hp3_ch
    cases rev <;> cases hbk : V.circ.genBank j3' m3' <;> cases rl3' <;>
      simp [bankOrb14, bankOrb, hbk] at hp3_ch ha2 ⊢ <;> rcases ha2 with rfl | rfl <;> exact absurd hp3_ch (by decide)
  have hj2_ne_var : regVar14 V.circ r j2 ≠ regVar14 V.circ s j2 := by
    intro heq
    rcases hpair_eq with ⟨h2, _⟩ | ⟨_, h3⟩
    · subst h2
      have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hvar2.symm.trans (heq.trans hq2'_eq.symm)))).2
      dsimp only at hm; rw [hm] at hbank_r2; rw [hbank_r2] at hbank_p2; cases rev <;> cases hbank_p2
    · subst h3
      have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hvar2.symm.trans (heq.trans hq3'_eq.symm)))).2
      dsimp only at hm; rw [hm] at hbank_r2; rw [hbank_r2] at hbank_p3; cases rev <;> cases hbank_p3
  have hj3_ne_var : regVar14 V.circ r j3 ≠ regVar14 V.circ s j3 := by
    intro heq
    rcases hpair_eq with ⟨_, h3⟩ | ⟨h2, _⟩
    · subst h3
      have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hvar3.symm.trans (heq.trans hq3'_eq.symm)))).2
      dsimp only at hm; rw [hm] at hbank_r3; rw [hbank_r3] at hbank_p3; cases rev <;> cases hbank_p3
    · subst h2
      have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hvar3.symm.trans (heq.trans hq2'_eq.symm)))).2
      dsimp only at hm; rw [hm] at hbank_r3; rw [hbank_r3] at hbank_p2; cases rev <;> cases hbank_p2
  -- 9. Apply step_diff_card_3body!
  have hpar_rs : r.val % 2 ≠ s.val % 2 := by
    have hp1_par' := clkMode_parity_of_chan14 V hp1_par
    have hq1_par' := clkMode_parity_of_chan14 V (hq1_eq ▸ clkParamsOf14_clkModeOf14 r x)
    rw [hp1_ch] at hp1_par'; rw [hq1_ch] at hq1_par'
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hc <;> rcases hc with ⟨rfl, rfl⟩
    · have h1 := hp1_par'.2 (Or.inl rfl); have h2 := hq1_par'.1 (Or.inl rfl); omega
    · have h1 := hp1_par'.1 (Or.inl rfl); have h2 := hq1_par'.2 (Or.inl rfl); omega
  have hnot0M : ¬ (r.val = 0 ∧ s.val = totalSteps14 n L_circ) := by
    rintro ⟨hr0, _⟩
    have hrh : regVar14 V.circ r j2 = hVar14 j2 := by
      unfold regVar14; rw [if_pos (by have := V.hn_pos; omega), if_neg (by omega)]
    exact hVar14_ne_qVar14 j2 j2 mr2 (hrh.symm.trans hvar2)
  have hnotM0 : ¬ (r.val = totalSteps14 n L_circ ∧ s.val = 0) := by
    rintro ⟨hrM, _⟩
    have hrh : regVar14 V.circ r j2 = hVar14 j2 := by
      unfold regVar14
      rw [if_neg (by unfold totalSteps14 at hrM; omega),
          dif_neg (by unfold totalSteps14 at hrM; have := V.hn_pos; omega),
          if_pos (by unfold totalSteps14 at hrM; omega)]
    exact hVar14_ne_qVar14 j2 j2 mr2 (hrh.symm.trans hvar2)
  have hsame_h : ∀ l : Fin n, regVar14 V.circ r l = hVar14 l ↔ regVar14 V.circ s l = hVar14 l := by
    intro l
    by_cases hl2 : l = j2
    · subst hl2
      have hL : regVar14 V.circ r l ≠ hVar14 l := fun h => hVar14_ne_qVar14 l l mr2 (h.symm.trans hvar2)
      have hR : regVar14 V.circ s l ≠ hVar14 l := fun h => by
        rcases hpair_eq with ⟨h2, _⟩ | ⟨_, h3⟩
        · subst h2; exact hVar14_ne_qVar14 j2' j2' m2' (h.symm.trans hq2'_eq.symm)
        · subst h3; exact hVar14_ne_qVar14 j3' j3' m3' (h.symm.trans hq3'_eq.symm)
      simp [hL, hR]
    · by_cases hl3 : l = j3
      · subst hl3
        have hL : regVar14 V.circ r l ≠ hVar14 l := fun h => hVar14_ne_qVar14 l l mr3 (h.symm.trans hvar3)
        have hR : regVar14 V.circ s l ≠ hVar14 l := fun h => by
          rcases hpair_eq with ⟨_, h3⟩ | ⟨h2, _⟩
          · subst h3; exact hVar14_ne_qVar14 j3' j3' m3' (h.symm.trans hq3'_eq.symm)
          · subst h2; exact hVar14_ne_qVar14 j2' j2' m2' (h.symm.trans hq2'_eq.symm)
        simp [hL, hR]
      · rw [hother l hl2 hl3]
  have hcard2 : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l).card = 2 := by
    have hset : (Finset.univ.filter fun l : Fin n => regVar14 V.circ r l ≠ regVar14 V.circ s l) = {j2, j3} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne; by_contra hnot; push_neg at hnot; exact hne (hother l hnot.1 hnot.2)
      · rintro (rfl | rfl); exact hj2_ne_var; exact hj3_ne_var
    rw [hset, Finset.card_pair hj23]
  obtain ⟨hr_lo, hr_hi, hs_lo, hs_hi, hadj⟩ := step_diff_card_3body V r s hpar_rs hnot0M hnotM0 hsame_h hcard2.le
  -- 10. Inside Stage 2, p1 = clkModeOf14 s x, and the CZ step fixes j2' = j2, j3' = j3, rl2' = x j2, rl3' = x j3!
  have hw0 : weightOf14 r x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
  have hp1_eq : p1 = clkModeOf14 s x := by
    have hs_w : weightOf14 s x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
    exact clkParamsOf14_inj hp1_par (by rw [hw'_eq, hw0, ← hs_w]; exact clkParamsOf14_clkModeOf14 s x)
  have hreg_r_eq : ∀ l, regVar14 V.circ r l = qVar14 l (V.circ.genOf ⟨r.val - n, by omega⟩ l) := fun l => by
    unfold regVar14; rw [if_neg (by omega), dif_pos hr_hi]
  have hreg_s_eq : ∀ l, regVar14 V.circ s l = qVar14 l (V.circ.genOf ⟨s.val - n, by omega⟩ l) := fun l => by
    unfold regVar14; rw [if_neg (by omega), dif_pos hs_hi]
  have hmr2 : mr2 = V.circ.genOf ⟨r.val - n, by omega⟩ j2 :=
    (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) ((hreg_r_eq j2).symm.trans hvar2))).2.symm
  have hmr3 : mr3 = V.circ.genOf ⟨r.val - n, by omega⟩ j3 :=
    (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) ((hreg_r_eq j3).symm.trans hvar3))).2.symm
  have hbr2 : V.circ.bankOf ⟨r.val - n, by omega⟩ j2 = (if rev then .C else .A) := by
    rw [← V.circ.hgenBank_eq, ← hmr2, hbank_r2]
  have hbr3 : V.circ.bankOf ⟨r.val - n, by omega⟩ j3 = (if rev then .D else .B) := by
    rw [← V.circ.hgenBank_eq, ← hmr3, hbank_r3]
  -- Check banks at s from the CZ step between r and s!
  have hbs : V.circ.bankOf ⟨s.val - n, by omega⟩ j2 = (if rev then .A else .C) ∧
             V.circ.bankOf ⟨s.val - n, by omega⟩ j3 = (if rev then .B else .D) := by
    rcases hadj with hs | hr
    · let r' : Fin L_circ := ⟨r.val - n, by omega⟩
      have hr_c : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = r'.castSucc := Fin.ext rfl
      have hs_c : (⟨s.val - n, by omega⟩ : Fin (L_circ + 1)) = r'.succ := Fin.ext (by simp only [Fin.val_succ, r']; omega)
      have hj2_act : (V.circ.steps r').actsOn j2 = true := by
        apply (genOf_step_ne_iff V.circ r' j2).mp
        intro h; apply hj2_ne_var; rw [hreg_r_eq, hreg_s_eq, hr_c, hs_c, h]
      have hj3_act : (V.circ.steps r').actsOn j3 = true := by
        apply (genOf_step_ne_iff V.circ r' j3).mp
        intro h; apply hj3_ne_var; rw [hreg_r_eq, hreg_s_eq, hr_c, hs_c, h]
      have hval := V.circ.hvalid r'; have hbj2 := V.circ.hbank_step r' j2; have hbj3 := V.circ.hbank_step r' j3
      rw [hr_c] at hbr2 hbr3; rw [hs_c]
      cases hg : V.circ.steps r' with
      | H q => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | T q => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | CZ q1 q2 hqne =>
        rw [hg] at hj2_act hj3_act hval hbj2 hbj3
        simp [BankedGate.actsOn] at hj2_act hj3_act
        cases rev <;> cases hpar' : (r'.val % 2 == 0) <;> simp [BankedGate.validAt, hpar'] at hval
        all_goals
          rcases hj2_act with rfl | rfl
          · rcases hj3_act with rfl | rfl
            · exact absurd rfl hj23
            · first
              | (simp [hbr2] at hval; done)
              | (simp [BankedGate.nextBank, hpar', hqne.symm] at hbj2 hbj3 ⊢; exact ⟨hbj2, hbj3⟩)
          · simp [hbr2] at hval
    · let s' : Fin L_circ := ⟨s.val - n, by omega⟩
      have hs_c : (⟨s.val - n, by omega⟩ : Fin (L_circ + 1)) = s'.castSucc := Fin.ext rfl
      have hr_c : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = s'.succ := Fin.ext (by simp only [Fin.val_succ, s']; omega)
      have hj2_act : (V.circ.steps s').actsOn j2 = true := by
        apply (genOf_step_ne_iff V.circ s' j2).mp
        intro h; apply hj2_ne_var; rw [hreg_r_eq, hreg_s_eq, hr_c, hs_c, h]
      have hj3_act : (V.circ.steps s').actsOn j3 = true := by
        apply (genOf_step_ne_iff V.circ s' j3).mp
        intro h; apply hj3_ne_var; rw [hreg_r_eq, hreg_s_eq, hr_c, hs_c, h]
      have hval := V.circ.hvalid s'; have hbj2 := V.circ.hbank_step s' j2; have hbj3 := V.circ.hbank_step s' j3
      rw [hr_c] at hbr2 hbr3; rw [hs_c]
      cases hg : V.circ.steps s' with
      | H q => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | T q => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | Xfer q _ _ => simp [hg, BankedGate.actsOn] at hj2_act hj3_act; exact absurd (hj2_act.trans hj3_act.symm) hj23
      | CZ q1 q2 hqne =>
        rw [hg] at hj2_act hj3_act hval hbj2 hbj3
        simp [BankedGate.actsOn] at hj2_act hj3_act
        cases rev <;> cases hpar' : (s'.val % 2 == 0) <;> simp [BankedGate.validAt, hpar'] at hval
        all_goals
          rcases hj2_act with rfl | rfl
          · rcases hj3_act with rfl | rfl
            · exact absurd rfl hj23
            · first
              | exact hval
              | (simp [BankedGate.nextBank, hpar', hbr2] at hbj2)
          · simp [BankedGate.nextBank, hpar', hqne.symm, hbr2] at hbj2
  -- Therefore j2' = j2 and j3' = j3!
  have hj2'_eq : j2' = j2 := by
    rcases hpair_eq with ⟨h2, _⟩ | ⟨rfl, _⟩
    · exact h2
    · have hm := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hq2'_eq.trans (hreg_s_eq j2')))).2
      dsimp only at hm
      rw [hm, V.circ.hgenBank_eq, hbs.2] at hbank_p2; cases rev <;> cases hbank_p2
  have hj3'_eq : j3' = j3 := by
    rcases hpair_eq with ⟨_, h3⟩ | ⟨h2, _⟩
    · exact h3
    · exact absurd (hj2'_eq.symm.trans h2) hj23
  rw [hj2'_eq] at hp2_qm hq2'_eq; rw [hj3'_eq] at hp3_qm hq3'_eq
  have hm2' : m2' = V.circ.genOf ⟨s.val - n, by omega⟩ j2 :=
    (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hq2'_eq.trans (hreg_s_eq j2)))).2
  have hm3' : m3' = V.circ.genOf ⟨s.val - n, by omega⟩ j3 :=
    (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) (hq3'_eq.trans (hreg_s_eq j3)))).2
  have hrlr2 : rlr2 = x j2 := by
    have h := hq2_reg.symm.trans hq2_qm
    unfold regMode14 at h; rw [if_neg (by omega), dif_pos hr_hi] at h
    exact (qMode14_inj_m h).2.symm
  have hrlr3 : rlr3 = x j3 := by
    have h := hq3_reg.symm.trans hq3_qm
    unfold regMode14 at h; rw [if_neg (by omega), dif_pos hr_hi] at h
    exact (qMode14_inj_m h).2.symm
  have hrl2' : rl2' = x j2 := by
    rw [← hrlr2]; exact hrail1 _ _ _ _ (by rw [hq2_qm, chan14_qMode14] at hq2_ch; exact hq2_ch)
      (by rw [hp2_qm, chan14_qMode14] at hp2_ch; exact hp2_ch)
  have hrl3' : rl3' = x j3 := by
    rw [← hrlr3]; exact hrail2 _ _ _ _ (by rw [hq3_qm, chan14_qMode14] at hq3_ch; exact hq3_ch)
      (by rw [hp3_qm, chan14_qMode14] at hp3_ch; exact hp3_ch)
  have hp2_reg : p2 = regMode14 V.circ s x j2 := by
    rw [hp2_qm, hm2', hrl2']; unfold regMode14; rw [if_neg (by omega), dif_pos hs_hi]
  have hp3_reg : p3 = regMode14 V.circ s x j3 := by
    rw [hp3_qm, hm3', hrl3']; unfold regMode14; rw [if_neg (by omega), dif_pos hs_hi]
  exact ⟨hq1_eq, j2, j3, s, hj23, hr_lo, hr_hi, hs_lo, hs_hi, hadj, hj2_ne_var, hj3_ne_var,
    hother, hp1_eq, hq2_reg, hp2_reg, hq3_reg, hp3_reg⟩

/-! ## Part 6C: Exact Resonant 2-Body, 3-Body, and Full 14-Mode Action on `enc14State` -/

lemma jwHop_comm_of_disjoint {N : ℕ} {p1 q1 p2 q2 : Fin N}
    (h1 : p1 ≠ p2) (h2 : p1 ≠ q2) (h3 : q1 ≠ p2) (h4 : q1 ≠ q2) :
    ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) =
    ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) := by
  have hc1 := (@jwHop_comm_jwAnnihilate_of_ne N p1 q1 q2 h2.symm h4.symm).symm
  have hc2 : ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * (jwAnnihilate p2)ᴴ =
      (jwAnnihilate p2)ᴴ * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) := by
    have h := congrArg Matrix.conjTranspose (@jwHop_comm_jwAnnihilate_of_ne N q1 p1 p2 h3.symm h1.symm)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    exact h
  calc ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2)
      = (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * (jwAnnihilate p2)ᴴ) * jwAnnihilate q2 := by simp [Matrix.mul_assoc]
    _ = ((jwAnnihilate p2)ᴴ * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) * jwAnnihilate q2 := by rw [hc2]
    _ = (jwAnnihilate p2)ᴴ * (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * jwAnnihilate q2) := by simp [Matrix.mul_assoc]
    _ = (jwAnnihilate p2)ᴴ * (jwAnnihilate q2 * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) := by rw [hc1]
    _ = ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) := by simp [Matrix.mul_assoc]

lemma eta14_data_eq_qubitEta14 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (ch : Fin 14) (p : Fin (modes14 n L_circ))
    (hch : chan14 C p = ch) (hp : p.val < n * qBlockSize14 L_circ) :
    eta14 C ch p = qubitEta14 n L_circ := by
  rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rl, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
  · rw [chan14_resMode14] at hch; rw [← hch]; exact eta14_resMode14 C j
  · rw [chan14_mirMode14] at hch; rw [← hch]; exact eta14_mirMode14 C j
  · rw [chan14_qMode14] at hch; rw [← hch]; exact eta14_qMode14 C j m rl
  · exfalso; simp only [mainClkMode14] at hp; omega
  · exfalso; simp only [mirClkMode14] at hp; omega
  · exfalso; simp only [locMode14] at hp; omega

/-- Helper: `weightOf14` changes by `if x k then 1 else 0` across Stage 3 step `r' → r' + 1`,
    and is `0` on Stages 1 and 2. -/
lemma weightOf14_step3 {n L_circ : ℕ} (r' : Fin (totalSteps14 n L_circ))
    (hr' : n + L_circ ≤ r'.val) (x : Fin n → Bool) :
    let k : Fin n := ⟨r'.val - (n + L_circ), by have := r'.isLt; unfold totalSteps14 at this; omega⟩
    weightOf14 r'.succ x = weightOf14 r'.castSucc x + (if x k = true then 1 else 0) := by
  intro k
  unfold weightOf14
  have h1 : n + L_circ < r'.succ.val := by simp only [Fin.val_succ]; omega
  rw [if_pos h1]
  have hsub : r'.succ.val - (n + L_circ) = k.val + 1 := by simp only [Fin.val_succ, k]; omega
  rw [hsub, hammingPrefix_succ k x]
  by_cases h2 : n + L_circ < r'.castSucc.val
  · rw [if_pos h2]; rfl
  · rw [if_neg h2]
    have hzero : k.val = 0 := by simp only [Fin.val_castSucc] at h2; simp only [k]; omega
    have hhp0 : hammingPrefix k.val x = 0 := by
      rw [hzero]; unfold hammingPrefix; simp
    rw [hhp0]

/-- Canonical 2-body step contribution from `(r, x)` to adjacent step `s`. -/
noncomputable def twoBodyStepTerm14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (c1 c2 a b : Fin 14) (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    (Fin (modes14 n L_circ) → Bool) → ℂ :=
  ∑ j : Fin n, ∑ y_j : Bool,
    let y := Function.update x j y_j
    if (s.val < n → y_j = x j) ∧
       regVar14 V.circ r j ≠ regVar14 V.circ s j ∧
       (∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l) ∧
       chan14 V.circ (clkModeOf14 r x) = c2 ∧
       chan14 V.circ (clkModeOf14 s y) = c1 ∧
       chan14 V.circ (regMode14 V.circ r x j) = b ∧
       chan14 V.circ (regMode14 V.circ s y j) = a then
      ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 : ℝ) : ℂ) •
        (fockBasisVec (enc14State V.circ s y)).ofLp
    else 0

/-- Canonical 3-body step contribution from `(r, x)` to adjacent step `s` (Stage 2 `CZ`). -/
noncomputable def threeBodyStepTerm14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (c1 c2 a1 b1 a2 b2 : Fin 14) (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    (Fin (modes14 n L_circ) → Bool) → ℂ :=
  ∑ j2 : Fin n, ∑ j3 : Fin n,
    if j2 ≠ j3 ∧
       n ≤ r.val ∧ r.val ≤ n + L_circ ∧ n ≤ s.val ∧ s.val ≤ n + L_circ ∧
       regVar14 V.circ r j2 ≠ regVar14 V.circ s j2 ∧
       regVar14 V.circ r j3 ≠ regVar14 V.circ s j3 ∧
       (∀ l : Fin n, l ≠ j2 → l ≠ j3 → regVar14 V.circ r l = regVar14 V.circ s l) ∧
       chan14 V.circ (clkModeOf14 r x) = c2 ∧
       chan14 V.circ (clkModeOf14 s x) = c1 ∧
       chan14 V.circ (regMode14 V.circ r x j2) = b1 ∧
       chan14 V.circ (regMode14 V.circ s x j2) = a1 ∧
       chan14 V.circ (regMode14 V.circ r x j3) = b2 ∧
       chan14 V.circ (regMode14 V.circ s x j3) = a2 then
      ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 : ℝ) : ℂ) •
        (fockBasisVec (enc14State V.circ s x)).ofLp
    else 0

/-- Helper: for adjacent `(r, s)` with a unique qubit `j` changing `regVar14`, if `p2` is in qubit `j`'s block
    with `chan14 p2 = a`, `chan14 (regMode14 r x j) = b`, `validDataPair14 a b`, and `p2, p1` satisfy the
    2-body linear-form resonance equation, then `p2 = regMode14 s (update x j y_j) j` and
    `p1 = clkModeOf14 s (update x j y_j)` for a UNIQUE `y_j : Bool` (with `s < n → y_j = x j`)! -/
lemma resonant_2body14_identify_target {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (hr_x : r.val ≤ n → x = fun _ => false)
    (hadj : s.val = r.val + 1 ∨ r.val = s.val + 1)
    {a b : Fin 14} (hdata : validDataPair14 a b)
    (j : Fin n) (hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l)
    {p1 p2 : Fin (modes14 n L_circ)} {w' : ℕ}
    (hp1_par : clkParamsOf14 p1 = some (s, w'))
    (hp2_ch : chan14 V.circ p2 = a) (hq2_ch : chan14 V.circ (regMode14 V.circ r x j) = b)
    (hp2_lt : p2.val < n * qBlockSize14 L_circ) (hp2_div : p2.val / qBlockSize14 L_circ = j.val)
    (hdiff : ∀ i : Fin (numIndep14 n L_circ),
      modeLinForm14 V.circ p2 i - modeLinForm14 V.circ (regMode14 V.circ r x j) i =
        (unitVec (regVar14 V.circ s j) i - unitVec (regVar14 V.circ r j) i) +
        ((w' : ℤ) - (weightOf14 r x : ℤ)) * unitVec (shiftVar14 n L_circ) i) :
    regVar14 V.circ r j ≠ regVar14 V.circ s j ∧
    ∃ y_j : Bool, (s.val < n → y_j = x j) ∧
      p2 = regMode14 V.circ s (Function.update x j y_j) j ∧
      p1 = clkModeOf14 s (Function.update x j y_j) := by
  have hM_eq : totalSteps14 n L_circ = 2 * n + L_circ := rfl
  -- Helper: evaluate hdiff at shiftVar14 and at regVar14 s j
  have hshift_eq : modeLinForm14 V.circ p2 (shiftVar14 n L_circ) -
      modeLinForm14 V.circ (regMode14 V.circ r x j) (shiftVar14 n L_circ) =
      (w' : ℤ) - (weightOf14 r x : ℤ) := by
    have h := hdiff (shiftVar14 n L_circ)
    have h0 : ∀ t, unitVec (regVar14 V.circ t j) (shiftVar14 n L_circ) = 0 := fun t => by
      unfold unitVec; have hne : shiftVar14 n L_circ ≠ regVar14 V.circ t j := by
        unfold regVar14; split_ifs
        · exact (qVar14_ne_shiftVar14 _ _).symm
        · exact (hVar14_ne_shiftVar14 _).symm
        · exact (qVar14_ne_shiftVar14 _ _).symm
        · exact (hVar14_ne_shiftVar14 _).symm
        · exact (qVar14_ne_shiftVar14 _ _).symm
      simp [hne]
    rw [h0 s, h0 r] at h; simp [unitVec] at h; linarith
  -- Identify p2 as resMode14 j, mirMode14 j, or qMode14 j m rl
  have hp2_cases : p2 = resMode14 j ∨ p2 = mirMode14 j ∨ ∃ m rl, p2 = qMode14 j m rl := by
    have hpos : 0 < qBlockSize14 L_circ := by unfold qBlockSize14; omega
    rcases mode14_cases p2 with ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨j', m', rl', rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
    · have hj' : j' = j := Fin.ext (by simp only [resMode14] at hp2_div; rw [Nat.mul_div_cancel _ hpos] at hp2_div; exact hp2_div)
      subst hj'; exact Or.inl rfl
    · have hj' : j' = j := Fin.ext (by
        simp only [mirMode14] at hp2_div
        rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by unfold qBlockSize14; omega), add_zero] at hp2_div
        exact hp2_div)
      subst hj'; exact Or.inr (Or.inl rfl)
    · have hj' : j' = j := Fin.ext (by
        have hoff : 2 + 2 * m'.val + (if rl' then 1 else 0) < qBlockSize14 L_circ := by
          unfold qBlockSize14; cases rl' <;> simp <;> omega
        simp only [qMode14] at hp2_div
        have heq : j'.val * qBlockSize14 L_circ + 2 + 2 * m'.val + (if rl' then 1 else 0) =
            qBlockSize14 L_circ * j'.val + (2 + 2 * m'.val + (if rl' then 1 else 0)) := by ring
        rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, add_zero] at hp2_div; exact hp2_div)
      subst hj'; exact Or.inr (Or.inr ⟨m', rl', rfl⟩)
    · exfalso; simp only [mainClkMode14] at hp2_lt; omega
    · exfalso; simp only [mirClkMode14] at hp2_lt; omega
    · exfalso; simp only [locMode14] at hp2_lt; omega
  -- Helper: extract base variable of p2 equals regVar14 V.circ s j
  have hp2_var_eq : ∀ u2 : Fin (numIndep14 n L_circ), u2 ≠ shiftVar14 n L_circ →
      (∀ i, i ≠ shiftVar14 n L_circ → modeLinForm14 V.circ p2 i = unitVec u2 i) →
      u2 = regVar14 V.circ s j := by
    intro u2 hu2_sh hp2f
    have hq2f : ∀ i, i ≠ shiftVar14 n L_circ →
        modeLinForm14 V.circ (regMode14 V.circ r x j) i = unitVec (regVar14 V.circ r j) i := by
      intro i hi; unfold regMode14 regVar14
      by_cases h1 : r.val < n
      · rw [if_pos h1, if_pos h1]; split_ifs
        · rw [modeLinForm14_qMode14]
        · rw [modeLinForm14_resMode14]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : r.val ≤ n + L_circ
        · rw [dif_pos h2, dif_pos h2, modeLinForm14_qMode14]
        · rw [dif_neg h2, dif_neg h2]
          by_cases hjk : j.val < r.val - (n + L_circ)
          · rw [if_pos hjk, if_pos hjk]; cases x j
            · simp [modeLinForm14_resMode14]
            · simp [modeLinForm14_mirMode14, unitVec, hi]
          · rw [if_neg hjk, if_neg hjk, modeLinForm14_qMode14]
    have hi := hdiff u2
    rw [hp2f u2 hu2_sh, hq2f u2 hu2_sh] at hi
    have hs0 : unitVec (shiftVar14 n L_circ) u2 = 0 := by unfold unitVec; simp [hu2_sh]
    rw [hs0] at hi; simp only [zero_mul, add_zero, unitVec, ↓reduceIte] at hi
    by_contra hne; rw [if_neg hne] at hi; omega
  -- Helper: split into Stage 1 (min < n), Stage 2 (n ≤ min < n + L_circ), Stage 3 (n + L_circ ≤ min)
  obtain ⟨r', hr'_cases⟩ : ∃ r' : Fin (totalSteps14 n L_circ),
      (r = r'.castSucc ∧ s = r'.succ) ∨ (r = r'.succ ∧ s = r'.castSucc) := by
    rcases hadj with hs | hr
    · exact ⟨⟨r.val, by have := s.isLt; omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext hs⟩⟩
    · exact ⟨⟨s.val, by have := r.isLt; omega⟩, Or.inr ⟨Fin.ext hr, Fin.ext rfl⟩⟩
  -- Case split on which stage r' belongs to!
  by_cases hst1 : r'.val < n
  · -- Stage 1: only qubit j0 = ⟨r'.val, hst1⟩ changes between hVar14 and qVar14 _ 0!
    let j0 : Fin n := ⟨r'.val, hst1⟩
    have hj0_ne : regVar14 V.circ r'.castSucc j0 ≠ regVar14 V.circ r'.succ j0 := by
      unfold regVar14
      rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
      by_cases hlt : r'.succ.val < n
      · rw [if_pos hlt, if_pos (by simp [j0])]; exact hVar14_ne_qVar14 _ _ _
      · rw [if_neg hlt, dif_pos (by simp; omega)]; exact hVar14_ne_qVar14 _ _ _
    have hj_eq : j = j0 := by
      by_contra hne
      rcases hr'_cases with ⟨hr_e, hs_e⟩ | ⟨hr_e, hs_e⟩
      · rw [hr_e, hs_e] at hother; exact hj0_ne (hother j0 (Ne.symm hne))
      · rw [hr_e, hs_e] at hother; exact hj0_ne (hother j0 (Ne.symm hne)).symm
    subst hj_eq
    have hr_le_n : r.val ≤ n := by rcases hr'_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp <;> omega
    have hx0 : x = fun _ => false := hr_x hr_le_n
    have hw_r : weightOf14 r x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
    have hw_s : w' = 0 := by
      rcases mode14_cases p1 with ⟨j1, rfl⟩ | ⟨j1, rfl⟩ | ⟨j1, m1, rl1, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (resMode14_lt j1)] at hp1_par; cases hp1_par
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (mirMode14_lt j1)] at hp1_par; cases hp1_par
      · unfold clkParamsOf14 at hp1_par; rw [dif_pos (qMode14_lt j1 m1 rl1)] at hp1_par; cases hp1_par
      · rw [clkParamsOf14_mainClkMode14] at hp1_par; exact (Prod.ext_iff.mp (Option.some.inj hp1_par)).2.symm
      · rw [clkParamsOf14_mirClkMode14] at hp1_par
        have hs_val := congrArg Fin.val (Prod.ext_iff.mp (Option.some.inj hp1_par)).1
        rcases hr'_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hs_val <;> omega
      · unfold clkParamsOf14 at hp1_par
        have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
        have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
        have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3] at hp1_par; cases hp1_par
    have hupd_self : Function.update x j0 (x j0) = x := Function.update_eq_self j0 x
    rcases hr'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Forward Stage 1: r'.castSucc → r'.succ
      refine ⟨hj0_ne, x j0, fun _ => rfl, ?_, ?_⟩
      · rw [hupd_self]
        have hq2_is : regMode14 V.circ r'.castSucc x j0 = resMode14 j0 := by
          unfold regMode14; rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
        have hb10 : b = 10 := by rw [← hq2_ch, hq2_is, chan14_resMode14]
        have hgen0_j0 : V.circ.genOf 0 j0 = 0 := Fin.ext (V.circ.hgen0 j0)
        have hs_var : regVar14 V.circ r'.succ j0 = qVar14 j0 0 := by
          unfold regVar14; by_cases hlt : r'.succ.val < n
          · rw [if_pos hlt, if_pos (by simp [j0])]
          · rw [if_neg hlt, dif_pos (by simp; omega)]
            have hz : (⟨r'.succ.val - n, by simp; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hz, hgen0_j0]
        have hs_reg : regMode14 V.circ r'.succ x j0 = qMode14 j0 0 false := by
          unfold regMode14; by_cases hlt : r'.succ.val < n
          · rw [if_pos hlt, if_pos (by simp [j0])]
          · rw [if_neg hlt, dif_pos (by simp; omega)]
            have hz : (⟨r'.succ.val - n, by simp; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hz, hgen0_j0, hx0]
        rw [hs_reg]
        rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
        · exfalso; have := hp2_var_eq (hVar14 j0) (hVar14_ne_shiftVar14 j0) (fun i _ => by rw [modeLinForm14_resMode14])
          rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
        · exfalso; have := hp2_var_eq (hVar14 j0) (hVar14_ne_shiftVar14 j0) (fun i _ => by rw [modeLinForm14_mirMode14]; unfold unitVec; simp [‹_›])
          rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
        · have hm0 : m = 0 := (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _)
            ((hp2_var_eq (qVar14 j0 m) (qVar14_ne_shiftVar14 j0 m) (fun i _ => by rw [modeLinForm14_qMode14])).trans hs_var))).2
          subst hm0
          have hrl : rl = false := by
            cases rl
            · rfl
            · exfalso; rw [chan14_qMode14, ← hgen0_j0, V.circ.hgenBank_eq, V.circ.hbank0, V.hinit_A] at hp2_ch
              have ha1 : a = 1 := hp2_ch.symm
              exact hdata.2.2.2.2.1 ⟨ha1, hb10⟩
          rw [hrl]
      · rw [hupd_self]
        have hws0 : weightOf14 r'.succ x = 0 := by unfold weightOf14; rw [if_neg (by simp; omega)]
        exact clkParamsOf14_inj hp1_par (by rw [hw_s, ← hws0]; exact clkParamsOf14_clkModeOf14 r'.succ x)
    · -- Backward Stage 1: r'.succ → r'.castSucc
      refine ⟨hj0_ne.symm, x j0, fun _ => rfl, ?_, ?_⟩
      · rw [hupd_self]
        have hgen0_j0 : V.circ.genOf 0 j0 = 0 := Fin.ext (V.circ.hgen0 j0)
        have hq2_is : regMode14 V.circ r'.succ x j0 = qMode14 j0 0 false := by
          unfold regMode14; by_cases hlt : r'.succ.val < n
          · rw [if_pos hlt, if_pos (by simp [j0])]
          · rw [if_neg hlt, dif_pos (by simp; omega)]
            have hz : (⟨r'.succ.val - n, by simp; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hz, hgen0_j0, hx0]
        have hs_var : regVar14 V.circ r'.castSucc j0 = hVar14 j0 := by
          unfold regVar14; rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
        have hs_reg : regMode14 V.circ r'.castSucc x j0 = resMode14 j0 := by
          unfold regMode14; rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
        rw [hs_reg]
        rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
        · rfl
        · exfalso
          rw [modeLinForm14_mirMode14, hq2_is, modeLinForm14_qMode14, hw_s, hw_r] at hshift_eq
          dsimp only at hshift_eq
          have h1 : unitVec (hVar14 (n := n) (L_circ := L_circ) j0) (shiftVar14 n L_circ) = 0 := by unfold unitVec; simp [(hVar14_ne_shiftVar14 j0).symm]
          have h2 : unitVec (qVar14 (n := n) (L_circ := L_circ) j0 0) (shiftVar14 n L_circ) = 0 := by unfold unitVec; simp [(qVar14_ne_shiftVar14 j0 0).symm]
          have h3 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
          rw [h1, h2, h3] at hshift_eq; omega
        · exfalso
          have := hp2_var_eq (qVar14 j0 m) (qVar14_ne_shiftVar14 j0 m) (fun i _ => by rw [modeLinForm14_qMode14])
          rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this.symm
      · rw [hupd_self]
        have hws0 : weightOf14 r'.castSucc x = 0 := by unfold weightOf14; rw [if_neg (by simp; omega)]
        exact clkParamsOf14_inj hp1_par (by rw [hw_s, ← hws0]; exact clkParamsOf14_clkModeOf14 r'.castSucc x)
  · by_cases hst2 : r'.val < n + L_circ
    · -- Stage 2: n ≤ r'.val < n + L_circ
      let t' : Fin L_circ := ⟨r'.val - n, by omega⟩
      have hrc : ∀ l, regVar14 V.circ r'.castSucc l = qVar14 l (V.circ.genOf t'.castSucc l) := fun l => by
        unfold regVar14; rw [if_neg (by simp; omega), dif_pos (by simp; omega)]
        congr 2
      have hrs : ∀ l, regVar14 V.circ r'.succ l = qVar14 l (V.circ.genOf t'.succ l) := fun l => by
        unfold regVar14; rw [if_neg (by simp; omega), dif_pos (by simp; omega)]
        congr 2; apply Fin.ext; simp [t']; omega
      have hj_ne : regVar14 V.circ r j ≠ regVar14 V.circ s j := by
        intro heq
        have hall : ∀ l : Fin n, V.circ.genOf t'.castSucc l = V.circ.genOf t'.succ l := by
          intro l
          have hvar_eq : regVar14 V.circ r l = regVar14 V.circ s l :=
            if hlj : l = j then hlj ▸ heq else hother l hlj
          rcases hr'_cases with ⟨hr_e, hs_e⟩ | ⟨hr_e, hs_e⟩
          · rw [hr_e, hs_e, hrc, hrs] at hvar_eq; exact (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) hvar_eq)).2
          · rw [hr_e, hs_e, hrc, hrs] at hvar_eq; exact (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) hvar_eq.symm)).2
        cases hg : V.circ.steps t' with
        | H q => exact (genOf_step_ne_iff V.circ t' q).mpr (by simp [hg, BankedGate.actsOn]) (hall q)
        | T q => exact (genOf_step_ne_iff V.circ t' q).mpr (by simp [hg, BankedGate.actsOn]) (hall q)
        | Xfer q _ _ => exact (genOf_step_ne_iff V.circ t' q).mpr (by simp [hg, BankedGate.actsOn]) (hall q)
        | CZ q1 q2 _ => exact (genOf_step_ne_iff V.circ t' q1).mpr (by simp [hg, BankedGate.actsOn]) (hall q1)
      have hs_ge_n : ¬ s.val < n := by rcases hr'_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
      have hs_le : s.val ≤ n + L_circ := by rcases hr'_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
      have hr_le : r.val ≤ n + L_circ := by rcases hr'_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp <;> omega
      have hw_s : w' = 0 := by
        rcases mode14_cases p1 with ⟨j1, rfl⟩ | ⟨j1, rfl⟩ | ⟨j1, m1, rl1, rfl⟩ | ⟨r0, rfl⟩ | ⟨k0, w0, rfl⟩ | ⟨α, rfl⟩
        · unfold clkParamsOf14 at hp1_par; rw [dif_pos (resMode14_lt j1)] at hp1_par; cases hp1_par
        · unfold clkParamsOf14 at hp1_par; rw [dif_pos (mirMode14_lt j1)] at hp1_par; cases hp1_par
        · unfold clkParamsOf14 at hp1_par; rw [dif_pos (qMode14_lt j1 m1 rl1)] at hp1_par; cases hp1_par
        · rw [clkParamsOf14_mainClkMode14] at hp1_par; exact (Prod.ext_iff.mp (Option.some.inj hp1_par)).2.symm
        · rw [clkParamsOf14_mirClkMode14] at hp1_par
          have hs_val := congrArg Fin.val (Prod.ext_iff.mp (Option.some.inj hp1_par)).1
          dsimp only at hs_val; omega
        · unfold clkParamsOf14 at hp1_par
          have h1 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ := by simp only [locMode14]; omega
          have h2 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) := by simp only [locMode14]; omega
          have h3 : ¬ (locMode14 (n := n) (L_circ := L_circ) α).val < n * qBlockSize14 L_circ + (totalSteps14 n L_circ + 1) + n * n := by simp only [locMode14]; omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3] at hp1_par; cases hp1_par
      have hs_var : regVar14 V.circ s j = qVar14 j (V.circ.genOf ⟨s.val - n, by omega⟩ j) := by
        unfold regVar14; rw [if_neg hs_ge_n, dif_pos hs_le]
      rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
      · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_resMode14])
        rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
      · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_mirMode14]; unfold unitVec; simp [‹_›])
        rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
      · have hm : m = V.circ.genOf ⟨s.val - n, by omega⟩ j :=
          (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _)
            ((hp2_var_eq (qVar14 j m) (qVar14_ne_shiftVar14 j m) (fun i _ => by rw [modeLinForm14_qMode14])).trans hs_var))).2
        refine ⟨hj_ne, rl, fun hlt => absurd hlt hs_ge_n, ?_, ?_⟩
        · unfold regMode14; rw [if_neg hs_ge_n, dif_pos hs_le, Function.update_self, hm]
        · have hws0 : weightOf14 s (Function.update x j rl) = 0 := by unfold weightOf14; rw [if_neg (by omega)]
          exact clkParamsOf14_inj hp1_par (by rw [hw_s, ← hws0]; exact clkParamsOf14_clkModeOf14 s (Function.update x j rl))
    · -- Stage 3: n + L_circ ≤ r'.val < totalSteps14 n L_circ
      obtain ⟨k0, hk0_val⟩ : ∃ k0 : Fin n, k0.val = r'.val - (n + L_circ) :=
        ⟨⟨r'.val - (n + L_circ), by have := r'.isLt; omega⟩, rfl⟩
      have hk0_ne : regVar14 V.circ r'.castSucc k0 ≠ regVar14 V.circ r'.succ k0 := by
        have hrc_ge : ¬ r'.castSucc.val < n := by simp only [Fin.val_castSucc]; omega
        have hrs_ge : ¬ r'.succ.val < n := by simp only [Fin.val_succ]; omega
        have hrs_gt : ¬ r'.succ.val ≤ n + L_circ := by simp only [Fin.val_succ]; omega
        have hk0_lt_s : k0.val < r'.succ.val - (n + L_circ) := by simp only [Fin.val_succ, hk0_val]; omega
        unfold regVar14
        rw [if_neg hrc_ge, if_neg hrs_ge, dif_neg hrs_gt, if_pos hk0_lt_s]
        by_cases hle : r'.castSucc.val ≤ n + L_circ
        · rw [dif_pos hle]; exact (hVar14_ne_qVar14 _ _ _).symm
        · rw [dif_neg hle, if_neg (by simp only [Fin.val_castSucc, hk0_val]; omega)]
          exact (hVar14_ne_qVar14 _ _ _).symm
      have hj_eq : j = k0 := by
        by_contra hne
        rcases hr'_cases with ⟨hr_e, hs_e⟩ | ⟨hr_e, hs_e⟩
        · rw [hr_e, hs_e] at hother; exact hk0_ne (hother k0 (Ne.symm hne))
        · rw [hr_e, hs_e] at hother; exact hk0_ne (hother k0 (Ne.symm hne)).symm
      subst hj_eq
      have hs_ge_n : ¬ s.val < n := by rcases hr'_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
      have hupd_self : Function.update x j (x j) = x := Function.update_eq_self j x
      have hws_step : weightOf14 r'.succ x = weightOf14 r'.castSucc x + (if x j = true then 1 else 0) := by
        have h := weightOf14_step3 r' (by omega) x
        have heq : (⟨r'.val - (n + L_circ), by have := r'.isLt; unfold totalSteps14 at this; omega⟩ : Fin n) = j :=
          Fin.ext hk0_val.symm
        simpa only [heq] using h
      rcases hr'_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- Forward Stage 3: r'.castSucc → r'.succ
        have hq2_is : regMode14 V.circ r'.castSucc x j = qMode14 j (V.circ.genOf (Fin.last L_circ) j) (x j) := by
          unfold regMode14; rw [if_neg (by simp; omega)]
          by_cases hle : r'.castSucc.val ≤ n + L_circ
          · rw [dif_pos hle]
            have hlast : (⟨r'.castSucc.val - n, by simp at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
              Fin.ext (by simp at hle ⊢; omega)
            rw [hlast]
          · rw [dif_neg hle, if_neg (by simp [hk0_val])]
        have hs_var : regVar14 V.circ r'.succ j = hVar14 j := by
          unfold regVar14; rw [if_neg (by simp; omega), dif_neg (by simp; omega), if_pos (by simp [hk0_val]; omega)]
        have hs_reg : regMode14 V.circ r'.succ x j = if x j then mirMode14 j else resMode14 j := by
          unfold regMode14; rw [if_neg (by simp; omega), dif_neg (by simp; omega), if_pos (by simp [hk0_val]; omega)]
        have hq2_ch' : bankOrb14 .A (x j) = b := by
          rw [hq2_is, chan14_qMode14, V.circ.hgenBank_eq, V.hfin_A] at hq2_ch; exact hq2_ch
        have hq2_sh : modeLinForm14 V.circ (regMode14 V.circ r'.castSucc x j) (shiftVar14 n L_circ) = 0 := by
          rw [hq2_is, modeLinForm14_qMode14]; unfold unitVec; simp [(qVar14_ne_shiftVar14 _ _).symm]
        refine ⟨hk0_ne, x j, fun hlt => absurd hlt hs_ge_n, ?_, ?_⟩
        · rw [hupd_self, hs_reg]
          rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
          · have ha10 : a = 10 := by rw [← hp2_ch, chan14_resMode14]
            cases hxk : x j
            · simp
            · exfalso; rw [hxk] at hq2_ch'
              have hb1 : b = 1 := hq2_ch'.symm
              exact hdata.2.2.2.2.2.2.1 ⟨ha10, hb1⟩
          · have ha11 : a = 11 := by rw [← hp2_ch, chan14_mirMode14]
            cases hxk : x j
            · exfalso; rw [hxk] at hq2_ch'
              have hb0 : b = 0 := hq2_ch'.symm
              exact hdata.2.2.2.2.2.2.2 ⟨ha11, hb0⟩
            · simp
          · exfalso
            have := hp2_var_eq (qVar14 j m) (qVar14_ne_shiftVar14 j m) (fun i _ => by rw [modeLinForm14_qMode14])
            rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this.symm
        · rw [hupd_self]
          have hw'_eq : w' = weightOf14 r'.succ x := by
            rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
            · have ha10 : a = 10 := by rw [← hp2_ch, chan14_resMode14]
              have hxk : x j = false := by
                cases hx : x j
                · rfl
                · rw [hx] at hq2_ch'; exact absurd ⟨ha10, hq2_ch'.symm⟩ hdata.2.2.2.2.2.2.1
              rw [modeLinForm14_resMode14, hq2_sh] at hshift_eq
              have h0 : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
                unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
              rw [h0] at hshift_eq; rw [hws_step, hxk]; simp; omega
            · have ha11 : a = 11 := by rw [← hp2_ch, chan14_mirMode14]
              have hxk : x j = true := by
                cases hx : x j
                · rw [hx] at hq2_ch'; exact absurd ⟨ha11, hq2_ch'.symm⟩ hdata.2.2.2.2.2.2.2
                · rfl
              rw [modeLinForm14_mirMode14, hq2_sh] at hshift_eq; dsimp only at hshift_eq
              have h0 : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
                unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
              have h1 : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
              rw [h0, h1] at hshift_eq; rw [hws_step, hxk]; simp; omega
            · exfalso
              have := hp2_var_eq (qVar14 j m) (qVar14_ne_shiftVar14 j m) (fun i _ => by rw [modeLinForm14_qMode14])
              rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this.symm
          exact clkParamsOf14_inj hp1_par (hw'_eq ▸ clkParamsOf14_clkModeOf14 r'.succ x)
      · -- Backward Stage 3: r'.succ → r'.castSucc
        have hq2_is : regMode14 V.circ r'.succ x j = if x j then mirMode14 j else resMode14 j := by
          unfold regMode14; rw [if_neg (by simp; omega), dif_neg (by simp; omega), if_pos (by simp [hk0_val]; omega)]
        have hs_var : regVar14 V.circ r'.castSucc j = qVar14 j (V.circ.genOf (Fin.last L_circ) j) := by
          unfold regVar14; rw [if_neg (by simp; omega)]
          by_cases hle : r'.castSucc.val ≤ n + L_circ
          · rw [dif_pos hle]
            have hlast : (⟨r'.castSucc.val - n, by simp at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
              Fin.ext (by simp at hle ⊢; omega)
            rw [hlast]
          · rw [dif_neg hle, if_neg (by simp [hk0_val])]
        have hs_reg : regMode14 V.circ r'.castSucc x j = qMode14 j (V.circ.genOf (Fin.last L_circ) j) (x j) := by
          unfold regMode14; rw [if_neg (by simp; omega)]
          by_cases hle : r'.castSucc.val ≤ n + L_circ
          · rw [dif_pos hle]
            have hlast : (⟨r'.castSucc.val - n, by simp at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
              Fin.ext (by simp at hle ⊢; omega)
            rw [hlast]
          · rw [dif_neg hle, if_neg (by simp [hk0_val])]
        refine ⟨hk0_ne.symm, x j, fun hlt => absurd hlt hs_ge_n, ?_, ?_⟩
        · rw [hupd_self, hs_reg]
          rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
          · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_resMode14])
            rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
          · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_mirMode14]; unfold unitVec; simp [‹_›])
            rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
          · have hm : m = V.circ.genOf (Fin.last L_circ) j :=
              (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _)
                ((hp2_var_eq (qVar14 j m) (qVar14_ne_shiftVar14 j m) (fun i _ => by rw [modeLinForm14_qMode14])).trans hs_var))).2
            subst hm
            rw [chan14_qMode14, V.circ.hgenBank_eq, V.hfin_A] at hp2_ch
            have hrl : rl = x j := by
              cases hxk : x j <;> cases rl
              · rfl
              · rw [hq2_is, hxk, if_neg Bool.false_ne_true, chan14_resMode14] at hq2_ch
                exact absurd ⟨hp2_ch.symm, hq2_ch.symm⟩ hdata.2.2.2.2.1
              · rw [hq2_is, hxk, if_pos rfl, chan14_mirMode14] at hq2_ch
                exact absurd ⟨hp2_ch.symm, hq2_ch.symm⟩ hdata.2.2.2.2.2.1
              · rfl
            rw [hrl]
        · rw [hupd_self]
          have hw'_eq : w' = weightOf14 r'.castSucc x := by
            rcases hp2_cases with rfl | rfl | ⟨m, rl, rfl⟩
            · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_resMode14])
              rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
            · exfalso; have := hp2_var_eq (hVar14 j) (hVar14_ne_shiftVar14 j) (fun i _ => by rw [modeLinForm14_mirMode14]; unfold unitVec; simp [‹_›])
              rw [hs_var] at this; exact hVar14_ne_qVar14 _ _ _ this
            · rw [modeLinForm14_qMode14] at hshift_eq
              have h0q : unitVec (qVar14 (n := n) (L_circ := L_circ) j m) (shiftVar14 n L_circ) = 0 := by
                unfold unitVec; simp [(qVar14_ne_shiftVar14 j m).symm]
              have h0h : unitVec (hVar14 (n := n) (L_circ := L_circ) j) (shiftVar14 n L_circ) = 0 := by
                unfold unitVec; simp [(hVar14_ne_shiftVar14 j).symm]
              have h1s : unitVec (shiftVar14 n L_circ) (shiftVar14 n L_circ) = 1 := by simp [unitVec]
              rw [hq2_is] at hshift_eq
              cases hxk : x j
              · rw [hxk, if_neg Bool.false_ne_true, modeLinForm14_resMode14, h0q, h0h] at hshift_eq
                rw [hws_step, hxk] at hshift_eq; simp at hshift_eq; omega
              · rw [hxk, if_pos rfl, modeLinForm14_mirMode14] at hshift_eq; dsimp only at hshift_eq
                rw [h0q, h0h, h1s] at hshift_eq
                rw [hws_step, hxk] at hshift_eq; simp at hshift_eq; omega
          exact clkParamsOf14_inj hp1_par (hw'_eq ▸ clkParamsOf14_clkModeOf14 r'.castSucc x)

/-- **Exact 2-Body Resonant Monomial Action** on `|enc14State V.circ r x⟩` for any valid clock pair `(c1, c2)`
    and valid data pair `(a, b)` appearing in `fixedImpurity14`. -/
lemma resPart_twoBody14_enc14State {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    {c1 c2 a b : Fin 14} (hclk : validClkPair14 c1 c2) (hdata : validDataPair14 a b)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (hr_x : r.val ≤ n → x = fun _ => false) :
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    ((clkCoupling14 V.circ c1 c2 : ℂ) •
      resPart ε (((dressedAnnihilate (eta14C V.circ c1))ᴴ * dressedAnnihilate (eta14C V.circ c2)) *
                 ((dressedAnnihilate (eta14C V.circ a))ᴴ * dressedAnnihilate (eta14C V.circ b)))) *ᵥ
      (fockBasisVec (enc14State V.circ r x)).ofLp =
    (if hr : r.val < totalSteps14 n L_circ then
      twoBodyStepTerm14 V c1 c2 a b r ⟨r.val + 1, by omega⟩ x else 0) +
    (if hr : 0 < r.val then
      twoBodyStepTerm14 V c1 c2 a b r ⟨r.val - 1, by omega⟩ x else 0) := by
  intro ε
  classical
  have hM_pos : 0 < totalSteps14 n L_circ := by unfold totalSteps14; have := V.hn_pos; omega
  have hc1_clk : c1 = 4 ∨ c1 = 5 ∨ c1 = 12 ∨ c1 = 13 := by
    rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hc2_clk : c2 = 4 ∨ c2 = 5 ∨ c2 = 12 ∨ c2 = 13 := by
    rcases hclk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hres_iff : ∀ p1 q1 p2 q2,
      chan14 V.circ p1 = c1 → chan14 V.circ q1 = c2 → chan14 V.circ p2 = a → chan14 V.circ q2 = b →
      ((ε p1 - ε q1) + (ε p2 - ε q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0) := by
    intro p1 q1 p2 q2 hp1 hq1 hp2 hq2
    have hmul : (ε p1 - ε q1) + (ε p2 - ε q2) = (((k p1 - k q1) + (k p2 - k q2) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
    refine hk_2 p1 q1 p2 q2 ⟨?_, ?_, ?_, ?_⟩
    · exact (isClkChannelMode14_iff_chan14 V.circ p1).mpr (hp1 ▸ hc1_clk)
    · exact (isClkChannelMode14_iff_chan14 V.circ q1).mpr (hq1 ▸ hc2_clk)
    · rw [Bool.eq_false_iff]; intro ht
      have h := (isClkChannelMode14_iff_chan14 V.circ p2).mp ht; rw [hp2] at h
      rcases h with h | h | h | h; exact hdata.1.1 h; exact hdata.1.2.1 h; exact hdata.1.2.2.1 h; exact hdata.1.2.2.2 h
    · rw [Bool.eq_false_iff]; intro ht
      have h := (isClkChannelMode14_iff_chan14 V.circ q2).mp ht; rw [hq2] at h
      rcases h with h | h | h | h; exact hdata.2.1.1 h; exact hdata.2.1.2.1 h; exact hdata.2.1.2.2.1 h; exact hdata.2.1.2.2.2 h
  rw [Matrix.smul_mulVec, resPart_twoBody]
  simp only [Matrix.sum_mulVec, Finset.smul_sum]
  -- Define term function F(p1, q1, p2, q2)
  let F : Fin (modes14 n L_circ) → Fin (modes14 n L_circ) → Fin (modes14 n L_circ) → Fin (modes14 n L_circ) →
      (Fin (modes14 n L_circ) → Bool) → ℂ := fun p1 q1 p2 q2 =>
    (clkCoupling14 V.circ c1 c2 : ℂ) •
      ((if (ε p1 - ε q1) + (ε p2 - ε q2) = 0 then
        ((star (eta14C V.circ c1 p1) * eta14C V.circ c2 q1) *
         (star (eta14C V.circ a p2) * eta14C V.circ b q2)) •
        (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2))
       else 0) *ᵥ (fockBasisVec (enc14State V.circ r x)).ofLp)
  change ∑ p1, ∑ q1, ∑ p2, ∑ q2, F p1 q1 p2 q2 = _
  -- Helper: if F p1 q1 p2 q2 ≠ 0, then p1, q1, p2, q2 have the exact channels, q1/q2 are occupied, and resonance holds!
  have hF_ne_zero : ∀ p1 q1 p2 q2, F p1 q1 p2 q2 ≠ 0 →
      chan14 V.circ p1 = c1 ∧ chan14 V.circ q1 = c2 ∧ chan14 V.circ p2 = a ∧ chan14 V.circ q2 = b ∧
      enc14State V.circ r x q1 = true ∧ enc14State V.circ r x q2 = true ∧
      ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
           (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0 := by
    intro p1 q1 p2 q2 hne
    have h0 : (ε p1 - ε q1) + (ε p2 - ε q2) = 0 := by
      by_contra hn; apply hne; simp [F, hn]
    have hp1_c : chan14 V.circ p1 = c1 := by
      by_contra hn; apply hne; simp [F, h0, eta14C, eta14_supp V.circ hM_pos c1 p1 hn]
    have hq1_c : chan14 V.circ q1 = c2 := by
      by_contra hn; apply hne; simp [F, h0, eta14C, eta14_supp V.circ hM_pos c2 q1 hn]
    have hp2_c : chan14 V.circ p2 = a := by
      by_contra hn; apply hne; simp [F, h0, eta14C, eta14_supp V.circ hM_pos a p2 hn]
    have hq2_c : chan14 V.circ q2 = b := by
      by_contra hn; apply hne; simp [F, h0, eta14C, eta14_supp V.circ hM_pos b q2 hn]
    have hq2_occ : enc14State V.circ r x q2 = true := by
      by_contra hn; apply hne
      have hf : enc14State V.circ r x q2 = false := Bool.eq_false_iff.mpr hn
      simp only [F, h0, ↓reduceIte, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        jwHop_mulVec_of_false p2 q2 _ hf, Matrix.mulVec_zero, smul_zero]
    have hq1_occ : enc14State V.circ r x q1 = true := by
      by_contra hn; apply hne
      have hf : enc14State V.circ r x q1 = false := Bool.eq_false_iff.mpr hn
      have hne_ch : ∀ (x1 x2 : Fin 14), (x1 = 4 ∨ x1 = 5 ∨ x1 = 12 ∨ x1 = 13) →
          (x2 ≠ 4 ∧ x2 ≠ 5 ∧ x2 ≠ 12 ∧ x2 ≠ 13) → x1 ≠ x2 := by
        intro x1 x2 h1 h2 h; subst h
        rcases h1 with rfl | rfl | rfl | rfl; exact h2.1 rfl; exact h2.2.1 rfl; exact h2.2.2.1 rfl; exact h2.2.2.2 rfl
      have hcomm := @jwHop_comm_of_disjoint _ p1 q1 p2 q2
        (fun h => hne_ch c1 a hc1_clk hdata.1 (by rw [← hp1_c, h, hp2_c]))
        (fun h => hne_ch c1 b hc1_clk hdata.2.1 (by rw [← hp1_c, h, hq2_c]))
        (fun h => hne_ch c2 a hc2_clk hdata.1 (by rw [← hq1_c, h, hp2_c]))
        (fun h => hne_ch c2 b hc2_clk hdata.2.1 (by rw [← hq1_c, h, hq2_c]))
      simp only [F, h0, ↓reduceIte, Matrix.smul_mulVec, hcomm, ← Matrix.mulVec_mulVec,
        jwHop_mulVec_of_false p1 q1 _ hf, Matrix.mulVec_zero, smul_zero]
    exact ⟨hp1_c, hq1_c, hp2_c, hq2_c, hq1_occ, hq2_occ, (hres_iff p1 q1 p2 q2 hp1_c hq1_c hp2_c hq2_c).mp h0⟩
  -- For any adjacent step s, prove ∑ p1, ∑ p2, ∑ q2, F p1 (clkModeOf14 r x) p2 q2 (restricted to p1 at step s) = twoBodyStepTerm14 V c1 c2 a b r s x!
  have hstep_eval : ∀ (s : Fin (totalSteps14 n L_circ + 1)),
      (s.val = r.val + 1 ∨ r.val = s.val + 1) →
      (∑ p1 : Fin (modes14 n L_circ), if (∃ w', clkParamsOf14 p1 = some (s, w')) then
        ∑ p2 : Fin (modes14 n L_circ), ∑ q2 : Fin (modes14 n L_circ), F p1 (clkModeOf14 r x) p2 q2 else 0) =
      twoBodyStepTerm14 V c1 c2 a b r s x := by
    intro s hadj
    have hrs : r ≠ s := fun h => by subst h; omega
    -- First collapse the RHS (twoBodyStepTerm14) vs LHS by embedding (j, y_j) ↦ (clkModeOf14 s y, regMode14 s y j, regMode14 r x j)!
    let embed : (Fin n × Bool) → (Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ)) :=
      fun ⟨j, y_j⟩ =>
        let y := Function.update x j y_j
        (clkModeOf14 s y, regMode14 V.circ s y j, regMode14 V.circ r x j)
    -- Rewrite LHS as a single sum over the product Fin N × Fin N × Fin N
    have hlhs_prod :
        (∑ p1 : Fin (modes14 n L_circ), if (∃ w', clkParamsOf14 p1 = some (s, w')) then
          ∑ p2 : Fin (modes14 n L_circ), ∑ q2 : Fin (modes14 n L_circ), F p1 (clkModeOf14 r x) p2 q2 else 0) =
        ∑ t : Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ),
          if (∃ w', clkParamsOf14 t.1 = some (s, w')) then F t.1 (clkModeOf14 r x) t.2.1 t.2.2 else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      split_ifs <;> simp
    rw [hlhs_prod]
    -- Rewrite RHS as a single sum over Fin n × Bool
    unfold twoBodyStepTerm14
    rw [← Fintype.sum_prod_type']
    -- Define the active set S_act ⊆ Fin n × Bool
    let P_act : Fin n × Bool → Prop := fun u =>
      let y := Function.update x u.1 u.2
      (s.val < n → u.2 = x u.1) ∧
      regVar14 V.circ r u.1 ≠ regVar14 V.circ s u.1 ∧
      (∀ l : Fin n, l ≠ u.1 → regVar14 V.circ r l = regVar14 V.circ s l) ∧
      chan14 V.circ (clkModeOf14 r x) = c2 ∧
      chan14 V.circ (clkModeOf14 s y) = c1 ∧
      chan14 V.circ (regMode14 V.circ r x u.1) = b ∧
      chan14 V.circ (regMode14 V.circ s y u.1) = a
    haveI : DecidablePred P_act := fun _ => Classical.propDecidable _
    -- Prove embed is injective on {u | P_act u}
    have hinj : Set.InjOn embed {u : Fin n × Bool | P_act u} := by
      rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 heq
      have hq_eq : regMode14 V.circ r x j1 = regMode14 V.circ r x j2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
      have hj : j1 = j2 := Fin.ext (by
        have d1 := regMode14_div V.circ r x j1; have d2 := regMode14_div V.circ r x j2
        rw [hq_eq] at d1; exact d1.symm.trans d2)
      subst hj
      have hp2_eq : regMode14 V.circ s (Function.update x j1 b1) j1 =
          regMode14 V.circ s (Function.update x j1 b2) j1 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
      have hb : b1 = b2 := by
        by_cases hs1 : s.val < n
        · exact (h1.1 hs1).trans (h2.1 hs1).symm
        · unfold regMode14 at hp2_eq; rw [if_neg hs1, if_neg hs1] at hp2_eq
          by_cases hs2 : s.val ≤ n + L_circ
          · rw [dif_pos hs2, dif_pos hs2, Function.update_self, Function.update_self] at hp2_eq
            exact (qMode14_inj_m hp2_eq).2
          · rw [dif_neg hs2, dif_neg hs2] at hp2_eq
            by_cases hjk : j1.val < s.val - (n + L_circ)
            · rw [if_pos hjk, if_pos hjk, Function.update_self, Function.update_self] at hp2_eq
              cases b1 <;> cases b2 <;> simp at hp2_eq ⊢
              · have := congrArg Fin.val hp2_eq; simp only [resMode14, mirMode14] at this; omega
              · have := congrArg Fin.val hp2_eq; simp only [resMode14, mirMode14] at this; omega
            · rw [if_neg hjk, if_neg hjk, Function.update_self, Function.update_self] at hp2_eq
              exact (qMode14_inj_m hp2_eq).2
      rw [hb]
    -- Show LHS sum over all triples equals sum over (Finset.univ.filter P_act).image embed
    have hlhs_sub :
        (∑ t : Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ),
          if (∃ w', clkParamsOf14 t.1 = some (s, w')) then F t.1 (clkModeOf14 r x) t.2.1 t.2.2 else 0) =
        ∑ t ∈ (Finset.univ.filter P_act).image embed,
          if (∃ w', clkParamsOf14 t.1 = some (s, w')) then F t.1 (clkModeOf14 r x) t.2.1 t.2.2 else 0 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro ⟨p1, p2, q2⟩ _ hnotmem
      split_ifs with hpar
      · by_contra hne
        obtain ⟨w', hp1_par⟩ := hpar
        obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hq1_occ, hq2_occ, hlin⟩ := hF_ne_zero p1 (clkModeOf14 r x) p2 q2 hne
        obtain ⟨_, j, s', w'', hq2_eq, hp1_par', _, hother, hp2_lt, hp2_div, hdiff⟩ :=
          resonant_2body14_classify V r x hclk hdata.1 hdata.2.1 ⟨hdata.2.2.1, hdata.2.2.2.1⟩
            hp1_c hq1_c hp2_c hq2_c hq1_occ hq2_occ hlin
        have hss' : s' = s ∧ w'' = w' := Prod.ext_iff.mp (Option.some.inj (hp1_par'.symm.trans hp1_par))
        rcases hss' with ⟨rfl, rfl⟩
        rw [hq2_eq] at hq2_c hdiff
        obtain ⟨hj_ne, y_j, hlt_eq, hp2_eq, hp1_eq⟩ :=
          resonant_2body14_identify_target V r s' x hr_x hadj hdata j hother hp1_par hp2_c hq2_c hp2_lt hp2_div hdiff
        apply hnotmem; rw [Finset.mem_image]
        refine ⟨(j, y_j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact ⟨hlt_eq, hj_ne, hother, hq1_c, hp1_eq ▸ hp1_c, hq2_c, hp2_eq ▸ hp2_c⟩
        · exact Prod.ext hp1_eq.symm (Prod.ext hp2_eq.symm hq2_eq.symm)
      · rfl
    have hinj_f : Set.InjOn embed (Finset.univ.filter P_act : Set (Fin n × Bool)) :=
      fun u1 hu1 u2 hu2 heq => hinj (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2 heq
    rw [hlhs_sub, Finset.sum_image hinj_f]
    -- Restrict RHS sum to Finset.univ.filter P_act (avoiding Decidable instance mismatch!)
    trans (∑ u ∈ Finset.univ.filter P_act,
      ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 : ℝ) : ℂ) •
        (fockBasisVec (enc14State V.circ s (Function.update x u.1 u.2))).ofLp)
    swap
    · symm; rw [← Finset.sum_subset (Finset.filter_subset P_act Finset.univ)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only; rw [if_pos (Finset.mem_filter.mp hu).2]
      · intro u _ hu; dsimp only
        exact if_neg (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    refine Finset.sum_congr rfl fun ⟨j, y_j⟩ hu => ?_
    obtain ⟨hlt_eq, hj_ne, hother, hq1_c, hp1_c, hq2_c, hp2_c⟩ := (Finset.mem_filter.mp hu).2
    let y := Function.update x j y_j
    have hp1_par : clkParamsOf14 (clkModeOf14 s y) = some (s, weightOf14 s y) := clkParamsOf14_clkModeOf14 s y
    rw [if_pos ⟨weightOf14 s y, hp1_par⟩]
    dsimp only [embed, F]
    -- Show exact energy resonance holds for (clkModeOf14 s y, clkModeOf14 r x, regMode14 s y j, regMode14 r x j)!
    have hzero_xy : ∀ l, l ≠ j → (r.val < n ∨ s.val < n) → x l = false ∧ y l = false := by
      intro l hlj hlt
      have hr_le : r.val ≤ n := by omega
      have hxl : x l = false := congrFun (hr_x hr_le) l
      exact ⟨hxl, by simp [y, hlj, hxl]⟩
    have hother_reg : ∀ l : Fin n, l ≠ j → regMode14 V.circ r x l = regMode14 V.circ s y l := fun l hlj =>
      regMode14_eq_of_regVar14_eq V.circ (by simp [y, hlj]) (hzero_xy l hlj) (hother l hlj)
    have hlin_res : ∀ i : Fin (numIndep14 n L_circ),
        (modeLinForm14 V.circ (clkModeOf14 s y) i - modeLinForm14 V.circ (clkModeOf14 r x) i) +
        (modeLinForm14 V.circ (regMode14 V.circ s y j) i - modeLinForm14 V.circ (regMode14 V.circ r x j) i) = 0 := by
      -- First check the shiftVar14 difference equals weightOf14 s y - weightOf14 r x!
      have hreg_form : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (z : Fin n → Bool) (i : Fin (numIndep14 n L_circ)),
          modeLinForm14 V.circ (regMode14 V.circ t z j) i =
            unitVec (regVar14 V.circ t j) i +
            (if n + L_circ < t.val ∧ j.val < t.val - (n + L_circ) ∧ z j = true then 1 else 0) *
              unitVec (shiftVar14 n L_circ) i := by
        intro t z i; unfold regMode14 regVar14
        by_cases h1 : t.val < n
        · have hnot3 : ¬ (n + L_circ < t.val ∧ j.val < t.val - (n + L_circ) ∧ z j = true) := by omega
          rw [if_pos h1, if_pos h1, if_neg hnot3]
          by_cases hjt : j.val < t.val
          · rw [if_pos hjt, if_pos hjt, modeLinForm14_qMode14]; simp
          · rw [if_neg hjt, if_neg hjt, modeLinForm14_resMode14]; simp
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : t.val ≤ n + L_circ
          · have hnot3 : ¬ (n + L_circ < t.val ∧ j.val < t.val - (n + L_circ) ∧ z j = true) := by omega
            rw [dif_pos h2, dif_pos h2, if_neg hnot3, modeLinForm14_qMode14]; simp
          · rw [dif_neg h2, dif_neg h2]
            by_cases hjk : j.val < t.val - (n + L_circ)
            · rw [if_pos hjk, if_pos hjk]
              cases hzj : z j
              · rw [if_neg Bool.false_ne_true, if_neg (by simp), modeLinForm14_resMode14]; simp
              · rw [if_pos rfl, if_pos ⟨by omega, hjk, rfl⟩, modeLinForm14_mirMode14]; simp
            · rw [if_neg hjk, if_neg hjk, if_neg (by omega), modeLinForm14_qMode14]; simp
      have hsh_bal :
          ((if n + L_circ < s.val ∧ j.val < s.val - (n + L_circ) ∧ y j = true then (1 : ℤ) else 0) -
           (if n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true then (1 : ℤ) else 0)) =
          (weightOf14 s y : ℤ) - (weightOf14 r x : ℤ) := by
        -- Only Stage 3 has t.val > n + L_circ!
        by_cases h3 : n + L_circ < s.val ∨ n + L_circ < r.val
        · -- Then min(r, s) ≥ n + L_circ, so this is a Stage 3 step on qubit j!
          let r' : Fin (totalSteps14 n L_circ) :=
            if h : s.val = r.val + 1 then ⟨r.val, by have := s.isLt; omega⟩
            else ⟨s.val, by have := r.isLt; rcases hadj with hs | hr <;> omega⟩
          have hr'_ge : n + L_circ ≤ r'.val := by
            by_cases hs : s.val = r.val + 1
            · have hr'v : r'.val = r.val := by simp only [r', dif_pos hs]
              rw [hr'v]; rcases h3 with h3s | h3r <;> omega
            · have hr_eq : r.val = s.val + 1 := by rcases hadj with h | h; exact absurd h hs; exact h
              have hr'v : r'.val = s.val := by simp only [r', dif_neg hs]
              rw [hr'v]; rcases h3 with h3s | h3r <;> omega
          let k0 : Fin n := ⟨r'.val - (n + L_circ), by have := r'.isLt; unfold totalSteps14 at this; omega⟩
          have hj_k0 : j = k0 := by
            by_contra hne
            have hreg_s_k0 : regVar14 V.circ r'.succ k0 = hVar14 k0 := by
              unfold regVar14
              rw [if_neg (by simp only [Fin.val_succ]; omega),
                  dif_neg (by simp only [Fin.val_succ]; omega),
                  if_pos (by simp only [Fin.val_succ, k0]; omega)]
            have hk0_ne : regVar14 V.circ r'.castSucc k0 ≠ regVar14 V.circ r'.succ k0 := by
              rw [hreg_s_k0]; unfold regVar14
              rw [if_neg (by simp only [Fin.val_castSucc]; omega)]
              by_cases hle : r'.castSucc.val ≤ n + L_circ
              · rw [dif_pos hle]; exact (hVar14_ne_qVar14 _ _ _).symm
              · rw [dif_neg hle, if_neg (by simp only [Fin.val_castSucc, k0]; omega)]
                exact (hVar14_ne_qVar14 _ _ _).symm
            rcases hadj with hs | hr
            · have hr_e : r = r'.castSucc := Fin.ext (by simp only [r', dif_pos hs, Fin.val_castSucc])
              have hs_e : s = r'.succ := Fin.ext (by simp only [r', dif_pos hs, Fin.val_succ]; omega)
              rw [hr_e, hs_e] at hother; exact hk0_ne (hother k0 (Ne.symm hne))
            · have hns : ¬ s.val = r.val + 1 := by omega
              have hr_e : r = r'.succ := Fin.ext (by simp only [r', dif_neg hns, Fin.val_succ]; omega)
              have hs_e : s = r'.castSucc := Fin.ext (by simp only [r', dif_neg hns, Fin.val_castSucc])
              rw [hr_e, hs_e] at hother; exact hk0_ne (hother k0 (Ne.symm hne)).symm
          have hj_val : j.val = r'.val - (n + L_circ) := congrArg Fin.val hj_k0
          -- Also y = x in Stage 3 (from hdata + hp2_c + hq2_c)!
          have hyx : y = x := by
            suffices hyj : y_j = x j by simp [y, hyj]
            rcases hadj with hs | hr
            · have hr_v : r.val = r'.val := by simp only [r', dif_pos hs]
              have hq2_e : regMode14 V.circ r x j = qMode14 j (V.circ.genOf (Fin.last L_circ) j) (x j) := by
                unfold regMode14; rw [if_neg (by omega)]
                by_cases hle : r.val ≤ n + L_circ
                · rw [dif_pos hle]
                  have hl : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
                    Fin.ext (by simp only [Fin.val_last]; omega)
                  rw [hl]
                · rw [dif_neg hle, if_neg (by omega)]
              have hp2_e : regMode14 V.circ s y j = if y_j then mirMode14 j else resMode14 j := by
                have hs_val : s.val = r'.val + 1 := by omega
                unfold regMode14; rw [if_neg (by omega), dif_neg (by omega),
                  if_pos (by omega)]; simp [y]
              rw [hq2_e, chan14_qMode14, V.circ.hgenBank_eq, V.hfin_A] at hq2_c
              rw [hp2_e] at hp2_c
              cases hx : x j <;> cases y_j
              · rfl
              · rw [if_pos rfl, chan14_mirMode14] at hp2_c; rw [hx] at hq2_c
                exact absurd ⟨hp2_c.symm, hq2_c.symm⟩ hdata.2.2.2.2.2.2.2
              · rw [if_neg Bool.false_ne_true, chan14_resMode14] at hp2_c; rw [hx] at hq2_c
                exact absurd ⟨hp2_c.symm, hq2_c.symm⟩ hdata.2.2.2.2.2.2.1
              · rfl
            · have hns : ¬ s.val = r.val + 1 := by omega
              have hs_val : s.val = r'.val := by simp only [r', dif_neg hns]
              have hr_val : r.val = r'.val + 1 := by omega
              have hq2_e : regMode14 V.circ r x j = if x j then mirMode14 j else resMode14 j := by
                unfold regMode14; rw [if_neg (by omega), dif_neg (by omega), if_pos (by omega)]
              have hp2_e : regMode14 V.circ s y j = qMode14 j (V.circ.genOf (Fin.last L_circ) j) y_j := by
                unfold regMode14; rw [if_neg (by omega)]
                by_cases hle : s.val ≤ n + L_circ
                · rw [dif_pos hle]
                  have hl : (⟨s.val - n, by omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
                    Fin.ext (by simp only [Fin.val_last]; omega)
                  rw [hl]; simp [y]
                · rw [dif_neg hle, if_neg (by omega)]; simp [y]
              rw [hp2_e, chan14_qMode14, V.circ.hgenBank_eq, V.hfin_A] at hp2_c
              rw [hq2_e] at hq2_c
              cases hx : x j <;> cases y_j
              · rfl
              · rw [hx, if_neg Bool.false_ne_true, chan14_resMode14] at hq2_c
                exact absurd ⟨hp2_c.symm, hq2_c.symm⟩ hdata.2.2.2.2.1
              · rw [hx, if_pos rfl, chan14_mirMode14] at hq2_c
                exact absurd ⟨hp2_c.symm, hq2_c.symm⟩ hdata.2.2.2.2.2.1
              · rfl
          rw [hyx]
          have hws := weightOf14_step3 r' hr'_ge x; dsimp only at hws
          have h1 : n + L_circ < r'.succ.val ∧ k0.val < r'.succ.val - (n + L_circ) := by
            simp only [Fin.val_succ, k0]; omega
          have h2 : ¬ (n + L_circ < r'.castSucc.val ∧ k0.val < r'.castSucc.val - (n + L_circ)) := by
            simp only [Fin.val_castSucc, k0]; omega
          rcases hadj with hs | hr
          · have hr_e : r = r'.castSucc := Fin.ext (by simp only [r', dif_pos hs, Fin.val_castSucc])
            have hs_e : s = r'.succ := Fin.ext (by simp only [r', dif_pos hs, Fin.val_succ]; omega)
            rw [hr_e, hs_e, hws, hj_k0]
            cases hx : x k0
            · simp [h1, h2, hx]
            · simp only [h1.1, h1.2, hx, true_and, ↓reduceIte]
              rw [if_neg (by intro h; exact h2 ⟨h.1, h.2.1⟩)]
              push_cast; ring
          · have hns : ¬ s.val = r.val + 1 := by omega
            have hr_e : r = r'.succ := Fin.ext (by simp only [r', dif_neg hns, Fin.val_succ]; omega)
            have hs_e : s = r'.castSucc := Fin.ext (by simp only [r', dif_neg hns, Fin.val_castSucc])
            rw [hr_e, hs_e, hws, hj_k0]
            cases hx : x k0
            · simp [h1, h2, hx]
            · simp only [h1.1, h1.2, hx, true_and, ↓reduceIte]
              rw [if_neg (by intro h; exact h2 ⟨h.1, h.2.1⟩)]
              push_cast; ring
        · push_neg at h3
          have hwr : weightOf14 r x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
          have hws : weightOf14 s y = 0 := by unfold weightOf14; rw [if_neg (by omega)]
          rw [hwr, hws, if_neg (by omega), if_neg (by omega)]; ring
      intro i
      rw [modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 s y),
          modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 r x),
          hreg_form s y i, hreg_form r x i]
      unfold clkLinForm14
      have hsum_diff : ∑ l : Fin n, unitVec (regVar14 V.circ r l) i -
          ∑ l : Fin n, unitVec (regVar14 V.circ s l) i =
          unitVec (regVar14 V.circ r j) i - unitVec (regVar14 V.circ s j) i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · intro l _ hlj; rw [hother l hlj, sub_self]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hsh_mul :
          ((if n + L_circ < s.val ∧ j.val < s.val - (n + L_circ) ∧ y j = true then (1 : ℤ) else 0) -
           (if n + L_circ < r.val ∧ j.val < r.val - (n + L_circ) ∧ x j = true then (1 : ℤ) else 0)) *
            unitVec (shiftVar14 n L_circ) i =
          ((weightOf14 s y : ℤ) - (weightOf14 r x : ℤ)) * unitVec (shiftVar14 n L_circ) i := by
        rw [hsh_bal]
      linarith
    have hε0 : (ε (clkModeOf14 s y) - ε (clkModeOf14 r x)) +
        (ε (regMode14 V.circ s y j) - ε (regMode14 V.circ r x j)) = 0 :=
      (hres_iff _ _ _ _ hp1_c hq1_c hp2_c hq2_c).mpr hlin_res
    rw [if_pos hε0, Matrix.smul_mulVec, smul_smul]
    rw [jwHop_2body14_enc14State V.circ r s x y j hrs (regMode14_ne_of_regVar14_ne V.circ hj_ne) hother_reg]
    congr 1
    have hclk_prod := clkCoupling14_mul_eta14 V hclk (clkParamsOf14_clkModeOf14 s y)
      (clkParamsOf14_clkModeOf14 r x) hp1_c hq1_c
    have hq_p2 := eta14_data_eq_qubitEta14 V.circ a (regMode14 V.circ s y j) hp2_c (regMode14_lt V.circ s y j)
    have hq_q2 := eta14_data_eq_qubitEta14 V.circ b (regMode14 V.circ r x j) hq2_c (regMode14_lt V.circ r x j)
    dsimp only [y] at hclk_prod hq_p2 ⊢
    simp only [eta14C, Complex.star_def, Complex.conj_ofReal, hq_p2, hq_q2]
    have hreal : clkCoupling14 V.circ c1 c2 *
        (eta14 V.circ c1 (clkModeOf14 s (Function.update x j y_j)) * eta14 V.circ c2 (clkModeOf14 r x) *
          (qubitEta14 n L_circ * qubitEta14 n L_circ)) =
        clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 := by
      calc clkCoupling14 V.circ c1 c2 *
            (eta14 V.circ c1 (clkModeOf14 s (Function.update x j y_j)) * eta14 V.circ c2 (clkModeOf14 r x) *
              (qubitEta14 n L_circ * qubitEta14 n L_circ))
          = (clkCoupling14 V.circ c1 c2 *
              (eta14 V.circ c1 (clkModeOf14 s (Function.update x j y_j)) * eta14 V.circ c2 (clkModeOf14 r x))) *
            (qubitEta14 n L_circ) ^ 2 := by ring
        _ = clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 := by rw [hclk_prod]
    rw [← hreal]; push_cast; ring
  -- Collapse q1 to clkModeOf14 r x!
  have hsum_q1 : ∀ p1, ∑ q1, ∑ p2, ∑ q2, F p1 q1 p2 q2 =
      ∑ p2, ∑ q2, F p1 (clkModeOf14 r x) p2 q2 := by
    intro p1
    rw [Finset.sum_eq_single (clkModeOf14 r x)]
    · intro q1 _ hne
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ => ?_
      by_contra hF0
      obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hq1_occ, hq2_occ, hlin⟩ := hF_ne_zero p1 q1 p2 q2 hF0
      exact hne (resonant_2body14_classify V r x hclk hdata.1 hdata.2.1 ⟨hdata.2.2.1, hdata.2.2.2.1⟩
        hp1_c hq1_c hp2_c hq2_c hq1_occ hq2_occ hlin).1
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_q1]
  -- Split ∑ p1 into {p1 at step r+1} + {p1 at step r-1} (all other p1 give 0!)
  let P_succ : Fin (modes14 n L_circ) → Prop := fun p1 =>
    ∃ (hr : r.val < totalSteps14 n L_circ) (w' : ℕ), clkParamsOf14 p1 = some (⟨r.val + 1, by omega⟩, w')
  let P_pred : Fin (modes14 n L_circ) → Prop := fun p1 =>
    ∃ (hr : 0 < r.val) (w' : ℕ), clkParamsOf14 p1 = some (⟨r.val - 1, by omega⟩, w')
  haveI : DecidablePred P_succ := fun _ => Classical.propDecidable _
  haveI : DecidablePred P_pred := fun _ => Classical.propDecidable _
  have hdisj_sp : ∀ p1, ¬ (P_succ p1 ∧ P_pred p1) := by
    rintro p1 ⟨⟨_, w1, h1⟩, ⟨_, w2, h2⟩⟩
    have hv := congrArg Fin.val (Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))).1
    simp at hv; omega
  have hsplit_p1 : ∀ p1,
      (∑ p2, ∑ q2, F p1 (clkModeOf14 r x) p2 q2) =
      (if P_succ p1 then ∑ p2, ∑ q2, F p1 (clkModeOf14 r x) p2 q2 else 0) +
      (if P_pred p1 then ∑ p2, ∑ q2, F p1 (clkModeOf14 r x) p2 q2 else 0) := by
    intro p1
    by_cases h1 : P_succ p1
    · rw [if_pos h1, if_neg (fun h2 => hdisj_sp p1 ⟨h1, h2⟩), add_zero]
    · by_cases h2 : P_pred p1
      · rw [if_neg h1, if_pos h2, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ => ?_
        by_contra hF0
        obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hq1_occ, hq2_occ, hlin⟩ := hF_ne_zero p1 (clkModeOf14 r x) p2 q2 hF0
        obtain ⟨_, _, s, w', _, hp1_par, hadj, _, _, _, _⟩ :=
          resonant_2body14_classify V r x hclk hdata.1 hdata.2.1 ⟨hdata.2.2.1, hdata.2.2.2.1⟩
            hp1_c hq1_c hp2_c hq2_c hq1_occ hq2_occ hlin
        rcases hadj with hs | hr
        · apply h1; refine ⟨by omega, w', ?_⟩
          have heq : s = ⟨r.val + 1, by omega⟩ := Fin.ext hs
          exact heq ▸ hp1_par
        · apply h2; refine ⟨by omega, w', ?_⟩
          have heq : s = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact heq ▸ hp1_par
  rw [Finset.sum_congr rfl fun p1 _ => hsplit_p1 p1]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hr : r.val < totalSteps14 n L_circ
    · rw [dif_pos hr, ← hstep_eval ⟨r.val + 1, by omega⟩ (Or.inl rfl)]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      have hiff : P_succ p1 ↔ ∃ w', clkParamsOf14 p1 = some (⟨r.val + 1, by omega⟩, w') :=
        ⟨fun ⟨_, w', h⟩ => ⟨w', h⟩, fun ⟨w', h⟩ => ⟨hr, w', h⟩⟩
      by_cases h : P_succ p1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · rw [dif_neg hr]
      refine Finset.sum_eq_zero fun p1 _ => by rw [if_neg (fun ⟨h, _⟩ => hr h)]
  · by_cases hr : 0 < r.val
    · rw [dif_pos hr, ← hstep_eval ⟨r.val - 1, by omega⟩ (Or.inr (by dsimp only; omega))]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      have hiff : P_pred p1 ↔ ∃ w', clkParamsOf14 p1 = some (⟨r.val - 1, by omega⟩, w') :=
        ⟨fun ⟨_, w', h⟩ => ⟨w', h⟩, fun ⟨w', h⟩ => ⟨hr, w', h⟩⟩
      by_cases h : P_pred p1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · rw [dif_neg hr]
      refine Finset.sum_eq_zero fun p1 _ => by rw [if_neg (fun ⟨h, _⟩ => hr h)]

/-- **Exact 3-Body Resonant Monomial Action** on `|enc14State V.circ r x⟩` for any CZ channel tuple
    `(c1, c2, a1, b1, a2, b2)` appearing in `fixedImpurity14` (`opCZ` or `opCZd`). -/
lemma resPart_threeBody14_enc14State {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ)
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    {rev : Bool} {c1 c2 a1 b1 a2 b2 : Fin 14}
    (hc : if rev then c1 = 4 ∧ c2 = 5 else c1 = 5 ∧ c2 = 4)
    (ha1 : if rev then a1 = 0 ∨ a1 = 1 else a1 = 6 ∨ a1 = 7)
    (hb1 : if rev then b1 = 6 ∨ b1 = 7 else b1 = 0 ∨ b1 = 1)
    (ha2 : if rev then a2 = 2 ∨ a2 = 3 else a2 = 8 ∨ a2 = 9)
    (hb2 : if rev then b2 = 8 ∨ b2 = 9 else b2 = 2 ∨ b2 = 3)
    (hrail1 : ∀ bk1 bk2 rl1 rl2, bankOrb14 bk1 rl1 = b1 → bankOrb14 bk2 rl2 = a1 → rl2 = rl1)
    (hrail2 : ∀ bk1 bk2 rl1 rl2, bankOrb14 bk1 rl1 = b2 → bankOrb14 bk2 rl2 = a2 → rl2 = rl1)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    resPart ε
      (((dressedAnnihilate (eta14C V.circ c1))ᴴ * dressedAnnihilate (eta14C V.circ c2)) *
       (((dressedAnnihilate (eta14C V.circ a1))ᴴ * dressedAnnihilate (eta14C V.circ b1)) *
        ((dressedAnnihilate (eta14C V.circ a2))ᴴ * dressedAnnihilate (eta14C V.circ b2)))) *ᵥ
      (fockBasisVec (enc14State V.circ r x)).ofLp =
    (if hr : r.val < totalSteps14 n L_circ then
      threeBodyStepTerm14 V c1 c2 a1 b1 a2 b2 r ⟨r.val + 1, by omega⟩ x else 0) +
    (if hr : 0 < r.val then
      threeBodyStepTerm14 V c1 c2 a1 b1 a2 b2 r ⟨r.val - 1, by omega⟩ x else 0) := by
  intro ε
  classical
  have hM_pos : 0 < totalSteps14 n L_circ := by unfold totalSteps14; have := V.hn_pos; omega
  have hclk_pair : validClkPair14 c1 c2 := by
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hc <;> rcases hc with ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hc_clk : (c1 = 4 ∨ c1 = 5) ∧ (c2 = 4 ∨ c2 = 5) := by
    cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hc <;> rcases hc with ⟨rfl, rfl⟩ <;> simp
  have hnonclk : ∀ ch : Fin 14, (ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 ∨ ch = 6 ∨ ch = 7 ∨ ch = 8 ∨ ch = 9) →
      ch ≠ 4 ∧ ch ≠ 5 ∧ ch ≠ 12 ∧ ch ≠ 13 := by
    intro ch h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ha1_d : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 6 ∨ a1 = 7 ∨ a1 = 8 ∨ a1 = 9 := by
    cases rev <;> simp at ha1 <;> rcases ha1 with rfl | rfl <;> simp
  have hb1_d : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 ∨ b1 = 6 ∨ b1 = 7 ∨ b1 = 8 ∨ b1 = 9 := by
    cases rev <;> simp at hb1 <;> rcases hb1 with rfl | rfl <;> simp
  have ha2_d : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 ∨ a2 = 3 ∨ a2 = 6 ∨ a2 = 7 ∨ a2 = 8 ∨ a2 = 9 := by
    cases rev <;> simp at ha2 <;> rcases ha2 with rfl | rfl <;> simp
  have hb2_d : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 ∨ b2 = 6 ∨ b2 = 7 ∨ b2 = 8 ∨ b2 = 9 := by
    cases rev <;> simp at hb2 <;> rcases hb2 with rfl | rfl <;> simp
  have hdisj_12 : (a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2) := by
    cases rev <;> simp at ha1 hb1 ha2 hb2 <;>
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide
  have hres_iff : ∀ p1 q1 p2 q2 p3 q3,
      chan14 V.circ p1 = c1 → chan14 V.circ q1 = c2 →
      chan14 V.circ p2 = a1 → chan14 V.circ q2 = b1 →
      chan14 V.circ p3 = a2 → chan14 V.circ q3 = b2 →
      ((ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0) := by
    intro p1 q1 p2 q2 p3 q3 hp1 hq1 hp2 hq2 hp3 hq3
    have hmul : (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) =
        (((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) : ℤ) : ℝ) * Δ_det := by
      dsimp only [ε]; push_cast; ring
    rw [hmul, mul_eq_zero, or_iff_left (ne_of_gt hΔ), Int.cast_eq_zero]
    have hnc_mode : ∀ (p : Fin (modes14 n L_circ)) (ch : Fin 14), chan14 V.circ p = ch →
        (ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 ∨ ch = 6 ∨ ch = 7 ∨ ch = 8 ∨ ch = 9) →
        isClkChannelMode14 p = false := by
      intro p ch hp hd; rw [Bool.eq_false_iff]; intro ht
      have h := (isClkChannelMode14_iff_chan14 V.circ p).mp ht; rw [hp] at h
      have hn := hnonclk ch hd
      rcases h with h | h | h | h; exact hn.1 h; exact hn.2.1 h; exact hn.2.2.1 h; exact hn.2.2.2 h
    refine hk_3 p1 q1 p2 q2 p3 q3 ⟨?_, ?_, hnc_mode p2 a1 hp2 ha1_d, hnc_mode q2 b1 hq2 hb1_d,
      hnc_mode p3 a2 hp3 ha2_d, hnc_mode q3 b2 hq3 hb2_d⟩
    · exact (isClkChannelMode14_iff_chan14 V.circ p1).mpr (by rw [hp1]; rcases hc_clk.1 with h | h <;> simp [h])
    · exact (isClkChannelMode14_iff_chan14 V.circ q1).mpr (by rw [hq1]; rcases hc_clk.2 with h | h <;> simp [h])
  rw [resPart_threeBody]
  simp only [Matrix.sum_mulVec]
  let G : Fin (modes14 n L_circ) → Fin (modes14 n L_circ) → Fin (modes14 n L_circ) →
      Fin (modes14 n L_circ) → Fin (modes14 n L_circ) → Fin (modes14 n L_circ) →
      (Fin (modes14 n L_circ) → Bool) → ℂ := fun p1 q1 p2 q2 p3 q3 =>
    (if (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 then
      ((star (eta14C V.circ c1 p1) * eta14C V.circ c2 q1) *
       ((star (eta14C V.circ a1 p2) * eta14C V.circ b1 q2) *
        (star (eta14C V.circ a2 p3) * eta14C V.circ b2 q3))) •
      (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) *
       (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)))
     else 0) *ᵥ (fockBasisVec (enc14State V.circ r x)).ofLp
  change ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ p3, ∑ q3, G p1 q1 p2 q2 p3 q3 = _
  have hG_ne_zero : ∀ p1 q1 p2 q2 p3 q3, G p1 q1 p2 q2 p3 q3 ≠ 0 →
      chan14 V.circ p1 = c1 ∧ chan14 V.circ q1 = c2 ∧
      chan14 V.circ p2 = a1 ∧ chan14 V.circ q2 = b1 ∧
      chan14 V.circ p3 = a2 ∧ chan14 V.circ q3 = b2 ∧
      enc14State V.circ r x q1 = true ∧ enc14State V.circ r x q2 = true ∧ enc14State V.circ r x q3 = true ∧
      ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
           ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
            (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0 := by
    intro p1 q1 p2 q2 p3 q3 hne
    have h0 : (ε p1 - ε q1) + ((ε p2 - ε q2) + (ε p3 - ε q3)) = 0 := by
      by_contra hn; apply hne; simp [G, hn]
    have hp1_c : chan14 V.circ p1 = c1 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos c1 p1 hn]
    have hq1_c : chan14 V.circ q1 = c2 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos c2 q1 hn]
    have hp2_c : chan14 V.circ p2 = a1 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos a1 p2 hn]
    have hq2_c : chan14 V.circ q2 = b1 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos b1 q2 hn]
    have hp3_c : chan14 V.circ p3 = a2 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos a2 p3 hn]
    have hq3_c : chan14 V.circ q3 = b2 := by by_contra hn; apply hne; simp [G, h0, eta14C, eta14_supp V.circ hM_pos b2 q3 hn]
    have hmv3 : ∀ (A B C : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ) v,
        (A * (B * C)) *ᵥ v = A *ᵥ (B *ᵥ (C *ᵥ v)) := fun A B C v => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hq3_occ : enc14State V.circ r x q3 = true := by
      by_contra hn; apply hne
      have hf : enc14State V.circ r x q3 = false := Bool.eq_false_iff.mpr hn
      simp only [G, h0, ↓reduceIte, Matrix.smul_mulVec]
      rw [hmv3, jwHop_mulVec_of_false p3 q3 _ hf, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hq2_occ : enc14State V.circ r x q2 = true := by
      by_contra hn; apply hne
      have hf : enc14State V.circ r x q2 = false := Bool.eq_false_iff.mpr hn
      have hcomm := @jwHop_comm_of_disjoint _ p2 q2 p3 q3
        (fun h => hdisj_12.1 (by rw [← hp2_c, h, hp3_c]))
        (fun h => hdisj_12.2.1 (by rw [← hp2_c, h, hq3_c]))
        (fun h => hdisj_12.2.2.1 (by rw [← hq2_c, h, hp3_c]))
        (fun h => hdisj_12.2.2.2 (by rw [← hq2_c, h, hq3_c]))
      simp only [G, h0, ↓reduceIte, Matrix.smul_mulVec, hcomm]
      rw [hmv3, jwHop_mulVec_of_false p2 q2 _ hf, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]
    have hq1_occ : enc14State V.circ r x q1 = true := by
      by_contra hn; apply hne
      have hf : enc14State V.circ r x q1 = false := Bool.eq_false_iff.mpr hn
      have hne_c : ∀ (x1 x2 : Fin 14), (x1 = 4 ∨ x1 = 5) →
          (x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9) → x1 ≠ x2 := by
        intro x1 x2 h1 h2 h; subst h; have hnn := hnonclk x1 h2
        rcases h1 with rfl | rfl; exact hnn.1 rfl; exact hnn.2.1 rfl
      have hcomm12 := @jwHop_comm_of_disjoint _ p1 q1 p2 q2
        (fun h => hne_c c1 a1 hc_clk.1 ha1_d (by rw [← hp1_c, h, hp2_c]))
        (fun h => hne_c c1 b1 hc_clk.1 hb1_d (by rw [← hp1_c, h, hq2_c]))
        (fun h => hne_c c2 a1 hc_clk.2 ha1_d (by rw [← hq1_c, h, hp2_c]))
        (fun h => hne_c c2 b1 hc_clk.2 hb1_d (by rw [← hq1_c, h, hq2_c]))
      have hcomm13 := @jwHop_comm_of_disjoint _ p1 q1 p3 q3
        (fun h => hne_c c1 a2 hc_clk.1 ha2_d (by rw [← hp1_c, h, hp3_c]))
        (fun h => hne_c c1 b2 hc_clk.1 hb2_d (by rw [← hp1_c, h, hq3_c]))
        (fun h => hne_c c2 a2 hc_clk.2 ha2_d (by rw [← hq1_c, h, hp3_c]))
        (fun h => hne_c c2 b2 hc_clk.2 hb2_d (by rw [← hq1_c, h, hq3_c]))
      have hmove : ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) *
          (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) =
          (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) *
          ((jwAnnihilate p1)ᴴ * jwAnnihilate q1) := by
        calc _ = (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p2)ᴴ * jwAnnihilate q2)) *
                   ((jwAnnihilate p3)ᴴ * jwAnnihilate q3) := (Matrix.mul_assoc _ _ _).symm
          _ = (((jwAnnihilate p2)ᴴ * jwAnnihilate q2) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) *
                   ((jwAnnihilate p3)ᴴ * jwAnnihilate q3) := by rw [hcomm12]
          _ = ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) *
                   (((jwAnnihilate p1)ᴴ * jwAnnihilate q1) * ((jwAnnihilate p3)ᴴ * jwAnnihilate q3)) := Matrix.mul_assoc _ _ _
          _ = ((jwAnnihilate p2)ᴴ * jwAnnihilate q2) *
                   (((jwAnnihilate p3)ᴴ * jwAnnihilate q3) * ((jwAnnihilate p1)ᴴ * jwAnnihilate q1)) := by rw [hcomm13]
          _ = _ := (Matrix.mul_assoc _ _ _).symm
      simp only [G, h0, ↓reduceIte, Matrix.smul_mulVec, hmove]
      rw [← Matrix.mulVec_mulVec, jwHop_mulVec_of_false p1 q1 _ hf, Matrix.mulVec_zero, smul_zero]
    exact ⟨hp1_c, hq1_c, hp2_c, hq2_c, hp3_c, hq3_c, hq1_occ, hq2_occ, hq3_occ,
      (hres_iff p1 q1 p2 q2 p3 q3 hp1_c hq1_c hp2_c hq2_c hp3_c hq3_c).mp h0⟩
  -- Collapse q1 to clkModeOf14 r x
  have hsum_q1 : ∀ p1, ∑ q1, ∑ p2, ∑ q2, ∑ p3, ∑ q3, G p1 q1 p2 q2 p3 q3 =
      ∑ p2, ∑ q2, ∑ p3, ∑ q3, G p1 (clkModeOf14 r x) p2 q2 p3 q3 := by
    intro p1
    rw [Finset.sum_eq_single (clkModeOf14 r x)]
    · intro q1 _ hne
      refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
        Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ => ?_
      by_contra hG0
      obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hp3_c, hq3_c, hq1_o, hq2_o, hq3_o, hlin⟩ :=
        hG_ne_zero p1 q1 p2 q2 p3 q3 hG0
      exact hne (resonant_3body14_classify V r x hc ha1 hb1 ha2 hb2 hrail1 hrail2
        hp1_c hq1_c hp2_c hq2_c hp3_c hq3_c hq1_o hq2_o hq3_o hlin).1
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum_q1]
  -- Evaluate inner 4-sum at p1 = clkModeOf14 s x for any adjacent s!
  have hstep_eval : ∀ (s : Fin (totalSteps14 n L_circ + 1)),
      (s.val = r.val + 1 ∨ r.val = s.val + 1) →
      (∑ p2, ∑ q2, ∑ p3, ∑ q3, G (clkModeOf14 s x) (clkModeOf14 r x) p2 q2 p3 q3) =
      threeBodyStepTerm14 V c1 c2 a1 b1 a2 b2 r s x := by
    intro s hadj
    have hrs : r ≠ s := fun h => by subst h; omega
    let embed : (Fin n × Fin n) →
        (Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ)) :=
      fun ⟨j2, j3⟩ => (regMode14 V.circ s x j2, regMode14 V.circ r x j2, regMode14 V.circ s x j3, regMode14 V.circ r x j3)
    have hlhs_prod :
        (∑ p2, ∑ q2, ∑ p3, ∑ q3, G (clkModeOf14 s x) (clkModeOf14 r x) p2 q2 p3 q3) =
        ∑ t : Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ),
          G (clkModeOf14 s x) (clkModeOf14 r x) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
      simp_rw [Fintype.sum_prod_type]
    rw [hlhs_prod]
    unfold threeBodyStepTerm14
    rw [← Fintype.sum_prod_type']
    let P_act : Fin n × Fin n → Prop := fun ⟨j2, j3⟩ =>
      j2 ≠ j3 ∧
      n ≤ r.val ∧ r.val ≤ n + L_circ ∧ n ≤ s.val ∧ s.val ≤ n + L_circ ∧
      regVar14 V.circ r j2 ≠ regVar14 V.circ s j2 ∧
      regVar14 V.circ r j3 ≠ regVar14 V.circ s j3 ∧
      (∀ l : Fin n, l ≠ j2 → l ≠ j3 → regVar14 V.circ r l = regVar14 V.circ s l) ∧
      chan14 V.circ (clkModeOf14 r x) = c2 ∧
      chan14 V.circ (clkModeOf14 s x) = c1 ∧
      chan14 V.circ (regMode14 V.circ r x j2) = b1 ∧
      chan14 V.circ (regMode14 V.circ s x j2) = a1 ∧
      chan14 V.circ (regMode14 V.circ r x j3) = b2 ∧
      chan14 V.circ (regMode14 V.circ s x j3) = a2
    have hinj : Set.InjOn embed (Finset.univ.filter P_act : Set (Fin n × Fin n)) := by
      rintro ⟨j2, j3⟩ _ ⟨j2', j3'⟩ _ heq
      have h1 : regMode14 V.circ s x j2 = regMode14 V.circ s x j2' := (Prod.ext_iff.mp heq).1
      have h2 : regMode14 V.circ s x j3 = regMode14 V.circ s x j3' := (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2).1
      have hj2 : j2 = j2' := Fin.ext (by have d1 := regMode14_div V.circ s x j2; have d2 := regMode14_div V.circ s x j2'; rw [h1] at d1; exact d1.symm.trans d2)
      have hj3 : j3 = j3' := Fin.ext (by have d1 := regMode14_div V.circ s x j3; have d2 := regMode14_div V.circ s x j3'; rw [h2] at d1; exact d1.symm.trans d2)
      exact Prod.ext hj2 hj3
    have hlhs_sub :
        (∑ t : Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ) × Fin (modes14 n L_circ),
          G (clkModeOf14 s x) (clkModeOf14 r x) t.1 t.2.1 t.2.2.1 t.2.2.2) =
        ∑ t ∈ (Finset.univ.filter P_act).image embed,
          G (clkModeOf14 s x) (clkModeOf14 r x) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro ⟨p2, q2, p3, q3⟩ _ hnotmem
      by_contra hG0
      obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hp3_c, hq3_c, hq1_o, hq2_o, hq3_o, hlin⟩ :=
        hG_ne_zero (clkModeOf14 s x) (clkModeOf14 r x) p2 q2 p3 q3 hG0
      obtain ⟨_, j2, j3, s', hj23, hr_lo, hr_hi, hs'_lo, hs'_hi, _, hj2_ne, hj3_ne, hother,
        hp1_eq, hq2_eq, hp2_eq, hq3_eq, hp3_eq⟩ :=
        resonant_3body14_classify V r x hc ha1 hb1 ha2 hb2 hrail1 hrail2
          hp1_c hq1_c hp2_c hq2_c hp3_c hq3_c hq1_o hq2_o hq3_o hlin
      have hss' : s = s' := by
        have h1 := clkParamsOf14_clkModeOf14 s x; have h2 := clkParamsOf14_clkModeOf14 s' x
        rw [hp1_eq] at h1; exact (Prod.ext_iff.mp (Option.some.inj (h1.symm.trans h2))).1
      subst hss'
      apply hnotmem; rw [Finset.mem_image]
      refine ⟨(j2, j3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact ⟨hj23, hr_lo, hr_hi, hs'_lo, hs'_hi, hj2_ne, hj3_ne, hother, hq1_c, hp1_c,
          hq2_eq ▸ hq2_c, hp2_eq ▸ hp2_c, hq3_eq ▸ hq3_c, hp3_eq ▸ hp3_c⟩
      · exact Prod.ext hp2_eq.symm (Prod.ext hq2_eq.symm (Prod.ext hp3_eq.symm hq3_eq.symm))
    rw [hlhs_sub, Finset.sum_image hinj]
    have hrhs_filt :
        (∑ u : Fin n × Fin n,
          if P_act u then
            ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 : ℝ) : ℂ) •
              (fockBasisVec (enc14State V.circ s x)).ofLp
          else 0) =
        ∑ u ∈ Finset.univ.filter P_act,
          ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 : ℝ) : ℂ) •
            (fockBasisVec (enc14State V.circ s x)).ofLp := by
      rw [Finset.sum_filter]
    rw [hrhs_filt]
    refine Finset.sum_congr rfl fun ⟨j2, j3⟩ hu => ?_
    obtain ⟨hj23, hr_lo, hr_hi, hs_lo, hs_hi, hj2_ne, hj3_ne, hother,
      hq1_c, hp1_c, hq2_c, hp2_c, hq3_c, hp3_c⟩ := (Finset.mem_filter.mp hu).2
    dsimp only [embed, G]
    have hother_reg : ∀ l : Fin n, l ≠ j2 → l ≠ j3 → regMode14 V.circ r x l = regMode14 V.circ s x l :=
      fun l hl2 hl3 => regMode14_eq_of_regVar14_eq V.circ rfl (by omega) (hother l hl2 hl3)
    have hreg_form_s2 : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (l : Fin n),
        n ≤ t.val → t.val ≤ n + L_circ →
        modeLinForm14 V.circ (regMode14 V.circ t x l) = unitVec (regVar14 V.circ t l) := by
      intro t l ht1 ht2; unfold regMode14 regVar14
      rw [if_neg (by omega), dif_pos ht2, if_neg (by omega), dif_pos ht2, modeLinForm14_qMode14]
    have hlin_res : ∀ i : Fin (numIndep14 n L_circ),
        (modeLinForm14 V.circ (clkModeOf14 s x) i - modeLinForm14 V.circ (clkModeOf14 r x) i) +
        ((modeLinForm14 V.circ (regMode14 V.circ s x j2) i - modeLinForm14 V.circ (regMode14 V.circ r x j2) i) +
         (modeLinForm14 V.circ (regMode14 V.circ s x j3) i - modeLinForm14 V.circ (regMode14 V.circ r x j3) i)) = 0 := by
      intro i
      rw [modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 s x),
          modeLinForm14_of_clkParamsOf14 V.circ (clkParamsOf14_clkModeOf14 r x),
          hreg_form_s2 s j2 hs_lo hs_hi, hreg_form_s2 r j2 hr_lo hr_hi,
          hreg_form_s2 s j3 hs_lo hs_hi, hreg_form_s2 r j3 hr_lo hr_hi]
      have hwr : weightOf14 r x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
      have hws : weightOf14 s x = 0 := by unfold weightOf14; rw [if_neg (by omega)]
      rw [hwr, hws]; unfold clkLinForm14
      have hsum_diff : ∑ l : Fin n, unitVec (regVar14 V.circ r l) i -
          ∑ l : Fin n, unitVec (regVar14 V.circ s l) i =
          (unitVec (regVar14 V.circ r j2) i - unitVec (regVar14 V.circ s j2) i) +
          (unitVec (regVar14 V.circ r j3) i - unitVec (regVar14 V.circ s j3) i) := by
        rw [← Finset.sum_sub_distrib]
        have hsub : (Finset.univ : Finset (Fin n)) = {j2, j3} ∪ (Finset.univ \ {j2, j3}) := by ext l; simp
        rw [hsub, Finset.sum_union Finset.disjoint_sdiff]
        have hrest : ∑ l ∈ Finset.univ \ {j2, j3},
            (unitVec (regVar14 V.circ r l) i - unitVec (regVar14 V.circ s l) i) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          rw [hother l hl.2.1 hl.2.2, sub_self]
        rw [hrest, add_zero, Finset.sum_pair hj23]
      linarith
    have hε0 := (hres_iff _ _ _ _ _ _ hp1_c hq1_c hp2_c hq2_c hp3_c hq3_c).mpr hlin_res
    rw [if_pos hε0, Matrix.smul_mulVec]
    rw [jwHop_3body14_enc14State V.circ r s x j2 j3 hj23 hrs
      (regMode14_ne_of_regVar14_ne V.circ hj2_ne) (regMode14_ne_of_regVar14_ne V.circ hj3_ne) hother_reg]
    congr 1
    have hclk_prod := clkCoupling14_mul_eta14 V hclk_pair (clkParamsOf14_clkModeOf14 s x)
      (clkParamsOf14_clkModeOf14 r x) hp1_c hq1_c
    have hcp1 : clkCoupling14 V.circ c1 c2 = 1 := by
      unfold clkCoupling14
      cases rev <;> simp only [↓reduceIte, Bool.false_eq_true] at hc <;> rcases hc with ⟨rfl, rfl⟩ <;> simp
    rw [hcp1, one_mul] at hclk_prod
    have hq_p2 := eta14_data_eq_qubitEta14 V.circ a1 (regMode14 V.circ s x j2) hp2_c (regMode14_lt V.circ s x j2)
    have hq_q2 := eta14_data_eq_qubitEta14 V.circ b1 (regMode14 V.circ r x j2) hq2_c (regMode14_lt V.circ r x j2)
    have hq_p3 := eta14_data_eq_qubitEta14 V.circ a2 (regMode14 V.circ s x j3) hp3_c (regMode14_lt V.circ s x j3)
    have hq_q3 := eta14_data_eq_qubitEta14 V.circ b2 (regMode14 V.circ r x j3) hq3_c (regMode14_lt V.circ r x j3)
    simp only [eta14C, Complex.star_def, Complex.conj_ofReal, hq_p2, hq_q2, hq_p3, hq_q3]
    norm_cast
    calc eta14 V.circ c1 (clkModeOf14 s x) * eta14 V.circ c2 (clkModeOf14 r x) *
          (qubitEta14 n L_circ * qubitEta14 n L_circ * (qubitEta14 n L_circ * qubitEta14 n L_circ))
        = (eta14 V.circ c1 (clkModeOf14 s x) * eta14 V.circ c2 (clkModeOf14 r x)) *
          (qubitEta14 n L_circ) ^ 4 := by ring
      _ = clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 := by rw [hclk_prod]
  -- Collapse p1 to {clkModeOf14 (r+1) x, clkModeOf14 (r-1) x}!
  have hp1_only : ∀ p1 : Fin (modes14 n L_circ),
      (∀ hr : r.val < totalSteps14 n L_circ, p1 ≠ clkModeOf14 ⟨r.val + 1, by omega⟩ x) →
      (∀ hr : 0 < r.val, p1 ≠ clkModeOf14 ⟨r.val - 1, by omega⟩ x) →
      ∑ p2, ∑ q2, ∑ p3, ∑ q3, G p1 (clkModeOf14 r x) p2 q2 p3 q3 = 0 := by
    intro p1 h1 h2
    refine Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun q2 _ =>
      Finset.sum_eq_zero fun p3 _ => Finset.sum_eq_zero fun q3 _ => ?_
    by_contra hG0
    obtain ⟨hp1_c, hq1_c, hp2_c, hq2_c, hp3_c, hq3_c, hq1_o, hq2_o, hq3_o, hlin⟩ :=
      hG_ne_zero p1 (clkModeOf14 r x) p2 q2 p3 q3 hG0
    obtain ⟨_, _, _, s, _, _, _, _, _, hadj, _, _, _, hp1_eq, _, _, _, _⟩ :=
      resonant_3body14_classify V r x hc ha1 hb1 ha2 hb2 hrail1 hrail2
        hp1_c hq1_c hp2_c hq2_c hp3_c hq3_c hq1_o hq2_o hq3_o hlin
    rcases hadj with hs | hr
    · have hlt : r.val < totalSteps14 n L_circ := by omega
      have hse : s = ⟨r.val + 1, by omega⟩ := Fin.ext hs
      exact h1 hlt (hse ▸ hp1_eq)
    · have hgt : 0 < r.val := by omega
      have hse : s = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact h2 hgt (hse ▸ hp1_eq)
  by_cases hlt : r.val < totalSteps14 n L_circ <;> by_cases hgt : 0 < r.val
  · let rs : Fin (totalSteps14 n L_circ + 1) := ⟨r.val + 1, by omega⟩
    let rp : Fin (totalSteps14 n L_circ + 1) := ⟨r.val - 1, by omega⟩
    let p_s : Fin (modes14 n L_circ) := clkModeOf14 rs x
    let p_p : Fin (modes14 n L_circ) := clkModeOf14 rp x
    have hne_sp : p_s ≠ p_p := clkModeOf14_ne_of_step_ne (by
      intro h; have := congrArg Fin.val h; dsimp only [rs, rp] at this; omega)
    rw [dif_pos hlt, dif_pos hgt, ← Finset.sum_subset (Finset.subset_univ ({p_s, p_p} : Finset _))]
    · rw [Finset.sum_pair hne_sp, hstep_eval rs (Or.inl rfl),
          hstep_eval rp (Or.inr (by dsimp only [rp]; omega))]
    · intro p1 _ hp1; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp1
      exact hp1_only p1 (fun _ => hp1.1) (fun _ => hp1.2)
  · let rs : Fin (totalSteps14 n L_circ + 1) := ⟨r.val + 1, by omega⟩
    let p_s : Fin (modes14 n L_circ) := clkModeOf14 rs x
    rw [dif_pos hlt, dif_neg hgt, add_zero, ← Finset.sum_subset (Finset.subset_univ ({p_s} : Finset _))]
    · rw [Finset.sum_singleton, hstep_eval rs (Or.inl rfl)]
    · intro p1 _ hp1; simp only [Finset.mem_singleton] at hp1
      exact hp1_only p1 (fun _ => hp1) (fun h => absurd h hgt)
  · let rp : Fin (totalSteps14 n L_circ + 1) := ⟨r.val - 1, by omega⟩
    let p_p : Fin (modes14 n L_circ) := clkModeOf14 rp x
    rw [dif_neg hlt, dif_pos hgt, zero_add, ← Finset.sum_subset (Finset.subset_univ ({p_p} : Finset _))]
    · rw [Finset.sum_singleton, hstep_eval rp (Or.inr (by dsimp only [rp]; omega))]
    · intro p1 _ hp1; simp only [Finset.mem_singleton] at hp1
      exact hp1_only p1 (fun h => absurd h hlt) (fun _ => hp1)
  · rw [dif_neg hlt, dif_neg hgt, add_zero]
    exact Finset.sum_eq_zero fun p1 _ => hp1_only p1 (fun h => absurd h hlt) (fun h => absurd h hgt)

/-- Unified logical gate matrix on `n` qubits at step `r' : Fin (totalSteps14 n L_circ)`:
    identity on Stages 1 and 3, and `stepGateMat V.circ ⟨r' - n, _⟩` on Stage 2. -/
noncomputable def stepGateMat14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h1 : r'.val < n then 1
  else if h2 : r'.val < n + L_circ then stepGateMat V.circ ⟨r'.val - n, by omega⟩
  else 1

lemma stepGateMat14_unitary {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) :
    stepGateMat14 V r' * (stepGateMat14 V r')ᴴ = 1 ∧ (stepGateMat14 V r')ᴴ * stepGateMat14 V r' = 1 := by
  unfold stepGateMat14; split_ifs
  · simp
  · exact stepGateMat_unitary V.circ _
  · simp

/-- Sum of all resonant monomial step contributions of `fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)`
    from `(r, x)` to an adjacent step `s`. -/
noncomputable def evalFixed14Step {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    (Fin (modes14 n L_circ) → Bool) → ℂ :=
  let initTerm (c1 c2 : Fin 14) :=
    twoBodyStepTerm14 V c1 c2 0 10 r s x + twoBodyStepTerm14 V c1 c2 10 0 r s x +
    twoBodyStepTerm14 V c1 c2 1 11 r s x + twoBodyStepTerm14 V c1 c2 11 1 r s x
  let hTerm (c1 c2 : Fin 14) :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (twoBodyStepTerm14 V c1 c2 0 0 r s x - twoBodyStepTerm14 V c1 c2 1 1 r s x +
       twoBodyStepTerm14 V c1 c2 0 1 r s x + twoBodyStepTerm14 V c1 c2 1 0 r s x)
  let tTerm (c1 c2 : Fin 14) (ph : ℂ) :=
    twoBodyStepTerm14 V c1 c2 2 2 r s x + ph • twoBodyStepTerm14 V c1 c2 3 3 r s x
  let xfTerm (c1 c2 : Fin 14) :=
    (twoBodyStepTerm14 V c1 c2 2 0 r s x + twoBodyStepTerm14 V c1 c2 3 1 r s x +
     twoBodyStepTerm14 V c1 c2 0 2 r s x + twoBodyStepTerm14 V c1 c2 1 3 r s x) +
    (twoBodyStepTerm14 V c1 c2 6 0 r s x + twoBodyStepTerm14 V c1 c2 7 1 r s x +
     twoBodyStepTerm14 V c1 c2 0 6 r s x + twoBodyStepTerm14 V c1 c2 1 7 r s x) +
    (twoBodyStepTerm14 V c1 c2 8 2 r s x + twoBodyStepTerm14 V c1 c2 9 3 r s x +
     twoBodyStepTerm14 V c1 c2 2 8 r s x + twoBodyStepTerm14 V c1 c2 3 9 r s x)
  let czFwd :=
    (threeBodyStepTerm14 V 5 4 6 0 8 2 r s x + threeBodyStepTerm14 V 5 4 6 0 9 3 r s x) +
    (threeBodyStepTerm14 V 5 4 7 1 8 2 r s x - threeBodyStepTerm14 V 5 4 7 1 9 3 r s x)
  let czBwd :=
    (threeBodyStepTerm14 V 4 5 0 6 2 8 r s x + threeBodyStepTerm14 V 4 5 0 6 3 9 r s x) +
    (threeBodyStepTerm14 V 4 5 1 7 2 8 r s x - threeBodyStepTerm14 V 4 5 1 7 3 9 r s x)
  ((initTerm 5 4 + hTerm 5 4 + tTerm 5 4 (Complex.exp (I * (Real.pi / 4 : ℂ))) + xfTerm 5 4 + czFwd) +
   (initTerm 4 5 + hTerm 4 5 + tTerm 4 5 (Complex.exp (-(I * (Real.pi / 4 : ℂ)))) + xfTerm 4 5 + czBwd)) +
  ((initTerm 5 12 + initTerm 13 4) + (initTerm 12 5 + initTerm 4 13))

private lemma twoBodyStepTerm14_eq_zero_of_two_changed {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ) (c1 c2 a b : Fin 14)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (j k : Fin n) (hjk : j ≠ k)
    (hj : regVar14 V.circ r j ≠ regVar14 V.circ s j) (hk : regVar14 V.circ r k ≠ regVar14 V.circ s k) :
    twoBodyStepTerm14 V c1 c2 a b r s x = 0 := by
  unfold twoBodyStepTerm14
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun rl _ => ?_
  dsimp only; split_ifs with h
  · exfalso
    by_cases hlj : l = j
    · subst hlj; exact hk (h.2.2.1 k hjk.symm)
    · exact hj (h.2.2.1 j (Ne.symm hlj))
  · rfl

private lemma threeBodyStepTerm14_eq_zero_of_one_changed {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ) (c1 c2 a1 b1 a2 b2 : Fin 14)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (j : Fin n) (hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l) :
    threeBodyStepTerm14 V c1 c2 a1 b1 a2 b2 r s x = 0 := by
  unfold threeBodyStepTerm14
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exfalso
    by_cases haj : a = j
    · subst haj; exact h.2.2.2.2.2.2.1 (hother b h.1.symm)
    · exact h.2.2.2.2.2.1 (hother a haj)
  · rfl

private lemma twoBodyStepTerm14_of_one_changed_uniq {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ) (c1 c2 a b : Fin 14)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n)
    (hj : regVar14 V.circ r j ≠ regVar14 V.circ s j)
    (hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l)
    (huniq : ∀ y_j : Bool, (s.val < n → y_j = x j) →
      chan14 V.circ (regMode14 V.circ r x j) = b →
      chan14 V.circ (regMode14 V.circ s (Function.update x j y_j) j) = a → y_j = x j) :
    twoBodyStepTerm14 V c1 c2 a b r s x =
    if chan14 V.circ (clkModeOf14 r x) = c2 ∧
       chan14 V.circ (clkModeOf14 s x) = c1 ∧
       chan14 V.circ (regMode14 V.circ r x j) = b ∧
       chan14 V.circ (regMode14 V.circ s x j) = a then
      ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 : ℝ) : ℂ) •
        (fockBasisVec (enc14State V.circ s x)).ofLp
    else 0 := by
  unfold twoBodyStepTerm14
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (x j)]
    · dsimp only; rw [Function.update_eq_self]
      by_cases h : chan14 V.circ (clkModeOf14 r x) = c2 ∧ chan14 V.circ (clkModeOf14 s x) = c1 ∧
          chan14 V.circ (regMode14 V.circ r x j) = b ∧ chan14 V.circ (regMode14 V.circ s x j) = a
      · rw [if_pos ⟨fun _ => rfl, hj, hother, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, if_pos h]
      · rw [if_neg (fun hc => h ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩), if_neg h]
    · intro y_j _ hne; dsimp only; rw [if_neg]; intro hc
      exact hne (huniq y_j hc.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hlj
    refine Finset.sum_eq_zero fun _ _ => ?_
    dsimp only; rw [if_neg (fun hc => hc.2.1 (hother l hlj))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twoBodyStepTerm14_of_one_changed_stage2 {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ) (c1 c2 a b : Fin 14)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j : Fin n)
    (hr_lo : n ≤ r.val) (hr_hi : r.val ≤ n + L_circ) (hs_lo : n ≤ s.val) (hs_hi : s.val ≤ n + L_circ)
    (hj : regVar14 V.circ r j ≠ regVar14 V.circ s j)
    (hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l) :
    twoBodyStepTerm14 V c1 c2 a b r s x =
    if chan14 V.circ (mainClkMode14 r) = c2 ∧ chan14 V.circ (mainClkMode14 s) = c1 then
      (if bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b ∧
          bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) false = a then
        ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 : ℝ) : ℂ) •
          (fockBasisVec (enc14State V.circ s (Function.update x j false))).ofLp else 0) +
      (if bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b ∧
          bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) true = a then
        ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 : ℝ) : ℂ) •
          (fockBasisVec (enc14State V.circ s (Function.update x j true))).ofLp else 0)
    else 0 := by
  have hcr : clkModeOf14 r x = mainClkMode14 r := by unfold clkModeOf14; rw [dif_neg (by omega)]
  have hcs : ∀ y, clkModeOf14 s y = mainClkMode14 s := fun y => by unfold clkModeOf14; rw [dif_neg (by omega)]
  have hrr : chan14 V.circ (regMode14 V.circ r x j) = bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) := by
    unfold regMode14; rw [if_neg (by omega), dif_pos hr_hi, chan14_qMode14, V.circ.hgenBank_eq]
  have hrs : ∀ rl, chan14 V.circ (regMode14 V.circ s (Function.update x j rl) j) =
      bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) rl := fun rl => by
    unfold regMode14; rw [if_neg (by omega), dif_pos hs_hi, Function.update_self, chan14_qMode14, V.circ.hgenBank_eq]
  unfold twoBodyStepTerm14
  rw [Finset.sum_eq_single j]
  · rw [Fintype.sum_bool, add_comm]
    dsimp only; simp_rw [hcr, hcs, hrr, hrs]
    by_cases hclk : chan14 V.circ (mainClkMode14 r) = c2 ∧ chan14 V.circ (mainClkMode14 s) = c1
    · rw [if_pos hclk]
      congr 1
      · by_cases h : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b ∧
            bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) false = a
        · rw [if_pos ⟨fun hlt => absurd hlt (by omega), hj, hother, hclk.1, hclk.2, h.1, h.2⟩, if_pos h]
        · rw [if_neg (fun hc => h ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩), if_neg h]
      · by_cases h : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b ∧
            bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) true = a
        · rw [if_pos ⟨fun hlt => absurd hlt (by omega), hj, hother, hclk.1, hclk.2, h.1, h.2⟩, if_pos h]
        · rw [if_neg (fun hc => h ⟨hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩), if_neg h]
    · rw [if_neg hclk, if_neg (fun hc => hclk ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩),
          if_neg (fun hc => hclk ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩), add_zero]
  · intro l _ hlj
    refine Finset.sum_eq_zero fun _ _ => ?_
    dsimp only; rw [if_neg (fun hc => hc.2.1 (hother l hlj))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma threeBodyStepTerm14_of_two_changed {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ) (c1 c2 a1 b1 a2 b2 : Fin 14)
    (r s : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) (j k : Fin n) (hjk : j ≠ k)
    (hr_lo : n ≤ r.val) (hr_hi : r.val ≤ n + L_circ) (hs_lo : n ≤ s.val) (hs_hi : s.val ≤ n + L_circ)
    (hj : regVar14 V.circ r j ≠ regVar14 V.circ s j) (hk : regVar14 V.circ r k ≠ regVar14 V.circ s k)
    (hother : ∀ l : Fin n, l ≠ j → l ≠ k → regVar14 V.circ r l = regVar14 V.circ s l)
    (hb1_ne_k : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ b1) :
    threeBodyStepTerm14 V c1 c2 a1 b1 a2 b2 r s x =
    if chan14 V.circ (mainClkMode14 r) = c2 ∧ chan14 V.circ (mainClkMode14 s) = c1 ∧
       bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b1 ∧
       bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) (x j) = a1 ∧
       bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) = b2 ∧
       bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ k) (x k) = a2 then
      ((clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 : ℝ) : ℂ) •
        (fockBasisVec (enc14State V.circ s x)).ofLp
    else 0 := by
  have hcr : clkModeOf14 r x = mainClkMode14 r := by unfold clkModeOf14; rw [dif_neg (by omega)]
  have hcs : clkModeOf14 s x = mainClkMode14 s := by unfold clkModeOf14; rw [dif_neg (by omega)]
  have hreg_ch : ∀ (t : Fin (totalSteps14 n L_circ + 1)) (ht1 : n ≤ t.val) (ht2 : t.val ≤ n + L_circ) (l : Fin n),
      chan14 V.circ (regMode14 V.circ t x l) = bankOrb14 (V.circ.bankOf ⟨t.val - n, by omega⟩ l) (x l) := by
    intro t ht1 ht2 l; unfold regMode14; rw [if_neg (by omega), dif_pos ht2, chan14_qMode14, V.circ.hgenBank_eq]
  unfold threeBodyStepTerm14
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp_rw [hcr, hcs, hreg_ch r hr_lo hr_hi, hreg_ch s hs_lo hs_hi]
      by_cases h : chan14 V.circ (mainClkMode14 r) = c2 ∧ chan14 V.circ (mainClkMode14 s) = c1 ∧
          bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ j) (x j) = b1 ∧
          bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ j) (x j) = a1 ∧
          bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) = b2 ∧
          bankOrb14 (V.circ.bankOf ⟨s.val - n, by omega⟩ k) (x k) = a2
      · rw [if_pos ⟨hjk, hr_lo, hr_hi, hs_lo, hs_hi, hj, hk, hother, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, if_pos h]
      · rw [if_neg (fun hc => h ⟨hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
            hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩), if_neg h]
    · intro l _ hlk; rw [if_neg]; intro hc; exact hc.2.2.2.2.2.2.1 (hother l hc.1.symm hlk)
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro l _ hlj
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro hc
    by_cases hlk : l = k
    · subst hlk; rw [hreg_ch r hr_lo hr_hi] at hc; exact hb1_ne_k hc.2.2.2.2.2.2.2.2.2.2.1
    · exact hc.2.2.2.2.2.1 (hother l hlj hlk)
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Helper: adjacent clock modes always have a `validClkPair14` of channels! -/
private lemma clkModeOf14_adj_validClkPair14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (fwd : Bool) (x : Fin n → Bool) :
    let r := if fwd then r'.castSucc else r'.succ
    let s := if fwd then r'.succ else r'.castSucc
    validClkPair14 (chan14 V.circ (clkModeOf14 s x)) (chan14 V.circ (clkModeOf14 r x)) := by
  intro r s
  have hM_ge3 : 3 ≤ totalSteps14 n L_circ := by
    unfold totalSteps14; have := V.hn_pos; have := V.hL_odd; omega
  have hM_odd : totalSteps14 n L_circ % 2 = 1 := by
    unfold totalSteps14; have := V.hL_odd; omega
  have hch_t : ∀ t : Fin (totalSteps14 n L_circ + 1),
      (t.val = 0 → chan14 V.circ (clkModeOf14 t x) = 12) ∧
      (0 < t.val → t.val < totalSteps14 n L_circ →
        chan14 V.circ (clkModeOf14 t x) = if t.val % 2 = 0 then 4 else 5) ∧
      (t.val = totalSteps14 n L_circ →
        chan14 V.circ (clkModeOf14 t x) = 13 ∨ chan14 V.circ (clkModeOf14 t x) = 5) := by
    intro t
    refine ⟨fun h0 => ?_, fun h0 hM => ?_, fun hM => ?_⟩
    · unfold clkModeOf14; rw [dif_neg (by omega), chan14_mainClkMode14, if_pos h0]
    · unfold clkModeOf14
      by_cases h3 : n + L_circ < t.val
      · rw [dif_pos h3]
        by_cases hw : 0 < hammingPrefix (t.val - (n + L_circ)) x
        · rw [dif_pos hw, chan14_mirClkMode14]
          have heq : n + L_circ + 1 + (t.val - (n + L_circ) - 1) = t.val := by omega
          simp [heq]
        · rw [dif_neg hw, chan14_mainClkMode14, if_neg (by omega), if_neg (by omega)]
      · rw [dif_neg h3, chan14_mainClkMode14, if_neg (by omega), if_neg (by omega)]
    · unfold clkModeOf14
      have h3 : n + L_circ < t.val := by unfold totalSteps14 at hM; have := V.hn_pos; omega
      rw [dif_pos h3]
      by_cases hw : 0 < hammingPrefix (t.val - (n + L_circ)) x
      · right; rw [dif_pos hw, chan14_mirClkMode14]
        have heq : n + L_circ + 1 + (t.val - (n + L_circ) - 1) = t.val := by omega
        have hodd : t.val % 2 ≠ 0 := by omega
        simp [heq, hodd]
      · left; rw [dif_neg hw, chan14_mainClkMode14, if_neg (by omega), if_pos hM]
  by_cases hr0 : r'.val = 0
  · have hc0 : chan14 V.circ (clkModeOf14 r'.castSucc x) = 12 := (hch_t r'.castSucc).1 (by simp [hr0])
    have hc1 : chan14 V.circ (clkModeOf14 r'.succ x) = 5 := by
      have h := (hch_t r'.succ).2.1 (by simp) (by simp; omega)
      simp [hr0] at h; exact h
    cases fwd <;> simp [r, s, hc0, hc1, validClkPair14]
  · by_cases hrM : r'.val + 1 = totalSteps14 n L_circ
    · have hc_ev : chan14 V.circ (clkModeOf14 r'.castSucc x) = 4 := by
        have h := (hch_t r'.castSucc).2.1 (by simp; omega) (by simp)
        have hev : r'.castSucc.val % 2 = 0 := by simp; omega
        rw [if_pos hev] at h; exact h
      rcases (hch_t r'.succ).2.2 (by simp [hrM]) with hcM | hcM <;>
        cases fwd <;> simp [r, s, hc_ev, hcM, validClkPair14]
    · have h1 := (hch_t r'.castSucc).2.1 (by simp; omega) (by simp)
      have h2 := (hch_t r'.succ).2.1 (by simp) (by have := r'.isLt; simp; omega)
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      by_cases hp : r'.val % 2 = 0
      · have hp' : (r'.val + 1) % 2 ≠ 0 := by omega
        rw [if_pos hp] at h1; rw [if_neg hp'] at h2
        cases fwd <;> simp [r, s, h1, h2, validClkPair14]
      · have hp' : (r'.val + 1) % 2 = 0 := by omega
        rw [if_neg hp] at h1; rw [if_pos hp'] at h2
        cases fwd <;> simp [r, s, h1, h2, validClkPair14]

set_option maxHeartbeats 400000 in
/-- **Single-Step Evaluation of `evalFixed14Step`** across ALL 3 stages (Initialization, Circuit,
    Symmetrized Un-initialization), both forward (`r'.castSucc → r'.succ`) and backward
    (`r'.succ → r'.castSucc`)! -/
lemma evalFixed14Step_step {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (fwd : Bool) (x : Fin n → Bool)
    (hr_x : (if fwd then r'.castSucc else r'.succ).val ≤ n → x = fun _ => false) :
    let r : Fin (totalSteps14 n L_circ + 1) := if fwd then r'.castSucc else r'.succ
    let s : Fin (totalSteps14 n L_circ + 1) := if fwd then r'.succ else r'.castSucc
    evalFixed14Step V r s x =
    ((effKrawtchoukScale14 V.circ *
        Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) : ℝ) : ℂ) •
      ∑ y : Fin n → Bool,
        (if fwd then stepGateMat14 V r' else (stepGateMat14 V r')ᴴ) y x •
        (fockBasisVec (enc14State V.circ s y)).ofLp := by
  intro r s
  have hclk_comm : clkEta14 V.circ s * clkEta14 V.circ r =
      clkEta14 V.circ r'.succ * clkEta14 V.circ r'.castSucc := by
    cases fwd <;> simp [r, s, mul_comm]
  have hprod := clkEta14_step_prod V.circ r'
  have hvalid_clk := clkModeOf14_adj_validClkPair14 V r' fwd x
  dsimp only at hvalid_clk
  -- Helper: sum of 6 clock pairs of a conditional term where (c1, c2) is matched
  have hsum6 : ∀ {v : (Fin (modes14 n L_circ) → Bool) → ℂ} (c1 c2 : Fin 14),
      validClkPair14 c1 c2 →
      ((if c2 = 4 ∧ c1 = 5 then v else 0) + (if c2 = 5 ∧ c1 = 4 then v else 0)) +
      (((if c2 = 12 ∧ c1 = 5 then v else 0) + (if c2 = 4 ∧ c1 = 13 then v else 0)) +
       ((if c2 = 5 ∧ c1 = 12 then v else 0) + (if c2 = 13 ∧ c1 = 4 then v else 0))) = v := by
    intro v c1 c2 hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  by_cases hst1 : r'.val < n
  · -- ===== STAGE 1: Initialization (r' < n) =====
    let j0 : Fin n := ⟨r'.val, hst1⟩
    have hr_le : r.val ≤ n := by cases fwd <;> simp [r] <;> omega
    have hx0 : x = fun _ => false := hr_x hr_le
    have hreg_c : regMode14 V.circ r'.castSucc x j0 = resMode14 j0 := by
      unfold regMode14; rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
    have hgen0_j0 : V.circ.genOf 0 j0 = 0 := Fin.ext (V.circ.hgen0 j0)
    have hreg_s : regMode14 V.circ r'.succ x j0 = qMode14 j0 0 false := by
      unfold regMode14; by_cases hlt : r'.succ.val < n
      · rw [if_pos hlt, if_pos (by simp [j0])]
      · rw [if_neg hlt, dif_pos (by simp; omega)]
        have hz : (⟨r'.succ.val - n, by simp; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
        rw [hz, hgen0_j0, hx0]
    have hj_ne : regVar14 V.circ r j0 ≠ regVar14 V.circ s j0 := by
      have h1 : regVar14 V.circ r'.castSucc j0 ≠ regVar14 V.circ r'.succ j0 := by
        unfold regVar14; rw [if_pos (show r'.castSucc.val < n from hst1), if_neg (by simp [j0])]
        by_cases hlt : r'.succ.val < n
        · rw [if_pos hlt, if_pos (by simp [j0])]; exact hVar14_ne_qVar14 _ _ _
        · rw [if_neg hlt, dif_pos (by simp; omega)]; exact hVar14_ne_qVar14 _ _ _
      cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
      · exact h1.symm
      · exact h1
    have hother : ∀ l : Fin n, l ≠ j0 → regVar14 V.circ r l = regVar14 V.circ s l := by
      intro l hlj
      have h1 : regVar14 V.circ r'.castSucc l = regVar14 V.circ r'.succ l := by
        unfold regVar14; rw [if_pos (show r'.castSucc.val < n from hst1)]
        have hlt_iff : l.val < r'.castSucc.val ↔ l.val < r'.succ.val := by
          have hne : l.val ≠ r'.val := fun h => hlj (Fin.ext h)
          simp only [Fin.val_castSucc, Fin.val_succ]; omega
        by_cases hlt : r'.succ.val < n
        · rw [if_pos hlt]
          by_cases hl : l.val < r'.castSucc.val
          · rw [if_pos hl, if_pos (hlt_iff.mp hl)]
          · rw [if_neg hl, if_neg (mt hlt_iff.mpr hl)]
        · rw [if_neg hlt, dif_pos (by simp; omega)]
          have hz : (⟨r'.succ.val - n, by simp; omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
          have hne_val : l.val ≠ r'.val := fun h => hlj (Fin.ext h)
          have hl : l.val < r'.castSucc.val := by
            have := l.isLt; simp only [Fin.val_succ] at hlt; simp only [Fin.val_castSucc]; omega
          have hgen0_l : V.circ.genOf 0 l = 0 := Fin.ext (V.circ.hgen0 l)
          rw [if_pos hl, hz, hgen0_l]
      cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
      · exact h1.symm
      · exact h1
    have hch_rc : chan14 V.circ (regMode14 V.circ r'.castSucc x j0) = 10 := by rw [hreg_c, chan14_resMode14]
    have hch_rs : chan14 V.circ (regMode14 V.circ r'.succ x j0) = 0 := by
      rw [hreg_s, chan14_qMode14, ← hgen0_j0, V.circ.hgenBank_eq, V.circ.hbank0, V.hinit_A]; rfl
    have huniq_st1 : ∀ (a b : Fin 14), validDataPair14 a b →
        ∀ y_j : Bool, (s.val < n → y_j = x j0) →
          chan14 V.circ (regMode14 V.circ r x j0) = b →
          chan14 V.circ (regMode14 V.circ s (Function.update x j0 y_j) j0) = a → y_j = x j0 := by
      intro a b hdata y_j hlt hb ha
      cases fwd
      · exact hlt (by simp [s, hst1])
      · simp only [r, s, ↓reduceIte] at hb ha
        rw [hch_rc] at hb
        have hxj : x j0 = false := congrFun hx0 j0
        cases y_j
        · exact hxj.symm
        · exfalso
          by_cases hsn : r'.succ.val < n
          · have hlt' := hlt hsn; rw [hxj] at hlt'; cases hlt'
          · unfold regMode14 at ha; rw [if_neg hsn, dif_pos (by simp; omega), Function.update_self] at ha
            have hz : V.circ.genOf ⟨r'.succ.val - n, by simp; omega⟩ j0 = V.circ.genOf 0 j0 := by
              congr 1; apply Fin.ext; simp; omega
            rw [hz, chan14_qMode14, V.circ.hgenBank_eq, V.circ.hbank0, V.hinit_A] at ha
            exact hdata.2.2.2.2.1 ⟨ha.symm, hb.symm⟩
    have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 =
        effKrawtchoukScale14 V.circ *
          Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
      rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_pos hst1] at hprod; exact hprod
    -- Collapse RHS sum over y to x (stepGateMat14 = 1 on Stage 1!)
    have hrhs_eq : ∑ y : Fin n → Bool,
        (if fwd then stepGateMat14 V r' else (stepGateMat14 V r')ᴴ) y x •
        (fockBasisVec (enc14State V.circ s y)).ofLp = (fockBasisVec (enc14State V.circ s x)).ofLp := by
      rw [Finset.sum_eq_single x]
      · cases fwd <;> simp [stepGateMat14, hst1]
      · intro y _ hyx; cases fwd <;> simp [stepGateMat14, hst1, hyx, hyx.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hrhs_eq]
    have h2u : ∀ c1 c2 a b, validDataPair14 a b →
        twoBodyStepTerm14 V c1 c2 a b r s x =
        if chan14 V.circ (clkModeOf14 r x) = c2 ∧ chan14 V.circ (clkModeOf14 s x) = c1 ∧
           chan14 V.circ (regMode14 V.circ r x j0) = b ∧ chan14 V.circ (regMode14 V.circ s x j0) = a then
          ((effKrawtchoukScale14 V.circ *
            Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) : ℝ) : ℂ) •
            (fockBasisVec (enc14State V.circ s x)).ofLp
        else 0 := fun c1 c2 a b hd => by
      rw [twoBodyStepTerm14_of_one_changed_uniq V c1 c2 a b r s x j0 hj_ne hother (huniq_st1 a b hd), hamp]
    unfold evalFixed14Step
    simp only [threeBodyStepTerm14_eq_zero_of_one_changed V _ _ _ _ _ _ r s x j0 hother]
    simp only [
      h2u _ _ 0 10 (by decide), h2u _ _ 10 0 (by decide), h2u _ _ 1 11 (by decide), h2u _ _ 11 1 (by decide),
      h2u _ _ 0 0 (by decide), h2u _ _ 1 1 (by decide), h2u _ _ 0 1 (by decide), h2u _ _ 1 0 (by decide),
      h2u _ _ 2 2 (by decide), h2u _ _ 3 3 (by decide),
      h2u _ _ 2 0 (by decide), h2u _ _ 3 1 (by decide), h2u _ _ 0 2 (by decide), h2u _ _ 1 3 (by decide),
      h2u _ _ 6 0 (by decide), h2u _ _ 7 1 (by decide), h2u _ _ 0 6 (by decide), h2u _ _ 1 7 (by decide),
      h2u _ _ 8 2 (by decide), h2u _ _ 9 3 (by decide), h2u _ _ 2 8 (by decide), h2u _ _ 3 9 (by decide)]
    cases fwd
    · simp only [r, s, Bool.false_eq_true, ↓reduceIte, hch_rc, hch_rs] at hvalid_clk ⊢
      simp only [show (0 : Fin 14) = 10 ↔ False by decide, show (10 : Fin 14) = 0 ↔ False by decide,
        show (0 : Fin 14) = 11 ↔ False by decide, show (10 : Fin 14) = 1 ↔ False by decide,
        show (0 : Fin 14) = 1 ↔ False by decide, show (0 : Fin 14) = 2 ↔ False by decide,
        show (0 : Fin 14) = 3 ↔ False by decide, show (0 : Fin 14) = 6 ↔ False by decide,
        show (0 : Fin 14) = 7 ↔ False by decide, show (0 : Fin 14) = 8 ↔ False by decide,
        show (0 : Fin 14) = 9 ↔ False by decide,
        show (10 : Fin 14) = 2 ↔ False by decide, show (10 : Fin 14) = 3 ↔ False by decide,
        show (10 : Fin 14) = 6 ↔ False by decide, show (10 : Fin 14) = 7 ↔ False by decide,
        show (10 : Fin 14) = 8 ↔ False by decide, show (10 : Fin 14) = 9 ↔ False by decide,
        and_false, false_and, ↓reduceIte, and_true, add_zero, zero_add, sub_zero, smul_zero]
      exact hsum6 _ _ hvalid_clk
    · simp only [r, s, ↓reduceIte, hch_rc, hch_rs] at hvalid_clk ⊢
      simp only [show (10 : Fin 14) = 0 ↔ False by decide, show (0 : Fin 14) = 10 ↔ False by decide,
        show (10 : Fin 14) = 11 ↔ False by decide, show (0 : Fin 14) = 1 ↔ False by decide,
        show (10 : Fin 14) = 1 ↔ False by decide, show (10 : Fin 14) = 2 ↔ False by decide,
        show (10 : Fin 14) = 3 ↔ False by decide, show (10 : Fin 14) = 6 ↔ False by decide,
        show (10 : Fin 14) = 7 ↔ False by decide, show (10 : Fin 14) = 8 ↔ False by decide,
        show (10 : Fin 14) = 9 ↔ False by decide,
        show (0 : Fin 14) = 2 ↔ False by decide, show (0 : Fin 14) = 3 ↔ False by decide,
        show (0 : Fin 14) = 6 ↔ False by decide, show (0 : Fin 14) = 7 ↔ False by decide,
        show (0 : Fin 14) = 8 ↔ False by decide, show (0 : Fin 14) = 9 ↔ False by decide,
        and_false, false_and, ↓reduceIte, and_true, add_zero, zero_add, sub_zero, smul_zero]
      exact hsum6 _ _ hvalid_clk
  · by_cases hst2 : r'.val < n + L_circ
    · -- ===== STAGE 2: Banked Circuit Evolution (n ≤ r' < n + L_circ) =====
      let t' : Fin L_circ := ⟨r'.val - n, by omega⟩
      have hr_lo : n ≤ r.val := by cases fwd <;> simp [r] <;> omega
      have hr_hi : r.val ≤ n + L_circ := by cases fwd <;> simp [r] <;> omega
      have hs_lo : n ≤ s.val := by cases fwd <;> simp [s] <;> omega
      have hs_hi : s.val ≤ n + L_circ := by cases fwd <;> simp [s] <;> omega
      have hr_mid : 0 < r.val ∧ r.val < totalSteps14 n L_circ := by
        unfold totalSteps14; have := V.hn_pos; omega
      have hs_mid : 0 < s.val ∧ s.val < totalSteps14 n L_circ := by
        unfold totalSteps14; have := V.hn_pos; omega
      have hch_clk_r : chan14 V.circ (mainClkMode14 r) = if r.val % 2 = 0 then 4 else 5 := by
        rw [chan14_mainClkMode14, if_neg (by omega), if_neg (by omega)]
      have hch_clk_s : chan14 V.circ (mainClkMode14 s) = if r.val % 2 = 0 then 5 else 4 := by
        rw [chan14_mainClkMode14, if_neg (by omega), if_neg (by omega)]
        have hpar : s.val % 2 = 0 ↔ ¬ r.val % 2 = 0 := by cases fwd <;> simp [r, s] <;> omega
        by_cases hp : r.val % 2 = 0 <;> simp [hp, hpar]
      have hrt : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = if fwd then t'.castSucc else t'.succ := by
        cases fwd <;> apply Fin.ext <;> simp [r, t'] <;> omega
      have hst : (⟨s.val - n, by omega⟩ : Fin (L_circ + 1)) = if fwd then t'.succ else t'.castSucc := by
        cases fwd <;> apply Fin.ext <;> simp [s, t'] <;> omega
      have hvar_diff : ∀ l : Fin n, regVar14 V.circ r l ≠ regVar14 V.circ s l ↔ (V.circ.steps t').actsOn l = true := by
        intro l
        have hrr : regVar14 V.circ r l = qVar14 l (V.circ.genOf (if fwd then t'.castSucc else t'.succ) l) := by
          unfold regVar14; rw [if_neg (by omega), dif_pos hr_hi, hrt]
        have hss : regVar14 V.circ s l = qVar14 l (V.circ.genOf (if fwd then t'.succ else t'.castSucc) l) := by
          unfold regVar14; rw [if_neg (by omega), dif_pos hs_hi, hst]
        rw [hrr, hss]
        have hiff : qVar14 l (V.circ.genOf (if fwd then t'.castSucc else t'.succ) l) ≠
            qVar14 l (V.circ.genOf (if fwd then t'.succ else t'.castSucc) l) ↔
            V.circ.genOf t'.castSucc l ≠ V.circ.genOf t'.succ l := by
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · constructor
            · intro hne heq; exact hne (by rw [heq])
            · intro hne heq; exact hne ((Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) heq)).2).symm
          · constructor
            · intro hne heq; exact hne (by rw [heq])
            · intro hne heq; exact hne (Prod.ext_iff.mp (@qVar14_inj n L_circ (_, _) (_, _) heq)).2
        rw [hiff, genOf_step_ne_iff]
      have hstep_mat_eq : stepGateMat14 V r' = stepGateMat V.circ t' := by
        unfold stepGateMat14; rw [dif_neg hst1, dif_pos hst2]
      rw [hstep_mat_eq]
      have hval := V.circ.hvalid t'
      have hbk := V.circ.hbank_step t'
      -- Notice: bankOrb14 NEVER equals 10 or 11, and chan14 (mainClkMode14 r/s) ∈ {4, 5}, never 12 or 13!
      have hne10 : ∀ bk rl, bankOrb14 bk rl ≠ 10 := fun bk rl => (bankOrb14_not_clk bk rl).2.2.1
      have hne11 : ∀ bk rl, bankOrb14 bk rl ≠ 11 := fun bk rl => (bankOrb14_not_clk bk rl).2.2.2.1
      -- Case on V.circ.steps t' (H, T, Xfer, CZ)
      cases hg : V.circ.steps t' with
      | H j =>
        have hj_ne : regVar14 V.circ r j ≠ regVar14 V.circ s j := (hvar_diff j).mpr (by simp [hg, BankedGate.actsOn])
        have hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l := by
          intro l hlj; by_contra hne; have := (hvar_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
        have hbrj : V.circ.bankOf ⟨r.val - n, by omega⟩ j = .A := by
          rw [hrt]; rw [hg] at hval; simp only [BankedGate.validAt] at hval
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · rw [hbk j, hg]; simp [BankedGate.nextBank]
          · exact hval
        have hbsj : V.circ.bankOf ⟨s.val - n, by omega⟩ j = .A := by
          rw [hst]; rw [hg] at hval; simp only [BankedGate.validAt] at hval
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hval
          · rw [hbk j, hg]; simp [BankedGate.nextBank]
        have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 =
            effKrawtchoukScale14 V.circ *
              Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
          rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_neg hst1, dif_pos hst2] at hprod
          have ht' : (⟨r'.val - n, by omega⟩ : Fin L_circ) = t' := rfl
          rw [ht', hg] at hprod; simpa [stepAlpha] using hprod
        unfold evalFixed14Step
        simp only [threeBodyStepTerm14_eq_zero_of_one_changed V _ _ _ _ _ _ r s x j hother,
          twoBodyStepTerm14_of_one_changed_stage2 V _ _ _ _ r s x j hr_lo hr_hi hs_lo hs_hi hj_ne hother,
          hch_clk_r, hch_clk_s, hbrj, hbsj, hamp]
        let fY : Bool → (Fin n → Bool) := fun b => Function.update x j b
        have hfY_inj : Set.InjOn fY (Finset.univ : Finset Bool) := fun b1 _ b2 _ h => by
          have := congrFun h j; simpa [fY] using this
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fY))]
        · rw [Finset.sum_image hfY_inj, Fintype.sum_bool, add_comm]; dsimp only [fY]
          have hH_mat : ∀ (b : Bool),
              (if fwd then stepGateMat V.circ t' else (stepGateMat V.circ t')ᴴ) (Function.update x j b) x =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x j = true ∧ b = true then (-1 : ℂ) else 1) := by
            intro b; cases fwd <;> simp only [stepGateMat, hg, bankedGateMat, Matrix.conjTranspose_apply,
              Matrix.of_apply, ↓reduceIte, Bool.false_eq_true]
            · rw [if_pos (fun q hq => (Function.update_of_ne hq b x).symm)]
              simp only [Function.update_self, star_mul', Complex.star_def, Complex.conj_ofReal]
              cases x j <;> cases b <;> simp
            · rw [if_pos (fun q hq => Function.update_of_ne hq b x)]; simp only [Function.update_self]
          rw [hH_mat false, hH_mat true]
          by_cases hpar : r.val % 2 = 0 <;> cases hx : x j <;>
            simp [hpar, bankOrb14, bankOrb, smul_add, smul_smul, mul_comm, add_comm, sub_eq_add_neg]
        · intro y _ hy
          have hne : ¬ ∀ q, q ≠ j → y q = x q := by
            intro hall; apply hy; rw [Finset.mem_image]
            refine ⟨y j, Finset.mem_univ _, funext fun q => ?_⟩
            by_cases hqj : q = j; subst hqj; simp [fY]; simp [fY, hqj, hall q hqj]
          have hne' : ¬ ∀ q, q ≠ j → x q = y q := fun h => hne fun q hq => (h q hq).symm
          cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hne, hne']
      | T j =>
        have hj_ne : regVar14 V.circ r j ≠ regVar14 V.circ s j := (hvar_diff j).mpr (by simp [hg, BankedGate.actsOn])
        have hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l := by
          intro l hlj; by_contra hne; have := (hvar_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
        have hbrj : V.circ.bankOf ⟨r.val - n, by omega⟩ j = .B := by
          rw [hrt]; rw [hg] at hval; simp only [BankedGate.validAt] at hval
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · rw [hbk j, hg]; simp [BankedGate.nextBank]
          · exact hval
        have hbsj : V.circ.bankOf ⟨s.val - n, by omega⟩ j = .B := by
          rw [hst]; rw [hg] at hval; simp only [BankedGate.validAt] at hval
          cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hval
          · rw [hbk j, hg]; simp [BankedGate.nextBank]
        have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 =
            effKrawtchoukScale14 V.circ *
              Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
          rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_neg hst1, dif_pos hst2] at hprod
          have ht' : (⟨r'.val - n, by omega⟩ : Fin L_circ) = t' := rfl
          rw [ht', hg] at hprod; simpa [stepAlpha] using hprod
        unfold evalFixed14Step
        simp only [threeBodyStepTerm14_eq_zero_of_one_changed V _ _ _ _ _ _ r s x j hother,
          twoBodyStepTerm14_of_one_changed_stage2 V _ _ _ _ r s x j hr_lo hr_hi hs_lo hs_hi hj_ne hother,
          hch_clk_r, hch_clk_s, hbrj, hbsj, hamp]
        rw [Finset.sum_eq_single x]
        · have hstar1 : star (Complex.exp (I * (Real.pi / 4 : ℂ))) = Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            congr 1; simp [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
          have hstar2 : star (Complex.exp (-(I * (Real.pi / 4 : ℂ)))) = Complex.exp (I * (Real.pi / 4 : ℂ)) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            congr 1; simp [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
          have hpar_eq : r'.val % 2 = t'.val % 2 := by
            have hev := V.hn_even; dsimp only [t']; omega
          have hT_diag : (if fwd then stepGateMat V.circ t' else (stepGateMat V.circ t')ᴴ) x x =
              if x j = false then 1
              else if r.val % 2 = 0 then Complex.exp (I * (Real.pi / 4 : ℂ))
              else Complex.exp (-(I * (Real.pi / 4 : ℂ))) := by
            cases fwd <;> simp only [r, stepGateMat, hg, bankedGateMat, Matrix.diagonal_conjTranspose,
              Matrix.diagonal_apply_eq, Pi.star_apply, ↓reduceIte, Bool.false_eq_true]
            · cases hx : x j
              · simp
              · by_cases hev : t'.val % 2 = 0
                · have hodd : (r'.val + 1) % 2 ≠ 0 := by omega
                  have hb : (t'.val % 2 == 0) = true := by simp [hev]
                  simp [hb, hodd, hstar1]
                · have hev' : (r'.val + 1) % 2 = 0 := by omega
                  have hb : (t'.val % 2 == 0) = false := by simp [hev]
                  simp [hb, hev', hstar2]
            · cases hx : x j
              · simp
              · by_cases hev : t'.val % 2 = 0
                · have hev' : r'.val % 2 = 0 := by omega
                  have hb : (t'.val % 2 == 0) = true := by simp [hev]
                  simp [hb, hev']
                · have hodd : r'.val % 2 ≠ 0 := by omega
                  have hb : (t'.val % 2 == 0) = false := by simp [hev]
                  simp [hb, hodd]
          rw [hT_diag]
          have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
          by_cases hpar : r.val % 2 = 0 <;> cases hx : x j <;>
            (try rw [hx] at hupd; simp [hpar, bankOrb14, bankOrb, hupd, smul_smul, mul_comm])
        · intro y _ hyx; cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      | Xfer j src dst =>
        have hj_ne : regVar14 V.circ r j ≠ regVar14 V.circ s j := (hvar_diff j).mpr (by simp [hg, BankedGate.actsOn])
        have hother : ∀ l : Fin n, l ≠ j → regVar14 V.circ r l = regVar14 V.circ s l := by
          intro l hlj; by_contra hne; have := (hvar_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj] at this
        rw [hg] at hval; simp only [BankedGate.validAt] at hval
        have hbrs : (V.circ.bankOf ⟨r.val - n, by omega⟩ j = src ∧ V.circ.bankOf ⟨s.val - n, by omega⟩ j = dst) ∨
                    (V.circ.bankOf ⟨r.val - n, by omega⟩ j = dst ∧ V.circ.bankOf ⟨s.val - n, by omega⟩ j = src) := by
          rw [hrt, hst]; cases fwd <;> simp only [↓reduceIte, Bool.false_eq_true]
          · right; exact ⟨by rw [hbk j, hg]; simp [BankedGate.nextBank], hval.1⟩
          · left; exact ⟨hval.1, by rw [hbk j, hg]; simp [BankedGate.nextBank]⟩
        have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 =
            effKrawtchoukScale14 V.circ *
              Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
          rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_neg hst1, dif_pos hst2] at hprod
          have ht' : (⟨r'.val - n, by omega⟩ : Fin L_circ) = t' := rfl
          rw [ht', hg] at hprod; simpa [stepAlpha] using hprod
        unfold evalFixed14Step
        simp only [threeBodyStepTerm14_eq_zero_of_one_changed V _ _ _ _ _ _ r s x j hother,
          twoBodyStepTerm14_of_one_changed_stage2 V _ _ _ _ r s x j hr_lo hr_hi hs_lo hs_hi hj_ne hother,
          hch_clk_r, hch_clk_s, hamp]
        rw [Finset.sum_eq_single x]
        · have h1 : (if fwd then stepGateMat V.circ t' else (stepGateMat V.circ t')ᴴ) x x = 1 := by
            cases fwd <;> simp [stepGateMat, hg, bankedGateMat]
          rw [h1, one_smul]
          have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
          rcases hval.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hbrs with ⟨hbrj, hbsj⟩ | ⟨hbrj, hbsj⟩ <;> rw [hbrj, hbsj] <;>
            by_cases hpar : r.val % 2 = 0 <;> cases hx : x j <;>
            (try rw [hx] at hupd; simp [hpar, bankOrb14, bankOrb, hupd])
        · intro y _ hyx; cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      | CZ j k hjk =>
        have hj_ne : regVar14 V.circ r j ≠ regVar14 V.circ s j := (hvar_diff j).mpr (by simp [hg, BankedGate.actsOn])
        have hk_ne : regVar14 V.circ r k ≠ regVar14 V.circ s k := (hvar_diff k).mpr (by simp [hg, BankedGate.actsOn])
        have hother : ∀ l : Fin n, l ≠ j → l ≠ k → regVar14 V.circ r l = regVar14 V.circ s l := by
          intro l hlj hlk; by_contra hne; have := (hvar_diff l).mp hne; simp [hg, BankedGate.actsOn, hlj, hlk] at this
        have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 4 =
            effKrawtchoukScale14 V.circ *
              Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
          rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_neg hst1, dif_pos hst2] at hprod
          have ht' : (⟨r'.val - n, by omega⟩ : Fin L_circ) = t' := rfl
          rw [ht', hg] at hprod; simpa [stepAlpha] using hprod
        have hpar_eq : r'.val % 2 = t'.val % 2 := by have hev := V.hn_even; dsimp only [t']; omega
        rw [hg] at hval; simp only [BankedGate.validAt] at hval
        have hbanks :
            (r.val % 2 = 0 → V.circ.bankOf ⟨r.val - n, by omega⟩ j = .A ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ k = .B ∧
              V.circ.bankOf ⟨s.val - n, by omega⟩ j = .C ∧ V.circ.bankOf ⟨s.val - n, by omega⟩ k = .D) ∧
            (r.val % 2 ≠ 0 → V.circ.bankOf ⟨r.val - n, by omega⟩ j = .C ∧ V.circ.bankOf ⟨r.val - n, by omega⟩ k = .D ∧
              V.circ.bankOf ⟨s.val - n, by omega⟩ j = .A ∧ V.circ.bankOf ⟨s.val - n, by omega⟩ k = .B) := by
          rw [hrt, hst]; cases fwd <;> simp only [r, ↓reduceIte, Bool.false_eq_true]
          · constructor
            · intro hev
              have hodd : (t'.val % 2 == 0) = false := by simp only [Fin.val_succ] at hev; simp only [beq_eq_false_iff_ne]; omega
              rw [hodd] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
              refine ⟨?_, ?_, hval.1, hval.2⟩
              · rw [hbk j, hg]; simp [BankedGate.nextBank, hodd]
              · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hodd]
            · intro hodd
              have hev : (t'.val % 2 == 0) = true := by simp only [Fin.val_succ] at hodd; simp only [beq_iff_eq]; omega
              rw [hev] at hval; simp only [↓reduceIte] at hval
              refine ⟨?_, ?_, hval.1, hval.2⟩
              · rw [hbk j, hg]; simp [BankedGate.nextBank, hev]
              · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hev]
          · constructor
            · intro hev
              have hev' : (t'.val % 2 == 0) = true := by simp only [Fin.val_castSucc] at hev; simp only [beq_iff_eq]; omega
              rw [hev'] at hval; simp only [↓reduceIte] at hval
              refine ⟨hval.1, hval.2, ?_, ?_⟩
              · rw [hbk j, hg]; simp [BankedGate.nextBank, hev']
              · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hev']
            · intro hodd
              have hodd' : (t'.val % 2 == 0) = false := by simp only [Fin.val_castSucc] at hodd; simp only [beq_eq_false_iff_ne]; omega
              rw [hodd'] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
              refine ⟨hval.1, hval.2, ?_, ?_⟩
              · rw [hbk j, hg]; simp [BankedGate.nextBank, hodd']
              · rw [hbk k, hg]; simp [BankedGate.nextBank, hjk.symm, hodd']
        unfold evalFixed14Step
        simp only [twoBodyStepTerm14_eq_zero_of_two_changed V _ _ _ _ r s x j k hjk hj_ne hk_ne]
        rw [Finset.sum_eq_single x]
        · have hCZ_diag : (if fwd then stepGateMat V.circ t' else (stepGateMat V.circ t')ᴴ) x x =
              if x j = true ∧ x k = true then (-1 : ℂ) else 1 := by
            cases fwd <;> simp only [stepGateMat, hg, bankedGateMat, Matrix.diagonal_conjTranspose,
              Matrix.diagonal_apply_eq, Pi.star_apply, ↓reduceIte, Bool.false_eq_true]
            · split_ifs <;> simp
          rw [hCZ_diag]
          by_cases hpar : r.val % 2 = 0
          · obtain ⟨hbrj, hbrk, hbsj, hbsk⟩ := hbanks.1 hpar
            have hne0 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 0 := by rw [hbrk]; cases x k <;> decide
            have hne1 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 1 := by rw [hbrk]; cases x k <;> decide
            have hne6 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 6 := by rw [hbrk]; cases x k <;> decide
            have hne7 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 7 := by rw [hbrk]; cases x k <;> decide
            simp only [
              threeBodyStepTerm14_of_two_changed V 5 4 6 0 8 2 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne0,
              threeBodyStepTerm14_of_two_changed V 5 4 6 0 9 3 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne0,
              threeBodyStepTerm14_of_two_changed V 5 4 7 1 8 2 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne1,
              threeBodyStepTerm14_of_two_changed V 5 4 7 1 9 3 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne1,
              threeBodyStepTerm14_of_two_changed V 4 5 0 6 2 8 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne6,
              threeBodyStepTerm14_of_two_changed V 4 5 0 6 3 9 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne6,
              threeBodyStepTerm14_of_two_changed V 4 5 1 7 2 8 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne7,
              threeBodyStepTerm14_of_two_changed V 4 5 1 7 3 9 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne7,
              hch_clk_r, hch_clk_s, hpar, hbrj, hbrk, hbsj, hbsk, hamp]
            cases x j <;> cases x k <;> simp [bankOrb14, bankOrb, smul_neg]
          · obtain ⟨hbrj, hbrk, hbsj, hbsk⟩ := hbanks.2 hpar
            have hne0 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 0 := by rw [hbrk]; cases x k <;> decide
            have hne1 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 1 := by rw [hbrk]; cases x k <;> decide
            have hne6 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 6 := by rw [hbrk]; cases x k <;> decide
            have hne7 : bankOrb14 (V.circ.bankOf ⟨r.val - n, by omega⟩ k) (x k) ≠ 7 := by rw [hbrk]; cases x k <;> decide
            simp only [
              threeBodyStepTerm14_of_two_changed V 5 4 6 0 8 2 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne0,
              threeBodyStepTerm14_of_two_changed V 5 4 6 0 9 3 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne0,
              threeBodyStepTerm14_of_two_changed V 5 4 7 1 8 2 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne1,
              threeBodyStepTerm14_of_two_changed V 5 4 7 1 9 3 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne1,
              threeBodyStepTerm14_of_two_changed V 4 5 0 6 2 8 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne6,
              threeBodyStepTerm14_of_two_changed V 4 5 0 6 3 9 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne6,
              threeBodyStepTerm14_of_two_changed V 4 5 1 7 2 8 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne7,
              threeBodyStepTerm14_of_two_changed V 4 5 1 7 3 9 r s x j k hjk hr_lo hr_hi hs_lo hs_hi hj_ne hk_ne hother hne7,
              hch_clk_r, hch_clk_s, hpar, hbrj, hbrk, hbsj, hbsk, hamp]
            cases x j <;> cases x k <;> simp [bankOrb14, bankOrb, smul_neg]
        · intro y _ hyx; cases fwd <;> simp [stepGateMat, hg, bankedGateMat, hyx, hyx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
    · -- ===== STAGE 3: Symmetrized Un-initialization (n + L_circ ≤ r' < M) =====
      let k0 : Fin n := ⟨r'.val - (n + L_circ), by have := r'.isLt; unfold totalSteps14 at this; omega⟩
      have hreg_c : ∀ z : Fin n → Bool,
          regMode14 V.circ r'.castSucc z k0 = qMode14 k0 (V.circ.genOf (Fin.last L_circ) k0) (z k0) := fun z => by
        unfold regMode14; rw [if_neg (by simp; omega)]
        by_cases hle : r'.castSucc.val ≤ n + L_circ
        · rw [dif_pos hle]
          have hl : (⟨r'.castSucc.val - n, by simp at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
            Fin.ext (by simp at hle ⊢; omega)
          rw [hl]
        · rw [dif_neg hle, if_neg (by simp only [Fin.val_castSucc, k0]; omega)]
      have hreg_s : ∀ z : Fin n → Bool,
          regMode14 V.circ r'.succ z k0 = if z k0 then mirMode14 k0 else resMode14 k0 := fun z => by
        unfold regMode14; rw [if_neg (by simp; omega), dif_neg (by simp; omega),
          if_pos (by simp only [Fin.val_succ, k0]; omega)]
      have hk_ne : regVar14 V.circ r k0 ≠ regVar14 V.circ s k0 := by
        have h1 : regVar14 V.circ r'.castSucc k0 ≠ regVar14 V.circ r'.succ k0 := by
          have hrc_ge : ¬ r'.castSucc.val < n := by simp only [Fin.val_castSucc]; omega
          have hrs_ge : ¬ r'.succ.val < n := by simp only [Fin.val_succ]; omega
          have hrs_gt : ¬ r'.succ.val ≤ n + L_circ := by simp only [Fin.val_succ]; omega
          have hk_lt_s : k0.val < r'.succ.val - (n + L_circ) := by simp only [Fin.val_succ, k0]; omega
          unfold regVar14; rw [if_neg hrc_ge, if_neg hrs_ge, dif_neg hrs_gt, if_pos hk_lt_s]
          by_cases hle : r'.castSucc.val ≤ n + L_circ
          · rw [dif_pos hle]; exact (hVar14_ne_qVar14 _ _ _).symm
          · rw [dif_neg hle, if_neg (by simp only [Fin.val_castSucc, k0]; omega)]; exact (hVar14_ne_qVar14 _ _ _).symm
        cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
        · exact h1.symm
        · exact h1
      have hother : ∀ l : Fin n, l ≠ k0 → regVar14 V.circ r l = regVar14 V.circ s l := by
        intro l hlk
        have h1 : regVar14 V.circ r'.castSucc l = regVar14 V.circ r'.succ l := by
          have hne_val : l.val ≠ r'.val - (n + L_circ) := fun h => hlk (Fin.ext h)
          have hrc_ge : ¬ r'.castSucc.val < n := by simp only [Fin.val_castSucc]; omega
          have hrs_ge : ¬ r'.succ.val < n := by simp only [Fin.val_succ]; omega
          have hrs_gt : ¬ r'.succ.val ≤ n + L_circ := by simp only [Fin.val_succ]; omega
          unfold regVar14; rw [if_neg hrc_ge, if_neg hrs_ge, dif_neg hrs_gt]
          by_cases hle : r'.castSucc.val ≤ n + L_circ
          · rw [dif_pos hle]
            have hl : (⟨r'.castSucc.val - n, by simp at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
              Fin.ext (by simp at hle ⊢; omega)
            have hnot : ¬ l.val < r'.succ.val - (n + L_circ) := by simp only [Fin.val_castSucc] at hle; simp only [Fin.val_succ]; omega
            rw [hl, if_neg hnot]
          · rw [dif_neg hle]
            have hiff : l.val < r'.castSucc.val - (n + L_circ) ↔ l.val < r'.succ.val - (n + L_circ) := by
              simp only [Fin.val_castSucc, Fin.val_succ]; omega
            by_cases hlt : l.val < r'.castSucc.val - (n + L_circ)
            · rw [if_pos hlt, if_pos (hiff.mp hlt)]
            · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
        cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true]
        · exact h1.symm
        · exact h1
      have hch_rc : ∀ z, chan14 V.circ (regMode14 V.circ r'.castSucc z k0) = if z k0 then 1 else 0 := fun z => by
        rw [hreg_c, chan14_qMode14, V.circ.hgenBank_eq, V.hfin_A]; cases z k0 <;> simp [bankOrb14, bankOrb]
      have hch_rs : ∀ z, chan14 V.circ (regMode14 V.circ r'.succ z k0) = if z k0 then 11 else 10 := fun z => by
        rw [hreg_s]; cases z k0 <;> simp [chan14_resMode14, chan14_mirMode14]
      have huniq_st3 : ∀ (a b : Fin 14), validDataPair14 a b →
          ∀ y_j : Bool, (s.val < n → y_j = x k0) →
            chan14 V.circ (regMode14 V.circ r x k0) = b →
            chan14 V.circ (regMode14 V.circ s (Function.update x k0 y_j) k0) = a → y_j = x k0 := by
        intro a b hdata y_j _ hb ha
        cases fwd <;> simp only [r, s, ↓reduceIte, Bool.false_eq_true, hch_rc, hch_rs, Function.update_self] at hb ha
        · cases hx : x k0 <;> cases y_j <;> simp [hx] at hb ha ⊢
          · exact absurd ⟨ha.symm, hb.symm⟩ hdata.2.2.2.2.1
          · exact absurd ⟨ha.symm, hb.symm⟩ hdata.2.2.2.2.2.1
        · cases hx : x k0 <;> cases y_j <;> simp [hx] at hb ha ⊢
          · exact absurd ⟨ha.symm, hb.symm⟩ hdata.2.2.2.2.2.2.2
          · exact absurd ⟨ha.symm, hb.symm⟩ hdata.2.2.2.2.2.2.1
      have hamp : clkEta14 V.circ s * clkEta14 V.circ r * (qubitEta14 n L_circ) ^ 2 =
          effKrawtchoukScale14 V.circ *
            Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) := by
        rw [hclk_comm]; unfold stepAlpha14 at hprod; rw [dif_neg hst1, dif_neg hst2] at hprod; exact hprod
      have hrhs_eq : ∑ y : Fin n → Bool,
          (if fwd then stepGateMat14 V r' else (stepGateMat14 V r')ᴴ) y x •
          (fockBasisVec (enc14State V.circ s y)).ofLp = (fockBasisVec (enc14State V.circ s x)).ofLp := by
        rw [Finset.sum_eq_single x]
        · cases fwd <;> simp [stepGateMat14, hst1, hst2]
        · intro y _ hyx; cases fwd <;> simp [stepGateMat14, hst1, hst2, hyx, hyx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hrhs_eq]
      have h2u : ∀ c1 c2 a b, validDataPair14 a b →
          twoBodyStepTerm14 V c1 c2 a b r s x =
          if chan14 V.circ (clkModeOf14 r x) = c2 ∧ chan14 V.circ (clkModeOf14 s x) = c1 ∧
             chan14 V.circ (regMode14 V.circ r x k0) = b ∧ chan14 V.circ (regMode14 V.circ s x k0) = a then
            ((effKrawtchoukScale14 V.circ *
              Real.sqrt (((r'.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r'.val : ℕ) : ℝ)) : ℝ) : ℂ) •
              (fockBasisVec (enc14State V.circ s x)).ofLp
          else 0 := fun c1 c2 a b hd => by
        rw [twoBodyStepTerm14_of_one_changed_uniq V c1 c2 a b r s x k0 hk_ne hother (huniq_st3 a b hd), hamp]
      unfold evalFixed14Step
      simp only [threeBodyStepTerm14_eq_zero_of_one_changed V _ _ _ _ _ _ r s x k0 hother]
      simp only [
        h2u _ _ 0 10 (by decide), h2u _ _ 10 0 (by decide), h2u _ _ 1 11 (by decide), h2u _ _ 11 1 (by decide),
        h2u _ _ 0 0 (by decide), h2u _ _ 1 1 (by decide), h2u _ _ 0 1 (by decide), h2u _ _ 1 0 (by decide),
        h2u _ _ 2 2 (by decide), h2u _ _ 3 3 (by decide),
        h2u _ _ 2 0 (by decide), h2u _ _ 3 1 (by decide), h2u _ _ 0 2 (by decide), h2u _ _ 1 3 (by decide),
        h2u _ _ 6 0 (by decide), h2u _ _ 7 1 (by decide), h2u _ _ 0 6 (by decide), h2u _ _ 1 7 (by decide),
        h2u _ _ 8 2 (by decide), h2u _ _ 9 3 (by decide), h2u _ _ 2 8 (by decide), h2u _ _ 3 9 (by decide)]
      cases fwd <;> cases hxk : x k0 <;>
        simp only [r, s, Bool.false_eq_true, ↓reduceIte, hch_rc, hch_rs, hxk] at hvalid_clk ⊢ <;>
        (simp only [
          show (0 : Fin 14) = 10 ↔ False by decide, show (10 : Fin 14) = 0 ↔ False by decide,
          show (0 : Fin 14) = 11 ↔ False by decide, show (11 : Fin 14) = 0 ↔ False by decide,
          show (1 : Fin 14) = 10 ↔ False by decide, show (10 : Fin 14) = 1 ↔ False by decide,
          show (1 : Fin 14) = 11 ↔ False by decide, show (11 : Fin 14) = 1 ↔ False by decide,
          show (0 : Fin 14) = 1 ↔ False by decide, show (1 : Fin 14) = 0 ↔ False by decide,
          show (10 : Fin 14) = 11 ↔ False by decide, show (11 : Fin 14) = 10 ↔ False by decide,
          show (0 : Fin 14) = 2 ↔ False by decide, show (0 : Fin 14) = 3 ↔ False by decide,
          show (0 : Fin 14) = 6 ↔ False by decide, show (0 : Fin 14) = 7 ↔ False by decide,
          show (0 : Fin 14) = 8 ↔ False by decide, show (0 : Fin 14) = 9 ↔ False by decide,
          show (1 : Fin 14) = 2 ↔ False by decide, show (1 : Fin 14) = 3 ↔ False by decide,
          show (1 : Fin 14) = 6 ↔ False by decide, show (1 : Fin 14) = 7 ↔ False by decide,
          show (1 : Fin 14) = 8 ↔ False by decide, show (1 : Fin 14) = 9 ↔ False by decide,
          show (10 : Fin 14) = 2 ↔ False by decide, show (10 : Fin 14) = 3 ↔ False by decide,
          show (10 : Fin 14) = 6 ↔ False by decide, show (10 : Fin 14) = 7 ↔ False by decide,
          show (10 : Fin 14) = 8 ↔ False by decide, show (10 : Fin 14) = 9 ↔ False by decide,
          show (11 : Fin 14) = 2 ↔ False by decide, show (11 : Fin 14) = 3 ↔ False by decide,
          show (11 : Fin 14) = 6 ↔ False by decide, show (11 : Fin 14) = 7 ↔ False by decide,
          show (11 : Fin 14) = 8 ↔ False by decide, show (11 : Fin 14) = 9 ↔ False by decide,
          and_false, false_and, ↓reduceIte, and_true, add_zero, zero_add, sub_zero, smul_zero];
         exact hsum6 _ _ hvalid_clk)

set_option maxHeartbeats 600000 in
/-- **Main 14-Mode Resonant Action Theorem (All 3 Stages)**:
    The resonant part `resPart ε (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ))`
    acts identically as the Krawtchouk-weighted 3-stage Feynman–Kitaev Hamiltonian
    (Initialization → Banked Circuit → Symmetrized Un-initialization) on every encoded basis state
    `|enc14State V.circ r x⟩` with `r.val ≤ n → x = 0^n`! -/
theorem resPart_fixedImpurity14_mulVec_enc14State {n L_circ : ℕ}
    (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det)
    (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool)
    (hr_x : r.val ≤ n → x = fun _ => false) :
    resPart (fun p => (k p : ℝ) * Δ_det)
      (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)) *ᵥ
      (fockBasisVec (enc14State V.circ r x)).ofLp =
    (if hr : r.val < totalSteps14 n L_circ then
      ((effKrawtchoukScale14 V.circ *
        Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((totalSteps14 n L_circ - r.val : ℕ) : ℝ)) : ℝ) : ℂ) •
        ∑ y : Fin n → Bool, stepGateMat14 V ⟨r.val, hr⟩ y x •
          (fockBasisVec (enc14State V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
     else 0) +
    (if hr : 0 < r.val then
      ((effKrawtchoukScale14 V.circ *
        Real.sqrt (((r.val : ℕ) : ℝ) * ((totalSteps14 n L_circ - (r.val - 1) : ℕ) : ℝ)) : ℝ) : ℂ) •
        ∑ y : Fin n → Bool, (stepGateMat14 V ⟨r.val - 1, by omega⟩)ᴴ y x •
          (fockBasisVec (enc14State V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
     else 0) := by
  set ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
  have hM_pos : 0 < totalSteps14 n L_circ := by unfold totalSteps14; have := V.hn_pos; omega
  have hdisj : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ (q : Fin 14), (q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 12 ∧ q ≠ 13) →
      ∀ p : Fin (modes14 n L_circ), eta14C V.circ c p ≠ 0 → eta14C V.circ q p = 0 := by
    intro c hc q hq p hp
    have hcp : chan14 V.circ p = c := by by_contra hne; exact hp (by simp [eta14C, eta14_supp V.circ hM_pos c p hne])
    have hqp : chan14 V.circ p ≠ q := by
      rw [hcp]; intro heq; subst heq
      rcases hc with rfl | rfl | rfl | rfl; exact hq.1 rfl; exact hq.2.1 rfl; exact hq.2.2.1 rfl; exact hq.2.2.2 rfl
    simp [eta14C, eta14_supp V.circ hM_pos q p hqp]
  have hAC_BD : ∀ (a : Fin 14), (a = 0 ∨ a = 1 ∨ a = 6 ∨ a = 7) →
      ∀ (b : Fin 14), (b = 2 ∨ b = 3 ∨ b = 8 ∨ b = 9) →
      ∀ p : Fin (modes14 n L_circ), eta14C V.circ a p ≠ 0 → eta14C V.circ b p = 0 := by
    intro a ha b hb p hp
    have hap : chan14 V.circ p = a := by by_contra hne; exact hp (by simp [eta14C, eta14_supp V.circ hM_pos a p hne])
    have hbp : chan14 V.circ p ≠ b := by
      rw [hap]; rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
    simp [eta14C, eta14_supp V.circ hM_pos b p hbp]
  have h2 := fun (c1 c2 a b : Fin 14) (hclk : validClkPair14 c1 c2) (hdata : validDataPair14 a b) =>
    resPart_twoBody14_enc14State V k hk_2 Δ_det hΔ hclk hdata r x hr_x
  have h2_unit : ∀ (c1 c2 a b : Fin 14),
      ((c1 = 5 ∧ c2 = 4) ∨ (c1 = 4 ∧ c2 = 5)) → validDataPair14 a b →
      resPart ε (((dressedAnnihilate (eta14C V.circ c1))ᴴ * dressedAnnihilate (eta14C V.circ c2)) *
                 ((dressedAnnihilate (eta14C V.circ a))ᴴ * dressedAnnihilate (eta14C V.circ b))) *ᵥ
        (fockBasisVec (enc14State V.circ r x)).ofLp =
      (if hr : r.val < totalSteps14 n L_circ then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val - 1, by omega⟩ x else 0) := by
    intro c1 c2 a b h45 hdata
    have hclk : validClkPair14 c1 c2 := by rcases h45 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    have hcp1 : clkCoupling14 V.circ c1 c2 = 1 := by
      unfold clkCoupling14; rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have h := h2 c1 c2 a b hclk hdata
    simpa [hcp1] using h
  have h2_in : ∀ (c1 c2 a b : Fin 14),
      ((c1 = 5 ∧ c2 = 12) ∨ (c1 = 12 ∧ c2 = 5)) → validDataPair14 a b →
      ((uIn14 V.circ : ℂ) •
        resPart ε (((dressedAnnihilate (eta14C V.circ c1))ᴴ * dressedAnnihilate (eta14C V.circ c2)) *
                   ((dressedAnnihilate (eta14C V.circ a))ᴴ * dressedAnnihilate (eta14C V.circ b)))) *ᵥ
        (fockBasisVec (enc14State V.circ r x)).ofLp =
      (if hr : r.val < totalSteps14 n L_circ then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val - 1, by omega⟩ x else 0) := by
    intro c1 c2 a b hc hdata
    have hclk : validClkPair14 c1 c2 := by
      rcases hc with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have hcp : clkCoupling14 V.circ c1 c2 = uIn14 V.circ := by
      unfold clkCoupling14; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have h := h2 c1 c2 a b hclk hdata
    simpa [hcp] using h
  have h2_out : ∀ (c1 c2 a b : Fin 14),
      ((c1 = 13 ∧ c2 = 4) ∨ (c1 = 4 ∧ c2 = 13)) → validDataPair14 a b →
      ((uOut14 V.circ : ℂ) •
        resPart ε (((dressedAnnihilate (eta14C V.circ c1))ᴴ * dressedAnnihilate (eta14C V.circ c2)) *
                   ((dressedAnnihilate (eta14C V.circ a))ᴴ * dressedAnnihilate (eta14C V.circ b)))) *ᵥ
        (fockBasisVec (enc14State V.circ r x)).ofLp =
      (if hr : r.val < totalSteps14 n L_circ then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then
        twoBodyStepTerm14 V c1 c2 a b r ⟨r.val - 1, by omega⟩ x else 0) := by
    intro c1 c2 a b hc hdata
    have hclk : validClkPair14 c1 c2 := by
      rcases hc with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hcp : clkCoupling14 V.circ c1 c2 = uOut14 V.circ := by
      unfold clkCoupling14; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have h := h2 c1 c2 a b hclk hdata
    simpa [hcp] using h
  have h3 := fun (rev : Bool) (c1 c2 a1 b1 a2 b2 : Fin 14) hc ha1 hb1 ha2 hb2 hrail1 hrail2 =>
    resPart_threeBody14_enc14State V k hk_3 Δ_det hΔ (rev := rev) (c1 := c1) (c2 := c2)
      (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2) hc ha1 hb1 ha2 hb2 hrail1 hrail2 r x
  have hsplit : resPart ε (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)) *ᵥ
      (fockBasisVec (enc14State V.circ r x)).ofLp =
      (if hr : r.val < totalSteps14 n L_circ then evalFixed14Step V r ⟨r.val + 1, by omega⟩ x else 0) +
      (if hr : 0 < r.val then evalFixed14Step V r ⟨r.val - 1, by omega⟩ x else 0) := by
    rw [fixedImpurity14_left_form (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ) hdisj hAC_BD]
    dsimp only
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc,
      resPart_add, resPart_sub, resPart_smul,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, smul_add]
    have hassoc2 : ∀ (A B C1 D : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ),
        A * (B * (C1 * D)) = (A * B) * (C1 * D) := fun _ _ _ _ => by simp only [Matrix.mul_assoc]
    have hassoc3 : ∀ (A B C1 D E F : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ),
        ((A * B) * (C1 * D)) * (E * F) = (A * B) * ((C1 * D) * (E * F)) := fun _ _ _ _ _ _ => Matrix.mul_assoc _ _ _
    simp only [hassoc2]; simp only [hassoc3]
    have hsmul_pull : ∀ (s : ℂ) (M : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ) v,
        s • (M *ᵥ v) = (s • M) *ᵥ v := fun s M v => (Matrix.smul_mulVec s M v).symm
    -- Pull uIn14 and uOut14 inside mulVec on the H_end terms, then apply h2_unit, h2_in, h2_out, h3!
    simp_rw [hsmul_pull (uIn14 V.circ : ℂ), hsmul_pull (uOut14 V.circ : ℂ)]
    have hrail : ∀ (b1 a1 : Fin 14),
        ((a1 = 6 ∧ b1 = 0) ∨ (a1 = 7 ∧ b1 = 1) ∨ (a1 = 8 ∧ b1 = 2) ∨ (a1 = 9 ∧ b1 = 3) ∨
         (a1 = 0 ∧ b1 = 6) ∨ (a1 = 1 ∧ b1 = 7) ∨ (a1 = 2 ∧ b1 = 8) ∨ (a1 = 3 ∧ b1 = 9)) →
        ∀ bk1 bk2 rl1 rl2, bankOrb14 bk1 rl1 = b1 → bankOrb14 bk2 rl2 = a1 → rl2 = rl1 := by
      intro b1 a1 h bk1 bk2 rl1 rl2 h1 h2
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases bk1 <;> cases bk2 <;> cases rl1 <;> cases rl2 <;> simp [bankOrb14, bankOrb] at h1 h2 ⊢
    rw [
      -- H_bulk even (5, 4)
      h2_unit 5 4 0 10 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 10 0 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 1 11 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 11 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 0 0 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 1 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 0 1 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 1 0 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 2 2 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 3 3 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 2 0 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 3 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 0 2 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 1 3 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 6 0 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 7 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 0 6 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 1 7 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 8 2 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 9 3 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_unit 5 4 2 8 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_unit 5 4 3 9 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h3 false 5 4 6 0 8 2 ⟨rfl, rfl⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (hrail 0 6 (by simp)) (hrail 2 8 (by simp)),
      h3 false 5 4 6 0 9 3 ⟨rfl, rfl⟩ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (hrail 0 6 (by simp)) (hrail 3 9 (by simp)),
      h3 false 5 4 7 1 8 2 ⟨rfl, rfl⟩ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (hrail 1 7 (by simp)) (hrail 2 8 (by simp)),
      h3 false 5 4 7 1 9 3 ⟨rfl, rfl⟩ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (hrail 1 7 (by simp)) (hrail 3 9 (by simp)),
      -- H_bulk odd (4, 5)
      h2_unit 4 5 0 10 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 10 0 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 1 11 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 11 1 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 0 0 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 1 1 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 0 1 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 1 0 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 2 2 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 3 3 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 2 0 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 3 1 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 0 2 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 1 3 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 6 0 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 7 1 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 0 6 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 1 7 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 8 2 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 9 3 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_unit 4 5 2 8 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_unit 4 5 3 9 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h3 true 4 5 0 6 2 8 ⟨rfl, rfl⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (hrail 6 0 (by simp)) (hrail 8 2 (by simp)),
      h3 true 4 5 0 6 3 9 ⟨rfl, rfl⟩ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (hrail 6 0 (by simp)) (hrail 9 3 (by simp)),
      h3 true 4 5 1 7 2 8 ⟨rfl, rfl⟩ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (hrail 7 1 (by simp)) (hrail 8 2 (by simp)),
      h3 true 4 5 1 7 3 9 ⟨rfl, rfl⟩ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (hrail 7 1 (by simp)) (hrail 9 3 (by simp)),
      -- H_end: (5, 12), (13, 4), (12, 5), (4, 13)
      h2_in 5 12 0 10 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_in 5 12 10 0 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_in 5 12 1 11 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_in 5 12 11 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_out 13 4 0 10 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_out 13 4 10 0 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_out 13 4 1 11 (Or.inl ⟨rfl, rfl⟩) (by decide), h2_out 13 4 11 1 (Or.inl ⟨rfl, rfl⟩) (by decide),
      h2_in 12 5 0 10 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_in 12 5 10 0 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_in 12 5 1 11 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_in 12 5 11 1 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_out 4 13 0 10 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_out 4 13 10 0 (Or.inr ⟨rfl, rfl⟩) (by decide),
      h2_out 4 13 1 11 (Or.inr ⟨rfl, rfl⟩) (by decide), h2_out 4 13 11 1 (Or.inr ⟨rfl, rfl⟩) (by decide)]
    by_cases hlt : r.val < totalSteps14 n L_circ <;> by_cases hgt : 0 < r.val <;>
      simp only [dif_pos, dif_neg, hlt, hgt, not_false_eq_true, evalFixed14Step,
        smul_add, smul_sub, smul_zero, add_zero, zero_add, sub_zero] <;>
      (funext σ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring)
  rw [hsplit]
  congr 1
  · by_cases hlt : r.val < totalSteps14 n L_circ
    · rw [dif_pos hlt, dif_pos hlt]
      have hfwd := evalFixed14Step_step V ⟨r.val, hlt⟩ true x (by simpa only [↓reduceIte, Fin.val_castSucc] using hr_x)
      simpa only [Fin.castSucc_mk, Fin.succ_mk, ↓reduceIte] using hfwd
    · rw [dif_neg hlt, dif_neg hlt]
  · by_cases hgt : 0 < r.val
    · rw [dif_pos hgt, dif_pos hgt]
      have hsucc : (⟨r.val - 1, by omega⟩ : Fin (totalSteps14 n L_circ)).succ = r := Fin.ext (by simp; omega)
      have hbwd := evalFixed14Step_step V ⟨r.val - 1, by omega⟩ false x (by simpa only [Bool.false_eq_true, ↓reduceIte, hsucc] using hr_x)
      have hsub1 : (r.val - 1) + 1 = r.val := by omega
      simpa only [hsucc, Fin.castSucc_mk, hsub1, Bool.false_eq_true, ↓reduceIte] using hbwd
    · rw [dif_neg hgt, dif_neg hgt]

/-! ## Part 7: 3-Stage Krawtchouk Trajectory, ODE Uniqueness & Exact Ideal Green's Function -/

lemma dataState14_eq_zero_of_le_n {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r : Fin (totalSteps14 n L_circ + 1)) (hr : r.val ≤ n)
    (x : Fin n → Bool) (hx : x ≠ fun _ => false) :
    dataState14 C r x = 0 := by
  unfold dataState14
  by_cases hlt : r.val < n
  · rw [if_pos hlt, if_neg hx]
  · have hrn : r.val = n := by omega
    rw [if_neg hlt, dif_pos (by omega)]
    have h0 : (⟨r.val - n, by omega⟩ : Fin (L_circ + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h0, circuitPrefixU_zero, Matrix.one_apply, if_neg hx]

lemma dataState14_zero {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (hn : 0 < n)
    (x : Fin n → Bool) :
    dataState14 C 0 x = if x = fun _ => false then 1 else 0 := by
  unfold dataState14; rw [if_pos (by simp [hn])]

lemma dataState14_last {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) (hn : 0 < n)
    (x : Fin n → Bool) :
    dataState14 C (Fin.last (totalSteps14 n L_circ)) x =
      circuitPrefixU C (Fin.last L_circ) x (fun _ => false) := by
  unfold dataState14
  have h1 : ¬ ((Fin.last (totalSteps14 n L_circ)).val < n) := by unfold totalSteps14; simp; omega
  have h2 : ¬ ((Fin.last (totalSteps14 n L_circ)).val ≤ n + L_circ) := by unfold totalSteps14; simp; omega
  rw [if_neg h1, dif_neg h2]

private lemma dataState14_eq_stage1 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (h1 : r'.val < n) (y : Fin n → Bool) :
    dataState14 C r'.castSucc y = dataState14 C r'.succ y := by
  have hc : dataState14 C r'.castSucc y = if y = fun _ => false then 1 else 0 := by
    unfold dataState14; rw [if_pos (by simp [h1])]
  have hs : dataState14 C r'.succ y = if y = fun _ => false then 1 else 0 := by
    unfold dataState14
    by_cases h1s : r'.succ.val < n
    · rw [if_pos h1s]
    · rw [if_neg h1s, dif_pos (by simp only [Fin.val_succ] at h1s ⊢; omega)]
      have h0 : (⟨r'.succ.val - n, by simp only [Fin.val_succ] at h1s ⊢; omega⟩ : Fin (L_circ + 1)) = 0 :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_zero] at h1s ⊢; omega)
      rw [h0, circuitPrefixU_zero, Matrix.one_apply]
  rw [hc, hs]

private lemma dataState14_eq_stage3 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (h2 : ¬ r'.val < n + L_circ) (y : Fin n → Bool) :
    dataState14 C r'.castSucc y = dataState14 C r'.succ y := by
  have hc : dataState14 C r'.castSucc y = circuitPrefixU C (Fin.last L_circ) y (fun _ => false) := by
    unfold dataState14; rw [if_neg (by simp only [Fin.val_castSucc]; omega)]
    by_cases hle : r'.castSucc.val ≤ n + L_circ
    · rw [dif_pos hle]
      have hL : (⟨r'.castSucc.val - n, by simp only [Fin.val_castSucc] at hle ⊢; omega⟩ : Fin (L_circ + 1)) = Fin.last L_circ :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last] at hle ⊢; omega)
      rw [hL]
    · rw [dif_neg hle]
  have hs : dataState14 C r'.succ y = circuitPrefixU C (Fin.last L_circ) y (fun _ => false) := by
    unfold dataState14
    rw [if_neg (by simp only [Fin.val_succ]; omega), dif_neg (by simp only [Fin.val_succ]; omega)]
  rw [hc, hs]

lemma dataState14_step_fwd {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, stepGateMat14 V r' y x * dataState14 V.circ r'.castSucc x =
      dataState14 V.circ r'.succ y := by
  unfold stepGateMat14
  by_cases h1 : r'.val < n
  · rw [dif_pos h1, Finset.sum_eq_single y]
    · simp only [Matrix.one_apply_eq, one_mul]; exact dataState14_eq_stage1 V.circ r' h1 y
    · intro x _ hxy; simp [Matrix.one_apply, hxy.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  · rw [dif_neg h1]
    by_cases h2 : r'.val < n + L_circ
    · rw [dif_pos h2]
      let t' : Fin L_circ := ⟨r'.val - n, by omega⟩
      have hcast : ∀ x, dataState14 V.circ r'.castSucc x = fixedDataState V.circ t'.castSucc (fun _ => false) x := by
        intro x; unfold dataState14 fixedDataState
        rw [if_neg (by simp only [Fin.val_castSucc]; omega), dif_pos (by simp only [Fin.val_castSucc]; omega)]
        have heq : (⟨r'.castSucc.val - n, by simp only [Fin.val_castSucc]; omega⟩ : Fin (L_circ + 1)) = t'.castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, t'])
        rw [heq]
      have hsucc : dataState14 V.circ r'.succ y = fixedDataState V.circ t'.succ (fun _ => false) y := by
        unfold dataState14 fixedDataState
        rw [if_neg (by simp only [Fin.val_succ]; omega), dif_pos (by simp only [Fin.val_succ]; omega)]
        have heq : (⟨r'.succ.val - n, by simp only [Fin.val_succ]; omega⟩ : Fin (L_circ + 1)) = t'.succ :=
          Fin.ext (by simp only [Fin.val_succ, t']; omega)
        rw [heq]
      simp_rw [hcast, hsucc]
      exact fixedDataState_step_fwd V.circ t' (fun _ => false) y
    · rw [dif_neg h2, Finset.sum_eq_single y]
      · simp only [Matrix.one_apply_eq, one_mul]; exact dataState14_eq_stage3 V.circ r' h2 y
      · intro x _ hxy; simp [Matrix.one_apply, hxy.symm]
      · intro h; exact absurd (Finset.mem_univ y) h

lemma dataState14_step_bwd {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (r' : Fin (totalSteps14 n L_circ)) (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, (stepGateMat14 V r')ᴴ y x * dataState14 V.circ r'.succ x =
      dataState14 V.circ r'.castSucc y := by
  unfold stepGateMat14
  by_cases h1 : r'.val < n
  · rw [dif_pos h1, Matrix.conjTranspose_one, Finset.sum_eq_single y]
    · simp only [Matrix.one_apply_eq, one_mul]; exact (dataState14_eq_stage1 V.circ r' h1 y).symm
    · intro x _ hxy; simp [Matrix.one_apply, hxy.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  · rw [dif_neg h1]
    by_cases h2 : r'.val < n + L_circ
    · rw [dif_pos h2]
      let t' : Fin L_circ := ⟨r'.val - n, by omega⟩
      have hcast : dataState14 V.circ r'.castSucc y = fixedDataState V.circ t'.castSucc (fun _ => false) y := by
        unfold dataState14 fixedDataState
        rw [if_neg (by simp only [Fin.val_castSucc]; omega), dif_pos (by simp only [Fin.val_castSucc]; omega)]
        have heq : (⟨r'.castSucc.val - n, by simp only [Fin.val_castSucc]; omega⟩ : Fin (L_circ + 1)) = t'.castSucc :=
          Fin.ext (by simp only [Fin.val_castSucc, t'])
        rw [heq]
      have hsucc : ∀ x, dataState14 V.circ r'.succ x = fixedDataState V.circ t'.succ (fun _ => false) x := by
        intro x; unfold dataState14 fixedDataState
        rw [if_neg (by simp only [Fin.val_succ]; omega), dif_pos (by simp only [Fin.val_succ]; omega)]
        have heq : (⟨r'.succ.val - n, by simp only [Fin.val_succ]; omega⟩ : Fin (L_circ + 1)) = t'.succ :=
          Fin.ext (by simp only [Fin.val_succ, t']; omega)
        rw [heq]
      simp_rw [hcast, hsucc]
      exact fixedDataState_step_bwd V.circ t' (fun _ => false) y
    · rw [dif_neg h2, Matrix.conjTranspose_one, Finset.sum_eq_single y]
      · simp only [Matrix.one_apply_eq, one_mul]; exact (dataState14_eq_stage3 V.circ r' h2 y).symm
      · intro x _ hxy; simp [Matrix.one_apply, hxy.symm]
      · intro h; exact absurd (Finset.mem_univ y) h

lemma fermiSeaEnergy_enc14State_eq {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ) (E_tot : ℤ)
    (hconst : ∀ r x, (∑ p : Fin (modes14 n L_circ), if enc14State C r x p then k p else 0) = E_tot)
    (Δ_det : ℝ) (r : Fin (totalSteps14 n L_circ + 1)) (x : Fin n → Bool) :
    fermiSeaEnergy (fun p => (k p : ℝ) * Δ_det) (enc14State C r x) = (E_tot : ℝ) * Δ_det := by
  unfold fermiSeaEnergy
  have h1 : (∑ p : Fin (modes14 n L_circ), if enc14State C r x p = true then (k p : ℝ) * Δ_det else 0) =
      (∑ p : Fin (modes14 n L_circ), (if enc14State C r x p then (k p : ℝ) else 0)) * Δ_det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [h1]
  have h2 : (∑ p : Fin (modes14 n L_circ), if enc14State C r x p then (k p : ℝ) else 0) = (E_tot : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (hconst r x)
    push_cast at this
    simpa [apply_ite] using this
  rw [h2]

lemma fermiSeaEnergy_enc14State_zero_sub_fs {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ)
    (ε : Fin (modes14 n L_circ) → ℝ) :
    fermiSeaEnergy ε (enc14State C 0 (fun _ => false)) - fermiSeaEnergy ε (fermiSea14 n L_circ) =
      ε (mainClkMode14 0) := by
  let a0 := mainClkMode14 (n := n) (L_circ := L_circ) 0
  have ha0_f : fermiSea14 n L_circ a0 = false := fermiSea14_ge_false a0 (by simp [a0, mainClkMode14])
  rw [enc14State_zero_eq_update_fermiSea C (fun _ => false)]
  unfold fermiSeaEnergy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  have hsame : ∑ p ∈ Finset.univ.erase a0,
        (if Function.update (fermiSea14 n L_circ) a0 true p = true then ε p else 0) =
      ∑ p ∈ Finset.univ.erase a0,
        (if fermiSea14 n L_circ p = true then ε p else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hsame, Function.update_self, ha0_f]
  dsimp only [a0]; simp

/-- Ideal 3-stage Krawtchouk trajectory vector on Fock space. -/
noncomputable def traj14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (E_enc ω_eff t : ℝ) : (Fin (modes14 n L_circ) → Bool) → ℂ :=
  ∑ r : Fin (totalSteps14 n L_circ + 1), ∑ x : Fin n → Bool,
    (Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
      krawtchoukVec (totalSteps14 n L_circ) (ω_eff * t) r *
      dataState14 V.circ r x) •
    (fockBasisVec (enc14State V.circ r x)).ofLp

lemma traj14_zero {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ) (E_enc ω_eff : ℝ) :
    traj14 V E_enc ω_eff 0 = (fockBasisVec (enc14State V.circ 0 (fun _ => false))).ofLp := by
  unfold traj14
  rw [Finset.sum_eq_single (0 : Fin (totalSteps14 n L_circ + 1))]
  · rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp [krawtchoukVec, dataState14_zero V.circ V.hn_pos]
    · intro x _ hx; simp [dataState14_zero V.circ V.hn_pos, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun x _ => ?_
    have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
    simp [krawtchoukVec, zero_pow hr0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma krawtchoukMatrix_mulVec_apply_14 (L : ℕ) (v : Fin (L + 1) → ℂ) (r : Fin (L + 1)) :
    (krawtchoukMatrix L *ᵥ v) r =
      (if hr : 0 < r.val then
        (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) * v ⟨r.val - 1, by omega⟩
       else 0) +
      (if hr : r.val < L then
        (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) * v ⟨r.val + 1, by omega⟩
       else 0) := by
  change ∑ j : Fin (L + 1), krawtchoukMatrix L r j * v j = _
  have hzero : ∀ j : Fin (L + 1), r.val ≠ j.val + 1 → j.val ≠ r.val + 1 →
      krawtchoukMatrix L r j * v j = 0 := by
    intro j h1 h2; simp [krawtchoukMatrix, h1, h2]
  by_cases h0 : 0 < r.val <;> by_cases hL : r.val < L
  · let jl : Fin (L + 1) := ⟨r.val - 1, by omega⟩
    let jr : Fin (L + 1) := ⟨r.val + 1, by omega⟩
    have hne : jl ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({jl, jr} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_pair hne, dif_pos h0, dif_pos hL]
      have h1 : krawtchoukMatrix L r jl = (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) := by
        have hlt1 : ¬ (jl.val = r.val + 1) := by dsimp [jl]; omega
        have heq1 : r.val = jl.val + 1 := by dsimp [jl]; omega
        simp only [krawtchoukMatrix, Matrix.of_apply, hlt1, ↓reduceIte, heq1]
        rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; push_cast; rfl
      have h2 : krawtchoukMatrix L r jr = (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) := by
        have heq2 : jr.val = r.val + 1 := rfl
        simp only [krawtchoukMatrix, Matrix.of_apply, heq2, ↓reduceIte]; push_cast; rfl
      rw [h1, h2]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hzero j (fun h => hj.1 (Fin.ext (by dsimp [jl]; omega))) (fun h => hj.2 (Fin.ext (by dsimp [jr]; omega)))
  · let jl : Fin (L + 1) := ⟨r.val - 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({jl} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_singleton, dif_pos h0, dif_neg hL, add_zero]
      have h1 : krawtchoukMatrix L r jl = (Real.sqrt (((r.val : ℕ) : ℝ) * ((L - (r.val - 1) : ℕ) : ℝ)) : ℂ) := by
        have hlt1 : ¬ (jl.val = r.val + 1) := by dsimp [jl]; omega
        have heq1 : r.val = jl.val + 1 := by dsimp [jl]; omega
        simp only [krawtchoukMatrix, Matrix.of_apply, hlt1, ↓reduceIte, heq1]
        rw [if_neg (by omega)]; simp only [Nat.add_sub_cancel]; push_cast; rfl
      rw [h1]
    · intro j _ hj; simp only [Finset.mem_singleton] at hj
      exact hzero j (fun h => hj (Fin.ext (by dsimp [jl]; omega))) (fun h => by omega)
  · let jr : Fin (L + 1) := ⟨r.val + 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({jr} : Finset (Fin (L + 1))))]
    · rw [Finset.sum_singleton, dif_neg h0, dif_pos hL, zero_add]
      have h2 : krawtchoukMatrix L r jr = (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((L - r.val : ℕ) : ℝ)) : ℂ) := by
        have heq2 : jr.val = r.val + 1 := rfl
        simp only [krawtchoukMatrix, Matrix.of_apply, heq2, ↓reduceIte]; push_cast; rfl
      rw [h2]
    · intro j _ hj; simp only [Finset.mem_singleton] at hj
      exact hzero j (fun h => by omega) (fun h => hj (Fin.ext (by dsimp [jr]; omega)))
  · rw [dif_neg h0, dif_neg hL, add_zero]
    exact Finset.sum_eq_zero fun j _ => hzero j (fun h => by omega) (fun h => by omega)

private lemma H0_diag_mulVec_traj14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ) (E_tot : ℤ)
    (hconst : ∀ r x, (∑ p : Fin (modes14 n L_circ), if enc14State V.circ r x p then k p else 0) = E_tot)
    (Δ_det ω_eff t : ℝ) :
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    Matrix.diagonal (fun c : Fin (modes14 n L_circ) → Bool => (fermiSeaEnergy ε c : ℂ)) *ᵥ
      traj14 V E_enc ω_eff t =
    (E_enc : ℂ) • traj14 V E_enc ω_eff t := by
  intro ε E_enc
  unfold traj14
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdiag : Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ)) *ᵥ
      (fockBasisVec (enc14State V.circ r x)).ofLp =
      (E_enc : ℂ) • (fockBasisVec (enc14State V.circ r x)).ofLp := by
    ext cfg
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, fockBasisVec, WithLp.ofLp_toLp]
    by_cases h : cfg = enc14State V.circ r x
    · subst h; rw [if_pos rfl, fermiSeaEnergy_enc14State_eq V.circ k E_tot hconst Δ_det r x]
    · simp [h]
  rw [Matrix.mulVec_smul, hdiag, smul_smul, smul_smul, mul_comm]

private lemma resPart_fixedImpurity14_mulVec_traj14 {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (E_enc ω_eff t : ℝ) :
    let M := totalSteps14 n L_circ
    resPart (fun p => (k p : ℝ) * Δ_det)
      (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)) *ᵥ
      traj14 V E_enc ω_eff t =
    ∑ r : Fin (M + 1), ∑ y : Fin n → Bool,
      ((effKrawtchoukScale14 V.circ : ℂ) *
        Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
        (krawtchoukMatrix M *ᵥ krawtchoukVec M (ω_eff * t)) r *
        dataState14 V.circ r y) •
      (fockBasisVec (enc14State V.circ r y)).ofLp := by
  intro M
  set W_res := resPart (fun p => (k p : ℝ) * Δ_det)
    (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ))
  set ph : ℂ := Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))
  set kv : Fin (M + 1) → ℂ := krawtchoukVec M (ω_eff * t)
  set sc : ℂ := (effKrawtchoukScale14 V.circ : ℂ)
  have hlin : W_res *ᵥ traj14 V E_enc ω_eff t =
      ∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
        (ph * kv r * dataState14 V.circ r x) •
          (W_res *ᵥ (fockBasisVec (enc14State V.circ r x)).ofLp) := by
    unfold traj14
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_smul]
  rw [hlin]
  have hterm : ∀ r x,
      (ph * kv r * dataState14 V.circ r x) • (W_res *ᵥ (fockBasisVec (enc14State V.circ r x)).ofLp) =
      (ph * kv r * dataState14 V.circ r x) •
        ((if hr : r.val < M then
          (sc * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, stepGateMat14 V ⟨r.val, hr⟩ y x •
              (fockBasisVec (enc14State V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
         else 0) +
        (if hr : 0 < r.val then
          (sc * (Real.sqrt (((r.val : ℕ) : ℝ) * ((M - (r.val - 1) : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, (stepGateMat14 V ⟨r.val - 1, by omega⟩)ᴴ y x •
              (fockBasisVec (enc14State V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
         else 0)) := by
    intro r x
    by_cases hrx : r.val ≤ n → x = fun _ => false
    · congr 1
      simpa only [W_res, sc, M, Complex.ofReal_mul] using
        resPart_fixedImpurity14_mulVec_enc14State V k hk_2 hk_3 Δ_det hΔ r x hrx
    · push_neg at hrx
      rw [dataState14_eq_zero_of_le_n V.circ r hrx.1 x hrx.2, mul_zero, zero_smul, zero_smul]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  have hfwd : (∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
      (ph * kv r * dataState14 V.circ r x) •
        if hr : r.val < M then
          (sc * (Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, stepGateMat14 V ⟨r.val, hr⟩ y x •
              (fockBasisVec (enc14State V.circ ⟨r.val + 1, by omega⟩ y)).ofLp
        else 0) =
      ∑ r : Fin (M + 1), ∑ y : Fin n → Bool,
        (if hr : 0 < r.val then
          sc * ph * ((Real.sqrt (((r.val : ℕ) : ℝ) * ((M - (r.val - 1) : ℕ) : ℝ)) : ℂ) *
            kv ⟨r.val - 1, by omega⟩) * dataState14 V.circ r y
         else 0) • (fockBasisVec (enc14State V.circ r y)).ofLp := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ x : Fin n → Bool,
        (ph * kv (Fin.last M) * dataState14 V.circ (Fin.last M) x) •
          if hr : (Fin.last M).val < M then
            (sc * (Real.sqrt ((((Fin.last M).val + 1 : ℕ) : ℝ) * ((M - (Fin.last M).val : ℕ) : ℝ)) : ℂ)) •
              ∑ y : Fin n → Bool, stepGateMat14 V ⟨(Fin.last M).val, hr⟩ y x •
                (fockBasisVec (enc14State V.circ ⟨(Fin.last M).val + 1, by omega⟩ y)).ofLp
          else 0) = 0 := Finset.sum_eq_zero fun x _ => by rw [dif_neg (by simp), smul_zero]
    rw [hlast, add_zero, Fin.sum_univ_succ]
    have hzero0 : (∑ y : Fin n → Bool,
        (if hr : 0 < (0 : Fin (M + 1)).val then
          sc * ph * ((Real.sqrt ((((0 : Fin (M + 1)).val : ℕ) : ℝ) * ((M - ((0 : Fin (M + 1)).val - 1) : ℕ) : ℝ)) : ℂ) *
            kv ⟨(0 : Fin (M + 1)).val - 1, by omega⟩) * dataState14 V.circ 0 y
         else 0) • (fockBasisVec (enc14State V.circ 0 y)).ofLp) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp
    rw [hzero0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.castSucc.val < M := j.isLt
    have hj_gt : 0 < j.succ.val := by simp
    simp_rw [dif_pos hj_lt, dif_pos hj_gt, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsucc_eq : (⟨j.castSucc.val + 1, by omega⟩ : Fin (M + 1)) = j.succ := Fin.ext (by simp)
    have hcast_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (M + 1)) = j.castSucc := Fin.ext (by simp)
    have hfin_eq : (⟨j.castSucc.val, hj_lt⟩ : Fin M) = j := Fin.ext (by simp)
    simp_rw [hsucc_eq, hcast_eq, hfin_eq, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [← Finset.sum_smul]
    congr 1
    rw [← dataState14_step_fwd V j y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hbwd : (∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
      (ph * kv r * dataState14 V.circ r x) •
        if hr : 0 < r.val then
          (sc * (Real.sqrt (((r.val : ℕ) : ℝ) * ((M - (r.val - 1) : ℕ) : ℝ)) : ℂ)) •
            ∑ y : Fin n → Bool, (stepGateMat14 V ⟨r.val - 1, by omega⟩)ᴴ y x •
              (fockBasisVec (enc14State V.circ ⟨r.val - 1, by omega⟩ y)).ofLp
        else 0) =
      ∑ r : Fin (M + 1), ∑ y : Fin n → Bool,
        (if hr : r.val < M then
          sc * ph * ((Real.sqrt (((r.val + 1 : ℕ) : ℝ) * ((M - r.val : ℕ) : ℝ)) : ℂ) *
            kv ⟨r.val + 1, by omega⟩) * dataState14 V.circ r y
         else 0) • (fockBasisVec (enc14State V.circ r y)).ofLp := by
    rw [Fin.sum_univ_succ]
    have hzero0 : (∑ x : Fin n → Bool,
        (ph * kv 0 * dataState14 V.circ 0 x) •
          if hr : 0 < (0 : Fin (M + 1)).val then
            (sc * (Real.sqrt ((((0 : Fin (M + 1)).val : ℕ) : ℝ) * ((M - ((0 : Fin (M + 1)).val - 1) : ℕ) : ℝ)) : ℂ)) •
              ∑ y : Fin n → Bool, (stepGateMat14 V ⟨(0 : Fin (M + 1)).val - 1, by omega⟩)ᴴ y x •
                (fockBasisVec (enc14State V.circ ⟨(0 : Fin (M + 1)).val - 1, by omega⟩ y)).ofLp
          else 0) = 0 := Finset.sum_eq_zero fun x _ => by simp
    rw [hzero0, zero_add, Fin.sum_univ_castSucc]
    have hlast : (∑ y : Fin n → Bool,
        (if hr : (Fin.last M).val < M then
          sc * ph * ((Real.sqrt ((((Fin.last M).val + 1 : ℕ) : ℝ) * ((M - (Fin.last M).val : ℕ) : ℝ)) : ℂ) *
            kv ⟨(Fin.last M).val + 1, by omega⟩) * dataState14 V.circ (Fin.last M) y
         else 0) • (fockBasisVec (enc14State V.circ (Fin.last M) y)).ofLp) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_gt : 0 < j.succ.val := by simp
    have hj_lt : j.castSucc.val < M := j.isLt
    simp_rw [dif_pos hj_gt, dif_pos hj_lt, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcast_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (M + 1)) = j.castSucc := Fin.ext (by simp)
    have hsucc_eq : (⟨j.castSucc.val + 1, by omega⟩ : Fin (M + 1)) = j.succ := Fin.ext (by simp)
    have hfin_eq : (⟨j.succ.val - 1, by omega⟩ : Fin M) = j := Fin.ext (by simp)
    simp_rw [hcast_eq, hsucc_eq, hfin_eq, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
    rw [← Finset.sum_smul]
    congr 1
    rw [← dataState14_step_bwd V j y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hfwd, hbwd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul, krawtchoukMatrix_mulVec_apply_14 M kv r]
  congr 1
  by_cases h0 : 0 < r.val <;> by_cases hL : r.val < M <;>
    simp only [dif_pos, dif_neg, h0, hL, not_false_eq_true] <;> ring

private lemma hasDerivAt_traj14_coord {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ) (E_tot : ℤ)
    (hconst : ∀ r x, (∑ p : Fin (modes14 n L_circ), if enc14State V.circ r x p then k p else 0) = E_tot)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (g t : ℝ) (cfg : Fin (modes14 n L_circ) → Bool) :
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ))
    HasDerivAt (fun s : ℝ => traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s cfg)
      ((((-I) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) t) cfg) t := by
  intro ε E_enc H₀_diag H_res
  let M := totalSteps14 n L_circ
  set ω_eff : ℝ := g * effKrawtchoukScale14 V.circ
  have hphase_deriv :
      HasDerivAt (fun s : ℝ => Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))))
        ((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ))))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(I * ((E_enc : ℂ) * (s : ℂ)))) (-(I * (E_enc : ℂ))) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(I * (E_enc : ℂ)))
      convert h1 using 1
      · funext s; simp [Complex.ofRealCLM_apply]; ring
      · simp
    simpa [mul_comm] using hlin.cexp
  have hkv_deriv : ∀ r : Fin (M + 1),
      HasDerivAt (fun s : ℝ => krawtchoukVec M (ω_eff * s) r)
        ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix M) *ᵥ krawtchoukVec M (ω_eff * t)) r)) t := by
    intro r
    have hmul : HasDerivAt (fun s : ℝ => ω_eff * s) ω_eff t := by
      simpa using (hasDerivAt_id t).const_mul ω_eff
    have hcomp := (hasDerivAt_krawtchoukVec_coord M (ω_eff * t) r).scomp t hmul
    exact hcomp.congr_deriv (by rw [Complex.real_smul])
  have hsum :
      HasDerivAt
        (fun s : ℝ => ∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
          Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
            krawtchoukVec M (ω_eff * s) r *
            dataState14 V.circ r x *
            (fockBasisVec (enc14State V.circ r x)).ofLp cfg)
        (∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
          (((-(I * (E_enc : ℂ))) * Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              krawtchoukVec M (ω_eff * t) r +
            Complex.exp (-(I * ((E_enc : ℂ) * (t : ℂ)))) *
              ((ω_eff : ℂ) * ((((-I) • krawtchoukMatrix M) *ᵥ krawtchoukVec M (ω_eff * t)) r))) *
            dataState14 V.circ r x *
            (fockBasisVec (enc14State V.circ r x)).ofLp cfg)) t := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun x _ => ?_
    exact (((hphase_deriv.fun_mul (hkv_deriv r)).mul_const (dataState14 V.circ r x)).mul_const
      ((fockBasisVec (enc14State V.circ r x)).ofLp cfg))
  have hfun_eq : (fun s : ℝ => traj14 V E_enc ω_eff s cfg) =
      (fun s : ℝ => ∑ r : Fin (M + 1), ∑ x : Fin n → Bool,
        Complex.exp (-(I * ((E_enc : ℂ) * (s : ℂ)))) *
          krawtchoukVec M (ω_eff * s) r *
          dataState14 V.circ r x *
          (fockBasisVec (enc14State V.circ r x)).ofLp cfg) := by
    funext s
    simp only [traj14, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
  rw [hfun_eq]
  convert hsum using 1
  dsimp only [H_res]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      H0_diag_mulVec_traj14 V k E_tot hconst Δ_det ω_eff t,
      resPart_fixedImpurity14_mulVec_traj14 V k hk_2 hk_3 Δ_det hΔ E_enc ω_eff t]
  have hωC : (ω_eff : ℂ) = (g : ℂ) * (effKrawtchoukScale14 V.circ : ℂ) := Complex.ofReal_mul g _
  simp only [traj14, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.smul_mulVec, hωC, M]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [ω_eff]
  ring

/-- **Exact Real-Time Evolution Under the Resonant 14-Mode Hamiltonian**:
    `e^{-i H_res t} |enc14State 0 0^n⟩ = traj14 V E_enc (g * effKrawtchoukScale14 V.circ) t`. -/
theorem fockEvol_resPart_fixedImpurity14_mulVec_init {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ) (E_tot : ℤ)
    (hconst : ∀ r x, (∑ p : Fin (modes14 n L_circ), if enc14State V.circ r x p then k p else 0) = E_tot)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (g t : ℝ) :
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let E_enc : ℝ := (E_tot : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ))
    fockEvol H_res t *ᵥ (fockBasisVec (enc14State V.circ 0 (fun _ => false))).ofLp =
      traj14 V E_enc (g * effKrawtchoukScale14 V.circ) t := by
  intro ε E_enc H₀_diag H_res
  let w : ℝ → (Fin (modes14 n L_circ) → Bool) → ℂ := fun s =>
    NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s
  have hw_deriv : ∀ s : ℝ, ∀ cfg : Fin (modes14 n L_circ) → Bool,
      HasDerivAt (fun u : ℝ => w u cfg) 0 s := by
    intro s cfg
    have hmat_deriv : HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res))
        (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) s := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (I • H_res)))
          (NormedSpace.exp ((s : ℂ) • (I • H_res)) * (I • H_res)) (s : ℂ) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (I • H_res) (s : ℂ)
      have h2 := h1.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt
      convert h2 using 1
      · funext u; simp [smul_smul, mul_comm]
      · simp [smul_smul, mul_comm]
    have hentry : ∀ c,
        HasDerivAt (fun u : ℝ => NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c)
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c) s := fun c => by
      let ev : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A => A cfg c
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hmat_deriv
    have hsum_deriv : HasDerivAt (fun u : ℝ => ∑ c,
        NormedSpace.exp ((I * (u : ℂ)) • H_res) cfg c *
          traj14 V E_enc (g * effKrawtchoukScale14 V.circ) u c)
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s) c))) s :=
      HasDerivAt.fun_sum fun c _ => (hentry c).fun_mul
        (hasDerivAt_traj14_coord V k E_tot hconst hk_2 hk_3 Δ_det hΔ g s c)
    have hzero :
        (∑ c, ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s c +
          NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s) c))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ c, (NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) cfg c *
            traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s c =
          ((NormedSpace.exp ((I * (s : ℂ)) • H_res) * (I • H_res)) *ᵥ
            traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s) cfg := rfl
      have h2 : ∑ c, NormedSpace.exp ((I * (s : ℂ)) • H_res) cfg c *
            ((((-I) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s) c) =
          (NormedSpace.exp ((I * (s : ℂ)) • H_res) *ᵥ
            (((-I) • H_res) *ᵥ traj14 V E_enc (g * effKrawtchoukScale14 V.circ) s)) cfg := rfl
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      ring
    rw [hzero] at hsum_deriv
    exact hsum_deriv
  have hw_eq : w t = w 0 := funext fun cfg =>
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s cfg).differentiableAt)
      (fun s => (hw_deriv s cfg).deriv) t 0
  have hw0 : w 0 = (fockBasisVec (enc14State V.circ 0 (fun _ => false))).ofLp := by
    simp [w, traj14_zero]
  rw [hw0] at hw_eq
  have hinv : fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res) = 1 := by
    unfold fockEvol heat
    rw [smul_neg, ← neg_smul,
        ← exp_add_commute (Commute.smul_left (Commute.smul_right (Commute.refl H_res) _) _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc fockEvol H_res t *ᵥ (fockBasisVec (enc14State V.circ 0 (fun _ => false))).ofLp
      = fockEvol H_res t *ᵥ w t := by rw [hw_eq]
    _ = (fockEvol H_res t * NormedSpace.exp ((I * (t : ℂ)) • H_res)) *ᵥ
          traj14 V E_enc (g * effKrawtchoukScale14 V.circ) t := by
        simp [w, Matrix.mulVec_mulVec]
    _ = traj14 V E_enc (g * effKrawtchoukScale14 V.circ) t := by rw [hinv, Matrix.one_mulVec]

set_option maxHeartbeats 400000 in
/-- **Exact Ideal Single-Particle Greater Green's Function Amplitude**:
    At `T = (π / 2) / (g * effKrawtchoukScale14 V.circ)`, applying `d_in†`, evolving under
    `H_res`, and applying `d_out` annihilates all `r < M` steps and all `w > 0` mirror branches,
    cancels the two `(-1)^n` Jordan–Wigner signs identically (`(-1)^n * (-1)^n = 1`), and returns
    `exp(-i ε(a_0) T) (-i)^M ⟨0^n | U_C | 0^n⟩`. -/
lemma ideal_green_function_14mode {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (k : Fin (modes14 n L_circ) → ℤ) (E_tot : ℤ)
    (hconst : ∀ r x, (∑ p : Fin (modes14 n L_circ), if enc14State V.circ r x p then k p else 0) = E_tot)
    (hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0))
    (hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0))
    (Δ_det : ℝ) (hΔ : 0 < Δ_det) (g : ℝ) (hg : 0 < g) :
    let M := totalSteps14 n L_circ
    let ε : Fin (modes14 n L_circ) → ℝ := fun p => (k p : ℝ) * Δ_det
    let H₀_diag : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ :=
      Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
    let H_res := H₀_diag + (g : ℂ) • resPart ε (fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ))
    let T : ℝ := (Real.pi / 2) / (g * effKrawtchoukScale14 V.circ)
    Complex.exp (I * ((fermiSeaEnergy ε (fermiSea14 n L_circ) * T : ℝ) : ℂ)) *
      @inner ℂ _ _ (fockBasisVec (fermiSea14 n L_circ))
        (Matrix.toEuclideanLin
          (jwAnnihilate (mainClkMode14 (Fin.last M)) * fockEvol H_res T *
           (jwAnnihilate (mainClkMode14 0))ᴴ)
          (fockBasisVec (fermiSea14 n L_circ))) =
    Complex.exp (-(I * ((ε (mainClkMode14 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
      circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) := by
  intro M ε H₀_diag H_res T
  set E_enc : ℝ := (E_tot : ℝ) * Δ_det
  set E_fs : ℝ := fermiSeaEnergy ε (fermiSea14 n L_circ)
  have hE_diff : E_enc - E_fs = ε (mainClkMode14 0) := by
    have h0 := fermiSeaEnergy_enc14State_eq V.circ k E_tot hconst Δ_det 0 (fun _ => false)
    dsimp only [E_enc, E_fs]; rw [← h0]; exact fermiSeaEnergy_enc14State_zero_sub_fs V.circ ε
  have hgT : g * effKrawtchoukScale14 V.circ * T = Real.pi / 2 :=
    mul_div_cancel₀ _ (ne_of_gt (mul_pos hg (effKrawtchoukScale14_pos V.circ)))
  have hkv_last : krawtchoukVec M (g * effKrawtchoukScale14 V.circ * T) (Fin.last M) = (-I) ^ M := by
    rw [hgT]; simp [krawtchoukVec, Real.cos_pi_div_two, Real.sin_pi_div_two, Nat.choose_self]
  have hd_out_traj : jwAnnihilate (mainClkMode14 (Fin.last M)) *ᵥ
      traj14 V E_enc (g * effKrawtchoukScale14 V.circ) T =
      (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) *
        ((-1 : ℂ) ^ n)) • (fockBasisVec (fermiSea14 n L_circ)).ofLp := by
    unfold traj14
    rw [Matrix.mulVec_sum, Finset.sum_eq_single (Fin.last M)]
    · rw [Matrix.mulVec_sum, Finset.sum_eq_single (fun _ : Fin n => false)]
      · rw [Matrix.mulVec_smul, d_out_mulVec_enc14State_last V.circ V.hn_pos (fun _ => false),
            if_pos rfl, smul_smul, hkv_last, dataState14_last V.circ V.hn_pos]
      · intro x _ hx
        rw [Matrix.mulVec_smul, d_out_mulVec_enc14State_last V.circ V.hn_pos x, if_neg hx, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.mulVec_smul, d_out_mulVec_enc14State_lt V.circ r (by have := r.isLt; have hne : r.val ≠ M := fun h => hr (Fin.ext h); omega) x, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hact :
      Matrix.toEuclideanLin
        (jwAnnihilate (mainClkMode14 (Fin.last M)) * fockEvol H_res T * (jwAnnihilate (mainClkMode14 0))ᴴ)
        (fockBasisVec (fermiSea14 n L_circ)) =
      (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)) •
        fockBasisVec (fermiSea14 n L_circ) := by
    ext cfg
    change ((jwAnnihilate (mainClkMode14 (Fin.last M)) * fockEvol H_res T *
        (jwAnnihilate (mainClkMode14 0))ᴴ) *ᵥ (fockBasisVec (fermiSea14 n L_circ)).ofLp) cfg = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        d_in_create_mulVec_fermiSea14 V.circ, Matrix.mulVec_smul,
        fockEvol_resPart_fixedImpurity14_mulVec_init V k E_tot hconst hk_2 hk_3 Δ_det hΔ g T,
        Matrix.mulVec_smul, hd_out_traj, smul_smul]
    have hsign : ((-1 : ℂ) ^ n) * (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) * ((-1 : ℂ) ^ n)) =
        Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) := by
      have hsq : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by rw [← mul_pow]; norm_num
      calc ((-1 : ℂ) ^ n) * (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
              circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) * ((-1 : ℂ) ^ n))
          = (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) * (Complex.exp (-(I * ((E_enc : ℂ) * (T : ℂ)))) * (-I) ^ M *
              circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [hsign]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hact, inner_smul_right]
  have hnorm1 : @inner ℂ _ _ (fockBasisVec (fermiSea14 n L_circ)) (fockBasisVec (fermiSea14 n L_circ)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_fockBasisVec]; simp
  rw [hnorm1, mul_one, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2; congr 1
  have hE_diffC : (E_enc : ℂ) - (E_fs : ℂ) = (ε (mainClkMode14 0) : ℂ) := by exact_mod_cast hE_diff
  push_cast
  linear_combination -(I * (T : ℂ)) * hE_diffC

/-! ## Part 8: End-to-End 14-Mode Single-Particle Greater Green's Function Theorems & Witness -/

lemma dressedAnnihilate_eta14C_12 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    dressedAnnihilate (eta14C C 12) = jwAnnihilate (mainClkMode14 (n := n) (L_circ := L_circ) 0) := by
  unfold dressedAnnihilate
  rw [Finset.sum_eq_single (mainClkMode14 0)]
  · simp [eta14C, eta14]
  · intro p _ hp; simp [eta14C, eta14, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma dressedAnnihilate_eta14C_13 {n L_circ : ℕ} (C : ValidBankedCircuit n L_circ) :
    dressedAnnihilate (eta14C C 13) = jwAnnihilate (mainClkMode14 (Fin.last (totalSteps14 n L_circ))) := by
  unfold dressedAnnihilate
  rw [Finset.sum_eq_single (mainClkMode14 (Fin.last (totalSteps14 n L_circ)))]
  · simp [eta14C, eta14]
  · intro p _ hp; simp [eta14C, eta14, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma norm_jwAnnihilate_le_one {N : ℕ} (p : Fin N) : ‖jwAnnihilate p‖ ≤ 1 := by
  have h := schur_test_opNorm_le (jwAnnihilate p) (R := 1) (C := 1) (by norm_num) (by norm_num)
    (jw_annihilate_row_col_l1 p).1 (jw_annihilate_row_col_l1 p).2
  simpa using h

private lemma norm_jwCreate_le_one {N : ℕ} (p : Fin N) : ‖(jwAnnihilate p)ᴴ‖ ≤ 1 := by
  have hrow : ∀ a, ∑ b, ‖(jwAnnihilate p)ᴴ a b‖ ≤ 1 := fun a => by
    simpa [Matrix.conjTranspose_apply, norm_star] using (jw_annihilate_row_col_l1 p).2 a
  have hcol : ∀ b, ∑ a, ‖(jwAnnihilate p)ᴴ a b‖ ≤ 1 := fun b => by
    simpa [Matrix.conjTranspose_apply, norm_star] using (jw_annihilate_row_col_l1 p).1 b
  have h := schur_test_opNorm_le (jwAnnihilate p)ᴴ (R := 1) (C := 1) (by norm_num) (by norm_num) hrow hcol
  simpa using h

private lemma resPart14_isHermitian {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (hM : M.IsHermitian) :
    (resPart ε M).IsHermitian := by
  ext a b
  change star (resPart ε M b a) = resPart ε M a b
  simp only [resPart, Matrix.of_apply]
  by_cases h : fermiSeaEnergy ε b = fermiSeaEnergy ε a
  · rw [if_pos h, if_pos h.symm]
    have := congrFun (congrFun hM.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

private lemma resPart14_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖resPart ε M a b‖ ≤ ‖M a b‖ := by
  simp only [resPart, Matrix.of_apply]; split_ifs <;> simp

private lemma offResPart14_norm_le {N : ℕ} (ε : Fin N → ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (a b : Fin N → Bool) :
    ‖offResPart ε M a b‖ ≤ ‖M a b‖ := by
  simp only [offResPart, Matrix.of_apply]; split_ifs <;> simp

set_option maxHeartbeats 600000 in
/-- **Theorem 8 (14-Mode Impurity, Filled Fermi Sea, Single-Particle Greater Green's Function Readout)**:
    For ANY `ValidFourteenModeCircuit n L_circ` `V`, ANY detuning scale `Δ_det > 0`, ANY target
    precision `0 < η_err ≤ 1`, and ANY Fock unitary `U`:
    1. There exist signed integer dressed energies `k : Fin N → ℤ` with:
       - `k (resMode14 j) ≤ -1` for all `j : Fin n` (negative-energy filled reservoir modes),
       - `1 ≤ k p` for every other mode `p` (positive-energy qubit, mirror, clock, and localized modes),
       - explicit polynomial bound `|k p| ≤ (4*n + 4) * (N^4 + N^6 + 2)`,
       making `|FS⟩ = fermiSea14 n L_circ` (`n` fermions) the unique ground state of `H_0` with gap `≥ Δ_det`.
    2. There exists an **exact 14-channel disjoint star-graph single-particle Hamiltonian `h_quad`**
       with zero bath–bath couplings, zero inter-impurity couplings, and **strictly unhybridized
       readout modes** `d_in = c̃_{a_0}` (`impIdx 12 = mainClkMode14 0`) and
       `d_out = c̃_{a_{M,0}}` (`impIdx 13 = mainClkMode14 (Fin.last M)`).
    3. The 14-mode bare interaction `fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)`
       is Hermitian and **annihilates the filled `n`-particle Fermi sea `|FS⟩` identically**.
    4. With `d_in_bare = U * dressedAnnihilate (eta14C V.circ 12) * Uᴴ` and
       `d_out_bare = U * dressedAnnihilate (eta14C V.circ 13) * Uᴴ`, there exist explicit
       `β > 0`, `g > 0`, `T = (π / 2) / (g * effKrawtchoukScale14 V.circ)` such that the **actual
       single-particle greater Green's function**
       `G^>_{out,in}(T) = Tr(ρ_β(H_bare) e^{i H_bare T} d_out_bare e^{-i H_bare T} d_in_bare†)`
       satisfies
       `‖G^>_{out,in}(T) - e^{-i ε(a_0) T} (-i)^M ⟨0^n | U_C | 0^n⟩‖ ≤ η_err`. -/
theorem theorem_eight_14mode_green_function_closure
    {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    {Δ_det η_err : ℝ} (hΔ : 0 < Δ_det) (hη_pos : 0 < η_err) (hη_le : η_err ≤ 1)
    (U : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := modes14 n L_circ
    let M := totalSteps14 n L_circ
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ j : Fin n, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin n, p ≠ resMode14 j) → 1 ≤ k p) ∧
      (∀ p : Fin N, |k p| ≤ ((4 * n + 4 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      fermiSeaConfig ε = fermiSea14 n L_circ ∧
      (∀ c : Fin N → Bool, c ≠ fermiSea14 n L_circ →
        fermiSeaEnergy ε (fermiSea14 n L_circ) + Δ_det ≤ fermiSeaEnergy ε c) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = eta14C V.circ α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 14, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      impIdx 12 = mainClkMode14 0 ∧
      (∀ j : Fin N, j ≠ mainClkMode14 0 → h_quad (mainClkMode14 0) j = 0) ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      (∀ j : Fin N, j ≠ mainClkMode14 (Fin.last M) → h_quad (mainClkMode14 (Fin.last M)) j = 0) ∧
      fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ) *ᵥ
        (fockBasisVec (fermiSea14 n L_circ)).ofLp = 0 ∧
      0 < β ∧ β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = (2 / η_err) * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale14 V.circ)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale14 V.circ) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      let W_bare := U * ((g : ℂ) • fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let d_in_bare := U * dressedAnnihilate (eta14C V.circ 12) * Uᴴ
      let d_out_bare := U * dressedAnnihilate (eta14C V.circ 13) * Uᴴ
      let G_gt := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * d_out_bare * fockEvol H_bare T * d_in_bareᴴ)).trace
      ‖G_gt -
        Complex.exp (-(I * ((ε (mainClkMode14 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
          circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false)‖ ≤ η_err := by
  intro N M
  have hM_pos : 0 < M := by dsimp [M, totalSteps14]; have := V.hn_pos; omega
  -- 1. Polynomial non-resonant signed integer energies (negative on h_j, positive elsewhere)
  obtain ⟨k, E_tot, hk_neg, hk_pos, hk_bnd, hconst, hk_2_raw, hk_3_raw⟩ :=
    exists_nonresonant_14mode_int_energies V.circ
  have hk_2 : ∀ p1 q1 p2 q2,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false) →
      ((k p1 - k q1) + (k p2 - k q2) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            (modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) = 0) :=
    fun p1 q1 p2 q2 h => hk_2_raw p1 q1 p2 q2 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hk_3 : ∀ p1 q1 p2 q2 p3 q3,
      (isClkChannelMode14 p1 = true ∧ isClkChannelMode14 q1 = true ∧
       isClkChannelMode14 p2 = false ∧ isClkChannelMode14 q2 = false ∧
       isClkChannelMode14 p3 = false ∧ isClkChannelMode14 q3 = false) →
      ((k p1 - k q1) + ((k p2 - k q2) + (k p3 - k q3)) = 0 ↔
       ∀ i, (modeLinForm14 V.circ p1 i - modeLinForm14 V.circ q1 i) +
            ((modeLinForm14 V.circ p2 i - modeLinForm14 V.circ q2 i) +
             (modeLinForm14 V.circ p3 i - modeLinForm14 V.circ q3 i)) = 0) :=
    fun p1 q1 p2 q2 p3 q3 h => hk_3_raw p1 q1 p2 q2 p3 q3 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  set ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
  -- 2. Filled Fermi sea ground-state characterization and gap ≥ Δ_det
  have hfs_eq : fermiSeaConfig ε = fermiSea14 n L_circ := by
    ext p
    rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨kk, w, rfl⟩ | ⟨α, rfl⟩
    · have hlt : ε (resMode14 j) < 0 := by
        have h1 : (k (resMode14 j) : ℝ) ≤ -1 := by exact_mod_cast hk_neg j
        dsimp only [ε]; nlinarith
      simp [fermiSeaConfig, fermiSea14_resMode14, hlt]
    · have hge : 0 < ε (mirMode14 j) := by
        have h1 : (1 : ℝ) ≤ (k (mirMode14 j) : ℝ) := by
          exact_mod_cast hk_pos (mirMode14 j) (fun j' h => by
            have := congrArg Fin.val h; simp only [mirMode14, resMode14] at this
            have hmod := congrArg (· % qBlockSize14 L_circ) this
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold qBlockSize14; omega),
                Nat.mul_mod_left] at hmod; omega)
        dsimp only [ε]; nlinarith
      simp [fermiSeaConfig, fermiSea14_mirMode14, not_lt.mpr (le_of_lt hge)]
    · have hge : 0 < ε (qMode14 j m rail) := by
        have h1 : (1 : ℝ) ≤ (k (qMode14 j m rail) : ℝ) := by
          exact_mod_cast hk_pos (qMode14 j m rail) (fun j' h => by
            have := congrArg Fin.val h; simp only [qMode14, resMode14] at this
            have hmod := congrArg (· % qBlockSize14 L_circ) this
            have hoff : 2 + 2 * m.val + (if rail then 1 else 0) < qBlockSize14 L_circ := by
              unfold qBlockSize14; cases rail <;> simp <;> omega
            have hrew : j.val * qBlockSize14 L_circ + 2 + 2 * m.val + (if rail then 1 else 0) =
                qBlockSize14 L_circ * j.val + (2 + 2 * m.val + (if rail then 1 else 0)) := by ring
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff, Nat.mul_mod_left] at hmod
            cases rail <;> simp at hmod <;> omega)
        dsimp only [ε]; nlinarith
      simp [fermiSeaConfig, fermiSea14_qMode14, not_lt.mpr (le_of_lt hge)]
    · have hge : 0 < ε (mainClkMode14 r) := by
        have h1 : (1 : ℝ) ≤ (k (mainClkMode14 r) : ℝ) := by
          exact_mod_cast hk_pos (mainClkMode14 r) (fun j' h => by
            have hlt := resMode14_lt (L_circ := L_circ) j'; rw [← h] at hlt; simp only [mainClkMode14] at hlt; omega)
        dsimp only [ε]; nlinarith
      rw [fermiSeaConfig, fermiSea14_ge_false (mainClkMode14 r) (by simp only [mainClkMode14]; omega)]
      simp [not_lt.mpr (le_of_lt hge)]
    · have hge : 0 < ε (mirClkMode14 kk w) := by
        have h1 : (1 : ℝ) ≤ (k (mirClkMode14 kk w) : ℝ) := by
          exact_mod_cast hk_pos (mirClkMode14 kk w) (fun j' h => by
            have hlt := resMode14_lt (L_circ := L_circ) j'; rw [← h] at hlt; simp only [mirClkMode14] at hlt; omega)
        dsimp only [ε]; nlinarith
      rw [fermiSeaConfig, fermiSea14_ge_false (mirClkMode14 kk w) (by simp only [mirClkMode14]; omega)]
      simp [not_lt.mpr (le_of_lt hge)]
    · have hge : 0 < ε (locMode14 α) := by
        have h1 : (1 : ℝ) ≤ (k (locMode14 α) : ℝ) := by
          exact_mod_cast hk_pos (locMode14 α) (fun j' h => by
            have hlt := resMode14_lt (L_circ := L_circ) j'; rw [← h] at hlt; simp only [locMode14] at hlt; omega)
        dsimp only [ε]; nlinarith
      rw [fermiSeaConfig, fermiSea14_ge_false (locMode14 α) (by simp only [locMode14]; omega)]
      simp [not_lt.mpr (le_of_lt hge)]
  have hε_abs : ∀ p : Fin N, Δ_det ≤ |ε p| := by
    intro p
    by_cases hres : ∃ j : Fin n, p = resMode14 j
    · obtain ⟨j, rfl⟩ := hres
      have h1 : (k (resMode14 j) : ℝ) ≤ -1 := by exact_mod_cast hk_neg j
      have hneg : ε (resMode14 j) ≤ -Δ_det := by dsimp only [ε]; nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · push_neg at hres
      have h1 : (1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hk_pos p hres
      have hpos : Δ_det ≤ ε p := by dsimp only [ε]; nlinarith
      rw [abs_of_pos (lt_of_lt_of_le hΔ hpos)]; exact hpos
  have hgap : ∀ c : Fin N → Bool, c ≠ fermiSea14 n L_circ →
      fermiSeaEnergy ε (fermiSea14 n L_circ) + Δ_det ≤ fermiSeaEnergy ε c := by
    intro c hc
    rw [← hfs_eq] at hc ⊢
    exact fermiSea_energy_gap ε hε_abs c hc
  -- 3. Exact 14-channel disjoint star-graph with strictly unhybridized d_in and d_out
  obtain ⟨impIdx, W_sp, h_quad, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm, hWsp_eta, _,
      hbb_zero, hii_zero, hsing⟩ :=
    exists_disjoint_star_graph_channels_14 ε (chan14 V.circ) (eta14 V.circ)
      (eta14_supp V.circ hM_pos) (eta14_unit V.circ) (chan14_nonempty V.circ hM_pos)
  obtain ⟨himp12, hquad12⟩ := hsing 12 (mainClkMode14 0) (chan14_eq_12_iff V.circ)
  obtain ⟨himp13, hquad13⟩ := hsing 13 (mainClkMode14 (Fin.last M)) (chan14_eq_13_iff V.circ hM_pos)
  -- 4. Fermi-sea annihilation of fixedImpurity14
  have hdisj : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ (q : Fin 14), (q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 12 ∧ q ≠ 13) →
      ∀ p : Fin N, eta14C V.circ c p ≠ 0 → eta14C V.circ q p = 0 := by
    intro c hc q hq p hp
    have hcp : chan14 V.circ p = c := by by_contra hne; exact hp (by simp [eta14C, eta14_supp V.circ hM_pos c p hne])
    have hqp : chan14 V.circ p ≠ q := by
      rw [hcp]; intro heq; subst heq
      rcases hc with rfl | rfl | rfl | rfl; exact hq.1 rfl; exact hq.2.1 rfl; exact hq.2.2.1 rfl; exact hq.2.2.2 rfl
    simp [eta14C, eta14_supp V.circ hM_pos q p hqp]
  have hfs_zero : ∀ (c : Fin 14), (c = 4 ∨ c = 5 ∨ c = 12 ∨ c = 13) →
      ∀ p : Fin N, fermiSea14 n L_circ p = true → eta14C V.circ c p = 0 := by
    intro c hc p hp
    have hcp : chan14 V.circ p ≠ c := by
      rcases mode14_cases p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, m, rail, rfl⟩ | ⟨r, rfl⟩ | ⟨kk, w, rfl⟩ | ⟨α, rfl⟩
      · rw [chan14_resMode14]; rcases hc with rfl | rfl | rfl | rfl <;> decide
      · rw [fermiSea14_mirMode14] at hp; cases hp
      · rw [fermiSea14_qMode14] at hp; cases hp
      · rw [fermiSea14_ge_false _ (by simp [mainClkMode14])] at hp; cases hp
      · rw [fermiSea14_ge_false _ (by simp only [mirClkMode14]; omega)] at hp; cases hp
      · rw [fermiSea14_ge_false _ (by simp only [locMode14]; omega)] at hp; cases hp
    simp [eta14C, eta14_supp V.circ hM_pos c p hcp]
  have hW0_ann : fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ) *ᵥ
      (fockBasisVec (fermiSea14 n L_circ)).ofLp = 0 :=
    fixedImpurity14_annihilates_fermiSea (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)
      (fermiSea14 n L_circ) hdisj hfs_zero
  -- 5. Explicit β, g, T
  set C_card : ℝ := (Fintype.card (Fin N → Bool) : ℝ)
  have hC_card_eq : C_card = (2 : ℝ) ^ N := by
    simp only [C_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hC_pos : (0 : ℝ) < 6 * (C_card + 1) / η_err := by positivity
  set β : ℝ := (Real.log (6 * (C_card + 1) / η_err) + 1) / Δ_det
  have hlog_nn : 0 ≤ Real.log (6 * (C_card + 1) / η_err) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hη_pos]
    have h1 : (0 : ℝ) ≤ C_card := Nat.cast_nonneg _; nlinarith
  have hβ_pos : 0 < β := div_pos (by linarith) hΔ
  have hβ_le : β ≤ ((N : ℝ) + 4 + Real.log (1 / η_err)) / Δ_det := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hΔ)
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h6_le : 6 * (C_card + 1) / η_err ≤ 12 * (2 : ℝ) ^ N * (1 / η_err) := by
      rw [hC_card_eq, div_eq_mul_inv, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
    have hlog_le : Real.log (6 * (C_card + 1) / η_err) ≤
        Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by
      calc Real.log (6 * (C_card + 1) / η_err)
          ≤ Real.log (12 * (2 : ℝ) ^ N * (1 / η_err)) := Real.log_le_log hC_pos h6_le
        _ = Real.log (12 * (2 : ℝ) ^ N) + Real.log (1 / η_err) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log 12 + Real.log ((2 : ℝ) ^ N) + Real.log (1 / η_err) := by rw [Real.log_mul (by norm_num) (by positivity)]
        _ = Real.log 12 + (N : ℝ) * Real.log 2 + Real.log (1 / η_err) := by rw [Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog12_le : Real.log 12 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      rw [← Real.exp_nat_mul] at he3; norm_num at he3 ⊢; linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith
  set effSc : ℝ := effKrawtchoukScale14 V.circ
  have heff_pos : 0 < effSc := effKrawtchoukScale14_pos V.circ
  set B_0 : ℝ := 2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by dsimp [N, modes14]; omega
    exact_mod_cast this
  have hB0_pos : 0 < B_0 := by positivity
  set D_g : ℝ := 2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)
  have hDg_pos : 0 < D_g := by positivity
  set g : ℝ := (η_err / 2) / D_g
  have hg_pos : 0 < g := div_pos (half_pos hη_pos) hDg_pos
  have hinv_g : 1 / g = (2 / η_err) * D_g := by dsimp only [g]; field_simp
  set T : ℝ := (Real.pi / 2) / (g * effSc)
  have hT_pos : 0 < T := div_pos (half_pos Real.pi_pos) (mul_pos hg_pos heff_pos)
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_neg, hk_pos, hk_bnd, hfs_eq, hgap, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    fun α p => by simpa [eta14C] using hWsp_eta α p, hbb_zero, hii_zero,
    himp12, hquad12, himp13, hquad13, hW0_ann, hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, rfl, ?_⟩
  intro E H₀_diag W_bare H_bare d_in_bare d_out_bare G_gt
  -- 6. Apply theorem_eight_bare_basis_rwa_assembly with A_bare = d_out_bare, B_bare = d_in_bareᴴ
  set W0 := fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)
  set W_dr : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • W0
  set W_res : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • resPart ε W0
  set W_off : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (g : ℂ) • offResPart ε W0
  have hW0_herm : W0.IsHermitian := fixedImpurity14_isHermitian (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)
  have hWdr_herm : W_dr.IsHermitian := by
    show ((g : ℂ) • W0)ᴴ = (g : ℂ) • W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hW0_herm.eq]
  have hW_herm : W_bare.IsHermitian := by
    show (U * W_dr * Uᴴ)ᴴ = U * W_dr * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hWdr_herm.eq, Matrix.mul_assoc]
  have hWres_herm : W_res.IsHermitian := by
    show ((g : ℂ) • resPart ε W0)ᴴ = (g : ℂ) • resPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (resPart14_isHermitian ε W0 hW0_herm).eq]
  have hWoff_herm : W_off.IsHermitian := by
    show ((g : ℂ) • offResPart ε W0)ᴴ = (g : ℂ) • offResPart ε W0
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (offResPart_isHermitian ε hW0_herm).eq]
  have hconj_W : Uᴴ * W_bare * U = W_dr := by
    calc Uᴴ * (U * W_dr * Uᴴ) * U = (Uᴴ * U) * W_dr * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = W_dr := by rw [hU2]; simp
  have hconj_out : Uᴴ * d_out_bare * U = jwAnnihilate (mainClkMode14 (Fin.last M)) := by
    calc Uᴴ * (U * dressedAnnihilate (eta14C V.circ 13) * Uᴴ) * U
        = (Uᴴ * U) * dressedAnnihilate (eta14C V.circ 13) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = dressedAnnihilate (eta14C V.circ 13) := by rw [hU2]; simp
      _ = jwAnnihilate (mainClkMode14 (Fin.last M)) := dressedAnnihilate_eta14C_13 V.circ
  have hconj_in : Uᴴ * d_in_bareᴴ * U = (jwAnnihilate (mainClkMode14 0))ᴴ := by
    have hd_adj : d_in_bareᴴ = U * (dressedAnnihilate (eta14C V.circ 12))ᴴ * Uᴴ := by
      dsimp only [d_in_bare]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hd_adj]
    calc Uᴴ * (U * (dressedAnnihilate (eta14C V.circ 12))ᴴ * Uᴴ) * U
        = (Uᴴ * U) * (dressedAnnihilate (eta14C V.circ 12))ᴴ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = (dressedAnnihilate (eta14C V.circ 12))ᴴ := by rw [hU2]; simp
      _ = (jwAnnihilate (mainClkMode14 0))ᴴ := by rw [dressedAnnihilate_eta14C_12 V.circ]
  have hU_norm : ‖U‖ ≤ 1 := norm_unitary_le_one U hU2
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := norm_unitary_le_one Uᴴ (by simpa using hU1)
  have hA_norm : ‖d_out_bare‖ ≤ 1 := by
    dsimp only [d_out_bare]; rw [dressedAnnihilate_eta14C_13 V.circ]
    calc ‖U * jwAnnihilate (mainClkMode14 (Fin.last M)) * Uᴴ‖
        ≤ ‖U * jwAnnihilate (mainClkMode14 (Fin.last M))‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖jwAnnihilate (mainClkMode14 (Fin.last M))‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_jwAnnihilate_le_one _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hB_norm : ‖d_in_bareᴴ‖ ≤ 1 := by
    have hd_adj : d_in_bareᴴ = U * (jwAnnihilate (mainClkMode14 0))ᴴ * Uᴴ := by
      dsimp only [d_in_bare]; rw [dressedAnnihilate_eta14C_12 V.circ,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hd_adj]
    calc ‖U * (jwAnnihilate (mainClkMode14 0))ᴴ * Uᴴ‖
        ≤ ‖U * (jwAnnihilate (mainClkMode14 0))ᴴ‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖(jwAnnihilate (mainClkMode14 0))ᴴ‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hU_norm (norm_jwCreate_le_one _) (norm_nonneg _) (by norm_num))
          hUh_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hW_ann : (Uᴴ * W_bare * U) *ᵥ (fockBasisVec (fermiSea14 n L_circ)).ofLp = 0 := by
    rw [hconj_W, Matrix.smul_mulVec, hW0_ann, smul_zero]
  have hsplit_W : Uᴴ * W_bare * U = W_res + W_off := by
    rw [hconj_W]; dsimp only [W_dr, W_res, W_off]; rw [← smul_add, resPart_add_offResPart]
  -- Row/col L1 bounds on W0, W_res, W_off via Cauchy-Schwarz and Schur test
  have hη_l1_le : ∀ α : Fin 14, ∑ p : Fin N, ‖eta14C V.circ α p‖ ≤ Real.sqrt (N : ℝ) := by
    intro α
    have hcs : (∑ p : Fin N, ‖eta14C V.circ α p‖) ^ 2 ≤
        ((Finset.univ : Finset (Fin N)).card : ℝ) * ∑ p : Fin N, ‖eta14C V.circ α p‖ ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun p => ‖eta14C V.circ α p‖)
    have hsq1 : ∑ p : Fin N, ‖eta14C V.circ α p‖ ^ 2 = 1 := by
      have h2 : ∑ p : Fin N, ‖eta14C V.circ α p‖ ^ 2 = ∑ p : Fin N, (eta14 V.circ α p) ^ 2 :=
        Finset.sum_congr rfl fun p _ => by simp [eta14C, Complex.norm_real, sq_abs]
      rw [h2, eta14_unit V.circ α]
    have hcs' : (∑ p : Fin N, ‖eta14C V.circ α p‖) ^ 2 ≤ (N : ℝ) := by
      simpa [hsq1, Finset.card_univ, Fintype.card_fin] using hcs
    have hnn : 0 ≤ ∑ p : Fin N, ‖eta14C V.circ α p‖ := Finset.sum_nonneg fun p _ => norm_nonneg _
    rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hcs'
  have huin_abs : |uIn14 V.circ| ≤ 1 := by
    have ⟨h1, h2⟩ := uIn14_bounds V.circ; rw [abs_of_pos h1]; linarith
  have huout_abs : |uOut14 V.circ| ≤ 1 := by
    have ⟨h1, h2⟩ := uOut14_bounds V.circ; rw [abs_of_pos h1]; linarith
  have hW0_l1_raw := fixedImpurity14_row_col_l1 huin_abs huout_abs (eta14C V.circ) (Real.sqrt_nonneg (N : ℝ)) hη_l1_le
  have hB0_eq : 2 * (Real.sqrt (N : ℝ)) ^ 2 * (30 * (Real.sqrt (N : ℝ)) ^ 2 + 4 * (Real.sqrt (N : ℝ)) ^ 4) = B_0 := by
    have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
    have h4 : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    rw [hsq, h4]
  have hW0_l1 : (∀ a, ∑ b, ‖W0 a b‖ ≤ B_0) ∧ (∀ b, ∑ a, ‖W0 a b‖ ≤ B_0) := by
    rw [← hB0_eq]; exact hW0_l1_raw
  have hW0_norm : ‖W0‖ ≤ B_0 := by
    have h := schur_test_opNorm_le W0 (R := B_0) (C := B_0) (le_of_lt hB0_pos) (le_of_lt hB0_pos) hW0_l1.1 hW0_l1.2
    simpa [Real.sqrt_mul_self (le_of_lt hB0_pos)] using h
  have hWbare_norm : ‖W_bare‖ ≤ B_0 * g := by
    calc ‖U * ((g : ℂ) • W0) * Uᴴ‖
        ≤ ‖U * ((g : ℂ) • W0)‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖(g : ℂ) • W0‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (g * B_0)) * 1 := by
          refine mul_le_mul (mul_le_mul hU_norm ?_ (norm_nonneg _) (by norm_num)) hUh_norm (norm_nonneg _) (by positivity)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
          exact mul_le_mul_of_nonneg_left hW0_norm (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_row : ∀ a, ∑ b, ‖W_res a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_res a b‖
        = g * ∑ b, ‖resPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_res, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => resPart14_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_col : ∀ b, ∑ a, ‖W_res a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_res a b‖
        = g * ∑ a, ‖resPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_res, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => resPart14_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWres_norm : ‖W_res‖ ≤ B_0 * g := by
    have h := schur_test_opNorm_le W_res (R := B_0 * g) (C := B_0 * g) (by positivity) (by positivity) hWres_row hWres_col
    simpa [Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ B_0 * g)] using h
  have hWoff_row : ∀ a, ∑ b, ‖W_off a b‖ ≤ B_0 * g := fun a => by
    calc ∑ b, ‖W_off a b‖
        = g * ∑ b, ‖offResPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            simp [W_off, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ b, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => offResPart14_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.1 a) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_col : ∀ b, ∑ a, ‖W_off a b‖ ≤ B_0 * g := fun b => by
    calc ∑ a, ‖W_off a b‖
        = g * ∑ a, ‖offResPart ε W0 a b‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            simp [W_off, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hg_pos)]
      _ ≤ g * ∑ a, ‖W0 a b‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => offResPart14_norm_le ε W0 a b) (le_of_lt hg_pos)
      _ ≤ g * B_0 := mul_le_mul_of_nonneg_left (hW0_l1.2 b) (le_of_lt hg_pos)
      _ = B_0 * g := by ring
  have hWoff_det : ∀ a b, W_off a b ≠ 0 → Δ_det ≤ |E a - E b| := by
    intro a b hab
    have hab0 : offResPart ε W0 a b ≠ 0 := fun h0 => hab (by simp [W_off, h0])
    exact offResPart_detuned_of_int_spectrum k hΔ W0 a b hab0
  have hOneNorm : ‖(1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)‖ ≤ 1 := norm_unitary_le_one 1 (by simp)
  have hbase := theorem_eight_bare_basis_rwa_assembly U hU1 hU2 E (fermiSea14 n L_circ)
    (le_of_lt hβ_pos) hΔ hgap
    W_bare d_out_bare d_in_bareᴴ hW_herm hA_norm hB_norm hW_ann
    (M := 1) (fun _ => T) (fun _ => le_of_lt hT_pos)
    (fun _ => W_res) (fun _ => W_off) (fun _ => hWres_herm) (fun _ => hWoff_herm)
    (fun _ => hsplit_W)
    (fun _ => B_0 * g) (fun _ => by positivity)
    (fun _ a b h => hWoff_det a b h) (fun _ a => hWoff_row a) (fun _ b => hWoff_col b)
    (fun _ => 1) (fun _ => hOneNorm) (fun _ => by simp) (by simp)
  have hA_ideal_eq :
      Complex.exp (I * ((E (fermiSea14 n L_circ) * (∑ _ : Fin 1, T) : ℝ) : ℂ)) *
        @inner ℂ _ _ (fockBasisVec (fermiSea14 n L_circ))
          (Matrix.toEuclideanLin
            ((Uᴴ * d_out_bare * U) * gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) * (Uᴴ * d_in_bareᴴ * U))
            (fockBasisVec (fermiSea14 n L_circ))) =
      Complex.exp (-(I * ((ε (mainClkMode14 0) : ℂ) * (T : ℂ)))) * (-I) ^ M *
        circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) := by
    have hgp1 : gateProd 1 (fun _ => fockEvol (H₀_diag + W_res) T) = fockEvol (H₀_diag + W_res) T := by simp [gateProd]
    have hsum1 : (∑ _ : Fin 1, T) = T := by simp
    rw [hsum1, hgp1, hconj_out, hconj_in]
    exact ideal_green_function_14mode V k E_tot hconst hk_2 hk_3 Δ_det hΔ g hg_pos
  dsimp only at hbase
  rw [hA_ideal_eq] at hbase
  have hsum1 : (∑ _ : Fin 1, T) = T := by simp
  simp only [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at hbase
  have hterm2 : 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det)) ≤ η_err / 3 := by
    have hβΔ : β * Δ_det = Real.log (6 * (C_card + 1) / η_err) + 1 := div_mul_cancel₀ _ (ne_of_gt hΔ)
    have hexp : Real.exp (-(β * Δ_det)) ≤ 1 / (6 * (C_card + 1) / η_err) := by
      rw [hβΔ, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hC_pos]
      have he : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      calc (6 * (C_card + 1) / η_err)⁻¹ * Real.exp (-1)
          ≤ (6 * (C_card + 1) / η_err)⁻¹ * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ = 1 / (6 * (C_card + 1) / η_err) := by rw [mul_one, one_div]
    have hcard_le : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ C_card + 1 := by
      have h1 : ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card (Fin N → Bool)) 1
      dsimp only [C_card]; linarith
    calc 2 * ((Fintype.card (Fin N → Bool) - 1 : ℕ) : ℝ) * Real.exp (-(β * Δ_det))
        ≤ 2 * (C_card + 1) * (1 / (6 * (C_card + 1) / η_err)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = η_err / 3 := by
          have hne : C_card + 1 ≠ 0 := by positivity
          field_simp; ring
  have hterm13 :
      2 * β * ‖W_bare‖ +
      (2 * (B_0 * g / Δ_det) + T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))) ≤ η_err / 2 := by
    have h1 : 2 * β * ‖W_bare‖ ≤ 2 * B_0 * β * g := by
      calc 2 * β * ‖W_bare‖ ≤ 2 * β * (B_0 * g) := mul_le_mul_of_nonneg_left hWbare_norm (by positivity)
        _ = 2 * B_0 * β * g := by ring
    have h3 : T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g)) ≤ ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by
      have hTg : T * g = (Real.pi / 2) / effSc := by dsimp only [T]; field_simp
      have hinner : 2 * ‖W_res‖ + B_0 * g ≤ 3 * B_0 * g := by linarith
      calc T * (B_0 * g / Δ_det * (2 * ‖W_res‖ + B_0 * g))
          ≤ T * (B_0 * g / Δ_det * (3 * B_0 * g)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (le_of_lt hT_pos)
        _ = (T * g) * (3 * B_0 ^ 2 / Δ_det) * g := by ring
        _ = ((Real.pi / 2) / effSc) * (3 * B_0 ^ 2 / Δ_det) * g := by rw [hTg]
        _ = ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g := by ring
    have hsum_Dg : 2 * B_0 * β * g + (2 * (B_0 * g / Δ_det) + ((3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effSc)) * g) = D_g * g := by
      dsimp only [D_g]; ring
    have hDg_g : D_g * g = η_err / 2 := mul_div_cancel₀ _ (ne_of_gt hDg_pos)
    linarith
  linarith

set_option maxHeartbeats 600000 in
/-- **BQP Single-Particle Greater Green's Function Readout Theorem (Polynomial Bounds + `±7/30` Gap)**:
    For any balanced `ValidFourteenModeCircuit n L_circ` with `⟨0^n | U_C | 0^n⟩ = 1 - 2 p_acc`,
    instantiating `theorem_eight_14mode_green_function_closure` at `η_err = 1/10` gives:
    - `|Re (i^M * e^{i ε(a_0) T} * G^>_{out,in}(T)) - (1 - 2 * p_acc)| ≤ 1 / 10`,
    - YES/NO separation `2/3 ≤ p_acc → r ≤ -7/30` and `p_acc ≤ 1/3 → 7/30 ≤ r`,
    - explicit polynomial upper bounds on `|k p|`, `β`, `1 / effKrawtchoukScale14 V.circ`, `1 / g`, and `T`. -/
theorem theorem_eight_14mode_bqp_green_function_readout
    {n L_circ : ℕ} (V : ValidFourteenModeCircuit n L_circ)
    (p_acc : ℝ)
    (hamp : circuitPrefixU V.circ (Fin.last L_circ) (fun _ => false) (fun _ => false) = ((1 - 2 * p_acc : ℝ) : ℂ))
    (hbal : ∀ k : ℕ, 2 * k ≤ L_circ → |czImbalance V.circ k| ≤ 1)
    {Δ_det : ℝ} (hΔ : 0 < Δ_det)
    (U : Matrix (Fin (modes14 n L_circ) → Bool) (Fin (modes14 n L_circ) → Bool) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let N := modes14 n L_circ
    let M := totalSteps14 n L_circ
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ j : Fin n, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin n, p ≠ resMode14 j) → 1 ≤ k p) ∧
      (∀ p : Fin N, |k p| ≤ ((4 * n + 4 : ℕ) : ℤ) * ((N ^ 4 + N ^ 6 + 2 : ℕ) : ℤ)) ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ) * Δ_det
      fermiSeaConfig ε = fermiSea14 n L_circ ∧
      (∀ c : Fin N → Bool, c ≠ fermiSea14 n L_circ →
        fermiSeaEnergy ε (fermiSea14 n L_circ) + Δ_det ≤ fermiSeaEnergy ε c) ∧
      Function.Injective impIdx ∧
      W_spᴴ * W_sp = 1 ∧ W_sp * W_spᴴ = 1 ∧
      h_quad = W_sp * Matrix.diagonal (fun p => (ε p : ℂ)) * W_spᴴ ∧
      h_quad.IsHermitian ∧
      (∀ α p, W_sp (impIdx α) p = eta14C V.circ α p) ∧
      (∀ i j : Fin N, i ≠ j → (∀ α, i ≠ impIdx α) → (∀ β_, j ≠ impIdx β_) → h_quad i j = 0) ∧
      (∀ α β_ : Fin 14, α ≠ β_ → h_quad (impIdx α) (impIdx β_) = 0) ∧
      impIdx 12 = mainClkMode14 0 ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ) *ᵥ
        (fockBasisVec (fermiSea14 n L_circ)).ofLp = 0 ∧
      0 < β ∧ β ≤ ((N : ℝ) + 7) / Δ_det ∧
      1 / effKrawtchoukScale14 V.circ ≤
        4 * ((n + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 4 * ((8 * n * (L_circ + 1) + 8 * n + 4 : ℕ) : ℝ) ^ 6 ∧
      let B_0 : ℝ := 2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)
      0 < g ∧ 1 / g = 20 * (2 * B_0 * β + 2 * B_0 / Δ_det + (3 * Real.pi / 2) * B_0 ^ 2 / (Δ_det * effKrawtchoukScale14 V.circ)) ∧
      0 < T ∧ T = (Real.pi / 2) / (g * effKrawtchoukScale14 V.circ) ∧
      let E : (Fin N → Bool) → ℝ := fermiSeaEnergy ε
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (E c : ℂ))
      let W_bare := U * ((g : ℂ) • fixedImpurity14 (uIn14 V.circ) (uOut14 V.circ) (eta14C V.circ)) * Uᴴ
      let H_bare := U * H₀_diag * Uᴴ + W_bare
      let d_in_bare := U * dressedAnnihilate (eta14C V.circ 12) * Uᴴ
      let d_out_bare := U * dressedAnnihilate (eta14C V.circ 13) * Uᴴ
      let G_gt := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * d_out_bare * fockEvol H_bare T * d_in_bareᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (mainClkMode14 0) : ℂ) * (T : ℂ))) * G_gt).re
      |r - (1 - 2 * p_acc)| ≤ 1 / 10 ∧
      (2 / 3 ≤ p_acc → r ≤ -(7 / 30)) ∧ (p_acc ≤ 1 / 3 → 7 / 30 ≤ r) := by
  intro N M
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_neg, hk_pos, hk_bnd, hfs_eq, hgap, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    hWsp_eta, hbb_zero, hii_zero, himp12, _, himp13, _, hW0_ann,
    hβ_pos, hβ_le, hg_pos, hinv_g, hT_pos, hT_eq, herr⟩ :=
    theorem_eight_14mode_green_function_closure V hΔ (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) U hU1 hU2
  have hlog10 : Real.log (1 / (1 / 10 : ℝ)) ≤ 3 := by
    rw [one_div_one_div, Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have he3 : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    rw [← Real.exp_nat_mul] at he3; norm_num at he3 ⊢; linarith
  have hβ_le' : β ≤ ((N : ℝ) + 7) / Δ_det :=
    le_trans hβ_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hΔ))
  have hinv_g' : 1 / g = 20 * (2 * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) * β +
      2 * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) / Δ_det +
      (3 * Real.pi / 2) * (2 * (N : ℝ) * (30 * (N : ℝ) + 4 * (N : ℝ) ^ 2)) ^ 2 /
        (Δ_det * effKrawtchoukScale14 V.circ)) := by
    rw [hinv_g]; ring
  have hpoly := effKrawtchoukScale14_inv_poly_of_balanced V hbal
  refine ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_neg, hk_pos, hk_bnd, hfs_eq, hgap, himp_inj, hWsp1, hWsp2, hquad_eq, hquad_herm,
    hWsp_eta, hbb_zero, hii_zero, himp12, himp13, hW0_ann,
    hβ_pos, hβ_le', hpoly, hg_pos, hinv_g', hT_pos, hT_eq, ?_⟩
  intro E H₀_diag W_bare H_bare d_in_bare d_out_bare G_gt r
  dsimp only at herr
  rw [hamp] at herr
  set E_a0 : ℝ := (k (mainClkMode14 0) : ℝ) * Δ_det
  set ph : ℂ := I ^ M * Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ)))
  have hph_norm : ‖ph‖ = 1 := by
    dsimp only [ph]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have : I * ((E_a0 : ℂ) * (T : ℂ)) = ((E_a0 * T : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hph_cancel : ph * (Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) * (-I) ^ M) = 1 := by
    dsimp only [ph]
    have hI : I ^ M * (-I) ^ M = 1 := by rw [← mul_pow]; norm_num
    have hexp : Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
        Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc I ^ M * Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
          (Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) * (-I) ^ M)
        = (I ^ M * (-I) ^ M) *
          (Complex.exp (I * ((E_a0 : ℂ) * (T : ℂ))) *
           Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ))))) := by ring
      _ = 1 := by rw [hI, hexp, mul_one]
  have hre_err : |r - (1 - 2 * p_acc)| ≤ 1 / 10 := by
    have h1 : ph * G_gt - ((1 - 2 * p_acc : ℝ) : ℂ) =
        ph * (G_gt - Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) *
          (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)) := by
      rw [mul_sub, ← mul_assoc, hph_cancel, one_mul]
    have h2 : |r - (1 - 2 * p_acc)| = |(ph * G_gt - ((1 - 2 * p_acc : ℝ) : ℂ)).re| := by
      simp [r, ph, E_a0]
    rw [h2]
    calc |(ph * G_gt - ((1 - 2 * p_acc : ℝ) : ℂ)).re|
        ≤ ‖ph * G_gt - ((1 - 2 * p_acc : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖ph‖ * ‖G_gt - Complex.exp (-(I * ((E_a0 : ℂ) * (T : ℂ)))) *
            (-I) ^ M * ((1 - 2 * p_acc : ℝ) : ℂ)‖ := by rw [h1, norm_mul]
      _ ≤ 1 / 10 := by rw [hph_norm, one_mul]; exact herr
  have habs := abs_le.mp hre_err
  exact ⟨hre_err, fun hp => by linarith, fun hp => by linarith⟩

/-! ### Concrete Non-Vacuous Witness Instance (`n = 4, L_circ = 3, M = 11`) -/

/-- Concrete `ValidBankedCircuit 4 3`: Hadamard gates on qubits `0, 1, 2` in Bank A. -/
def witness14Banked : ValidBankedCircuit 4 3 where
  initBank := fun _ => QBank.A
  steps := fun r => BankedGate.H ⟨r.val, by omega⟩
  genOf := fun t j => if j.val < t.val then 1 else 0
  bankOf := fun _ _ => QBank.A
  genBank := fun _ _ => QBank.A
  hgen0 := fun j => by simp
  hbank0 := fun _ => rfl
  hgen_step := fun r j => by
    fin_cases r <;> fin_cases j <;> decide
  hbank_step := fun r j => by
    fin_cases r <;> fin_cases j <;> decide
  hgenBank_eq := fun _ _ => rfl
  hvalid := fun r => by
    fin_cases r <;> simp [BankedGate.validAt]
  hthree_step := fun r s hrs => by
    fin_cases r <;> fin_cases s <;> simp at hrs ⊢
    decide

/-- Concrete `ValidFourteenModeCircuit 4 3` (`n = 4` even, `L_circ = 3` odd, `M = 11` odd). -/
def witness14Circuit : ValidFourteenModeCircuit 4 3 where
  circ := witness14Banked
  hn_pos := by norm_num
  hn_even := by norm_num
  hL_odd := by norm_num
  hinit_A := fun _ => rfl
  hfin_A := fun _ => rfl
  hinit_circ_sep := fun t ht => by
    refine ⟨0, by norm_num, ?_⟩
    simp [witness14Banked]; omega
  hcirc_uninit_sep := fun t ht => by
    refine ⟨2, by norm_num, ?_⟩
    intro h
    have hv := congrArg Fin.val h
    have ht1 : ¬ ((2 : Fin 4).val < t.val) := by simp; omega
    have ht3 : (2 : Fin 4).val < (Fin.last 3).val := by simp
    simp only [witness14Banked, ht1, ht3, ↓reduceIte] at hv
    simp at hv

private lemma witness14Banked_step0_apply (y : Fin 4 → Bool) :
    circuitPrefixU witness14Banked 1 y (fun _ => false) =
      if y 1 = false ∧ y 2 = false ∧ y 3 = false then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have h1 : circuitPrefixU witness14Banked (0 : Fin 3).succ =
      stepGateMat witness14Banked 0 * circuitPrefixU witness14Banked 0 := circuitPrefixU_step witness14Banked 0
  rw [circuitPrefixU_zero, Matrix.mul_one] at h1
  change circuitPrefixU witness14Banked (0 : Fin 3).succ y (fun _ => false) = _
  rw [h1]
  have hq0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 4) = 0 := rfl
  simp only [stepGateMat, witness14Banked, bankedGateMat, Matrix.of_apply, hq0]
  have hcond : (∀ l : Fin 4, l ≠ 0 → y l = false) ↔ (y 1 = false ∧ y 2 = false ∧ y 3 = false) := by
    constructor
    · intro h; exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
    · intro ⟨h1, h2, h3⟩ l hl; fin_cases l
      · exact absurd rfl hl
      · exact h1
      · exact h2
      · exact h3
  by_cases hc : y 1 = false ∧ y 2 = false ∧ y 3 = false
  · rw [if_pos (hcond.mpr hc), if_pos hc]; cases y 0 <;> simp
  · rw [if_neg (mt hcond.mp hc), if_neg hc]

private lemma witness14Banked_step1_apply (y : Fin 4 → Bool) :
    circuitPrefixU witness14Banked 2 y (fun _ => false) =
      if y 2 = false ∧ y 3 = false then ((1 / 2 : ℝ) : ℂ) else 0 := by
  have h2 : circuitPrefixU witness14Banked (1 : Fin 3).succ =
      stepGateMat witness14Banked 1 * circuitPrefixU witness14Banked 1 := circuitPrefixU_step witness14Banked 1
  change circuitPrefixU witness14Banked (1 : Fin 3).succ y (fun _ => false) = _
  rw [h2, Matrix.mul_apply]
  have hq1 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 4) = 1 := rfl
  have hzero : ∀ z : Fin 4 → Bool, z ≠ Function.update y 1 false →
      stepGateMat witness14Banked 1 y z * circuitPrefixU witness14Banked 1 z (fun _ => false) = 0 := by
    intro z hz
    rw [witness14Banked_step0_apply]
    by_cases hz1 : z 1 = false ∧ z 2 = false ∧ z 3 = false
    · rw [if_pos hz1]
      have hne : ¬ (∀ l : Fin 4, l ≠ 1 → y l = z l) := by
        intro hall; apply hz; funext l; by_cases hl : l = 1
        · subst hl; simp [hz1.1]
        · rw [Function.update_of_ne hl]; exact (hall l hl).symm
      simp only [stepGateMat, witness14Banked, bankedGateMat, Matrix.of_apply, hq1, hne, ↓reduceIte, zero_mul]
    · rw [if_neg hz1, mul_zero]
  rw [Finset.sum_eq_single (Function.update y 1 false) (fun z _ hz => hzero z hz)
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [witness14Banked_step0_apply]
  have hall : ∀ l : Fin 4, l ≠ 1 → y l = Function.update y 1 false l := fun l hl => (Function.update_of_ne hl _ _).symm
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  by_cases hc : y 2 = false ∧ y 3 = false
  · have hzc : Function.update y 1 false 1 = false ∧ Function.update y 1 false 2 = false ∧
        Function.update y 1 false 3 = false := ⟨by simp, by simp [hc.1], by simp [hc.2]⟩
    rw [if_pos hzc, if_pos hc]
    simp only [stepGateMat, witness14Banked, bankedGateMat, Matrix.of_apply, hq1,
      Function.update_self, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
    rw [if_pos hall, hsq]
  · have hzc : ¬ (Function.update y 1 false 1 = false ∧ Function.update y 1 false 2 = false ∧
        Function.update y 1 false 3 = false) := by simp [hc]
    rw [if_neg hzc, if_neg hc, mul_zero]

private lemma witness14Banked_final_amp :
    circuitPrefixU witness14Banked (Fin.last 3) (fun _ => false) (fun _ => false) =
      ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
  have h3 : circuitPrefixU witness14Banked (2 : Fin 3).succ =
      stepGateMat witness14Banked 2 * circuitPrefixU witness14Banked 2 := circuitPrefixU_step witness14Banked 2
  change circuitPrefixU witness14Banked (2 : Fin 3).succ (fun _ => false) (fun _ => false) = _
  rw [h3, Matrix.mul_apply]
  have hq2 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 4) = 2 := rfl
  have hzero : ∀ z : Fin 4 → Bool, z ≠ (fun _ => false) →
      stepGateMat witness14Banked 2 (fun _ => false) z * circuitPrefixU witness14Banked 2 z (fun _ => false) = 0 := by
    intro z hz
    rw [witness14Banked_step1_apply]
    by_cases hz2 : z 2 = false ∧ z 3 = false
    · rw [if_pos hz2]
      have hne : ¬ (∀ l : Fin 4, l ≠ 2 → (fun _ : Fin 4 => false) l = z l) := by
        intro hall; apply hz; funext l; by_cases hl : l = 2
        · subst hl; exact hz2.1
        · exact (hall l hl).symm
      simp only [stepGateMat, witness14Banked, bankedGateMat, Matrix.of_apply, hq2, hne, ↓reduceIte, zero_mul]
    · rw [if_neg hz2, mul_zero]
  rw [Finset.sum_eq_single (fun _ => false) (fun z _ hz => hzero z hz)
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [witness14Banked_step1_apply, if_pos ⟨rfl, rfl⟩]
  simp only [stepGateMat, witness14Banked, bankedGateMat, Matrix.of_apply, hq2, ↓reduceIte,
    Bool.false_eq_true, and_self, mul_one, implies_true]
  rw [← Complex.ofReal_mul]; congr 1; ring

set_option maxHeartbeats 600000 in
/-- **Non-Vacuous Witness Instance for Theorem 8 (14-Mode Single-Particle Green's Function)**:
    Instantiates `theorem_eight_14mode_bqp_green_function_readout` on `witness14Circuit`
    (`n = 4, L_circ = 3, M = 11`, `Δ_det = 1`, `U = 1`, `p_acc = (1 - 1/(2√2))/2 ≤ 1/3`),
    establishing non-vacuity and explicit separation `7 / 30 ≤ r`. -/
theorem theorem_eight_14mode_witness_instance :
    let N := modes14 4 3
    let M := totalSteps14 4 3
    let p_acc : ℝ := (1 - 1 / (2 * Real.sqrt 2)) / 2
    ∃ (k : Fin N → ℤ)
      (impIdx : Fin 14 → Fin N) (W_sp h_quad : Matrix (Fin N) (Fin N) ℂ)
      (β g T : ℝ),
      (∀ j : Fin 4, k (resMode14 j) ≤ -1) ∧
      (∀ p : Fin N, (∀ j : Fin 4, p ≠ resMode14 j) → 1 ≤ k p) ∧
      fermiSeaConfig (fun p => (k p : ℝ)) = fermiSea14 4 3 ∧
      impIdx 12 = mainClkMode14 0 ∧
      impIdx 13 = mainClkMode14 (Fin.last M) ∧
      fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ) *ᵥ
        (fockBasisVec (fermiSea14 4 3)).ofLp = 0 ∧
      0 < β ∧ 0 < g ∧ 0 < T ∧
      let ε : Fin N → ℝ := fun p => (k p : ℝ)
      let H₀_diag : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Matrix.diagonal (fun c => (fermiSeaEnergy ε c : ℂ))
      let H_bare := H₀_diag + (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)
      let d_in := dressedAnnihilate (eta14C witness14Circuit.circ 12)
      let d_out := dressedAnnihilate (eta14C witness14Circuit.circ 13)
      let G_gt := (gibbs H_bare β * ((fockEvol H_bare T)ᴴ * d_out * fockEvol H_bare T * d_inᴴ)).trace
      let r := (I ^ M * Complex.exp (I * ((ε (mainClkMode14 0) : ℂ) * (T : ℂ))) * G_gt).re
      |r - (1 - 2 * p_acc)| ≤ 1 / 10 ∧ 7 / 30 ≤ r := by
  intro N M p_acc
  have hamp : circuitPrefixU witness14Circuit.circ (Fin.last 3) (fun _ => false) (fun _ => false) =
      ((1 - 2 * p_acc : ℝ) : ℂ) := by
    change circuitPrefixU witness14Banked (Fin.last 3) (fun _ => false) (fun _ => false) = _
    rw [witness14Banked_final_amp]; congr 1; dsimp only [p_acc]; ring
  have hbal : ∀ kk : ℕ, 2 * kk ≤ 3 → |czImbalance witness14Circuit.circ kk| ≤ 1 := by
    intro kk _
    have h0 : czImbalance witness14Circuit.circ kk = 0 := by
      unfold czImbalance
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> simp [witness14Circuit, witness14Banked, isCZStep]
    rw [h0]; norm_num
  have hp_le : p_acc ≤ 1 / 3 := by
    dsimp only [p_acc]
    have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
      have hpos : 0 ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiv : (1 / 3 : ℝ) ≤ 1 / (2 * Real.sqrt 2) :=
      one_div_le_one_div_of_le (by positivity) hsq2
    linarith
  obtain ⟨k, impIdx, W_sp, h_quad, β, g, T,
    hk_neg, hk_pos, _, hfs_eq, _, _, _, _, _, _, _, _, _, himp12, himp13, hW0_ann,
    hβ_pos, _, _, hg_pos, _, hT_pos, _, herr, _, hsep⟩ :=
    theorem_eight_14mode_bqp_green_function_readout witness14Circuit p_acc hamp hbal
      (Δ_det := 1) (by norm_num) (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (by simp) (by simp)
  have hfs_eq' : fermiSeaConfig (fun p => (k p : ℝ)) = fermiSea14 4 3 := by
    simpa only [mul_one] using hfs_eq
  have herr' : |(I ^ M * Complex.exp (I * (((k (mainClkMode14 0) : ℝ) : ℂ) * (T : ℂ))) *
      (gibbs (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
        (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) β *
        ((fockEvol (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
          (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) T)ᴴ *
         dressedAnnihilate (eta14C witness14Circuit.circ 13) *
         fockEvol (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
          (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) T *
         (dressedAnnihilate (eta14C witness14Circuit.circ 12))ᴴ)).trace).re - (1 - 2 * p_acc)| ≤ 1 / 10 := by
    simpa only [mul_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using herr
  have hsep' : 7 / 30 ≤ (I ^ M * Complex.exp (I * (((k (mainClkMode14 0) : ℝ) : ℂ) * (T : ℂ))) *
      (gibbs (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
        (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) β *
        ((fockEvol (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
          (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) T)ᴴ *
         dressedAnnihilate (eta14C witness14Circuit.circ 13) *
         fockEvol (Matrix.diagonal (fun c => (fermiSeaEnergy (fun p => (k p : ℝ)) c : ℂ)) +
          (g : ℂ) • fixedImpurity14 (uIn14 witness14Circuit.circ) (uOut14 witness14Circuit.circ) (eta14C witness14Circuit.circ)) T *
         (dressedAnnihilate (eta14C witness14Circuit.circ 12))ᴴ)).trace).re := by
    simpa only [mul_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using hsep hp_le
  exact ⟨k, impIdx, W_sp, h_quad, β, g, T, hk_neg, hk_pos, hfs_eq', himp12, himp13, hW0_ann,
    hβ_pos, hg_pos, hT_pos, herr', hsep'⟩

end ImpurityComplexity
