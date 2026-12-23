import ImpurityComplexity.JiangBitsDark
import ImpurityComplexity.JiangRunCost

/-!
# Size of one Monte Carlo run

`sc_heatTrace` computes the trace of a chain of heat operators and insertions as a product of known
matrices (`sc_lprod`). `sc_run` is the program of `cost_run` with bounds on its values: from the
arrays of a run, `β` and the jump times it computes the estimate `muHat` to accuracy `ε`, with at
most `Z ^ 3000` steps and values of modulus at most `X ^ (Z ^ 3000)`. Its divisors are the
determinants of `sc_wick` and twice the sum of the denominator samples, which is at least `(g/4)
e^{-BΛ}`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC
open scoped Matrix.Norms.L2Operator Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]
  {c e : ℕ}

/-! ## Products of lists of matrices -/

lemma SC.list {α : Type*} (l : List α) (hl : l.length ≤ Z ^ e) {T : α → Set (Ω → ℂ)}
    (h : ∀ a ∈ l, SC Z μ S (T a) c) : SC Z μ S {z | ∃ a ∈ l, z ∈ T a} (e + c) := by
  refine (SC.iUnion (T := fun i : Fin l.length => T l[i]) (by simpa using hl)
    fun i => h _ (List.getElem_mem i.2)).sub subset_rfl ?_
  rintro z ⟨a, ha, hz⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩

lemma lprod_ent_le {n : Type*} [Fintype n] [DecidableEq n] {X : ℝ} (hX : 0 ≤ X) :
    ∀ l : List (Matrix n n ℂ), (∀ M ∈ l, ∀ i j, ‖M i j‖ ≤ X) →
      ∀ i j, ‖l.prod i j‖ ≤ (Fintype.card n * X) ^ l.length
  | [], _, i, j => by simpa using norm_one_apply_le i j
  | M :: l, h, i, j => by
    have ih := lprod_ent_le hX l fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    rw [List.prod_cons, Matrix.mul_apply, List.length_cons]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖M i k * l.prod k j‖ ≤ ∑ _k : n, X * (Fintype.card n * X) ^ l.length :=
          Finset.sum_le_sum fun k _ => by
            rw [norm_mul]
            exact mul_le_mul (h M List.mem_cons_self i k) (ih k j) (norm_nonneg _) hX
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **A product of known matrices.** -/
lemma sc_lprod {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n ≤ Z ^ e)
    (l : List (Ω → Matrix n n ℂ)) (hl : l.length ≤ Z ^ e) (h : ∀ M ∈ l, mEnt M ⊆ S) :
    SC Z μ S (mEnt fun ω => (l.map fun M => M ω).prod) (10 * e + 10) := by
  have hdrop : ∀ j (_ : j < l.length), l.drop (l.length - (j + 1)) =
      l[l.length - (j + 1)]'(by omega) :: l.drop (l.length - j) := fun j hj => by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
  refine ((sc_oneM hn).bind (c' := e + (2 * e + 2) + (4 * e + 3)) fun S' s1 g1 => ?_).le (by omega)
  have := SC.loop (S := S') (μ := μ) (T := fun j => mEnt fun ω =>
      ((l.drop (l.length - j)).map fun M => M ω).prod) (b := 2 * e + 2) (c := 4 * e + 3)
    (n := l.length) hl
    (by simpa using g1) (fun j hj X hX _ hS t ht ω => ?_) fun j hj S'' s2 g2 => ?_
  · simpa using this
  · obtain ⟨⟨i, k⟩, rfl⟩ := ht
    refine (lprod_ent_le (X := X) (by linarith) _ (fun M hM i k => ?_) i k).trans ?_
    · obtain ⟨M', hM', rfl⟩ := List.mem_map.mp hM
      exact hS _ (s1 (mEnt_sub.mp (h M' (List.mem_of_mem_drop hM')) i k)) ω
    · refine (pow_le_pow_left₀ (by positivity) (nat_mul_le hX _) _).trans ?_
      rw [← pow_mul]
      refine pow_le_pow_right₀ (by linarith) (mul_size (add_size hn (one_le_pow_size Z 0)
        (d := e + 2) (by omega) (by omega)) (le_trans ?_ hl) (by omega))
      rw [List.length_map, List.length_drop]; omega
  · have e1 : (fun ω => ((l.drop (l.length - (j + 1))).map fun M => M ω).prod) = fun ω =>
        (l[l.length - (j + 1)]'(by omega)) ω * ((l.drop (l.length - j)).map fun M => M ω).prod := by
      funext ω; rw [hdrop j hj, List.map_cons, List.prod_cons]
    rw [e1]
    exact sc_mmul hn hn hn ((h _ (List.getElem_mem _)).trans (s1.trans s2)) g2

/-! ## The bright chain -/

section Cost
variable {d : ℕ}

/-- The factors of a chain. -/
noncomputable def facs (N R : ℕ) (A : Ω → Matrix (Fin d) (Fin d) ℂ) :
    (Ω → ℝ) → List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ)) → List (Ω → Matrix (Fin d) (Fin d) ℂ)
  | t, [] => [fun ω => expT N R ((-t ω : ℝ) : ℂ) (A ω)]
  | t, x :: l => (fun ω => expT N R ((-(t ω - x.1 ω) : ℝ) : ℂ) (A ω)) :: x.2 :: facs N R A x.1 l

lemma facs_prod (N R : ℕ) (A : Ω → Matrix (Fin d) (Fin d) ℂ) (ω : Ω) :
    ∀ (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ))) (t : Ω → ℝ),
      ((facs N R A t l).map fun M => M ω).prod = chainT N R (A ω) (t ω) (inst l ω)
  | [], t => by simp [facs, inst, chainT]
  | x :: l, t => by
    simp only [facs, List.map_cons, List.prod_cons, facs_prod N R A ω l x.1, inst, chainT,
      Matrix.mul_assoc]

lemma facs_length (N R : ℕ) (A : Ω → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ))) (t : Ω → ℝ),
      (facs N R A t l).length = 2 * l.length + 1
  | [], t => rfl
  | x :: l, t => by simp only [facs, List.length_cons, facs_length N R A l x.1]; ring

lemma sc_facs {N R : ℕ} (hd : d ≤ Z ^ e) (hN : N ≤ Z ^ e) (hR : R ≤ Z ^ e)
    {A : Ω → Matrix (Fin d) (Fin d) ℂ} (hA : mEnt A ⊆ S) :
    ∀ (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ))) (t : Ω → ℝ),
      (fun ω => (t ω : ℂ)) ∈ S → (∀ x ∈ l, (fun ω => (x.1 ω : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) →
      ∀ M ∈ facs N R A t l, SC Z μ S (mEnt M) (27 * e + 40)
  | [], t, ht, _, M, hM => by
    rw [facs, List.mem_singleton] at hM
    subst hM
    have e1 : (fun ω => -((t ω : ℂ))) = fun ω => ((-t ω : ℝ) : ℂ) := by funext ω; push_cast; rfl
    have h1 := SC.neg (SC.mem (Z := Z) (μ := μ) ht)
    rw [e1] at h1
    exact (h1.bind fun S₁ s1 t1 => sc_expT hd (sub_single.mp t1) (hA.trans s1) hN hR).le (by omega)
  | x :: l, t, ht, hl, M, hM => by
    obtain ⟨hx1, hx2⟩ := hl x List.mem_cons_self
    rcases List.mem_cons.mp hM with rfl | hM
    · have e1 : (fun ω => (x.1 ω : ℂ) - (t ω : ℂ)) = fun ω => ((-(t ω - x.1 ω) : ℝ) : ℂ) := by
        funext ω; push_cast; ring
      have h1 := sc_sub (Z := Z) (μ := μ) hx1 ht
      rw [e1] at h1
      exact (h1.bind fun S₁ s1 t1 => sc_expT hd (sub_single.mp t1) (hA.trans s1) hN hR).le
        (by omega)
    · rcases List.mem_cons.mp hM with rfl | hM
      · exact SC.of_subset hx2 _
      · exact sc_facs hd hN hR hA l x.1 hx1 (fun y hy => hl y (List.mem_cons_of_mem _ hy)) M hM

/-- **Size of a chain trace**, up to `ε Tr e^{-tA}`: the program of `cost_heatTrace`. -/
theorem sc_heatTrace (hd : 0 < d) (l : List ((Ω → ℝ) × (Ω → Matrix (Fin d) (Fin d) ℂ)))
    (A X : Ω → Matrix (Fin d) (Fin d) ℂ) (t : Ω → ℝ) {Λ B ε : ℝ} (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : ∀ ω, (A ω).IsHermitian) (hAΛ : ∀ ω, ‖A ω‖ ≤ Λ)
    (htB : ∀ ω, t ω ≤ B) (hdesc : ∀ ω, Desc (t ω) ((inst l ω).map Prod.fst))
    (hX : ∀ ω, ‖X ω‖ ≤ 1) (hl : ∀ x ∈ l, ∀ ω, ‖x.2 ω‖ ≤ 1)
    (iA : mEnt A ⊆ S) (iX : mEnt X ⊆ S) (it : (fun ω => (t ω : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun ω => (x.1 ω : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) (hdZ : d ≤ Z) (hlZ : l.length ≤ Z)
    (hNZ : B * Λ + 2 ≤ Z) (hRZ : 2 * chOrder l.length (B * Λ) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ S {z} 160 ∧
      ∀ ω, ‖z ω - trace (X ω * chainL (A ω) (t ω) (inst l ω))‖ ≤
        ε * (heat (A ω) (t ω : ℂ)).trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set a := B * Λ with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hΛ
  set Λ' := chOrder l.length a ε with hΛ'
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ'⌉₊ + 1 with hR
  have hN0 : N ≠ 0 := by omega
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ' + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ')]
  obtain ⟨hΛ0, hmain⟩ := chOrder_spec (k := l.length) ha0 hε hε1 hN2 hR1
  obtain ⟨zN, zR⟩ := ceil_size ha0 hΛ0 hNZ hRZ
  have hd1 : d ≤ Z ^ 1 := by rwa [pow_one]
  have hd3 : d ≤ Z ^ 3 := hd1.trans (pow_size_mono Z (by norm_num))
  have hdc : Fintype.card (Fin d) ≤ Z ^ 3 := by simpa using hd3
  have hlen : (facs N R A t l).length ≤ Z ^ 3 := by
    rw [facs_length]
    exact add_size (mul_size (two_size Z) (size_one hlZ) (d := 2) (by norm_num))
      (one_le_pow_size Z 0) (by norm_num) (by norm_num)
  have comp := (SC.list (μ := μ) _ hlen (sc_facs hd1 zN zR iA l t it il)).bind fun S₁ s1 t1 =>
    (sc_lprod hdc _ hlen fun M hM z hz => t1 ⟨M, hM, hz⟩).bind fun S₂ s2 t2 =>
    (sc_mmul hdc hdc hdc (iX.trans (s1.trans s2)) t2).bind fun S₃ _ t3 =>
    sc_sum' (S := S₃) Finset.univ (e := 3)
      (f := fun i ω => (X ω * ((facs N R A t l).map fun M => M ω).prod) i i)
      (by rw [Finset.card_univ]; exact hdc) fun i _ => mEnt_sub.mp t3 i i
  simp only [facs_prod] at comp
  refine ⟨_, comp.le (by norm_num), fun ω => ?_⟩
  · have hinst : ∀ x ∈ inst l ω, ‖x.2‖ ≤ 1 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hl y hy ω
    obtain ⟨-, -, herr⟩ := chainT_err (hAΛ ω) hΛ hN0 hN1 R (inst l ω) (t ω) (htB ω) (hdesc ω)
      hinst
    have ht0 : 0 ≤ t ω := (hdesc ω).nonneg
    have hc := card_le_partition (hA ω) (hAΛ ω) ht0
    rw [Fintype.card_fin, length_inst] at *
    have hta : t ω * Λ ≤ a := mul_le_mul_of_nonneg_right (htB ω) hΛ
    have hZ : 0 ≤ (heat (A ω) (t ω : ℂ)).trace.re := by
      have := card_le_partition (hA ω) (hAΛ ω) ht0
      rw [Fintype.card_fin] at this
      by_contra hneg
      have : Real.exp (t ω * Λ) * (heat (A ω) (t ω : ℂ)).trace.re < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (lt_of_not_ge hneg)
      linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
    have e : (∑ i, (X ω * chainT N R (A ω) (t ω) (inst l ω)) i i) -
        trace (X ω * chainL (A ω) (t ω) (inst l ω)) =
        trace (X ω * (chainT N R (A ω) (t ω) (inst l ω) - chainL (A ω) (t ω) (inst l ω))) := by
      rw [Matrix.mul_sub, trace_sub]; rfl
    rw [e]
    set δ := (N : ℝ) / R.factorial
    have hδ : 0 ≤ δ := by positivity
    have hE := Real.exp_le_exp.mpr hta
    calc _ ≤ d * ‖X ω * (chainT N R (A ω) (t ω) (inst l ω) - chainL (A ω) (t ω) (inst l ω))‖ := by
          simpa using norm_trace_le_card (n := Fin d) _
      _ ≤ d * ((l.length + 1) * (δ * Real.exp (t ω * Λ))) := by
          gcongr
          refine (norm_mul_le _ _).trans ?_
          rw [norm_sub_rev]
          exact (mul_le_mul (hX ω) herr (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ ≤ (Real.exp (t ω * Λ) * (heat (A ω) (t ω : ℂ)).trace.re) *
            ((l.length + 1) * (δ * Real.exp (t ω * Λ))) := by gcongr
      _ = ((l.length + 1) * (δ * Real.exp (t ω * Λ)) * Real.exp (t ω * Λ)) *
            (heat (A ω) (t ω : ℂ)).trace.re := by ring
      _ ≤ ((l.length + 1) * (δ * Real.exp a) * Real.exp a) *
            (heat (A ω) (t ω : ℂ)).trace.re := by gcongr
      _ ≤ ε * (heat (A ω) (t ω : ℂ)).trace.re := by gcongr

end Cost

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC Arith
open scoped Matrix.Norms.L2Operator Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]

/-! ## The dark factor of a list of insertions -/

section Dark
variable {L : ℕ}

/-- **Size of a dark factor** for any list of creators and annihilators, up to `3 ε Tr e^{-β Q}`. -/
theorem sc_dark_list (l : List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ))) {m : ℕ} (hm : l.length ≤ m)
    (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ) {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ y, (h y).IsHermitian) (hhJ : ∀ y, ‖h y‖ ≤ J)
    (hβ0 : ∀ y, 0 ≤ β y) (hβ : ∀ y, β y ≤ B) (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y))
    (hv : ∀ x ∈ l, ∀ y, ∑ k, ‖x.2.2 y k‖ ^ 2 ≤ 1) (ih : mEnt h ⊆ S)
    (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ vEnt x.2.2 ⊆ S) (hμ1 : μ ≤ 3 / 4)
    (hLZ : L + m ≤ Z) (hNZ : B * J + 2 ≤ Z) (hRZ : 2 * wOrder (L + m) (B * J) ε + 2 ≤ Z)
    (hGZ : 2 * gtOrder L (B * J) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ S {z} 520 ∧
      ∀ y, ‖z y - trace (chainL (quad (h y)) (β y) (dkInst l y))‖ ≤
        3 * ε * (heat (quad (h y)) (β y : ℂ)).trace.re := by
  have hℓ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hZ0 : ∀ y, 0 ≤ (heat (quad (h y)) (β y : ℂ)).trace.re := fun y =>
    (partition_pos (quad_herm (hh y)) (hβ0 y)).1.le
  have hconst : ∀ w : ℂ, w ∈ gauss → ‖w‖ ≤ 2 →
      (∀ y, trace (chainL (quad (h y)) (β y) (dkInst l y)) = w) → ∃ z : Ω → ℂ,
        SC Z μ S {z} 520 ∧
          ∀ y, ‖z y - trace (chainL (quad (h y)) (β y) (dkInst l y))‖ ≤
            3 * ε * (heat (quad (h y)) (β y : ℂ)).trace.re := fun w hw hw2 he =>
    ⟨fun _ => w, (sc_gauss hw hw2).le (by norm_num), fun y => by
      rw [he y, sub_self, norm_zero]; have := hZ0 y; positivity⟩
  by_cases hc : (l.map fun x => x.2.1).count true = (l.map fun x => x.2.1).count false
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · cases l with
      | nil =>
        refine hconst 1 gauss.one_mem (by simp) fun y => ?_
        have : quad (h y) = 0 := by simp [quad]
        simp [dkInst, chainL, this, heat]
      | cons x l =>
        refine hconst 0 gauss.zero_mem (by simp) fun y => ?_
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
      have hwo : 2 * wOrder (L + lc.length) (B * J) ε + 2 ≤ Z := by
        refine le_trans ?_ hRZ
        have : ((L + lc.length : ℕ) : ℝ) ≤ (L + m : ℕ) := by exact_mod_cast Nat.add_le_add_left hr L
        have h0 := mul_nonneg hB hJ
        unfold wOrder
        gcongr
      obtain ⟨z, h1, h3⟩ := sc_dark (Z := Z) (μ := μ) (S := S) (r := lc.length) hL (l.map κ)
        (count_map_true κ l) ((count_map_false κ l).trans hc'.symm) h β
        (fun y k => (lc.getD k d₀).1 y) (fun y k => (la.getD k d₀).1 y)
        (fun y k => (lc.getD k d₀).2.2 y) (fun y k => (la.getD k d₀).2.2 y) hJ hB hε hε1 hh hhJ hβ
        (fun y => by
          rw [mergeL_filter κ d₀ (fun x => x.1 y) (fun x => x.1 y) l]; simpa using hdesc y)
        (fun y k => habs _ (memc k) y) (fun y k => habs _ (mema k) y)
        (fun y k => hvec _ (memc k) y) (fun y k => hvec _ (mema k) y) ih iβ
        (vEnt_sub.mpr fun k => (il _ (ec k)).1) (vEnt_sub.mpr fun k => (il _ (ea k)).1)
        (mEnt_sub.mpr fun k q => vEnt_sub.mp (il _ (ec k)).2 q)
        (mEnt_sub.mpr fun k q => vEnt_sub.mp (il _ (ea k)).2 q) hμ1 (by omega) hNZ hwo hGZ
      refine ⟨z, h1, fun y => ?_⟩
      have e := mergeL_filter κ d₀ (fun x => (x.1 y, (Free.Op.cr (x.2.2 y)).mat))
        (fun x => (x.1 y, (Free.Op.an (x.2.2 y)).mat)) l
      have e' : dkInst l y = l.map fun x => if κ x then (x.1 y, (Free.Op.cr (x.2.2 y)).mat) else
          (x.1 y, (Free.Op.an (x.2.2 y)).mat) := by
        refine List.map_congr_left fun x _ => ?_
        simp only [dkMat, κ]; split_ifs <;> rfl
      rw [e', ← e]
      exact h3 y
  · refine hconst 0 gauss.zero_mem (by simp) fun y => ?_
    have := trace_dk_eq_zero (h y) (β y) (l.map fun x => (x.1 y, x.2.1, x.2.2 y))
      (by simpa [List.map_map, Function.comp_def] using hc)
    simpa [dkInst, List.map_map, Function.comp_def] using this

end Dark

/-! ## The bright factor -/

section Bright

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Size of a bright factor** on any finite basis, up to `ε Tr e^{-β A}`. -/
theorem sc_bright_list [Nonempty n] (l : List ((Ω → ℝ) × (Ω → Matrix n n ℂ))) {K : ℕ}
    (hK : l.length ≤ K) (A X : Ω → Matrix n n ℂ) (β : Ω → ℝ) {Λ B ε : ℝ} (hΛ : 0 ≤ Λ)
    (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : ∀ y, (A y).IsHermitian)
    (hAΛ : ∀ y, ‖A y‖ ≤ Λ) (hβ : ∀ y, β y ≤ B)
    (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y)) (hX : ∀ y, ‖X y‖ ≤ 1)
    (hl : ∀ x ∈ l, ∀ y, ‖x.2 y‖ ≤ 1) (iA : mEnt A ⊆ S) (iX : mEnt X ⊆ S)
    (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S) (hdZ : Fintype.card n ≤ Z)
    (hKZ : K ≤ Z) (hNZ : B * Λ + 2 ≤ Z) (hRZ : 2 * chOrder K (B * Λ) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ S {z} 160 ∧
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
  have hlen : l'.length = l.length := List.length_map _
  have hch : 2 * chOrder l'.length (B * Λ) ε + 2 ≤ Z := by
    refine le_trans ?_ hRZ
    have : (l'.length : ℝ) ≤ K := by rw [hlen]; exact_mod_cast hK
    unfold chOrder; linarith
  obtain ⟨z, h1, h3⟩ := sc_heatTrace (Z := Z) (μ := μ) (S := S) (Fintype.card_pos (α := n)) l'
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
      exact ⟨(il x' hx').1, hent _ (il x' hx').2⟩) hdZ (by omega) hNZ hch
  refine ⟨z, h1, fun y => ?_⟩
  · have := h3 y
    rwa [hins, chainL_submatrix, submatrix_mul_equiv, trace_submatrix_equiv, heat_submatrix_equiv,
      trace_submatrix_equiv] at this

/-- **Size of a product term** `C Tr (X 𝒢_bright) Tr 𝒢_dark`, as `cost_pair`. -/
theorem sc_pair [Nonempty n] {L : ℕ} (l : List ((Ω → ℝ) × (Ω → Matrix n n ℂ)))
    (l' : List ((Ω → ℝ) × Bool × (Ω → Fin L → ℂ))) {K m : ℕ} (hK : l.length ≤ K)
    (hm : l'.length ≤ m) (A X : Ω → Matrix n n ℂ) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    (C : ℕ) {Λ J B ε : ℝ} (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : ∀ y, (A y).IsHermitian) (hAΛ : ∀ y, ‖A y‖ ≤ Λ) (hh : ∀ y, (h y).IsHermitian)
    (hhJ : ∀ y, ‖h y‖ ≤ J) (hβ0 : ∀ y, 0 ≤ β y) (hβ : ∀ y, β y ≤ B)
    (hdesc : ∀ y, Desc (β y) (l.map fun x => x.1 y))
    (hdesc' : ∀ y, Desc (β y) (l'.map fun x => x.1 y)) (hX : ∀ y, ‖X y‖ ≤ 1)
    (hl : ∀ x ∈ l, ∀ y, ‖x.2 y‖ ≤ 1) (hl' : ∀ x ∈ l', ∀ y, ∑ k, ‖x.2.2 y k‖ ^ 2 ≤ 1)
    (iA : mEnt A ⊆ S) (iX : SC Z μ S (mEnt X) 10)
    (ih : mEnt h ⊆ S) (iβ : (fun y => (β y : ℂ)) ∈ S)
    (il : ∀ x ∈ l, (fun y => (x.1 y : ℂ)) ∈ S ∧ mEnt x.2 ⊆ S)
    (il' : ∀ x ∈ l', (fun y => (x.1 y : ℂ)) ∈ S ∧ vEnt x.2.2 ⊆ S) (hC2 : C ≤ 2) (hμ1 : μ ≤ 3 / 4)
    (hdZ : Fintype.card n ≤ Z) (hKZ : K ≤ Z) (hNZ : B * Λ + 2 ≤ Z)
    (hRZ : 2 * chOrder K (B * Λ) ε + 2 ≤ Z) (hLZ : L + m ≤ Z) (hNZ' : B * J + 2 ≤ Z)
    (hWZ : 2 * wOrder (L + m) (B * J) ε + 2 ≤ Z) (hGZ : 2 * gtOrder L (B * J) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ S {z} 700 ∧
      ∀ y, ‖z y - C * (trace (X y * chainL (A y) (β y) (inst l y)) *
          trace (chainL (quad (h y)) (β y) (dkInst l' y)))‖ ≤
        7 * C * ε * ((heat (A y) (β y : ℂ)).trace.re * (heat (quad (h y)) (β y : ℂ)).trace.re) ∧
        ‖(C : ℂ) * (trace (X y * chainL (A y) (β y) (inst l y)) *
          trace (chainL (quad (h y)) (β y) (dkInst l' y)))‖ ≤
        C * ((heat (A y) (β y : ℂ)).trace.re * (heat (quad (h y)) (β y : ℂ)).trace.re) := by
  obtain ⟨z₁, a1, a3⟩ := sc_bright_list (Z := Z) (μ := μ) (S := S ∪ mEnt X) l hK A X β
      hΛ hB hε hε1 hA hAΛ
    hβ hdesc hX hl (iA.trans Set.subset_union_left) Set.subset_union_right (.inl iβ)
    (fun x hx => ⟨.inl (il x hx).1, (il x hx).2.trans Set.subset_union_left⟩) hdZ hKZ hNZ hRZ
  obtain ⟨z₂, b1, b3⟩ := sc_dark_list (Z := Z) (μ := μ) l' hm h β hJ hB
      hε hε1 hh hhJ hβ0 hβ hdesc' hl' ih
    iβ il' hμ1 hLZ hNZ' hWZ hGZ
  have hCq : ‖(((C : ℚ) : ℂ))‖ ≤ 2 := by
    push_cast; rw [Complex.norm_natCast]; exact_mod_cast hC2
  have comp := iX.bind fun S₁ s1 g1 => (a1.sub (Set.union_subset s1 g1) subset_rfl).bind
    fun S₂ s2 g2 => (b1.sub (s1.trans s2) subset_rfl).bind fun S₃ s3 g3 =>
    (sc_mul (s3 (sub_single.mp g2)) (sub_single.mp g3)).bind fun S₄ s4 g4 =>
    (sc_rat (S := S₄) (C : ℚ) hCq).bind fun S₅ s5 g5 =>
    sc_mul (sub_single.mp g5) (s5 (sub_single.mp g4))
  refine ⟨_, comp.le (by norm_num), fun y => ?_⟩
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

/-! ## The run -/

section Run

variable {n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] {L R : ℕ}

/-- The approximate denominator is at least `g/4`. -/
lemma ratio_ge {b y P g ε : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hP : 1 ≤ P) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hy : g / 2 < y)
    (hb : |b - y| ≤ 7 * P * (g ^ 2 * ε / (84 * P ^ 2))) : g / 4 ≤ b := by
  have hP0 : 0 < P := by linarith
  set t := 7 * P * (g ^ 2 * ε / (84 * P ^ 2)) with ht
  have et : t = g ^ 2 * ε / (12 * P) := by rw [ht]; field_simp; ring
  have hgP : g ^ 2 * ε / (12 * P) ≤ g / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : g ^ 2 * ε ≤ g * 1 := by
      have : g ^ 2 * ε ≤ g ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
      nlinarith
    nlinarith
  linarith [(abs_le.mp hb).1]

/-- **Size of one CT-QMC run.** The family and the accuracy are those of `cost_run`. `Z` bounds the
    dimensions, the orders of the configurations, the number of samples and of terms of the
    observable, and the numbers of Taylor steps and terms, and `μ ≤ (g/4) e^{-BΛ}`, `μ ≤ 3/4`. The
    inputs are those of `cost_run`: `β`, the arrays and the jump times. -/
theorem sc_run (D : RunArr Ω n ν L R) (c : ℕ → Ω → Cfg R) (M : ℕ) (sh : ℕ → List (Fin R))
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
    (hgood : ∀ y, gap (D.β y) (D.w y) / 2 < empMean (D.A y) (D.U y) (D.w y) (D.β y) 1 c M y)
    (hC2 : C ≤ 2) (hμ1 : μ ≤ 3 / 4) (hμg : μ ≤ g / 4 * Real.exp (-(B * Λ)))
    (hdZ : Fintype.card n ≤ Z) (hKZ : L + K + q ≤ Z) (hMZ : M ≤ Z) (hνZ : Fintype.card ν ≤ Z)
    (hNZ : B * Λ + 2 ≤ Z) (hNZ' : B * J + 2 ≤ Z) {e : ℝ}
    (he : e = g ^ 2 * ε / (84 * (Fintype.card ν * C + 1) ^ 2))
    (hRZ : 2 * chOrder K (B * Λ) e + 2 ≤ Z) (hWZ : 2 * wOrder (L + (K + q)) (B * J) e + 2 ≤ Z)
    (hGZ : 2 * gtOrder L (B * J) e + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ (D.inp c M sh) {z} 3000 ∧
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
  have he0 : 0 < e := by rw [he]; positivity
  have hge : g ^ 2 * ε ≤ 1 := by
    have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
    nlinarith
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  have ha := mul_nonneg hB hΛ
  have hb := mul_nonneg hB hJ
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨y₀⟩⟩
  · exact ⟨fun y => (D.β y : ℂ), .of_subset (sub_single.mpr iβ) _, fun y => hΩ.elim y⟩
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
  have hZpos : ∀ y, 0 < D.Z y := fun y => mul_pos (partition_pos (hHb y) (hβ0 y)).1
    (partition_pos (quad_herm (hh y)) (hβ0 y)).1
  set V : (Ω → Matrix n n ℂ) → List (Bool × (Ω → Fin L → ℂ)) → ℕ → Ω → ℂ := fun X w i y =>
    trace (X y * chainL (D.Hb y) (D.β y) (inst (D.bList (c i) (sh i)) y)) *
      trace (chainL (quad (D.h y)) (D.β y) (dkInst (D.dList (c i) (sh i) w) y)) with hV
  have hval : ∀ i < M, ∀ y, ∀ (X : Ω → Matrix n n ℂ) (w : List (Bool × (Ω → Fin L → ℂ))),
      cfgValue (D.A y) (D.U y) (D.β y) (X y ⊗ₖ (w.map fun x => dkMat x.1 (x.2 y)).prod) (c i y) =
        (Real.exp (-(D.β y * D.shift y)) : ℂ) * V X w i y := fun i hi y X w =>
    D.cfgValue_eq (c i) (sh i) y (hsh i hi y) (X y) w
  have term : ∀ (X : Ω → Matrix n n ℂ) (w : List (Bool × (Ω → Fin L → ℂ))) (C' : ℕ), C' ≤ 2 →
      (∀ y, ‖X y‖ ≤ 1) → SC Z μ S (mEnt X) 10 → w.length ≤ q →
      (∀ x ∈ w, ∀ y, ∑ k, ‖x.2 y k‖ ^ 2 ≤ 1) → (∀ x ∈ w, vEnt x.2 ⊆ S) → ∀ i : Fin M,
      ∃ z : Ω → ℂ, SC Z μ S {z} 700 ∧ ∀ y, ‖z y - C' * V X w i y‖ ≤ 7 * C' * e * D.Z y ∧
        ‖(C' : ℂ) * V X w i y‖ ≤ C' * D.Z y := by
    intro X w C' hC' hX1 cX hw1 hw2 hw3 i
    have hi := i.2
    obtain ⟨z, h1, h3⟩ := sc_pair (Z := Z) (μ := μ) (S := S) (K := K) (m := K + q)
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
      hC' hμ1 hdZ (by omega) hNZ hRZ (by omega) hNZ' hWZ hGZ
    exact ⟨z, h1, h3⟩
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
  have cX₁ : ∀ s, SC Z μ S (mEnt (X₁ s)) 10 := fun s => by
    have hq1 : ‖(((1 / C : ℚ)) : ℂ)‖ ≤ 2 := by
      push_cast
      rw [norm_div, norm_one, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos C with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ C := by exact_mod_cast h0
        rw [div_le_iff₀ (by linarith)]; linarith
    exact ((sc_rat (S := S) (1 / C : ℚ) hq1).bind fun S₁ s1 g1 =>
      sc_smulM (e := 1) (by rwa [pow_one]) (by rwa [pow_one]) (sub_single.mp g1)
        ((iO s).trans s1)).le (by norm_num)
  choose zO cO eO using fun (i : Fin M) (s : ν) => term (X₁ s) (D.wd s) C hC2 (hX₁n s)
    (cX₁ s) (hq s) (hwd s) (iw s) i
  choose z₁ c₁ e₁ using fun i : Fin M => term (fun _ => 1) [] 1 one_le_two
      (fun _ => norm_one_matrix_le)
    ((sc_oneM (e := 1) (by rwa [pow_one])).le (by norm_num)) (Nat.zero_le _) (by simp) (by simp) i
  set sg : Fin M → ℤ := fun i => (-1) ^ (sh i).length * ((sh i).map fun b => (σ b : ℤ)).prod
  have hsg : ∀ (i : Fin M) y, CTQMC.sgn (D.w y) (c i y).1 (c i y).2.1 = (sg i : ℝ) := fun i y =>
    sgn_cfg (D.w y) σ (c i y) (sh i) (hsh i i.2 y) fun b hb => hσ i i.2 b hb y
  have hsg1 : ∀ i : Fin M, |((sg i : ℤ) : ℝ)| ≤ 1 := fun i => by
    rw [← hsg i y₀]; exact abs_sgn_le _ _ _
  have csg : ∀ (i : Fin M) (S' : Set (Ω → ℂ)), SC Z μ S' {fun _ => ((sg i : ℤ) : ℂ)} 0 :=
    fun i S' => sc_gauss (intCast_mem gauss _) (by
      rw [Complex.norm_intCast]; exact (hsg1 i).trans one_le_two)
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
  set NO : Ω → ℂ := fun y => ∑ p : Fin M × ν, ((sg p.1 : ℤ) : ℂ) * zO p.1 p.2 y with hNO
  set N₁ : Ω → ℂ := fun y => ∑ i : Fin M, ((sg i : ℤ) : ℂ) * z₁ i y with hN₁
  have hM1 : Fintype.card (Fin M) ≤ Z ^ 1 := by simpa using hMZ
  have cNO : SC Z μ S {NO} 709 := (sc_sum (S := S) Finset.univ (e := 2)
      (f := fun (p : Fin M × ν) y =>
      ((sg p.1 : ℤ) : ℂ) * zO p.1 p.2 y)
      (by rw [Finset.card_univ, Fintype.card_prod]
          exact mul_size hM1 (size_one hνZ) (by norm_num))
      fun p _ => (csg p.1 S).mul (cO p.1 p.2)).le (by norm_num)
  have cN₁ : SC Z μ S {N₁} 709 := (sc_sum (S := S) Finset.univ (e := 1) (f := fun (i : Fin M) y =>
      ((sg i : ℤ) : ℂ) * z₁ i y) (by rwa [Finset.card_univ])
      fun i _ => (csg i S).mul (c₁ i)).le (by norm_num)
  have key : ∀ y, μ ≤ (N₁ y).re ∧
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
    obtain ⟨k1, k2⟩ := ratio_err hg hg1 hP1 hε hε1 absO (by linarith [hgap y])
      (he ▸ errO) (he ▸ err1)
    have hMZ' : 0 < M * D.Z y := mul_pos hM0 hZ
    refine ⟨?_, ?_⟩
    · have hb := ratio_ge hg hg1 hP1 hε hε1 (by linarith [hgap y]) (he ▸ err1)
      rw [le_div_iff₀ hMZ'] at hb
      have hZ1 : Real.exp (-(B * Λ)) ≤ D.Z y := by
        have h1 := card_le_partition (hHb y) (hHbΛ y) (hβ0 y)
        have h2 := one_le_heat_quad_trace_re (hh y) (D.β y)
        have h3 : Real.exp (D.β y * Λ) ≤ Real.exp (B * Λ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hβ y) hΛ)
        have h4 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
        have h5 := (partition_pos (hHb y) (hβ0 y)).1
        have h6 : Real.exp (-(B * Λ)) ≤ (heat (D.Hb y) (D.β y : ℂ)).trace.re := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          nlinarith [mul_le_mul_of_nonneg_right h3 h5.le]
        exact h6.trans (le_mul_of_one_le_right h5.le h2)
      have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      calc μ ≤ g / 4 * Real.exp (-(B * Λ)) := hμg
        _ ≤ g / 4 * (1 * D.Z y) := by rw [one_mul]; gcongr
        _ ≤ g / 4 * (M * D.Z y) := by gcongr
        _ ≤ _ := hb
    rwa [div_div_div_cancel_right₀ hMZ'.ne'] at k2
  have hre : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.add_conj]
  have hne : ∀ y, μ ≤ ‖N₁ y + star (N₁ y)‖ := fun y => by
    have h1 := (key y).1
    have h2 := hμ.out
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have comp := (cNO.add cNO.star).bind fun S₁ s1 g1 =>
    ((cN₁.add cN₁.star).sub s1 subset_rfl).bind fun S₂ s2 g2 =>
    sc_div (s2 (sub_single.mp g1)) (sub_single.mp g2) hne
  refine ⟨_, comp.le ?_, fun y => ?_⟩
  · norm_num
  · show ‖(NO y + star (NO y)) / (N₁ y + star (N₁ y)) - _‖ ≤ ε
    rw [hre, hre, ← Complex.ofReal_div, mul_div_mul_left _ _ two_ne_zero, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (key y).2

end Run

end ImpurityComplexity.Jiang
