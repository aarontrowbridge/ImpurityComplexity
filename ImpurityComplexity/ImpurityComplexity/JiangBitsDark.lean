import ImpurityComplexity.JiangBitsLinear

/-!
# Size of the dark factor

`sc_gaussTrace`, `sc_wick` and `sc_dark` are the programs of `cost_gaussTrace`, `cost_wick` and
`cost_dark` with bounds on their values. The only division is by `det (1 + M)`, where `M`
approximates `e^{-β h}`; its modulus is at least `3/4`.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix NormedSpace CTQMC Free
open scoped Matrix.Norms.L2Operator Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]

/-- The numbers of Taylor steps and terms are at most `Z`. -/
lemma ceil_size {a Λ : ℝ} (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (h1 : a + 2 ≤ Z) (h2 : 2 * Λ + 2 ≤ Z) :
    ⌈a⌉₊ + 1 ≤ Z ^ 1 ∧ ⌈2 * Λ⌉₊ + 1 ≤ Z ^ 1 := by
  rw [pow_one]
  constructor
  · have := Nat.ceil_lt_add_one ha
    have : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ Z := by push_cast; linarith
    exact_mod_cast this
  · have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by positivity)
    have : ((⌈2 * Λ⌉₊ + 1 : ℕ) : ℝ) ≤ Z := by push_cast; linarith
    exact_mod_cast this

/-- **Size of the Gaussian trace** `Tr e^{-β Q(h)} = det (1 + e^{-β h})`, up to `ε`. -/
theorem sc_gaussTrace {L : ℕ} (hL : 0 < L) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh : ∀ ω, (h ω).IsHermitian) (hhJ : ∀ ω, ‖h ω‖ ≤ J) (hβ : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B) (hLZ : L ≤ Z)
    (hNZ : B * J + 2 ≤ Z) (hRZ : 2 * gtOrder L (B * J) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ (mEnt h ∪ {fun ω => (β ω : ℂ)}) {z} 110 ∧
      ∀ ω, ‖z ω - trace (exp (-((β ω : ℂ) • quad (h ω))))‖ ≤ ε := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set a := B * J with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hJ
  set Λ := gtOrder L a ε with hΛ
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ⌉₊ + 1 with hR
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := gtOrder_spec (L := L) ha0 hε hε1 hN2 hR1
  obtain ⟨zN, zR⟩ := ceil_size ha0 hΛ0 hNZ hRZ
  set S₀ := mEnt h ∪ {fun ω => (β ω : ℂ)}
  have hL1 : L ≤ Z ^ 1 := by rwa [pow_one]
  have hLc : Fintype.card (Fin L) ≤ Z ^ 1 := by simpa using hLZ
  refine ⟨fun ω => (1 + expT N R (-(β ω : ℂ)) (h ω)).det, ?_, fun ω => ?_⟩
  · exact ((SC.neg (SC.mem (S := S₀) (a := fun ω => (β ω : ℂ))
      (Set.subset_union_right rfl))).bind fun S₁ s1 t1 =>
      (sc_expT hL1 (sub_single.mp t1) (Set.subset_union_left.trans s1) zN zR).bind fun S₂ s2 t2 =>
      (sc_oneM (S := S₂) hLc).bind fun S₃ s3 t3 => (sc_maddM hLc hLc t3 (t2.trans s3)).bind
      fun S₄ s4 t4 => sc_det hL1 t4).le (by norm_num)
  · obtain ⟨hb0, hb1⟩ := hβ ω
    have hy : ‖(-(β ω : ℂ)) • h ω‖ ≤ a := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]
      exact (mul_le_mul hb1 (hhJ ω) (norm_nonneg _) hB)
    obtain ⟨t1, t2⟩ := norm_exp_sub_tay_pow (Nat.succ_ne_zero _) R hy hN1
    have t0 : ‖exp ((-(β ω : ℂ)) • h ω)‖ ≤ Real.exp a :=
      (ModeWords.norm_exp_le' _).trans (Real.exp_le_exp.mpr hy)
    rw [Free.trace_exp_quad (hh ω), ← neg_smul]
    have hdet := norm_det_sub_le (A := 1 + expT N R (-(β ω : ℂ)) (h ω))
      (B := 1 + exp ((-(β ω : ℂ)) • h ω)) (a := 1 + Real.exp a)
      (δ := N / R.factorial * Real.exp a) (by linarith [Real.exp_pos a])
      (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    · rw [Fintype.card_fin] at hdet
      exact hdet.trans hmain
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_apply_le_l2_opNorm _ i j).trans t1))
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    · refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_apply_le_l2_opNorm _ i j).trans t0))
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    · rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub, ← Matrix.sub_apply]
      exact (norm_apply_le_l2_opNorm _ i j).trans (by rw [norm_sub_rev]; exact t2)

/-- The denominator of an approximate ratio of determinants is not small. -/
lemma norm_det_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P P' : Matrix ι ι ℂ} {Q Q' : Matrix κ κ ℂ} {A δ : ℝ} (hA : 1 ≤ A)
    (hn : 1 ≤ Fintype.card ι) (hm : 1 ≤ Fintype.card κ)
    (hP : ∀ i j, ‖P i j‖ ≤ A) (hP' : ∀ i j, ‖P' i j‖ ≤ A) (hPP : ∀ i j, ‖P i j - P' i j‖ ≤ δ)
    (hQ : ∀ i j, ‖Q i j‖ ≤ A) (hQ' : ∀ i j, ‖Q' i j‖ ≤ A) (hQQ : ∀ i j, ‖Q i j - Q' i j‖ ≤ δ)
    (hQ1 : 1 ≤ ‖Q.det‖)
    (hK : 4 * ((Fintype.card ι).factorial * Fintype.card ι *
      ((Fintype.card κ).factorial * Fintype.card κ) *
        A ^ (Fintype.card ι + Fintype.card κ + 1)) * δ ≤ 1) :
    (3 / 4 : ℝ) ≤ ‖Q'.det‖ := by
  set n := Fintype.card ι
  set m := Fintype.card κ
  have hι : Nonempty ι := Fintype.card_pos_iff.mp hn
  have hκ : Nonempty κ := Fintype.card_pos_iff.mp hm
  obtain ⟨i₀⟩ := hι
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hPP i₀ i₀)
  have hA0 : 0 ≤ A := by linarith
  set X : ℝ := n.factorial * n * A ^ n
  set Y : ℝ := m.factorial * m * A ^ m
  have hX : 1 ≤ X := by
    have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ A ^ n := one_le_pow₀ hA
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ n.factorial * n * A ^ n := by gcongr
  have hY : 1 ≤ Y := by
    have : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ A ^ m := one_le_pow₀ hA
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ m.factorial * m * A ^ m := by gcongr
  have eK : (n.factorial * n * (m.factorial * m) * A ^ (n + m + 1) : ℝ) = X * Y * A := by
    simp only [X, Y]; ring
  rw [eK] at hK
  have eP : ‖P.det - P'.det‖ ≤ X * δ := by
    have := norm_det_sub_le hA hP hP' hPP; simp only [X]; linarith
  have eQ : ‖Q.det - Q'.det‖ ≤ Y * δ := by
    have := norm_det_sub_le hA hQ hQ' hQQ; simp only [Y]; linarith
  have mP : ‖P.det‖ ≤ X * A := by
    have : Nonempty ι := ⟨i₀⟩
    have := norm_det_sub_le (B := 0) hA hP (fun _ _ => by simpa using hA0)
      (fun i j => by simpa using hP i j)
    rw [det_zero, sub_zero] at this; simp only [X]; linarith
  have mQ : ‖Q.det‖ ≤ Y * A := by
    have := norm_det_sub_le (B := 0) hA hQ (fun _ _ => by simpa using hA0)
      (fun i j => by simpa using hQ i j)
    rw [det_zero, sub_zero] at this; simp only [Y]; linarith
  have hYδ : 4 * (Y * δ) ≤ 1 := by
    have : Y * δ ≤ X * Y * A * δ := by
      have : 1 ≤ X * A := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Y) hδ]
    linarith
  have hq' : (3 / 4 : ℝ) ≤ ‖Q'.det‖ := by
    have := norm_sub_norm_le Q.det Q'.det
    linarith
  exact hq'

/-- **Size of correlations**: the program of `cost_wick`, one division by a determinant of modulus
    at least `3/4`. -/
theorem sc_wick {L r : ℕ} (hL : 0 < L) (p : List Bool) (hp1 : p.count true = r)
    (hp2 : p.count false = r) (h : Ω → Matrix (Fin L) (Fin L) ℂ) (β : Ω → ℝ)
    (s t : Ω → ℕ → ℝ) (u v : Ω → ℕ → Fin L → ℂ) {J B ε : ℝ} (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ ω, (h ω).IsHermitian) (hhJ : ∀ ω, ‖h ω‖ ≤ J)
    (hβ : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B) (hs : ∀ ω k, |s ω k| ≤ B) (ht : ∀ ω l, |t ω l| ≤ B)
    (hu : ∀ ω k q, ‖u ω k q‖ ≤ 1) (hv : ∀ ω l q, ‖v ω l q‖ ≤ 1)
    (hμ1 : μ ≤ 3 / 4) (hLZ : L + r ≤ Z) (hNZ : B * J + 2 ≤ Z)
    (hRZ : 2 * wOrder (L + r) (B * J) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ (mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
        (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
        (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
          mEnt (fun ω => of fun (l : Fin r) q => v ω l q)))))) {z} 400 ∧
      ∀ ω, ‖z ω - Free.corr (h ω) (β ω) p (fun k => (s ω k : ℂ)) (fun l => (t ω l : ℂ))
        (u ω) (v ω)‖ ≤ ε := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set a := B * J with ha
  have ha0 : 0 ≤ a := mul_nonneg hB hJ
  set Λ := wOrder (L + r) a ε with hΛ
  set N := ⌈a⌉₊ + 1 with hN
  set R := ⌈2 * Λ⌉₊ + 1 with hR
  have hN0 : N ≠ 0 := by omega
  have hN1 : a ≤ N := by rw [hN]; push_cast; linarith [Nat.le_ceil a]
  have hN2 : (N : ℝ) ≤ a + 2 := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one ha0]
  have hR1 : 2 * Λ + 1 ≤ R := by rw [hR]; push_cast; linarith [Nat.le_ceil (2 * Λ)]
  obtain ⟨hΛ0, hmain⟩ := wOrder_spec (L := L) (n := L + r) (by omega) ha0 hε hε1 hN2 hR1
  obtain ⟨zN, zR⟩ := ceil_size ha0 hΛ0 hNZ hRZ
  have hL1 : L ≤ Z ^ 1 := by rw [pow_one]; omega
  have hLr : L + r ≤ Z ^ 1 := by rwa [pow_one]
  have hLc : Fintype.card (Fin L) ≤ Z ^ 1 := by simpa using hL1
  have hrc : Fintype.card (Fin r) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  set S₀ := mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
        (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
        (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
          mEnt (fun ω => of fun (l : Fin r) q => v ω l q))))) with hS₀
  have iH : mEnt h ⊆ S₀ := fun x hx => .inl hx
  have iβ : (fun ω => (β ω : ℂ)) ∈ S₀ := .inr (.inl rfl)
  have iS : ∀ k : Fin r, (fun ω => (s ω k : ℂ)) ∈ S₀ := fun k => .inr (.inr (.inl ⟨k, rfl⟩))
  have iT : ∀ l : Fin r, (fun ω => (t ω l : ℂ)) ∈ S₀ :=
    fun l => .inr (.inr (.inr (.inl ⟨l, rfl⟩)))
  have iU : ∀ k : Fin r, vEnt (fun ω => u ω k) ⊆ S₀ :=
    fun k => vEnt_sub.mpr fun q => .inr (.inr (.inr (.inr (.inl ⟨(k, q), rfl⟩))))
  have iV : ∀ l : Fin r, vEnt (fun ω => v ω l) ⊆ S₀ :=
    fun l => vEnt_sub.mpr fun q => .inr (.inr (.inr (.inr (.inr ⟨(l, q), rfl⟩))))
  set Ma : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω => expT N R (-(β ω : ℂ)) (h ω) with hMa
  set Ua : Ω → ℕ → Fin L → ℂ := fun ω k => expT N R (s ω k : ℂ) (h ω) *ᵥ u ω k with hUa
  set Va : Ω → ℕ → Fin L → ℂ :=
    fun ω l => (expT N R (-(t ω l : ℂ)) (h ω))ᵀ *ᵥ v ω l with hVa
  set Ea : Ω → Matrix (Fin r) (Fin r) ℂ :=
    fun ω => of fun k l => if Free.befP p k l then Va ω l ⬝ᵥ Ua ω k else 0 with hEa
  set e := (finSumFinEquiv : Fin L ⊕ Fin r ≃ Fin (L + r))
  set Bf : Ω → Matrix (Fin (L + r)) (Fin (L + r)) ℂ :=
    fun ω => reindex e e (Free.bord (Ma ω) p (Ua ω) (Va ω) r) with hBf
  have cA := (SC.neg (SC.mem (Z := Z) (μ := μ) iβ)).bind fun S₁ s1 t1 =>
      (sc_expT hL1 (sub_single.mp t1) (iH.trans s1) zN zR).bind fun S₂ s2 t2 =>
      (sc_oneM (S := S₂) hLc).bind fun S₃ s3 t3 => sc_maddM hLc hLc t3 (t2.trans s3)
  have rows : ∀ {W : Ω → ℕ → Fin L → ℂ} {c : ℕ}, (∀ k : Fin r, SC Z μ S₀ (vEnt fun ω => W ω k) c) →
      SC Z μ S₀ (mEnt fun ω => of fun (k : Fin r) q => W ω k q) (1 + c) := fun {W c} hW => by
    refine (SC.iUnion hrc hW).sub subset_rfl ?_
    rintro _ ⟨⟨k, q⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, q, rfl⟩
  have cU : SC Z μ S₀ (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) _ :=
    rows fun k => (sc_expT hL1 (iS k) iH zN zR).bind fun S₁ s1 t1 =>
      sc_mulVec hLc hLc t1 ((iU k).trans s1)
  have cV : SC Z μ S₀ (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) _ :=
    rows fun l => (SC.neg (SC.mem (iT l))).bind
      fun S₁ s1 t1 => (sc_expT hL1 (sub_single.mp t1) (iH.trans s1) zN zR).bind fun S₂ s2 t2 =>
      sc_mulVec (A := fun ω => (expT N R (-(t ω l : ℂ)) (h ω))ᵀ) hLc hLc
        (mEnt_sub.mpr fun i j => mEnt_sub.mp t2 j i) ((iV l).trans (s1.trans s2))
  have cE : ∀ S', (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) ⊆ S' →
      (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) ⊆ S' → SC Z μ S' (mEnt Ea) (2 * 1 + 5) := by
    intro S' hU hV
    refine sc_ent hrc hrc fun k l => ?_
    by_cases hb : Free.befP p k l = true
    · have e : (fun ω => Ea ω k l) = fun ω => Va ω l ⬝ᵥ Ua ω k := by
        funext ω; simp [Ea, hb]
      rw [e]
      exact sc_dot hLc (vEnt_sub.mpr fun q => mEnt_sub.mp hV l q)
        (vEnt_sub.mpr fun q => mEnt_sub.mp hU k q)
    · have e : (fun ω => Ea ω k l) = fun _ => (0 : ℂ) := by funext ω; simp [Ea, hb]
      rw [e]; exact sc_zero.le (by norm_num)
  have cB : ∀ S', (mEnt fun ω => 1 + Ma ω) ⊆ S' →
      (mEnt fun ω => of fun (k : Fin r) q => Ua ω k q) ⊆ S' →
      (mEnt fun ω => of fun (l : Fin r) q => Va ω l q) ⊆ S' → mEnt Ea ⊆ S' → mEnt Bf ⊆ S' := by
    intro S' h1 hU hV hE
    have key : ∀ x y, (fun ω => Free.bord (Ma ω) p (Ua ω) (Va ω) r x y) ∈ S' := by
      intro x y
      rcases x with i | k <;> rcases y with j | l
      · exact mEnt_sub.mp h1 j i
      · exact mEnt_sub.mp hV l i
      · exact mEnt_sub.mp hU k j
      · exact mEnt_sub.mp hE k l
    exact mEnt_sub.mpr fun i j => key (e.symm i) (e.symm j)
  have hsg : Free.sgnP p ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) _
  set A₀ : ℝ := (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 with hA₀
  set δ₁ : ℝ := N / R.factorial * Real.exp a with hδ₁
  set δ₂ : ℝ := 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ with hδ₂
  set b : ℝ := L * (Real.exp a * 1) with hb
  set d : ℝ := L * (δ₁ * 1) with hd
  have hyc : ∀ ω (c : ℂ), ‖c‖ ≤ B → ‖c • h ω‖ ≤ a := fun ω c hc => by
    rw [norm_smul]; exact mul_le_mul hc (hhJ ω) (norm_nonneg _) hB
  have hea := Real.exp_pos a
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have hx : (L : ℝ) ≤ L + 1 := by linarith
  have hx1 : (1 : ℝ) ≤ L + 1 := by linarith
  have hy : Real.exp a ≤ Real.exp a + 1 := by linarith
  have hy1 : (1 : ℝ) ≤ Real.exp a + 1 := by linarith
  have hb0 : 0 ≤ b := by positivity
  have hd0 : 0 ≤ d := by positivity
  have p3 : (1 : ℝ) ≤ (L + 1) ^ 3 := one_le_pow₀ hx1
  have hx3 : (L : ℝ) + 1 ≤ (L + 1) ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hxL3 : (L : ℝ) ^ 3 ≤ (L + 1) ^ 3 := by gcongr
  have hy2 : Real.exp a + 1 ≤ (Real.exp a + 1) ^ 2 := le_self_pow₀ hy1 (by norm_num)
  have hA1 : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le p3 (one_le_pow₀ hy1)
  have c1 : 1 + Real.exp a ≤ A₀ :=
    calc 1 + Real.exp a = Real.exp a + 1 := by ring
      _ ≤ (Real.exp a + 1) ^ 2 := hy2
      _ ≤ A₀ := le_mul_of_one_le_left (by positivity) p3
  have c2 : b ≤ A₀ := by
    calc b = L * Real.exp a := by rw [hb, mul_one]
      _ ≤ (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 := by
          gcongr
          · linarith
          · linarith
  have c3 : L * (b * b) ≤ A₀ := by
    calc L * (b * b) = (L : ℝ) ^ 3 * Real.exp a ^ 2 := by rw [hb]; ring
      _ ≤ (L + 1) ^ 3 * (Real.exp a + 1) ^ 2 := by gcongr
  have q1 : (1 : ℝ) * 1 ≤ (L + 1) ^ 3 * (Real.exp a + 1) :=
    mul_le_mul p3 hy1 zero_le_one (by positivity)
  have c4 : δ₁ ≤ δ₂ := by
    rw [hδ₂]
    calc δ₁ = 1 * δ₁ := by ring
      _ ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ := by gcongr; linarith
  have c5 : d ≤ δ₂ := by
    rw [hd, hδ₂, mul_one]
    have : (L : ℝ) ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) := by
      have := mul_le_mul hx3 hy1 zero_le_one (by positivity)
      linarith
    gcongr
  have c6 : L * (2 * b * d) ≤ δ₂ := by
    calc L * (2 * b * d) = 2 * (L : ℝ) ^ 3 * Real.exp a * δ₁ := by rw [hb, hd]; ring
      _ ≤ 2 * (L + 1) ^ 3 * (Real.exp a + 1) * δ₁ := by gcongr
  have hc1 : Fintype.card (Fin L ⊕ Fin r) = L + r := by simp
  have hc2 : Fintype.card (Fin L) = L := Fintype.card_fin L
  have err : ∀ ω, (3 / 4 : ℝ) ≤ ‖(1 + Ma ω).det‖ ∧ ‖(Bf ω).det / (1 + Ma ω).det -
      (Free.bord (exp (-((β ω : ℂ) • h ω))) p (fun k => exp ((s ω k : ℂ) • h ω) *ᵥ u ω k)
        (fun l => (exp (-((t ω l : ℂ) • h ω)))ᵀ *ᵥ v ω l) r).det /
          (1 + exp (-((β ω : ℂ) • h ω))).det‖ ≤ ε := by
    intro ω
    obtain ⟨hβ0, hβ1⟩ := hβ ω
    have nβ : ‖-(β ω : ℂ)‖ ≤ B := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ0]; exact hβ1
    have nS : ∀ k, ‖(s ω k : ℂ)‖ ≤ B := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hs ω k
    have nT : ∀ l, ‖-(t ω l : ℂ)‖ ≤ B := fun l => by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact ht ω l
    have FM := expT_ent (hyc ω _ nβ) hN0 hN1 R
    have FS := fun k => expT_ent (hyc ω _ (nS k)) hN0 hN1 R
    have FT := fun l => expT_ent (hyc ω _ (nT l)) hN0 hN1 R
    simp only [neg_smul] at FM FT
    have hP := bord_bounds (r := r) p (M := exp (-((β ω : ℂ) • h ω))) (M' := Ma ω)
      (U := fun k => exp ((s ω k : ℂ) • h ω) *ᵥ u ω k) (U' := Ua ω)
      (V := fun l => (exp (-((t ω l : ℂ) • h ω)))ᵀ *ᵥ v ω l) (V' := Va ω)
      (fun i j => (FM i j).2.1) (fun i j => (FM i j).1) (fun i j => (FM i j).2.2)
      (fun k q => norm_mulVec_le (fun i j => (FS k i j).2.1) (hu ω k) hea.le q)
      (fun k q => norm_mulVec_le (fun i j => (FS k i j).1) (hu ω k) hea.le q)
      (fun l q => norm_mulVec_le (fun i j => (FT l j i).2.1) (hv ω l) hea.le q)
      (fun l q => norm_mulVec_le (fun i j => (FT l j i).1) (hv ω l) hea.le q)
      (fun k q => norm_mulVec_sub_le (fun i j => (FS k i j).2.2) (hu ω k) hδ₁0 q)
      (fun l q => norm_mulVec_sub_le (fun i j => (FT l j i).2.2) (hv ω l) hδ₁0 q)
      hb0 hd0 c1 c2 c3 c4 c5 c6
    have hQ : ∀ i j, ‖(1 + exp (-((β ω : ℂ) • h ω))) i j‖ ≤ A₀ := fun i j =>
      (norm_add_le _ _).trans (by linarith [norm_one_apply_le i j, (FM i j).2.1])
    have hQ' : ∀ i j, ‖(1 + Ma ω) i j‖ ≤ A₀ := fun i j =>
      (norm_add_le _ _).trans (by linarith [norm_one_apply_le i j, (FM i j).1])
    have hQQ : ∀ i j, ‖(1 + exp (-((β ω : ℂ) • h ω))) i j - (1 + Ma ω) i j‖ ≤ δ₂ := by
      intro i j
      rw [Matrix.add_apply, Matrix.add_apply, add_sub_add_left_eq_sub]
      exact (FM i j).2.2.trans c4
    have hr := norm_ratio_sub_le hA1 (by rw [hc1]; omega) (by rw [hc2]; omega)
      (fun x y => (hP x y).1) (fun x y => (hP x y).2.1) (fun x y => (hP x y).2.2) hQ hQ' hQQ
      (Free.one_le_norm_det (hh ω) (β ω)) (by rw [hc1, hc2]; linarith [hmain])
    rw [hc1, hc2] at hr
    refine ⟨norm_det_ge hA1 (by rw [hc1]; omega) (by rw [hc2]; omega)
      (fun x y => (hP x y).1) (fun x y => (hP x y).2.1) (fun x y => (hP x y).2.2) hQ hQ' hQQ
      (Free.one_le_norm_det (hh ω) (β ω)) (by rw [hc1, hc2]; linarith [hmain]), ?_⟩
    rw [hBf, det_reindex_self]
    exact hr.2.trans (by linarith [hmain])
  have comp := cA.bind fun S₁ s1 t1 => (cU.sub s1 subset_rfl).bind fun S₂ s2 t2 =>
    (cV.sub (s1.trans s2) subset_rfl).bind fun S₃ s3 t3 =>
    (cE S₃ (t2.trans s3) t3).bind fun S₄ s4 t4 =>
    (sc_det hLr (cB S₄ (t1.trans (s2.trans (s3.trans s4))) (t2.trans (s3.trans s4)) (t3.trans s4)
      t4)).bind fun S₅ s5 t5 =>
    (sc_det hL1 (t1.trans (s2.trans (s3.trans (s4.trans s5))))).bind fun S₆ s6 t6 =>
    (sc_div (s6 (sub_single.mp t5)) (sub_single.mp t6) fun ω => hμ1.trans (err ω).1).bind
      fun S₇ s7 t7 => (sc_gauss (S := S₇) hsg (by simp [Free.sgnP])).bind fun S₈ s8 t8 =>
    sc_mul (sub_single.mp t8) (s8 (sub_single.mp t7))
  refine ⟨_, comp.le (by norm_num), fun ω => ?_⟩
  · rw [Free.corr_eq (hh ω) (β ω) p hp1 hp2, ← mul_sub, norm_mul]
    have : ‖Free.sgnP p‖ = 1 := by simp [Free.sgnP]
    rw [this, one_mul]
    exact (err ω).2

section Helpers

variable {L : ℕ}

private lemma desc_nonneg : ∀ {t : ℝ} {l : List ℝ}, Desc t l → 0 ≤ t
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2⟩ => (desc_nonneg h2).trans h1

private lemma mergeL_length {α : Type*} (p : List Bool) (a b : ℕ → α) :
    (mergeL p a b).length = p.length := by
  induction p generalizing a b with
  | nil => rfl
  | cons c p ih => cases c <;> simp [mergeL, ih]

private lemma list_length_eq_count_true_add_false (p : List Bool) :
    p.length = p.count true + p.count false := by
  induction p with
  | nil => simp
  | cons c p ih => cases c <;> simp [ih] <;> omega

private lemma mergeL_mem_bounds {α : Type*} (p : List Bool) (a b : ℕ → α) :
    ∀ x ∈ mergeL p a b, (∃ k < p.count true, x = a k) ∨ (∃ l < p.count false, x = b l) := by
  induction p generalizing a b with
  | nil => intro x hx; simp [mergeL] at hx
  | cons c p ih =>
    intro x hx
    cases c with
    | true =>
      simp only [mergeL, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl ⟨0, by simp, rfl⟩
      · rcases ih (fun k => a (k + 1)) b x hx' with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
        · exact Or.inl ⟨k + 1, by simp; omega, rfl⟩
        · exact Or.inr ⟨l, by simpa using hl, rfl⟩
    | false =>
      simp only [mergeL, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inr ⟨0, by simp, rfl⟩
      · rcases ih a (fun l => b (l + 1)) x hx' with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
        · exact Or.inl ⟨k, by simpa using hk, rfl⟩
        · exact Or.inr ⟨l + 1, by simp; omega, rfl⟩

private lemma norm_cr_le_one {u : Fin L → ℂ} (hu : ∑ q, ‖u q‖ ^ 2 ≤ 1) :
    ‖(Free.Op.cr u).mat‖ ≤ 1 := by
  set M : Fock L := Free.cr u
  have hconj : Mᴴ = Free.an (star u) := by
    have hcr : Free.cr u = (Free.an (star u))ᴴ := by
      rw [Free.an_conjTranspose, star_star]
    show (Free.cr u)ᴴ = Free.an (star u)
    rw [hcr, conjTranspose_conjTranspose]
  have hcar : Mᴴ * M + M * Mᴴ = ((∑ q, ‖u q‖ ^ 2 : ℝ) : ℂ) • (1 : Fock L) := by
    rw [hconj, Free.an_cr]
    congr 1
    simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖M.toEuclideanLin x‖ ≤ ‖x‖
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hinner : ∀ (N : Fock L),
        (@inner ℂ _ _ x ((Nᴴ * N).toEuclideanLin x)).re = ‖N.toEuclideanLin x‖ ^ 2 := fun N => by
      have h1 : @inner ℂ _ _ x ((Nᴴ * N).toEuclideanLin x) =
          @inner ℂ _ _ (N.toEuclideanLin x) (N.toEuclideanLin x) := by
        have hmul : (Nᴴ * N).toEuclideanLin x = Nᴴ.toEuclideanLin (N.toEuclideanLin x) := by
          ext S; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hsum := congrArg (fun A : Fock L => (@inner ℂ _ _ x (A.toEuclideanLin x)).re) hcar
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsum
    have h1 := hinner M
    have h2 : (@inner ℂ _ _ x ((M * Mᴴ).toEuclideanLin x)).re = ‖Mᴴ.toEuclideanLin x‖ ^ 2 := by
      simpa [conjTranspose_conjTranspose] using hinner Mᴴ
    have h3 : (@inner ℂ _ _ x ((1 : Fock L).toEuclideanLin x)).re = ‖x‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [h1, h2, h3] at hsum
    have hnonneg : 0 ≤ ‖Mᴴ.toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have hle : (∑ q, ‖u q‖ ^ 2) * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    linarith
  nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]

private lemma norm_an_le_one {v : Fin L → ℂ} (hv : ∑ q, ‖v q‖ ^ 2 ≤ 1) :
    ‖(Free.Op.an v).mat‖ ≤ 1 := by
  have hstar : ∑ q, ‖(star v) q‖ ^ 2 ≤ 1 := by
    simpa [Pi.star_apply, norm_star] using hv
  have hcr := norm_cr_le_one hstar
  have heq : (Free.Op.an v).mat = ((Free.Op.cr (star v)).mat)ᴴ := by
    simp [Free.Op.mat, ← Free.an_conjTranspose]
  rw [heq, Matrix.l2_opNorm_conjTranspose]
  exact hcr

private lemma heat_trace_nonneg_and_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    0 ≤ (heat A (t : ℂ)).trace.re ∧ (heat A (t : ℂ)).trace.im = 0 := by
  set M : Matrix n n ℂ := exp ((-(t / 2 : ℝ) : ℂ) • A)
  have hM_herm : Mᴴ = M := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  have hfac : heat A (t : ℂ) = Mᴴ * M := by
    rw [hM_herm, heat, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
    congr 1
    rw [smul_neg, ← neg_smul]
    congr 1
    push_cast; ring
  have htr : (heat A (t : ℂ)).trace = ∑ i, ∑ j, ((‖M j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hfac, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [htr, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => by
      rw [Complex.ofReal_re]
      exact sq_nonneg _
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => Complex.ofReal_im _

lemma one_le_heat_quad_trace_re {h : Matrix (Fin L) (Fin L) ℂ} (hh : h.IsHermitian) (β : ℝ) :
    1 ≤ (heat (quad h) (β : ℂ)).trace.re := by
  set M : Fock L := exp ((-(β / 2 : ℝ) : ℂ) • quad h)
  have hQ : (quad h).IsHermitian := quad_herm hh
  have hM_herm : Mᴴ = M := by
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hQ.eq, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  have hfac : heat (quad h) (β : ℂ) = Mᴴ * M := by
    rw [hM_herm, heat, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl (quad h)).smul_left _).smul_right _), ← add_smul]
    congr 1
    rw [smul_neg, ← neg_smul]
    congr 1
    push_cast; ring
  have hdiag_nonneg : ∀ S : Finset (Fin L), 0 ≤ (heat (quad h) (β : ℂ) S S).re := fun S => by
    rw [hfac, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun T _ => ?_
    simp only [conjTranspose_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact sq_nonneg _
  have hvac : heat (quad h) (β : ℂ) ∅ ∅ = 1 := by
    have : heat (quad h) (β : ℂ) = exp (-((β : ℂ) • quad h)) := by rw [heat, smul_neg]
    rw [this]
    exact Free.vac_entry (Free.exp_vac h (β : ℂ))
  rw [Matrix.trace, Complex.re_sum]
  have hmem : (∅ : Finset (Fin L)) ∈ Finset.univ := Finset.mem_univ _
  calc (1 : ℝ) = (heat (quad h) (β : ℂ) ∅ ∅).re := by rw [hvac]; simp
    _ ≤ ∑ S ∈ Finset.univ, (heat (quad h) (β : ℂ) S S).re :=
        Finset.single_le_sum (fun S _ => hdiag_nonneg S) hmem

private lemma norm_entry_le_one_of_sq_sum {u : Fin L → ℂ} (hu : ∑ q, ‖u q‖ ^ 2 ≤ 1) (q : Fin L) :
    ‖u q‖ ≤ 1 := by
  have hsq : ‖u q‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖u i‖) (Finset.mem_univ q)).trans hu
  nlinarith [norm_nonneg (u q)]

end Helpers

/-- **Size of the dark factor**, up to `3 ε Re Tr e^{-β Q(h)}`. -/
theorem sc_dark {L r : ℕ} (hL : 0 < L) (p : List Bool)
    (hp1 : p.count true = r) (hp2 : p.count false = r) (h : Ω → Matrix (Fin L) (Fin L) ℂ)
    (β : Ω → ℝ) (s t : Ω → ℕ → ℝ) (u v : Ω → ℕ → Fin L → ℂ) {J B ε : ℝ} (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : ∀ ω, (h ω).IsHermitian)
    (hhJ : ∀ ω, ‖h ω‖ ≤ J) (hβ : ∀ ω, β ω ≤ B)
    (hdesc : ∀ ω, Desc (β ω) (mergeL p (s ω) (t ω))) (hs : ∀ ω k, |s ω k| ≤ B)
    (ht : ∀ ω l, |t ω l| ≤ B) (hu : ∀ ω k, ∑ q, ‖u ω k q‖ ^ 2 ≤ 1)
    (hv : ∀ ω l, ∑ q, ‖v ω l q‖ ^ 2 ≤ 1) (ih : mEnt h ⊆ S) (iβ : (fun ω => (β ω : ℂ)) ∈ S)
    (is : vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ⊆ S)
    (it : vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ⊆ S)
    (iu : mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ⊆ S)
    (iv : mEnt (fun ω => of fun (l : Fin r) q => v ω l q) ⊆ S) (hμ1 : μ ≤ 3 / 4)
    (hLZ : L + r ≤ Z) (hNZ : B * J + 2 ≤ Z) (hRZ : 2 * wOrder (L + r) (B * J) ε + 2 ≤ Z)
    (hGZ : 2 * gtOrder L (B * J) ε + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ S {z} 520 ∧
      ∀ ω, ‖z ω - trace (chainL (quad (h ω)) (β ω) (mergeL p
          (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
          (fun l => (t ω l, (Free.Op.an (v ω l)).mat))))‖ ≤
        3 * ε * (heat (quad (h ω)) (β ω : ℂ)).trace.re := by
  have hβ0 : ∀ ω, 0 ≤ β ω ∧ β ω ≤ B := fun ω => ⟨desc_nonneg (hdesc ω), hβ ω⟩
  obtain ⟨z_c, hc_comp, hc_err⟩ := sc_wick (Z := Z) (μ := μ) hL p hp1 hp2 h β s t u v hJ hB hε hε1
    hh hhJ hβ0 hs ht (fun ω k q => norm_entry_le_one_of_sq_sum (hu ω k) q)
    (fun ω l q => norm_entry_le_one_of_sq_sum (hv ω l) q) hμ1 hLZ hNZ hRZ
  obtain ⟨z_Z, hZ_comp, hZ_err⟩ := sc_gaussTrace (Z := Z) (μ := μ) hL h β hJ hB hε hε1 hh hhJ
    hβ0 (by omega) hNZ hGZ
  have hSc : mEnt h ∪ ({fun ω => (β ω : ℂ)} ∪
      (vEnt (fun ω (k : Fin r) => (s ω k : ℂ)) ∪ (vEnt (fun ω (l : Fin r) => (t ω l : ℂ)) ∪
      (mEnt (fun ω => of fun (k : Fin r) q => u ω k q) ∪
        mEnt (fun ω => of fun (l : Fin r) q => v ω l q))))) ⊆ S := by
    refine Set.union_subset ih (Set.union_subset (Set.singleton_subset_iff.mpr iβ)
      (Set.union_subset is (Set.union_subset it (Set.union_subset iu iv))))
  have hSZ : mEnt h ∪ {fun ω => (β ω : ℂ)} ⊆ S :=
    Set.union_subset ih (Set.singleton_subset_iff.mpr iβ)
  refine ⟨fun ω => z_c ω * z_Z ω, ((hc_comp.sub hSc subset_rfl).mul (hZ_comp.sub hSZ
    subset_rfl)).le (by norm_num), fun ω => ?_⟩
  · set Zq : ℂ := (heat (quad (h ω)) (β ω : ℂ)).trace
    have hZeq : trace (exp (-((β ω : ℂ) • quad (h ω)))) = Zq := by
      simp [Zq, heat, smul_neg]
    have hZ1 : 1 ≤ Zq.re := one_le_heat_quad_trace_re (hh ω) (β ω)
    have hZim : Zq.im = 0 := (heat_trace_nonneg_and_im_zero (quad_herm (hh ω)) (β ω)).2
    have hZnorm : ‖Zq‖ = Zq.re := by
      have hZre_nonneg : 0 ≤ Zq.re := by linarith
      rw [Complex.norm_eq_sqrt_sq_add_sq, hZim, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq hZre_nonneg]
    have hZne : Zq ≠ 0 := by
      intro h0
      have : Zq.re = 0 := by rw [h0]; simp
      linarith
    let lst : List (ℝ × Fock L) := mergeL p (fun k => (s ω k, (Free.Op.cr (u ω k)).mat))
      (fun l => (t ω l, (Free.Op.an (v ω l)).mat))
    set tr : ℂ := trace (chainL (quad (h ω)) (β ω) lst)
    set corrV : ℂ := Free.corr (h ω) (β ω) p (fun k => (s ω k : ℂ)) (fun l => (t ω l : ℂ))
      (u ω) (v ω)
    have htr_eq : tr = corrV * Zq := by
      have h1 : lst = (mergeL p (fun k => (s ω k, Free.Op.cr (u ω k)))
          (fun l => (t ω l, Free.Op.an (v ω l)))).map (fun x => (x.1, x.2.mat)) := by
        simp only [lst, Free.map_mergeL]
      have h2 : chainL (quad (h ω)) (β ω) lst =
          Free.tord (h ω) (β ω : ℂ) (mergeL p (fun k => ((s ω k : ℂ), Free.Op.cr (u ω k)))
            (fun l => ((t ω l : ℂ), Free.Op.an (v ω l)))) := by
        rw [h1, chainL_quad, Free.map_mergeL]
      rw [show tr = trace (chainL (quad (h ω)) (β ω) lst) from rfl, h2]
      unfold corrV Free.corr
      rw [hZeq, div_mul_cancel₀ _ hZne]
    have hcorr_le : ‖corrV‖ ≤ 1 := by
      have hlst_fst : lst.map Prod.fst = mergeL p (s ω) (t ω) := by
        simp only [lst, Free.map_mergeL]
      have hlst_norm : ∀ x ∈ lst, ‖x.2‖ ≤ 1 := by
        intro x hx
        rcases mergeL_mem_bounds p _ _ x hx with ⟨k, -, rfl⟩ | ⟨l, -, rfl⟩
        · exact norm_cr_le_one (hu ω k)
        · exact norm_an_le_one (hv ω l)
      have htr_le : ‖tr‖ ≤ Zq.re := by
        have h1 : ‖(1 : Fock L)‖ ≤ 1 := norm_one_matrix_le
        have hbd := norm_trace_chainL_le (quad_herm (hh ω)) (by rw [hlst_fst]; exact hdesc ω)
          hlst_norm h1
        rw [Matrix.one_mul] at hbd
        exact hbd
      rw [htr_eq, norm_mul, hZnorm] at htr_le
      nlinarith
    have hZc_err : ‖z_c ω - corrV‖ ≤ ε := hc_err ω
    have hZZ_err : ‖z_Z ω - Zq‖ ≤ ε := by rw [← hZeq]; exact hZ_err ω
    have hzZ_norm : ‖z_Z ω‖ ≤ Zq.re + ε := by
      have := norm_sub_norm_le (z_Z ω) Zq
      linarith [hZnorm]
    have hsplit : z_c ω * z_Z ω - tr = (z_c ω - corrV) * z_Z ω + corrV * (z_Z ω - Zq) := by
      rw [htr_eq]; ring
    rw [hsplit]
    calc ‖(z_c ω - corrV) * z_Z ω + corrV * (z_Z ω - Zq)‖
        ≤ ‖(z_c ω - corrV) * z_Z ω‖ + ‖corrV * (z_Z ω - Zq)‖ := norm_add_le _ _
      _ = ‖z_c ω - corrV‖ * ‖z_Z ω‖ + ‖corrV‖ * ‖z_Z ω - Zq‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε * (Zq.re + ε) + 1 * ε := by gcongr
      _ ≤ 3 * ε * Zq.re := by nlinarith

end ImpurityComplexity.Arith
