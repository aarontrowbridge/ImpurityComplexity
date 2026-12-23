import ImpurityComplexity.DMFTMultiFrames

/-!
# Attaching a register whose kicks have prescribed overlaps

`Sys.att` is a system `A` with a register at infinite temperature. The operators become
`a_α ⊗ |f⟩⟨g_α|`, and the kick `j` turns the unitary `W_j` of `exists_frames` into `W_{j+1}`. The
Green's function of `A` is multiplied by the overlap of the rows `g_α` of `W_s` and `g_α'` of `W_s'`
for the numbers `s`, `s'` of kick times passed at the two points, divided by the dimension
(`att_K`). The cone of bath kernels is therefore stable under this multiplication (`cone_mult`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

variable {N m : ℕ} {T β δ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β)

lemma heat_zeroH {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) :
    heat (0 : Matrix n n ℂ) z = 1 := by simp [heat]

lemma heis_zeroH {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) (X : Matrix n n ℂ) :
    heis 0 z X = X := by simp [heis, heat_zeroH]

/-- The kick that turns `W_j` into `W_{j+1}`. -/
def kk {n : Type*} [Fintype n] [DecidableEq n] (W : ℕ → Matrix n n ℂ) (j : ℕ) : Matrix n n ℂ :=
  W (j + 1) * (W j)ᴴ

lemma kk_unit {n : Type*} [Fintype n] [DecidableEq n] {W : ℕ → Matrix n n ℂ}
    (hW : ∀ s, (W s)ᴴ * W s = 1) (j : ℕ) : (kk W j)ᴴ * kk W j = 1 :=
  Drive.mul_unit (hW _) (by rw [conjTranspose_conjTranspose]; exact unit_comm (hW j))

/-- **The twist of these kicks** is `W_s W_0†`, where `s` is the number of kick times passed. -/
lemma acc_kk {n : Type*} [Fintype n] [DecidableEq n] {W : ℕ → Matrix n n ℂ}
    (hW : ∀ s, (W s)ᴴ * W s = 1) (hN : 0 < N) (t : ℝ) :
    ∀ n i : ℕ, i + n ≤ N → ∃ s : ℕ, i ≤ s ∧ s ≤ i + n ∧
      (∀ j, i ≤ j → j < i + n → (Drive.Act T N δ t j ↔ j < s)) ∧
      acc (kel hT hβ).toContour (0 : Matrix _ _ ℂ) (jsR (trp T N δ (kk W)) i n) t =
        W s * (W i)ᴴ := by
  intro n
  induction n with
  | zero =>
    intro i _
    exact ⟨i, le_rfl, by omega, fun j h1 h2 => absurd h2 (by omega), by
      simp [jsR, acc, unit_comm (hW i)]⟩
  | succ n ih =>
    intro i hi
    by_cases hA : Drive.Act T N δ t i
    · obtain ⟨s, h1, h2, h3, h5⟩ := ih (i + 1) (by omega)
      refine ⟨s, by omega, by omega, fun j hj1 hj2 => ?_, ?_⟩
      · rcases hj1.eq_or_lt with rfl | hj1
        · exact ⟨fun _ => by omega, fun _ => hA⟩
        · exact h3 j (by omega) (by omega)
      · have hA' : xg T N δ i < t ∧ t < 2 * T - xg T N δ i := hA
        rw [jsR, acc, h5]
        simp only [trp]
        rw [cj, ite_eq_left hA', heis_zeroH, kk, Matrix.mul_assoc, ← Matrix.mul_assoc _ (W (i + 1)),
          hW, Matrix.one_mul]
    · refine ⟨i, le_rfl, by omega, fun j hj1 hj2 => ⟨fun h => absurd ?_ hA, fun h => absurd h
        (by omega)⟩, ?_⟩
      · rcases hj1.eq_or_lt with rfl | hj1
        · exact h
        · have := xg_lt (δ := δ) hT hN hj1
          exact ⟨this.trans h.1, by linarith [h.2]⟩
      · rw [acc_out, unit_comm (hW i)]
        intro p hp h
        obtain ⟨j, hj, -, rfl⟩ := mem_jsR hp
        refine hA ?_
        rcases hj.eq_or_lt with rfl | hj
        · exact h
        · have := xg_lt (δ := δ) hT hN hj
          simp only [trp] at h
          exact ⟨this.trans h.1, by linarith [h.2]⟩

lemma st_le (N : ℕ) (δ t : ℝ) : st T N δ t ≤ N := by
  classical
  rw [st]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma acc_kk_st {n : Type*} [Fintype n] [DecidableEq n] {W : ℕ → Matrix n n ℂ}
    (hW : ∀ s, (W s)ᴴ * W s = 1) (hN : 0 < N) (t : ℝ) :
    acc (kel hT hβ).toContour (0 : Matrix _ _ ℂ)
      (jsR (trp T N δ (ext1 (N := N) fun i => kk W i)) 0 N) t = W (st T N δ t) * (W 0)ᴴ := by
  have hj : jsR (trp T N δ (ext1 (N := N) fun i => kk W i)) 0 N =
      jsR (trp T N δ (kk W)) 0 N := by
    rw [jsR_eq, jsR_eq]
    congr 1
    funext j
    simp [trp, ext1, j.2]
  obtain ⟨s, -, h2, h3, h5⟩ := acc_kk hT hβ hW hN t N 0 (by omega)
  have hst : st T N δ t = s := st_eq (by omega) fun j hj => h3 j (by omega) (by omega)
  rw [hj, h5, hst]

/-! ### The register as a system -/

section
variable (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)

/-- A finite system at infinite temperature with the kicks `W_{j+1} W_j†`. -/
def regS (m : ℕ) {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] (W : ℕ → Matrix R R ℂ)
    (hW : ∀ s, (W s)ᴴ * W s = 1) : Sys (fk hT hβ hN hδ hδ1) m where
  N := R
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := 0
  P := 1
  V i := kk W i
  a _ := 0
  H_herm := isHermitian_zero
  P_herm := isHermitian_one
  P_sq := Matrix.one_mul _
  PH := by rw [Matrix.one_mul, Matrix.mul_one]
  V_unit i := kk_unit hW i
  PV i := by rw [Matrix.one_mul, Matrix.mul_one]
  a_norm _ := by simp
  Pa _ := by simp

variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] (W : ℕ → Matrix R R ℂ)
  (hW : ∀ s, (W s)ᴴ * W s = 1)

lemma regS_Z : (regS hT hβ hN hδ hδ1 m W hW).Z = Fintype.card R := by
  change (heat (0 : Matrix R R ℂ) (β : ℂ)).trace.re = _
  rw [heat_zeroH, trace_one]
  simp

/-- The kicks of the register. -/
def regE (T : ℝ) (N : ℕ) (δ : ℝ) (W : ℕ → Matrix R R ℂ) : List (Ins R) :=
  kickList (Fin.append (fun j : Fin N => xg T N δ j) fun j : Fin N => 2 * T - xg T N δ j)
    (Fin.append id id) (Fin.append (fun _ : Fin N => false) fun _ : Fin N => true)
    fun i : Fin N => kk W i

lemma inv_regE : inv (regE T N δ W) = 0 := by
  have h := inv_even_left (regE T N δ W) [] (by
    intro x hx; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; rfl)
  simpa [inv] using h

include hN hδ hδ1 hW in
/-- The ordered trace of two operators in the register. -/
lemma reg_utr (F F' : Matrix R R ℂ) {τ τ' : ℝ}
    (hd : Dis (regE T N δ W ++ [⟨τ, F, false⟩, ⟨τ', F', false⟩])) (hne : τ ≠ τ') :
    utr (kel hT hβ).toContour 0 (regE T N δ W ++ [⟨τ, F, false⟩, ⟨τ', F', false⟩]) =
      (F * (W (st T N δ τ) * (W (st T N δ τ'))ᴴ) *
        (F' * (W (st T N δ τ') * (W (st T N δ τ))ᴴ))).trace := by
  have hf : ctr (kel hT hβ).toContour 0 (regE T N δ W ++ [⟨τ, F, false⟩, ⟨τ', F', false⟩]) =
      ctr (kel hT hβ).toContour 0 (List.map (tw (acc (kel hT hβ).toContour 0
        (jsR (trp T N δ (ext1 (N := N) fun i => kk W i)) 0 N)))
          [⟨τ, F, false⟩, ⟨τ', F', false⟩]) :=
    ctr_fold hT hβ N δ hN hδ hδ1 isHermitian_zero (V := fun i : Fin N => kk W i)
      (fun i => kk_unit hW i) [⟨τ, F, false⟩, ⟨τ', F', false⟩] hd
  set w := acc (kel hT hβ).toContour 0 (jsR (trp T N δ (ext1 (N := N) fun i => kk W i)) 0 N)
    with hw
  have hw' : ∀ t, w t = W (st T N δ t) * (W 0)ᴴ := acc_kk_st hT hβ hW hN
  rw [ctr_eq_utr, inv_even_right _ _ (by simp), inv_regE, pow_zero, one_mul, ctr_eq_utr,
    show inv (List.map (tw w) [⟨τ, F, false⟩, ⟨τ', F', false⟩]) = 0 by simp [inv, tw],
    pow_zero, one_mul] at hf
  rw [hf]
  set Y := (w τ)ᴴ * F * w τ
  set Y' := (w τ')ᴴ * F' * w τ'
  have hYY : (Y * Y').trace = (F * (W (st T N δ τ) * (W (st T N δ τ'))ᴴ) *
        (F' * (W (st T N δ τ') * (W (st T N δ τ))ᴴ))).trace := by
    have h1 : w τ * (w τ')ᴴ = W (st T N δ τ) * (W (st T N δ τ'))ᴴ := by
      rw [hw', hw', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (W 0)ᴴ, hW, Matrix.one_mul]
    have h2 : w τ' * (w τ)ᴴ = W (st T N δ τ') * (W (st T N δ τ))ᴴ := by
      rw [hw', hw', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (W 0)ᴴ, hW, Matrix.one_mul]
    rw [← h1, ← h2]
    have e : Y * Y' = (w τ)ᴴ * (F * (w τ * (w τ')ᴴ) * (F' * w τ')) := by
      simp only [Y, Y', Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ho : utr (kel hT hβ).toContour 0 (List.map (tw w)
      [⟨τ, F, false⟩, ⟨τ', F', false⟩]) = (Y * Y').trace := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [List.map_cons, List.map_nil]
      rw [utr, tsort_eq (s := [tw w ⟨τ', F', false⟩, tw w ⟨τ, F, false⟩])
        (List.Perm.swap _ _ _) (by simpa [SSorted, tw] using hlt)]
      simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
        heis_zeroH, heat_zeroH, Matrix.one_mul]
      exact Matrix.trace_mul_comm _ _
    · simp only [List.map_cons, List.map_nil]
      rw [utr, tsort_eq (s := [tw w ⟨τ, F, false⟩, tw w ⟨τ', F', false⟩])
        (List.Perm.refl _) (by simpa [SSorted, tw] using hlt)]
      simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
        heis_zeroH, heat_zeroH, Matrix.one_mul]
      rfl
  rw [ho, hYY]

end

/-! ### The register attached to a system -/

section
variable {hT hβ} {hN : 0 < N} {hδ : 0 < δ} {hδ1 : δ < 1}
variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

/-- The operator `|f⟩⟨g|` of the register. -/
def fg (f g : R) : Matrix R R ℂ := Matrix.single f g 1

lemma norm_fg (f g : R) : ‖fg f g‖ ≤ 1 := by
  have h1 : ‖fg f g‖ * ‖fg f g‖ = ‖(diagonal (Pi.single g 1) : Matrix R R ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self (x := fg f g), star_eq_conjTranspose, fg,
      conjTranspose_single, single_mul_single_same, star_one, mul_one, diagonal_single]
  have h2 : ‖(Pi.single g 1 : R → ℂ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases eq_or_ne i g with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  rw [Matrix.l2_opNorm_diagonal] at h1
  nlinarith [norm_nonneg (fg f g)]

lemma fg_trace (f g g' : R) (X Y : Matrix R R ℂ) :
    (fg f g * X * ((fg f g')ᴴ * Y)).trace = X g g' * Y f f := by
  have h1 : (fg f g')ᴴ = Matrix.single g' f 1 := by
    rw [fg, conjTranspose_single, star_one]
  have h2 : fg f g * X * ((fg f g')ᴴ * Y) = X g g' • (Matrix.single f f 1 * Y) := by
    rw [h1, ← Matrix.mul_assoc, fg, single_mul_mul_single]
    simp [← Matrix.smul_mul, smul_single]
  rw [h2, trace_smul, smul_eq_mul]
  congr 1
  simp [trace_single_mul]

/-- **The system `A` with the register** and the operators `a_α ⊗ |f⟩⟨g_α|`. -/
def Sys.att (A : Sys (fk hT hβ hN hδ hδ1) m) (W : ℕ → Matrix R R ℂ)
    (hW : ∀ s, (W s)ᴴ * W s = 1) (f : R) (g : Fin m → R) : Sys (fk hT hβ hN hδ hδ1) m where
  N := A.N × (regS hT hβ hN hδ hδ1 m W hW).N
  ft := inferInstance
  de := inferInstance
  ne := inferInstance
  H := Sys.cH A (regS hT hβ hN hδ hδ1 m W hW)
  P := A.P ⊗ₖ (1 : Matrix (regS hT hβ hN hδ hδ1 m W hW).N (regS hT hβ hN hδ hδ1 m W hW).N ℂ)
  V i := A.V i ⊗ₖ (regS hT hβ hN hδ hδ1 m W hW).V i
  a α := A.a α ⊗ₖ (fg f (g α) : Matrix R R ℂ)
  H_herm := Sys.cH_herm _ _
  P_herm := by rw [Matrix.IsHermitian, conjTranspose_kronecker, A.P_herm.eq, conjTranspose_one]
  P_sq := by rw [← mul_kronecker_mul, A.P_sq, Matrix.one_mul, one_kronecker_one]
  PH := by
    rw [Sys.cH, Matrix.mul_add, Matrix.add_mul]
    simp only [← mul_kronecker_mul, A.PH, Matrix.mul_one, Matrix.one_mul]
  V_unit i := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, A.V_unit,
      (regS hT hβ hN hδ hδ1 m W hW).V_unit, one_kronecker_one]
  PV i := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, A.PV, Matrix.one_mul, Matrix.mul_one]
  a_norm α := norm_kron (A.a_norm α) (norm_fg _ _)
  Pa α := by
    change A.P ⊗ₖ (1 : Matrix R R ℂ) * (A.a α ⊗ₖ (fg f (g α) : Matrix R R ℂ)) =
      -((A.a α ⊗ₖ (fg f (g α) : Matrix R R ℂ)) * (A.P ⊗ₖ (1 : Matrix R R ℂ)))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, A.Pa, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp

/-- The overlap of the rows `g_α` of `W_s` and `g_α'` of `W_s'`. -/
def ovl (T : ℝ) (N : ℕ) (δ : ℝ) (W : ℕ → Matrix R R ℂ) (g : Fin m → R) (y : Lab m) : ℂ :=
  (W (st T N δ y.1.1) * (W (st T N δ y.2.1))ᴴ) (g y.1.2) (g y.2.2)

/-- **The Green's function with the register.** -/
lemma att_K (A : Sys (fk hT hβ hN hδ hδ1) m) (W : ℕ → Matrix R R ℂ)
    (hW : ∀ s, (W s)ᴴ * W s = 1) (f : R) (g : Fin m → R)
    (hf : ∀ s s', (W s * (W s')ᴴ) f f = 1) :
    (fun y => ovl T N δ W g y * A.K y) =ᵐ[nu2 (kel hT hβ) m]
      (Fintype.card R : ℝ) • (A.att W hW f g).K := by
  set C := regS hT hβ hN hδ hδ1 m W hW
  filter_upwards [ae_avoid A] with y hy
  obtain ⟨h1, h2, hne⟩ := hy
  have h1C : ∀ x ∈ C.E, x.t ≠ y.1.1 := Sys.E_time A C h1
  have h2C : ∀ x ∈ C.E, x.t ≠ y.2.1 := Sys.E_time A C h2
  have hEq : (A.att W hW f g).E = Sys.cE A C := Sys.couple_E A C 0
  have c1 := Sys.cor_A A hne h1 h2 (A.a y.1.2) (A.a y.2.2)ᴴ
  have c2 := Sys.cor_A (A.att W hW f g) hne (Sys.E_time A _ h1) (Sys.E_time A _ h2)
    ((A.att W hW f g).a y.1.2) ((A.att W hW f g).a y.2.2)ᴴ
  let F : Matrix C.N C.N ℂ := (fg f (g y.1.2) : Matrix R R ℂ)
  let F' : Matrix C.N C.N ℂ := ((fg f (g y.2.2))ᴴ : Matrix R R ℂ)
  have e : ((A.att W hW f g).a y.2.2)ᴴ = (A.a y.2.2)ᴴ ⊗ₖ F' := conjTranspose_kronecker _ _
  set U := utr (kel hT hβ).toContour C.H (C.E ++ [⟨y.1.1, F, false⟩, ⟨y.2.1, F', false⟩])
  have c3 := cH_utr A C h1 h2 hne (A.a y.1.2) (A.a y.2.2)ᴴ F F'
  rw [← e, ← hEq] at c3
  have c4 : (A.att W hW f g).cor (gblk (A.att W hW f g).a
      (fun α => ((A.att W hW f g).a α)ᴴ) y) = A.cor (gblk A.a (fun α => (A.a α)ᴴ) y) * U := by
    refine c2.trans (Eq.trans (congrArg _ c3) ?_)
    rw [← mul_assoc]
    exact congrArg (· * U) c1.symm
  have hZ : (A.att W hW f g).Z = A.Z * Fintype.card R := by
    have h := Sys.zf_couple A C
    rw [← regS_Z (m := m) hT hβ hN hδ hδ1 W hW, ← h, zf,
      show Hl (Sys.cH A C) (Sys.cB A C) 0 = Sys.cH A C by simp [Hl]]
    rfl
  have hU : U = ovl T N δ W g y := by
    have h3 : U = _ := reg_utr hT hβ hN hδ hδ1 W hW (fg f (g y.1.2)) (fg f (g y.2.2))ᴴ
      (dis_two C h1C h2C hne F F' false false) hne
    rw [h3, fg_trace, hf, mul_one, ovl]
  have hZA : (A.Z : ℂ) ≠ 0 := by exact_mod_cast A.Z_pos.ne'
  have hR : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Pi.smul_apply, Complex.real_smul, Sys.K, c4, hZ, hU]
  push_cast
  field_simp

lemma norm_ovl_le {W : ℕ → Matrix R R ℂ} (hW : ∀ s, (W s)ᴴ * W s = 1) (g : Fin m → R)
    (y : Lab m) : ‖ovl T N δ W g y‖ ≤ 1 := by
  have h1 : ∀ s s', ‖W s * (W s')ᴴ‖ ≤ 1 := fun s s' =>
    Sys.norm_mul_one (Sys.norm_of_unit (hW s)) (by
      rw [Matrix.l2_opNorm_conjTranspose]; exact Sys.norm_of_unit (hW s'))
  exact (Matrix.norm_apply_le_l2_opNorm (W (st T N δ y.1.1) * (W (st T N δ y.2.1))ᴴ)
    (g y.1.2) (g y.2.2)).trans (h1 _ _)

lemma measurable_ovl (W : ℕ → Matrix R R ℂ) (g : Fin m → R) : Measurable (ovl T N δ W g) := by
  refine measurable_of_channels fun c => ?_
  have h1 : Measurable fun q : ℝ × ℝ => (st T N δ q.1, st T N δ q.2) :=
    (measurable_st.comp measurable_fst).prodMk (measurable_st.comp measurable_snd)
  have h2 : Measurable fun p : ℕ × ℕ => (W p.1 * (W p.2)ᴴ) (g c.1) (g c.2) :=
    measurable_of_countable _
  have h3 := h2.comp h1
  simp only [Function.comp_def] at h3
  exact h3

/-- **The cone is stable under multiplication by the overlaps.** -/
lemma cone_mult {W : ℕ → Matrix R R ℂ} (hW : ∀ s, (W s)ᴴ * W s = 1) {f : R} {g : Fin m → R}
    (hf : ∀ s s', (W s * (W s')ᴴ) f f = 1) {K : Lab m → ℂ}
    (h : Cone (fk hT hβ hN hδ hδ1) m K) : ∃ K', Cone (fk hT hβ hN hδ hδ1) m K' ∧
      (fun y => ovl T N δ W g y * K y) =ᵐ[nu2 (kel hT hβ) m] K' := by
  induction h with
  | zero => exact ⟨0, Cone.zero, Eventually.of_forall fun y => by simp⟩
  | @add K hK A w hw ih =>
    obtain ⟨K', h1, h2⟩ := ih
    refine ⟨K' + w • ((Fintype.card R : ℝ) • (A.att W hW f g).K), h1.sum
      (((Cone.single _).smul (Nat.cast_nonneg _)).smul hw), ?_⟩
    filter_upwards [h2, att_K A W hW f g hf] with y e1 e2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] at e1 e2 ⊢
    rw [← e1, ← e2]
    ring

end

end

end ImpurityComplexity.Hyb
