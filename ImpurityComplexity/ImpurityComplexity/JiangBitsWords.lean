import ImpurityComplexity.JiangBitsBasis

/-!
# Size of the bright Hamiltonian and of the bright words

The bright Hamiltonian is a combination of constant matrices of norm at most one (`brightH_slin`),
so its blocks are computed by programs of bounded size (`SLin.size`). `sc_word` computes a matrix
element of a word of creators and annihilators as one determinant, and `sc_brT` the blocks of the
bright factors of a Majorana monomial.
-/

namespace ImpurityComplexity.Arith

set_option linter.unusedSectionVars false

open Matrix Free
open scoped Matrix.Norms.L2Operator Kronecker

variable {Ω : Type*} {S : Set (Ω → ℂ)} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]

/-! ## Combinations of constant matrices -/

section lin
variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] {N N' c c' : ℕ}
  {X Y : Ω → Matrix ν ν ℂ}

/-- A matrix with entries in `ℚ + iℚ` and norm at most one. -/
def GN (M : Matrix ν ν ℂ) : Prop := GMat M ∧ ‖M‖ ≤ 1

lemma gn_mul {M N : Matrix ν ν ℂ} (hM : GN M) (hN : GN N) : GN (M * N) :=
  ⟨gmat_mul hM.1 hN.1, (l2_opNorm_mul _ _).trans
    ((mul_le_mul hM.2 hN.2 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)⟩

lemma gn_conj {M : Matrix ν ν ℂ} (hM : GN M) : GN Mᴴ :=
  ⟨gmat_conjTranspose hM.1, by rw [l2_opNorm_conjTranspose]; exact hM.2⟩

lemma gn_one : GN (1 : Matrix ν ν ℂ) := ⟨gmat_one, norm_one_matrix_le⟩

/-- `X` is a combination of at most `N` constant matrices of norm at most one with entries in
    `ℚ + iℚ`; the coefficients are computed from `S` by programs of size `c`. -/
def SLin (Z : ℕ) (μ : ℝ) (S : Set (Ω → ℂ)) (X : Ω → Matrix ν ν ℂ) (N c : ℕ) : Prop :=
  ∃ n ≤ N, ∃ (x : Fin n → Ω → ℂ) (G : Fin n → Matrix ν ν ℂ), (∀ a, SC Z μ S {x a} c) ∧
    (∀ a, GN (G a)) ∧ ∀ ω, X ω = ∑ a, x a ω • G a

namespace SLin

lemma mono (h : SLin Z μ S X N c) (hN : N ≤ N') (hc : c ≤ c') : SLin Z μ S X N' c' := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  exact ⟨n, hn.trans hN, x, G, fun a => (h1 a).le hc, h2, h3⟩

lemma single {x : Ω → ℂ} (hx : SC Z μ S {x} c) {G : Matrix ν ν ℂ} (hG : GN G) :
    SLin Z μ S (fun ω => x ω • G) 1 c :=
  ⟨1, le_rfl, fun _ => x, fun _ => G, fun _ => hx, fun _ => hG, fun ω => by simp⟩

lemma zero : SLin Z μ S (fun _ => (0 : Matrix ν ν ℂ)) 0 c :=
  ⟨0, le_rfl, fun _ => 0, fun _ => 0, fun a => a.elim0, fun a => a.elim0, fun ω => by simp⟩

lemma add (h : SLin Z μ S X N c) (h' : SLin Z μ S Y N' c) :
    SLin Z μ S (fun ω => X ω + Y ω) (N + N') c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  obtain ⟨n', hn', x', G', h1', h2', h3'⟩ := h'
  refine ⟨n + n', by omega, Fin.append x x', Fin.append G G', fun a => ?_, fun a => ?_, fun ω => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h1' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) a
    · rw [Fin.append_left]; exact h2 i
    · rw [Fin.append_right]; exact h2' i
  · show X ω + Y ω = _
    rw [h3, h3', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma sum {α : Type*} (s : Finset α) {X : α → Ω → Matrix ν ν ℂ}
    (h : ∀ i ∈ s, SLin Z μ S (X i) N c) :
    SLin Z μ S (fun ω => ∑ i ∈ s, X i ω) (s.card * N) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (Z := Z) (μ := μ) (S := S) (c := c)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by rw [Nat.succ_mul]; omega) le_rfl

lemma mulL (h : SLin Z μ S X N c) {M : Matrix ν ν ℂ} (hM : GN M) :
    SLin Z μ S (fun ω => M * X ω) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => M * G a, h1, fun a => gn_mul hM (h2 a), fun ω => ?_⟩
  show M * X ω = _
  rw [h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Matrix.mul_smul _ _ _

lemma mulR (h : SLin Z μ S X N c) {M : Matrix ν ν ℂ} (hM : GN M) :
    SLin Z μ S (fun ω => X ω * M) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => G a * M, h1, fun a => gn_mul (h2 a) hM, fun ω => ?_⟩
  show X ω * M = _
  rw [h3, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Matrix.smul_mul _ _ _

lemma conj (h : SLin Z μ S X N c) : SLin Z μ S (fun ω => (X ω)ᴴ) N (c + 1) := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, fun a ω => star (x a ω), fun a => (G a)ᴴ, fun a => (h1 a).star,
    fun a => gn_conj (h2 a), fun ω => ?_⟩
  show (X ω)ᴴ = _
  rw [h3, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => conjTranspose_smul _ _

lemma neg (h : SLin Z μ S X N c) : SLin Z μ S (fun ω => -X ω) N c := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  refine ⟨n, hn, x, fun a => -G a, h1, fun a => ⟨fun i j => gauss.neg_mem ((h2 a).1 i j),
      by rw [norm_neg]; exact (h2 a).2⟩, fun ω => ?_⟩
  show -X ω = _
  rw [h3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => (smul_neg _ _).symm

/-- **Size of a block** of a combination of constant matrices. -/
lemma size (h : SLin Z μ S X N c) (hN : N ≤ Z ^ 1) (hκ : Fintype.card κ ≤ Z ^ 1) (f : κ → ν) :
    SC Z μ S (mEnt fun ω => (X ω).submatrix f f) (c + 11) := by
  obtain ⟨n, hn, x, G, h1, h2, h3⟩ := h
  have e : (fun ω => (X ω).submatrix f f) = fun ω => ∑ a, x a ω • (G a).submatrix f f := by
    funext ω; ext i j; rw [h3]; simp [Matrix.sum_apply]
  rw [e]
  exact (sc_lincomb (e := 1) hκ hκ (by simpa using hn.trans hN) h1 (fun a i j => (h2 a).1 _ _)
    fun a i j => (norm_apply_le_l2_opNorm (G a) _ _).trans (h2 a).2).le (by omega)

end SLin
end lin

/-! ## Matrix elements of words -/

section words
variable {L : ℕ}

lemma sc_vacMat (hLZ : L ≤ Z ^ 1) (p : List Bool) {r : ℕ} (hr : r ≤ Z ^ 1) {U V : Ω → ℕ → Fin L → ℂ}
    (hU : ∀ k < r, vEnt (fun ω => U ω k) ⊆ S) (hV : ∀ l < r, vEnt (fun ω => V ω l) ⊆ S) :
    SC Z μ S {fun ω => sgnP p * det (vacMat p (U ω) (V ω) r)} 50 := by
  have hrc : Fintype.card (Fin r) ≤ Z ^ 1 := by simpa using hr
  have hE : SC Z μ S (mEnt fun ω => vacMat p (U ω) (V ω) r) 10 := by
    refine sc_ent (c := 8) hrc hrc fun k l => ?_
    by_cases hb : befP p k l = true
    · have e : (fun ω => vacMat p (U ω) (V ω) r k l) = fun _ => (0 : ℂ) := by
        funext ω; simp [vacMat, hb]
      rw [e]; exact sc_zero.le (by omega)
    · have e : (fun ω => vacMat p (U ω) (V ω) r k l) = fun ω => -(V ω l ⬝ᵥ U ω k) := by
        funext ω; simp [vacMat, hb]
      rw [e]
      exact (sc_dot (e := 1) (by simpa using hLZ) (hV l l.isLt) (hU k k.isLt)).neg
  have hs : sgnP p ∈ gauss := gauss.pow_mem (gauss.neg_mem gauss.one_mem) _
  exact ((sc_gauss (S := S) hs (by simp [sgnP])).mul (hE.bind fun S₁ _ t1 => sc_det hr t1)).le
    (by omega)

/-- **Size of a matrix element of a word.** -/
theorem sc_fock_word_elem (hLZ : L ≤ Z ^ 1) (p : List Bool) (U V : Ω → ℕ → Fin L → ℂ)
    (x y : Finset (Fin L))
    (hU : ∀ k < p.count true, vEnt (fun ω => U ω k) ⊆ S)
    (hV : ∀ l < p.count false, vEnt (fun ω => V ω l) ⊆ S) (hrZ : p.count true + y.card ≤ Z ^ 1) :
    SC Z μ S {fun ω => Free.word (opW (U ω) (V ω) p) x y} 60 := by
  set r := p.count true + y.card with hr
  by_cases hc : p.count true + y.card = p.count false + x.card
  · have e : (fun ω => Free.word (opW (U ω) (V ω) p) x y) = fun ω => sgnP (patExt p x y) *
        det (vacMat (patExt p x y) (crExt (p.count true) (U ω) y) (anExt x (V ω)) r) := by
      funext ω; exact opW_elem p _ _ x y rfl hc.symm
    rw [e]
    have h01 : SC Z μ S {fun _ => (0 : ℂ), fun _ => 1} 1 := by
      refine (sc_zero.union sc_one).mono subset_rfl ?_ le_rfl
      intro z hz
      rcases hz with rfl | rfl
      · exact .inl rfl
      · exact .inr (by simp)
    refine (h01.bind fun S₁ s1 t1 => sc_vacMat (S := S₁) hLZ (patExt p x y) hrZ
      (fun k hk => ?_) (fun l hl => ?_)).le (by omega)
    · by_cases hk' : k < p.count true
      · have e : (fun ω => crExt (p.count true) (U ω) y k) = fun ω => U ω k := by
          funext ω; simp [crExt, hk']
        rw [e]; exact (hU k hk').trans s1
      · refine vEnt_sub.mpr fun q => t1 ?_
        have e : (fun ω => crExt (p.count true) (U ω) y k q) =
            fun _ => ((crVecs y).getD (k - p.count true) 0) q := by
          funext ω; simp [crExt, hk']
        rw [e]; exact single_getD_mem _ _ q
    · by_cases hl' : l < x.card
      · refine vEnt_sub.mpr fun q => t1 ?_
        have e : (fun ω => anExt x (V ω) l q) = fun _ => ((anVecs x).getD l 0) q := by
          funext ω; simp [anExt, hl']
        rw [e]; exact single_getD_mem _ _ q
      · have e : (fun ω => anExt x (V ω) l) = fun ω => V ω (l - x.card) := by
          funext ω; simp [anExt, hl']
        rw [e]; exact (hV _ (by omega)).trans s1
  · have e : (fun ω => Free.word (opW (U ω) (V ω) p) x y) = fun _ => (0 : ℂ) := by
      funext ω
      exact word_elem_eq_zero _ (by rw [ncr_opW, nan_opW]; exact hc)
    rw [e]
    exact sc_zero.le (by omega)

end words

end ImpurityComplexity.Arith

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange CTQMC Majorana Quench
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {Ω : Type*} {S : Set (Ω → ℂ)} {m L : ℕ} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ}
  [hμ : Fact (0 < μ)]

section Const
variable {a : ℕ}

lemma gn_imp {X : IOp m} (hX : GN X) : GN (imp X : Op m a) :=
  ⟨gmat_imp' hX.1, (norm_imp_le _).trans hX.2⟩

lemma gn_jw {κ : Type*} [Fintype κ] [LinearOrder κ] (p : κ) : GN (jw p) :=
  ⟨Arith.gmat_jw p, norm_jw_le p⟩

lemma gn_d (α : Fin m) : GN (d α : Op m a) := gn_imp (gn_jw α)

lemma gn_single (i j : Finset (Fin m)) : GN (Matrix.single i j (1 : ℂ)) := by
  refine ⟨Arith.gmat_single _ _, ?_⟩
  have e : (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1 = Matrix.single j j 1 := by
    rw [conjTranspose_single, single_mul_single_same]; simp
  have h1 : ‖(Matrix.single j j (1 : ℂ))‖ ≤ 1 := by
    rw [← Matrix.diagonal_single]
    exact norm_diag_le _ zero_le_one fun x => by
      rw [Pi.single_apply]; split_ifs <;> simp
  have h2 := l2_opNorm_conjTranspose_mul_self (Matrix.single i j (1 : ℂ))
  rw [e] at h2
  nlinarith [norm_nonneg (Matrix.single i j (1 : ℂ))]

lemma gn_cs (s : Fin a → Bool) (k : Fin a) : GN (cs (m := m) s k) := by
  refine ⟨gmat_cs s k, Quench.norm_kron_le ?_ ?_⟩
  · rw [parity]; exact norm_diag_le _ zero_le_one fun x => by simp
  · split_ifs
    · exact norm_jw_le k
    · rw [l2_opNorm_conjTranspose]; exact norm_jw_le k

end Const

section Lin

variable (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ)
  (τ : DType m L) (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (hfr : ∀ ω, 0 < fr ω) {J : Ω → ℝ}
  (hJ0 : ∀ ω, 0 ≤ J ω) (hJ : ∀ ω p, |(D ω).ε p| ≤ J ω) (hH : ∀ ω, (D ω).Himp.IsHermitian)
  (hpar : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))

lemma imp_slin (hS : modelIn D A B ⊆ S) :
    SLin Z μ S (fun ω => (imp (D ω).Himp : Op m τ.a)) (4 ^ m) 0 := by
  have h := SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 0)
    (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m)))
    (X := fun x ω => (D ω).Himp x.1 x.2 • (imp (Matrix.single x.1 x.2 (1 : ℂ)) : Op m τ.a))
    fun x _ => .single (SC.mem (hS (Himp_mem D A B ⟨x, rfl⟩))) (gn_imp (gn_single _ _))
  have hc : (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).card = 4 ^ m := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hc, mul_one] at h
  have e : (fun ω => (imp (D ω).Himp : Op m τ.a)) = fun ω => ∑ x : Finset (Fin m) × Finset (Fin m),
      (D ω).Himp x.1 x.2 • (imp (Matrix.single x.1 x.2 (1 : ℂ)) : Op m τ.a) := by
    funext ω
    conv_lhs => rw [Matrix.matrix_eq_sum_single (D ω).Himp]
    rw [Fintype.sum_prod_type]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [imp, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]; exact h

/-- **The bright Hamiltonian is a combination of at most `linN m L` constant matrices**, with
    coefficients of size `5` from the entries of `H_imp`, the bath matrix and the hybridization. -/
theorem brightH_slin (hLZ : L ≤ Z ^ 1) (hS : modelIn D A B ⊆ S) (hM : maIn D τ ⊆ S) :
    SLin Z μ S (brightH D fr τ hτ hfr hJ0 hJ hH hpar) (linN m L) 5 := by
  have hb : ∀ j k, (fun ω => bathMat (D ω) (τ.basis (D ω)) j k) ∈ S :=
    fun j k => hM (.inl ⟨j, k, rfl⟩)
  have hy : ∀ α k, (fun ω => hybMat (D ω) (τ.basis (D ω)) α k) ∈ S :=
    fun α k => hM (.inr ⟨α, k, rfl⟩)
  have haL : τ.a ≤ L := τ.le
  have hsh : τ.sh.card ≤ L := (Finset.card_le_univ _).trans (by simpa using haL)
  have hres : (Finset.univ : Finset τ.Res).card ≤ L := by
    rw [Finset.card_univ]; exact (Fintype.card_subtype_le _).trans (by simp)
  let M : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω => bathMat (D ω) (τ.basis (D ω))
  let c : Fin τ.a → Op m τ.a := cs τ.sb
  let q : Fin τ.a → Op m τ.a := qa
  have hc : ∀ j, GN (c j) := fun j => gn_cs _ j
  have hq : ∀ j, GN (q j) := fun j => gn_cs _ j
  let W : Fin m → Ω → Op m τ.a := fun α ω => ∑ j, hybMat (D ω) (τ.basis (D ω)) α (lo τ.le j) • c j
  let X : τ.Res → Ω → Op m τ.a := fun i ω => if (τ.band i.1).1 then
      ∑ k ∈ τ.sh, M ω i.1 (lo τ.le k) • c k else -∑ k ∈ τ.sh, M ω (lo τ.le k) i.1 • (c k)ᴴ
  let rs : Finset (Fin L) := (Finset.univ.filter fun k => 1 ≤ τ.dp k).filter
    fun j => (τ.band j).1 = false
  let Q : Ω → Matrix (Fin L) (Fin L) ℂ := fun ω j k =>
    if (τ.band j).1 then M ω j k else -M ω k j
  have e : brightH D fr τ hτ hfr hJ0 hJ hH hpar = fun ω => (imp (D ω).Himp + ∑ α,
      ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α) + ∑ j ∈ τ.sh, ∑ k ∈ τ.sh,
        M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k) + (∑ j ∈ rs, M ω j j) • (1 : Op m τ.a)) +
      (∑ i : τ.Res, ∑ j : τ.Res, Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) +
      ∑ i : τ.Res, ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i)) := rfl
  have hW : ∀ α, SLin Z μ S (W α) L 0 := fun α => by
    have := SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 0) Finset.univ
        (X := fun (j : Fin τ.a) ω =>
      hybMat (D ω) (τ.basis (D ω)) α (lo τ.le j) • c j) fun j _ =>
        .single (SC.mem (hy α _)) (hc j)
    exact this.mono (by simpa using haL) le_rfl
  have hX : ∀ i, SLin Z μ S (X i) L 0 := fun i => by
    by_cases h : (τ.band i.1).1
    · simp only [X, h, ite_true]
      exact (SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 0) τ.sh
          (X := fun k ω => M ω i.1 (lo τ.le k) • c k)
        fun k _ => .single (SC.mem (hb _ _)) (hc k)).mono (by omega) le_rfl
    · simp only [X, h, Bool.false_eq_true, ite_false]
      exact ((SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 0) τ.sh
        (X := fun k ω => M ω (lo τ.le k) i.1 • (c k)ᴴ)
        fun k _ => .single (SC.mem (hb _ _)) (gn_conj (hc k))).neg).mono
          (by omega) le_rfl
  have h1 := (imp_slin (Z := Z) (μ := μ) D A B τ hS).mono le_rfl (Nat.zero_le 5)
  have h2 : SLin Z μ S (fun ω => ∑ α, ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α)) (2 * m * L) 5 := by
    have := SLin.sum (Z := Z) (μ := μ) (S := S) (N := 2 * L) (c := 1) Finset.univ
        (X := fun (α : Fin m) ω =>
      ((d α)ᴴ * W α ω + (W α ω)ᴴ * d α)) fun α _ =>
        ((((hW α).mulL (gn_conj (gn_d α))).mono le_rfl (Nat.zero_le 1)).add
          ((hW α).conj.mulR (gn_d α))).mono (by omega) le_rfl
    exact this.mono (by rw [Finset.card_univ, Fintype.card_fin]; exact (by ring : _ = _).le)
      (by omega)
  have h3 : SLin Z μ S (fun ω => ∑ j ∈ τ.sh, ∑ k ∈ τ.sh,
      M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k))
      (L * L) 5 := by
    have := SLin.sum (Z := Z) (μ := μ) (S := S) (N := L) (c := 0) τ.sh (X := fun j ω => ∑ k ∈ τ.sh,
      M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k)) fun j _ =>
        (SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 0) τ.sh (X := fun k ω =>
          M ω (lo τ.le j) (lo τ.le k) • ((c j)ᴴ * c k)) fun k _ => .single (SC.mem (hb _ _))
            (gn_mul (gn_conj (hc j)) (hc k))).mono (by omega) le_rfl
    exact this.mono (Nat.mul_le_mul_right _ hsh) (by omega)
  have h4 : SLin Z μ S (fun ω => (∑ j ∈ rs, M ω j j) • (1 : Op m τ.a)) 1 5 := by
    refine .single ((sc_sum' (Z := Z) (μ := μ) rs (e := 1) (f := fun j ω => M ω j j)
        ?_ fun j _ => hb j j).le ?_) gn_one
    · exact (Finset.card_le_univ _).trans (by simpa using hLZ)
    · norm_num
  have h5 : SLin Z μ S (fun ω => ∑ i : τ.Res, ∑ j : τ.Res,
      Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) (L * L) 5 := by
    have hQ : ∀ j k, SC Z μ S {fun ω => Q ω j k} 3 := fun j k => by
      by_cases h : (τ.band j).1
      · simp only [Q, h, ite_true]; exact (SC.mem (hb _ _)).le (by omega)
      · simp only [Q, h, Bool.false_eq_true, ite_false]
        exact (SC.mem (hb _ _)).neg.le (by omega)
    have := SLin.sum (Z := Z) (μ := μ) (S := S) (N := L) (c := 3) Finset.univ
        (X := fun (i : τ.Res) ω =>
      ∑ j : τ.Res, Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) fun i _ =>
        (SLin.sum (Z := Z) (μ := μ) (S := S) (N := 1) (c := 3) Finset.univ
            (X := fun (j : τ.Res) ω =>
          Q ω i.1 j.1 • ((q (τ.rb' i))ᴴ * q (τ.rb' j))) fun j _ => .single (hQ _ _)
            (gn_mul (gn_conj (hq _)) (hq _))).mono (by omega) le_rfl
    exact this.mono (Nat.mul_le_mul_right _ hres) (by omega)
  have h6 : SLin Z μ S (fun ω => ∑ i : τ.Res, ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i)))
      (2 * L * L) 5 := by
    have := SLin.sum (Z := Z) (μ := μ) (S := S) (N := 2 * L) (c := 1) Finset.univ
        (X := fun (i : τ.Res) ω =>
      ((q (τ.rb' i))ᴴ * X i ω + (X i ω)ᴴ * q (τ.rb' i))) fun i _ =>
        ((((hX i).mulL (gn_conj (hq _))).mono le_rfl (Nat.zero_le 1)).add
          ((hX i).conj.mulR (hq _))).mono (by omega) le_rfl
    exact this.mono ((Nat.mul_le_mul_right _ hres).trans (by ring_nf; rfl)) (by omega)
  rw [e]
  exact ((((h1.add h2).add h3).add h4).add h5 |>.add h6).mono
    (by unfold linN; nlinarith) le_rfl

end Lin

section BrT
variable {a : ℕ} {κ : Type*}

/-- **Size of a matrix element of a word** of creators and annihilators. -/
theorem sc_word {n : ℕ} (hnZ : n ≤ Z ^ 1) (l : List (Bool × (Ω → Fin n → ℂ)))
    (hl : ∀ x ∈ l, vEnt x.2 ⊆ S)
    (hlZ : l.length + n ≤ Z ^ 1)
    (x y : Finset (Fin n)) : SC Z μ S {fun ω => Free.word (l.map fun t =>
      if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω)) x y} 60 := by
  set d : Bool × (Ω → Fin n → ℂ) := (true, fun _ => 0)
  set p := l.map Prod.fst
  set U : Ω → ℕ → Fin n → ℂ := fun ω k => ((l.filter Prod.fst).getD k d).2 ω
  set V : Ω → ℕ → Fin n → ℂ := fun ω k => ((l.filter fun x => !x.1).getD k d).2 ω
  have e : ∀ ω, (l.map fun t => if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω)) =
      Free.opW (U ω) (V ω) p := fun ω =>
    (mergeL_filter Prod.fst d (fun t => Free.Op.cr (t.2 ω)) (fun t => Free.Op.an (t.2 ω)) l).symm
  have h1 : p.count true = (l.filter Prod.fst).length := count_map_true Prod.fst l
  have h2 : p.count false = (l.filter fun x => !x.1).length := count_map_false Prod.fst l
  have hg : ∀ (l' : List (Bool × (Ω → Fin n → ℂ))), (∀ x ∈ l', vEnt x.2 ⊆ S) → ∀ k < l'.length,
      vEnt (fun ω => (l'.getD k d).2 ω) ⊆ S := fun l' hl' k hk => by
    rw [List.getD_eq_getElem _ _ hk]
    exact hl' _ (List.getElem_mem hk)
  simp only [e]
  have h3 : p.count true ≤ l.length := by rw [h1]; exact List.length_filter_le _ _
  have h4 : y.card ≤ n := (Finset.card_le_univ y).trans (by simp)
  refine sc_fock_word_elem hnZ p U V x y (fun k hk => ?_) (fun k hk => ?_) (by omega)
  · exact hg _ (fun x hx => hl x (List.mem_of_mem_filter hx)) k (by rwa [← h1])
  · exact hg _ (fun x hx => hl x (List.mem_of_mem_filter hx)) k (by rwa [← h2])

/-- **Size of a bright factor** on a set of basis states. -/
theorem sc_brT {ν : Type*} [Fintype ν] (f : ν → Occ m a) {c : ℂ} (hc : c ∈ gauss)
    (hc1 : ‖c‖ ≤ 1)
    (G : Ω → κ → Fin (m + a) → ℂ) (z : Choice κ)
    (hG : ∀ t ∈ z, vEnt (fun ω => G ω t.1) ⊆ S ∧ vEnt (fun ω => star (G ω t.1)) ⊆ S)
    (hνZ : Fintype.card ν ≤ Z ^ 1) (hzZ : z.length + (m + a) ≤ Z ^ 1) :
    SC Z μ S (mEnt fun ω => (c • brT (G ω) z).submatrix f f) 70 := by
  refine (sc_ent (e := 1) (c := 63) hνZ hνZ fun i j => ?_).le (by norm_num)
  set l : List (Bool × (Ω → Fin (m + a) → ℂ)) := (z.filter fun t => !t.2.1).map fun t =>
    (t.2.2, fun ω => if t.2.2 then star (G ω t.1) else G ω t.1)
  have hl : ∀ x ∈ l, vEnt x.2 ⊆ S := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hG t (List.mem_of_mem_filter ht)
    cases h : t.2.2
    · simpa [h] using h1
    · simpa [h] using h2
  have hlen : l.length ≤ z.length := by
    simp only [l, List.length_map]; exact List.length_filter_le _ _
  have hw : ∀ ω, brW (G ω) z = l.map fun t =>
      if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω) := fun ω => by
    simp only [l, brW, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, opv]
    split_ifs <;> rfl
  have e : (fun ω => (c • brT (G ω) z).submatrix f f i j) = fun ω =>
      (c * (sgc z * ((-1) ^ (f i).1.card * (-1) ^ (f i).2.card) ^ ndk z)) *
        Free.word (l.map fun t => if t.1 then Free.Op.cr (t.2 ω) else Free.Op.an (t.2 ω))
          (occE m a (f i)) (occE m a (f j)) := by
    funext ω
    rw [submatrix_apply, Matrix.smul_apply, smul_eq_mul, brT_apply, hw]; ring
  rw [e]
  have hneg : ∀ k : ℕ, (-1 : ℂ) ^ k ∈ gauss := fun k =>
    gauss.pow_mem (gauss.neg_mem gauss.one_mem) k
  have hn1 : ∀ k : ℕ, ‖(-1 : ℂ) ^ k‖ = 1 := fun k => by simp
  exact (sc_gauss (gauss.mul_mem hc (gauss.mul_mem (sgc_gauss z)
    (gauss.pow_mem (gauss.mul_mem (hneg _) (hneg _)) _))) (by
      rw [norm_mul, norm_mul, norm_sgc, norm_pow, norm_mul, hn1, hn1]; simp; linarith)).mul
      (sc_word (by omega) l hl (by omega) _ _)

end BrT

end ImpurityComplexity.Jiang
