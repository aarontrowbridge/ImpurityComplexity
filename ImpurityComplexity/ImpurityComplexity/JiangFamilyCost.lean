import ImpurityComplexity.JiangFamilyWords

/-!
# Cost of one statics run from the entries of the model

For a family of models of one combinatorial type (`DType`, for example the type of any given model)
one program computes the CT-QMC estimate `monoEst` of a Majorana monomial of the frame of Theorem 5
to accuracy `ε`, at every instance where the sampled denominator is above its threshold
(`cost_monoEst`). The inputs are the levels, the hybridizations, the entries of `H_imp`, the inverse
temperature and the jump times of the sampled configurations. The program computes the bandwise
Krylov basis with square roots, the bath matrix, the bright Hamiltonian on the kept basis states,
the dark one-particle matrix and insertions, and the expansion of the monomial into bright factors
and dark words, and then runs `cost_run`. The count `famCost` is a polynomial in the number of
levels, `4^m`, the number of kept bright states, the number of samples, `4^|S|`, bounds on `β` times
the energies of the model, and logarithms.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange CTQMC Majorana Quench
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ}

/-! ## One instance -/

namespace DarkForm

variable {D : DiscreteModel m L} {ω : ℝ} (T : DarkForm D ω) (hω : 0 < ω) {J : ℝ} (hJ0 : 0 ≤ J)
  (hJ : ∀ p, |D.ε p| ≤ J) (hH : D.Himp.IsHermitian)
  (hpar : parity (Fin m) * D.Himp = D.Himp * parity (Fin m))
  (u : OrthonormalBasis (Fin L) ℂ (EuclideanSpace ℂ (Fin L)))

/-- The observable `P_S` in the split basis, on the kept bright states. -/
lemma obs_eq (τc Tc : ℝ) (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    (T.Ufᴴ * hmono (D.majU u) S * T.Uf).submatrix ((T.split hω hJ0 hJ hH hpar).inc τc Tc)
      ((T.split hω hJ0 hJ hH hpar).inc τc Tc) = ∑ s : Fin (terms (ord S)).length,
      (hph S • brT (T.brV u) (terms (ord S))[s]).submatrix Subtype.val Subtype.val ⊗ₖ
        Free.word (dkW (T.dkV u) (terms (ord S))[s]) := by
  rw [T.Uf_hmono_terms u S]
  ext z w
  simp only [submatrix_apply, Matrix.sum_apply]
  rfl

lemma quad_smul {n : ℕ} (c : ℂ) (h : Matrix (Fin n) (Fin n) ℂ) : quad (c • h) = c • quad h := by
  simp only [quad, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

/-- The reference Hamiltonian in units of the temperature. -/
lemma Aref_scale (τc Tc b : ℝ) : (b : ℂ) • (T.split hω hJ0 hJ hH hpar).Aref τc Tc =
    ((b : ℂ) • (T.depthModel hω hJ0 hJ hH hpar).H.submatrix Subtype.val Subtype.val) ⊗ₖ 1 +
      1 ⊗ₖ (quad ((b : ℂ) • T.hDark) + ((b * T.cDark : ℝ) : ℂ) • 1) := by
  have h1 : (T.split hω hJ0 hJ hH hpar).Aref τc Tc =
      (T.depthModel hω hJ0 hJ hH hpar).H.submatrix Subtype.val Subtype.val ⊗ₖ 1 + 1 ⊗ₖ T.Hdark :=
    rfl
  rw [h1, T.Hdark_eq_quad_add_const, smul_add, quad_smul, ← smul_kronecker,
    ← kronecker_smul (b : ℂ) (1 : Matrix _ _ ℂ), smul_add, smul_smul, Complex.ofReal_mul]

lemma brV_imp_imp (α α' : Fin m) (s : Fin 2) : T.brV u (.inl α, s) (Fin.castAdd T.a α') =
    if α' = α then phm s else 0 := by simp [brV]

lemma brV_imp_bath (α : Fin m) (s : Fin 2) (k : Fin T.a) :
    T.brV u (.inl α, s) (Fin.natAdd m k) = 0 := by simp [brV]

lemma brV_bath_imp (p : Fin L) (s : Fin 2) (α : Fin m) :
    T.brV u (.inr p, s) (Fin.castAdd T.a α) = 0 := by simp [brV]

lemma brV_bath_bath (p : Fin L) (s : Fin 2) (k : Fin T.a) : T.brV u (.inr p, s) (Fin.natAdd m k) =
    tw (T.sb k) (phm s * ⟪T.K.u (T.br k), u p⟫_ℂ) := by simp [brV]

/-- The insertions on the kept bright states. -/
lemma ins_eq (τc Tc : ℝ) (b : Fin (T.a * 2)) : (T.vB b ⊗ₖ T.vD b).submatrix
    ((T.split hω hJ0 hJ hH hpar).inc τc Tc) ((T.split hω hJ0 hJ hH hpar).inc τc Tc) =
      (T.vB b).submatrix Subtype.val Subtype.val ⊗ₖ dkMat (T.vDIsCr b) (T.vDVec b) := by
  rw [Split.kron_submatrix_inc, T.vD_eq_op]
  rfl

lemma sign_vw {b : ℝ} (hb : 0 < b) (k : Fin (T.a * 2)) : SignType.sign (b * T.vw k) =
    if (T.ix k).1 ∈ T.shell ∧ T.rb (T.ix k).1 ≠ 0 then 1 else 0 := by
  rw [sign_mul, sign_pos hb, one_mul, vw]
  by_cases h1 : (T.ix k).1 ∈ T.shell
  · by_cases h2 : T.rb (T.ix k).1 = 0
    · simp [h1, h2]
    · simp [h1, h2, sign_pos (lt_of_le_of_ne (T.rb_nonneg _) (Ne.symm h2))]
  · simp [h1]

lemma norm_vB_le (b : Fin (T.a * 2)) : ‖T.vB (m := m) b‖ ≤ 1 := by
  have hc : ∀ j, ‖T.cb (m := m) j‖ ≤ 1 := fun j => by
    refine Quench.norm_kron_le ?_ ?_
    · rw [parity]; exact norm_diag_le _ zero_le_one fun x => by simp
    · split_ifs
      · exact norm_jw_le j
      · rw [l2_opNorm_conjTranspose]; exact norm_jw_le j
  unfold vB
  split_ifs
  · refine (l2_opNorm_mul _ _).trans (mul_le_one_of ?_ (norm_nonneg _) norm_pb_le)
    rw [l2_opNorm_conjTranspose]; exact hc _
  · exact (l2_opNorm_mul _ _).trans (mul_le_one_of norm_pb_le (norm_nonneg _) (hc _))

end DarkForm

/-! ## The arrays of a run for a family -/

namespace KType

variable (τ : KType m L)

/-- The capped depth of a bright basis state. -/
noncomputable def cd (τc : ℝ) (x : Occ m τ.a) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : τ.Res => τ.rb' i ∈ x.2), DepthModel.hcap τc (τ.dp i.1)

/-- **The kept bright basis states**: capped depth at most `Tc`. The set depends on the type and the
    cutoffs only. -/
abbrev Cut (τc Tc : ℝ) := {x : Occ m τ.a // τ.cd τc x ≤ Tc}

/-- The bright factors of the insertions. -/
noncomputable def vBc (b : Fin (τ.a * 2)) : Op m τ.a :=
  if (finProdFinEquiv.symm b).2 = 0 then (cs τ.sb (finProdFinEquiv.symm b).1)ᴴ * pb m τ.a
  else pb m τ.a * cs τ.sb (finProdFinEquiv.symm b).1

/-- The kinds of the dark insertions. -/
def vKind (b : Fin (τ.a * 2)) : Bool :=
  if (finProdFinEquiv.symm b).2 = 0 then !τ.sb (finProdFinEquiv.symm b).1
  else τ.sb (finProdFinEquiv.symm b).1

lemma gmat_vBc (b : Fin (τ.a * 2)) : GMat (τ.vBc b : Op m τ.a) := by
  unfold vBc; split_ifs
  exacts [Arith.gmat_mul (Arith.gmat_conjTranspose (gmat_cs _ _)) gmat_pb,
    Arith.gmat_mul gmat_pb (gmat_cs _ _)]

end KType

section Family

variable {Ω : Type*} {M N : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ)
  (τ : DType m L) (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (hfr : ∀ ω, 0 < fr ω) {J : Ω → ℝ}
  (hJ0 : ∀ ω, 0 ≤ J ω) (hJ : ∀ ω p, |(D ω).ε p| ≤ J ω) (hH : ∀ ω, (D ω).Himp.IsHermitian)
  (hpar : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
  (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
  (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (β : Ω → ℝ) (τc Tc : ℝ)

/-- The kept bright states of the computed dark form are those of the type. -/
lemma card_Cut (ω : Ω) : Fintype.card (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω)
    (hpar ω)).Cut τc Tc) = Fintype.card (τ.Cut τc Tc) := rfl

/-- The coefficients of the Majorana operators on the impurity and bright modes. -/
noncomputable def famB (ω : Ω) : (Fin m ⊕ Fin L) × Fin 2 → Fin (m + τ.a) → ℂ :=
  (τ.form (hτ ω)).brV ((D ω).rot P ι (hP ω))

/-- The coefficients of the Majorana operators on the dark modes. -/
noncomputable def famD (ω : Ω) : (Fin m ⊕ Fin L) × Fin 2 → Fin (L - τ.a) → ℂ :=
  (τ.form (hτ ω)).dkV ((D ω).rot P ι (hP ω))

/-- **The arrays of the run for the monomial `S`**, in units of the temperature. -/
noncomputable def famArr (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) :
    RunArr Ω (τ.Cut τc Tc) (Fin (terms (ord S)).length) (L - τ.a) (τ.a * 2) where
  β _ := 1
  Hb ω := (β ω : ℂ) • (brightH D fr τ hτ hfr hJ0 hJ hH hpar ω).submatrix Subtype.val Subtype.val
  h ω := (β ω : ℂ) • (τ.form (hτ ω)).hDark
  shift ω := β ω * (τ.form (hτ ω)).cDark
  X b _ := (τ.vBc b).submatrix Subtype.val Subtype.val
  kind := τ.vKind
  v b ω := (τ.form (hτ ω)).vDVec b
  w ω b := β ω * (τ.form (hτ ω)).vw b
  O₁ s ω := (hph S • brT (famB D fr τ hτ P ι hP ω) (terms (ord S))[s]).submatrix Subtype.val
    Subtype.val
  wd s := ((terms (ord S))[s].filter fun t => t.2.1).map fun t => (t.2.2, fun ω =>
    if t.2.2 then star (famD D fr τ hτ P ι hP ω t.1) else famD D fr τ hτ P ι hP ω t.1)

lemma famArr_A (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) (ω : Ω) :
    (famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).A ω = (β ω : ℂ) •
      ((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).Aref τc Tc := by
  rw [(τ.form (hτ ω)).Aref_scale]; rfl

lemma famArr_U (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) (ω : Ω) :
    (famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).U ω = fun b =>
      ((τ.form (hτ ω)).vB b ⊗ₖ (τ.form (hτ ω)).vD b).submatrix
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc)
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc) := by
  funext b
  exact ((τ.form (hτ ω)).ins_eq (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω) τc Tc b).symm

lemma famArr_O (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) (ω : Ω) :
    (famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).O ω =
      ((τ.form (hτ ω)).Ufᴴ * hmono ((D ω).majU ((D ω).rot P ι (hP ω))) S *
        (τ.form (hτ ω)).Uf).submatrix
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc)
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc) := by
  rw [(τ.form (hτ ω)).obs_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Free.word, dkW, List.map_map]
  simp only [famArr, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, dkMat, opv]
  cases t.2.2 <;> rfl

/-! ## Entries of the arrays -/

variable {S₀ : Set (Ω → ℂ)}

/-- The coefficients of the Majorana operators of `S` and their conjugates. -/
noncomputable def coIn (S : Finset ((Fin m ⊕ Fin L) × Fin 2)) : Set (Ω → ℂ) :=
  ⋃ q ∈ S, ((vEnt (fun ω => famB D fr τ hτ P ι hP ω q) ∪
      vEnt fun ω => star (famB D fr τ hτ P ι hP ω q)) ∪
    (vEnt (fun ω => famD D fr τ hτ P ι hP ω q) ∪ vEnt fun ω => star (famD D fr τ hτ P ι hP ω q)))

lemma cost_tw (b : Bool) (s : Fin 2) {x : Ω → ℂ} (hx : x ∈ S₀) :
    Computes S₀ {fun ω => DarkForm.tw b (DarkForm.phm s * x ω)} 3 := by
  have h := (cost_gauss (S := S₀) (DarkForm.phm_gauss s)).mul (comp_mem hx)
  cases b
  · exact h.star
  · exact h.le (by omega)

/-- **Cost of the coefficients** of the Majorana operators of `S`. -/
lemma cost_coIn (hO : ovIn D τ P ι hP ⊆ S₀) {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) :
    Computes S₀ (coIn D fr τ hτ P ι hP S) (S.card * (7 * (m + L) + 7 * L)) := by
  have haL : τ.a ≤ L := τ.le
  have hov : ∀ j k, (fun ω => ⟪τ.basis (D ω) j, (D ω).rot P ι (hP ω) (ι k)⟫_ℂ) ∈ S₀ :=
    fun j k => hO (.inl ⟨j, k, rfl⟩)
  refine Computes.biUnion S fun q hq => ?_
  have hq' := Finset.mem_powerset.mp hS hq
  have h0 : Computes S₀ {fun _ : Ω => (0 : ℂ)} 3 := cost_zero.le (by omega)
  have hB : ∀ j, Computes S₀ {fun ω => famB D fr τ hτ P ι hP ω q j} 3 := fun j => by
    obtain ⟨α | p, s⟩ := q
    · refine Fin.addCases (fun α' => ?_) (fun k => ?_) j
      · have e : (fun ω => famB D fr τ hτ P ι hP ω (.inl α, s) (Fin.castAdd τ.a α')) =
            fun _ => if α' = α then DarkForm.phm s else 0 := by
          funext ω; exact (τ.form (hτ ω)).brV_imp_imp _ α α' s
        rw [e]
        refine (cost_gauss ?_).le (by omega)
        split_ifs
        exacts [DarkForm.phm_gauss s, gauss.zero_mem]
      · have e : (fun ω => famB D fr τ hτ P ι hP ω (.inl α, s) (Fin.natAdd m k)) =
            fun _ => 0 := by
          funext ω; exact (τ.form (hτ ω)).brV_imp_bath _ α s k
        rw [e]; exact h0
    · obtain ⟨k, rfl⟩ := mem_frameSet_inr hq'
      refine Fin.addCases (fun α' => ?_) (fun j' => ?_) j
      · have e : (fun ω => famB D fr τ hτ P ι hP ω (.inr (ι k), s) (Fin.castAdd τ.a α')) =
            fun _ => 0 := by
          funext ω; exact (τ.form (hτ ω)).brV_bath_imp _ (ι k) s α'
        rw [e]; exact h0
      · have e : (fun ω => famB D fr τ hτ P ι hP ω (.inr (ι k), s) (Fin.natAdd m j')) =
            fun ω => DarkForm.tw (τ.sb j') (DarkForm.phm s *
              ⟪τ.basis (D ω) (lo τ.le j'), (D ω).rot P ι (hP ω) (ι k)⟫_ℂ) := by
          funext ω; exact (τ.form (hτ ω)).brV_bath_bath _ (ι k) s j'
        rw [e]; exact cost_tw _ _ (hov _ _)
  have hD : ∀ j, Computes S₀ {fun ω => famD D fr τ hτ P ι hP ω q j} 3 := fun j => by
    obtain ⟨α | p, s⟩ := q
    · exact h0
    · obtain ⟨k, rfl⟩ := mem_frameSet_inr hq'
      exact cost_tw (τ.sd j) s (hov (hi τ.a j) k)
  have h1 := Computes.range hB
  have h2 := Computes.range fun j => (hB j).star
  have h3 := Computes.range hD
  have h4 := Computes.range fun j => (hD j).star
  rw [Fintype.card_fin] at h1 h2 h3 h4
  refine ((h1.union h2).union (h3.union h4)).le ?_
  omega

variable (x : Ω → ℕ → Cfg (τ.a * 2)) (Ms : ℕ) (sh : ℕ → List (Fin (τ.a * 2)))

/-- The jump times of the first `Ms` configurations, where configuration `j` has the indices
    `sh j`. -/
def timesIn : Set (Ω → ℂ) :=
  {z | ∃ j < Ms, ∃ l < (sh j).length, z = fun ω => (cfgTime (x ω j) l : ℂ)}

/-- **The inputs of the program**: the levels, the hybridizations, the entries of `H_imp` (and of
    the operators `A`, `B`, which are not used here), the inverse temperature, and the jump
    times. -/
def runIn : Set (Ω → ℂ) := modelIn D A B ∪ {fun ω => (β ω : ℂ)} ∪ timesIn τ x Ms sh

/-- The operation count of the arrays: Krylov basis, bath matrix and hybridization, dark insertions,
    frame, bright Hamiltonian on `d` states, dark one-particle matrix, bright insertions,
    coefficients and bright factors of the monomial, and the jump times. -/
def prepCost (m L N M d K Ms n : ℕ) : ℕ :=
  baCost L + ((L * L * (4 * L + 1) + m * L * (3 * L + 1)) + ((L * (3 * L + 2) + 2 * L * L * 2) +
    (ovCost M L N + ((linN m L * (L + 2) + d * d * (3 * linN m L + 1)) + (d * d + (L * L * 2 +
      (L * L + (2 * L * (d * d) + (n * (7 * (m + L) + 7 * L) + (4 ^ n * (d * d *
        (wCost (m + L) n + 3)) + (Ms * K + 1)))))))))))

/-- **Operation count of one statics run from the entries of the model**: `prepCost` for the arrays
    and `runCost` for the run. `d` is a bound on the number of kept bright states, `K` on the orders
    of the configurations, `Ms` the number of samples, `n = |S|` the degree of the monomial, `X` a
    bound on `β (‖H_imp‖ + v + J)`, `Y` one on `β ω`, `g` one from below on the gap, `ε` the
    accuracy. -/
noncomputable def famCost (m L N M d K Ms n : ℕ) (X Y g ε : ℝ) : ℝ :=
  prepCost m L N M d K Ms n + runCost d L K n (4 ^ n) Ms (((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y)
    ((L : ℝ) ^ 2 * X) (Real.log (84 * (4 ^ n + 1) ^ 2 / (g ^ 2 * ε))) + 2

/-! ## The program for the arrays -/

lemma cost_smul_ent {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {X : Ω → Matrix κ₁ κ₂ ℂ}
    (hb : (fun ω => (β ω : ℂ)) ∈ S₀) (hX : mEnt X ⊆ S₀) :
    Computes S₀ (mEnt fun ω => (β ω : ℂ) • X ω) (Fintype.card κ₁ * Fintype.card κ₂) := by
  have := cost_ent (S := S₀) (c := 1) (X := fun ω => (β ω : ℂ) • X ω) fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact cost_mul hb (mEnt_sub.mp hX i j)
  rwa [mul_one] at this

lemma cost_times (hβ : ∀ ω, 0 < β ω) (hb : (fun ω => (β ω : ℂ)) ∈ S₀)
    (hT : timesIn τ x Ms sh ⊆ S₀) {K : ℕ} (hK : ∀ j < Ms, (sh j).length ≤ K) :
    Computes S₀ {z | ∃ j < Ms, ∃ l < (sh j).length, z = fun ω =>
      (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)} (Ms * K) := by
  have h1 : ∀ j ∈ Finset.range Ms, Computes S₀ (⋃ l ∈ Finset.range (sh j).length,
      {fun ω => (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)}) K := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    have := Computes.biUnion (S := S₀) (k := 1) (Finset.range (sh j).length)
      (T := fun l => {fun ω => (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)}) fun l hl => by
        simp only [cfgTime_cfgS, Complex.ofReal_div]
        exact .op (.div (hT ⟨j, hj', l, Finset.mem_range.mp hl, rfl⟩) hb fun ω => by
          exact_mod_cast (hβ ω).ne')
    rw [Finset.card_range, mul_one] at this
    exact this.le (hK j hj')
  have h2 := Computes.biUnion (Finset.range Ms) h1
  rw [Finset.card_range] at h2
  refine h2.mono subset_rfl ?_ le_rfl
  rintro _ ⟨j, hj, l, hl, rfl⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)

/-- **Cost of the arrays of a run** from the entries of the model, the inverse temperature and the
    jump times, with square roots. -/
theorem cost_famArr (hβ : ∀ ω, 0 < β ω) {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) {d K : ℕ} (hd : Fintype.card (τ.Cut τc Tc) ≤ d)
    (hK : ∀ j < Ms, (sh j).length ≤ K) : ComputesRt (runIn D A B τ β x Ms sh)
      ((famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).inp
        (fun j ω => cfgS (β ω) (x ω j)) Ms sh) (prepCost m L N M d K Ms S.card) := by
  set S0 := runIn D A B τ β x Ms sh
  have haL : τ.a ≤ L := τ.le
  have hmod : modelIn D A B ⊆ S0 := fun z hz => .inl (.inl hz)
  have hb0 : (fun ω => (β ω : ℂ)) ∈ S0 := .inl (.inr rfl)
  have ht0 : timesIn τ x Ms sh ⊆ S0 := fun z hz => .inr hz
  have hlen : ∀ s : Fin (terms (ord S)).length, (terms (ord S))[s].length = S.card := fun s =>
    (length_of_mem_terms (List.getElem_mem s.2)).trans (length_ord S)
  have hmem : ∀ s : Fin (terms (ord S)).length, ∀ t ∈ (terms (ord S))[s], t.1 ∈ S := fun s t ht =>
    mem_ord.mp (mem_of_mem_terms (List.getElem_mem s.2) t ht)
  unfold prepCost
  refine (cost_basis D A B fr τ hτ hmod).bind fun S1 s1 g1 => ?_
  refine (cost_mats D A B τ (hmod.trans s1) g1).toRt.bind fun S2 s2 g2 => ?_
  refine (cost_dkIn D fr τ hτ g2).bind fun S3 s3 g3 => ?_
  have s03 : S0 ⊆ S3 := s1.trans (s2.trans s3)
  refine (cost_overlap D A B τ P ι hP (hmod.trans s03) (g1.trans (s2.trans s3))).bindA
    fun S4 s4 g4 => ?_
  have s04 : S0 ⊆ S4 := s03.trans s4
  have hM4 : maIn D τ ⊆ S4 := g2.trans (s3.trans s4)
  refine ((((brightH_lin D A B fr τ hτ hfr hJ0 hJ hH hpar (hmod.trans s04) hM4).cost
    (Subtype.val : τ.Cut τc Tc → Occ m τ.a))).le (by gcongr)).bind fun S5 s5 g5 => ?_
  refine ((cost_smul_ent β (s5 (s04 hb0)) g5).le (by gcongr)).bind fun S6 s6 g6 => ?_
  have s46 : S4 ⊆ S6 := s5.trans s6
  refine (cost_hDark D fr τ hτ (hM4.trans s46)).bind fun S7 s7 g7 => ?_
  have s47 : S4 ⊆ S7 := s46.trans s7
  refine ((cost_smul_ent β (s47 (s04 hb0)) g7).le (by
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))).bind fun S8 s8 g8 => ?_
  have s48 : S4 ⊆ S8 := s47.trans s8
  let W : Fin (τ.a * 2) → Ω → Matrix (τ.Cut τc Tc) (τ.Cut τc Tc) ℂ := fun b _ =>
    (τ.vBc b).submatrix Subtype.val Subtype.val
  have c9 : Computes S8 (⋃ b ∈ (Finset.univ : Finset (Fin (τ.a * 2))), mEnt (W b))
      (2 * L * (d * d)) := by
    have := Computes.biUnion (S := S8) (k := d * d) (Finset.univ : Finset (Fin (τ.a * 2)))
      (T := fun b => mEnt (W b)) fun b _ => by
        have := cost_ent (S := S8) (c := 1) (X := W b) fun i j => cost_gauss (τ.gmat_vBc b _ _)
        rw [mul_one] at this
        exact this.le (by gcongr)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.le (Nat.mul_le_mul_right _ (by omega))
  refine c9.bind fun S9 s9 g9 => ?_
  have s49 : S4 ⊆ S9 := s48.trans s9
  refine (cost_coIn D fr τ hτ P ι hP (g4.trans s49) hS).bind fun S10 s10 g10 => ?_
  have hco : ∀ q ∈ S, ((vEnt (fun ω => famB D fr τ hτ P ι hP ω q) ⊆ S10 ∧
      vEnt (fun ω => star (famB D fr τ hτ P ι hP ω q)) ⊆ S10) ∧
      (vEnt (fun ω => famD D fr τ hτ P ι hP ω q) ⊆ S10 ∧
        vEnt (fun ω => star (famD D fr τ hτ P ι hP ω q)) ⊆ S10)) := fun q hq =>
    ⟨⟨fun z hz => g10 (Set.mem_biUnion hq (.inl (.inl hz))),
      fun z hz => g10 (Set.mem_biUnion hq (.inl (.inr hz)))⟩,
      ⟨fun z hz => g10 (Set.mem_biUnion hq (.inr (.inl hz))),
        fun z hz => g10 (Set.mem_biUnion hq (.inr (.inr hz)))⟩⟩
  have hph : hph S ∈ gauss := by
    unfold Majorana.hph; split_ifs
    exacts [gauss.one_mem, I_mem_gauss]
  have c11 : Computes S10 (⋃ s : Fin (terms (ord S)).length,
      mEnt ((famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).O₁ s))
      (4 ^ S.card * (d * d * (wCost (m + L) S.card + 3))) := by
    have := Computes.biUnion (S := S10) (k := d * d * (wCost (m + L) S.card + 3))
      (Finset.univ : Finset (Fin (terms (ord S)).length))
      (T := fun s => mEnt ((famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).O₁ s))
      fun s _ => by
        have := cost_brT (S := S10) (Subtype.val : τ.Cut τc Tc → Occ m τ.a) hph
          (famB D fr τ hτ P ι hP) (terms (ord S))[s] fun t ht => (hco t.1 (hmem s t ht)).1
        refine this.le ?_
        rw [hlen s]
        have := wCost_mono (show m + τ.a ≤ m + L by omega) (le_refl S.card)
        gcongr
    exact this.mono subset_rfl (by simp)
      (by rw [Finset.card_univ, Fintype.card_fin, length_terms, length_ord])
  refine c11.bind fun S11 s11 g11 => ?_
  have s411 : S4 ⊆ S11 := s49.trans (s10.trans s11)
  refine (cost_times τ β x Ms sh hβ (s411 (s04 hb0)) (ht0.trans (s04.trans s411)) hK).bind
    fun S12 s12 g12 => ?_
  have h1 := cost_rat (S := S12) 1
  refine (h1.bind (k' := 0) fun S13 s13 g13 => .of_subset ?_ 0).le (by omega)
  rintro z (rfl | hz | hz | ⟨b, hz⟩ | ⟨b, hz⟩ | ⟨s, hz⟩ | ⟨s, t, ht, hz⟩ | ⟨j, hj, l, hl, rfl⟩)
  · have := sub_single.mp g13
    show (fun _ : Ω => ((1 : ℝ) : ℂ)) ∈ S13
    simpa using this
  · exact s13 (s12 (s11 (s10 (s9 (s8 (s7 (g6 hz)))))))
  · exact s13 (s12 (s11 (s10 (s9 (g8 hz)))))
  · exact s13 (s12 (s11 (s10 (g9 (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ b)) hz)))))
  · obtain ⟨k, rfl⟩ := hz
    exact s13 (s12 (s411 (s4 (g3 ⟨b, k, rfl⟩))))
  · exact s13 (s12 (g11 (Set.mem_iUnion.mpr ⟨s, hz⟩)))
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have hq := (hco t'.1 (hmem s t' (List.mem_of_mem_filter ht'))).2
    refine s13 (s12 (s11 ?_))
    cases h : t'.2.2
    · simp only [h, Bool.false_eq_true, ite_false] at hz; exact hq.1 hz
    · simp only [h, ite_true] at hz; exact hq.2 hz
  · exact s13 (g12 ⟨j, hj, l, hl, rfl⟩)

/-! ## The run -/

lemma herm_ofReal_smul {n : Type*} {X : Matrix n n ℂ} (hX : X.IsHermitian) (b : ℝ) :
    ((b : ℂ) • X).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]

lemma norm_ofReal_smul {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) {b : ℝ}
    (hb : 0 < b) : ‖(b : ℂ) • X‖ = b * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb.le]

/-- **Cost of one statics run from the entries of the model.** Consider a family of models `D ω`
    with parity-even Hermitian `H_imp`, thresholds `fr ω > 0`, inverse temperatures `β ω > 0` and
    level bounds `J ω`, all of one combinatorial type `τ` (`DType`; every model has one,
    `exists_dtype`) and with one set of pivots `P` of the frame of Theorem 5. Let `S` be a monomial
    of the frame and `x ω (S, i)` the sampled configurations of its run `i`; the first `Ms` of them
    have the same indices `sh j`, at most `K`, at every instance, and ordered jump times. If at
    every instance the mean of the denominator samples is above its threshold (`hgood`), then one
    program with square roots computes the CT-QMC estimate `monoEst` of the monomial for the
    computed dark form to accuracy `ε`. Its inputs (`runIn`) are the levels, the hybridizations, the
    entries of `H_imp`, the inverse temperature and the jump times; its length is at most
    `famCost`. -/
theorem cost_monoEst (hβ : ∀ ω, 0 < β ω) {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) (i : ℕ)
    (x : Ω → cfgSpace ((Fin m ⊕ Fin L) × Fin 2) (τ.a * 2)) (Ms : ℕ)
    (sh : ℕ → List (Fin (τ.a * 2))) {d K : ℕ} {X Y g ε : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hX : ∀ ω, β ω * (‖(D ω).Himp‖ + (D ω).v + J ω) ≤ X) (hY : ∀ ω, β ω * fr ω ≤ Y)
    (hd : Fintype.card (τ.Cut τc Tc) ≤ d)
    (hsh : ∀ j < Ms, ∀ ω, List.ofFn (x ω (S, i) j).2.1 = sh j) (hK : ∀ j < Ms, (sh j).length ≤ K)
    (hsim : ∀ j < Ms, ∀ ω, (x ω (S, i) j).2.2 ∈ simplex (x ω (S, i) j).1 (β ω))
    (hgap : ∀ ω, g ≤ gap (β ω) (τ.form (hτ ω)).vw)
    (hgood : ∀ ω, gap (β ω) (τ.form (hτ ω)).vw / 2 < empMean
      (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).Aref τc Tc)
      (fun b => ((τ.form (hτ ω)).vB b ⊗ₖ (τ.form (hτ ω)).vD b).submatrix
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc)
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc))
      (τ.form (hτ ω)).vw (β ω) 1 (fun j y => y j) Ms (x ω (S, i))) :
    ∃ (z : Ω → ℂ) (k : ℕ),
      ComputesRt (runIn D A B τ β (fun ω => x ω (S, i)) Ms sh) {z} k ∧
      (k : ℝ) ≤ famCost m L N M d K Ms S.card X Y g ε ∧
      ∀ ω, ‖z ω - (τ.form (hτ ω)).monoEst (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)
        ((D ω).majU ((D ω).rot P ι (hP ω))) τc Tc (β ω) Ms S i (x ω)‖ ≤ ε := by
  set E := famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S with hE
  set c : ℕ → Ω → Cfg (τ.a * 2) := fun j ω => cfgS (β ω) (x ω (S, i) j) with hc
  have hv0 : ∀ ω, 0 ≤ (D ω).v := fun ω => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJX : ∀ ω, β ω * J ω ≤ X := fun ω => (mul_le_mul_of_nonneg_left (by
    linarith [norm_nonneg (D ω).Himp, hv0 ω]) (hβ ω).le).trans (hX ω)
  have hHX : ∀ ω, β ω * (‖(D ω).Himp‖ + (D ω).v) ≤ X := fun ω =>
    (mul_le_mul_of_nonneg_left (by linarith [hJ0 ω]) (hβ ω).le).trans (hX ω)
  have hlen : ∀ s : Fin (terms (ord S)).length, (terms (ord S))[s].length = S.card := fun s =>
    (length_of_mem_terms (List.getElem_mem s.2)).trans (length_ord S)
  have hmean : ∀ ω, empMean (E.A ω) (E.U ω) (E.w ω) (E.β ω) 1 c Ms ω = empMean
      (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).Aref τc Tc)
      (fun b => ((τ.form (hτ ω)).vB b ⊗ₖ (τ.form (hτ ω)).vD b).submatrix
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc)
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc))
      (τ.form (hτ ω)).vw (β ω) 1 (fun j y => y j) Ms (x ω (S, i)) := fun ω => by
    rw [hE, famArr_A, famArr_U]
    exact empMean_scale _ _ _ (hβ ω) _ _ _ Ms _ _ fun j => rfl
  have hmu : ∀ ω, muHat (E.A ω) (E.U ω) (E.w ω) (E.β ω) (E.O ω) c Ms ω =
      (τ.form (hτ ω)).est (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω) τc Tc (β ω)
        (hmono ((D ω).majU ((D ω).rot P ι (hP ω))) S) (fun j y => y j) Ms (x ω (S, i)) :=
    fun ω => by
      rw [hE, famArr_A, famArr_U, famArr_O]
      exact muHat_scale _ _ _ (hβ ω) _ _ _ Ms _ _ fun j => rfl
  obtain ⟨z, k, h1, h2, h3⟩ := cost_run E c Ms sh
    (fun b => if (finProdFinEquiv.symm b).1 ∈ τ.sh ∧ τ.zr (finProdFinEquiv.symm b).1 = false then 1
      else 0) (Λ := ((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y) (J := (L : ℝ) ^ 2 * X) (B := 1) (g := g)
    (ε := ε) (K := K) (q := S.card) (C := 1) (by positivity) (by positivity) zero_le_one hg hg1 hε
    hε1 (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun ω => herm_ofReal_smul (((τ.form (hτ ω)).depthModel (hfr ω) (hJ0 ω) (hJ ω) (hH ω)
      (hpar ω)).H_herm.submatrix _) _)
    (fun ω => by
      show ‖(β ω : ℂ) • (brightH D fr τ hτ hfr hJ0 hJ hH hpar ω).submatrix Subtype.val
        Subtype.val‖ ≤ _
      rw [norm_ofReal_smul _ (hβ ω)]
      have h := (norm_submatrix_le (brightH D fr τ hτ hfr hJ0 hJ hH hpar ω)
        (f := (Subtype.val : τ.Cut τc Tc → Occ m τ.a)) Subtype.val_injective).trans
          ((τ.form (hτ ω)).norm_brightH_le (hJ0 ω) (hJ ω) (hfr ω) (hH ω) (hpar ω))
      refine (mul_le_mul_of_nonneg_left h (hβ ω).le).trans ?_
      have e : β ω * (‖(D ω).Himp‖ + (D ω).v + ((L : ℝ) + L ^ 2) * J ω + 2 * m * fr ω) =
          β ω * (‖(D ω).Himp‖ + (D ω).v) + ((L : ℝ) + L ^ 2) * (β ω * J ω) +
            2 * m * (β ω * fr ω) := by ring
      rw [e]
      have i1 := hHX ω
      have i2 : ((L : ℝ) + L ^ 2) * (β ω * J ω) ≤ ((L : ℝ) + L ^ 2) * X :=
        mul_le_mul_of_nonneg_left (hJX ω) (by positivity)
      have i3 : 2 * m * (β ω * fr ω) ≤ 2 * m * Y := mul_le_mul_of_nonneg_left (hY ω) (by positivity)
      linarith)
    (fun ω => herm_ofReal_smul (τ.form (hτ ω)).hDark_herm _)
    (fun ω => by
      show ‖(β ω : ℂ) • (τ.form (hτ ω)).hDark‖ ≤ _
      rw [norm_ofReal_smul _ (hβ ω)]
      refine (mul_le_mul_of_nonneg_left ((τ.form (hτ ω)).norm_hDark_le (hJ0 ω) (hJ ω))
        (hβ ω).le).trans ?_
      have : β ω * ((L : ℝ) ^ 2 * J ω) = (L : ℝ) ^ 2 * (β ω * J ω) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hJX ω) (by positivity))
    (fun b ω => (norm_submatrix_le _ Subtype.val_injective).trans ((τ.form (hτ ω)).norm_vB_le b))
    (fun b ω => (τ.form (hτ ω)).vDVec_norm_le b)
    (fun s ω => by
      refine (norm_submatrix_le _ Subtype.val_injective).trans ?_
      have h4 : ‖Majorana.hph S‖ = 1 := by unfold Majorana.hph; split_ifs <;> simp
      rw [norm_smul, h4, one_mul, Nat.cast_one]
      exact norm_brT_le ((τ.form (hτ ω)).brV_norm ((D ω).rot P ι (hP ω))) _)
    (fun s t ht ω => by
      obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
      have h5 := (τ.form (hτ ω)).dkV_norm ((D ω).rot P ι (hP ω)) t'.1
      cases h : t'.2.2
      · simp only [Bool.false_eq_true, ite_false]; exact h5
      · simp only [ite_true, Pi.star_apply, norm_star]; exact h5)
    (fun s => by
      show (List.map _ _).length ≤ _
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (hlen s).le)
    (fun j hj ω => hsh j hj ω) hK (fun j hj ω => cfgS_simplex (hβ ω) (hsim j hj ω))
    (fun j _ b _ ω => by
      refine ((τ.form (hτ ω)).sign_vw (hβ ω) b).trans ?_
      refine if_congr (and_congr Iff.rfl ?_) rfl rfl
      have h6 := (hτ ω).zr (finProdFinEquiv.symm b).1
      refine (not_congr h6).trans ?_
      simp)
    (fun ω => by rw [show gap (E.β ω) (E.w ω) = _ from gap_scale (hβ ω) _]; exact hgap ω)
    (fun ω => by
      rw [hmean ω, show gap (E.β ω) (E.w ω) = _ from gap_scale (hβ ω) _]; exact hgood ω)
  have hph : star (Majorana.hph S) ∈ gauss := by
    refine star_mem_gauss ?_
    unfold Majorana.hph; split_ifs
    exacts [gauss.one_mem, I_mem_gauss]
  refine ⟨fun ω => star (Majorana.hph S) * z ω, prepCost m L N M d K Ms S.card + (1 + (k + 1)),
    (cost_famArr D A B fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc (fun ω => x ω (S, i)) Ms sh hβ hS
      hd hK).bindA fun S' s1 g1 => (cost_gauss hph).mul (h1.mono g1 subset_rfl le_rfl), ?_,
    fun ω => ?_⟩
  · have hq : ((terms (ord S)).length : ℝ) = 4 ^ S.card := by
      rw [length_terms, length_ord]; push_cast; rfl
    rw [Fintype.card_fin, hq] at h2
    simp only [one_mul, Nat.cast_one, mul_one] at h2
    have h7 : runCost (Fintype.card (τ.Cut τc Tc)) (L - τ.a) K S.card (terms (ord S)).length Ms
        (((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y) ((L : ℝ) ^ 2 * X)
          (Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε))) ≤
        runCost d L K S.card (4 ^ S.card) Ms (((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y)
          ((L : ℝ) ^ 2 * X) (Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε))) := by
      have h8 : 0 ≤ Real.log (84 * ((4 : ℝ) ^ S.card + 1) ^ 2 / (g ^ 2 * ε)) := by
        refine Real.log_nonneg ?_
        rw [le_div_iff₀ (by positivity)]
        have h9 : g ^ 2 * ε ≤ 1 := by
          have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
          nlinarith
        have h10 : (1 : ℝ) ≤ ((4 : ℝ) ^ S.card + 1) ^ 2 :=
          one_le_pow₀ (le_add_of_nonneg_left (by positivity))
        linarith
      rw [length_terms, length_ord]
      unfold runCost
      have h11 : ((L - τ.a : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
      have h12 : (Fintype.card (τ.Cut τc Tc) : ℝ) ≤ d := by exact_mod_cast hd
      gcongr
    unfold famCost
    push_cast
    linarith
  · have h4 : ‖star (Majorana.hph S)‖ = 1 := by unfold Majorana.hph; split_ifs <;> simp
    show ‖star (Majorana.hph S) * z ω - star (Majorana.hph S) * _‖ ≤ ε
    rw [← mul_sub, norm_mul, h4, one_mul]
    exact (congrArg (fun r : ℝ => ‖z ω - (r : ℂ)‖) (hmu ω)).symm.le.trans (h3 ω)

end Family

end ImpurityComplexity.Jiang
