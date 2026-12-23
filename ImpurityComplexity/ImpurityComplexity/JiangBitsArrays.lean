import ImpurityComplexity.JiangBitsWords

/-!
# Size of the estimate of one monomial, from the entries of the model

`sc_famArr` computes the arrays of a run from the entries of the model, `β` and the jump times.
`sc_monoEst` adds the run (`sc_run`): the Monte Carlo estimate `monoEst` of a monomial to accuracy
`ε`, with at most `Z ^ 5000` steps and values of modulus at most `X ^ (Z ^ 5000)`. The numbers of
the model enter through three lower bounds: the pivots, the nonzero squared couplings and `β` are at
least `μ`.
-/

namespace ImpurityComplexity.Jiang

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Arith BD Exchange CTQMC Majorana Quench
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {m L : ℕ} {Z : ℕ} [hZ : Fact (2 ≤ Z)] {μ : ℝ} [hμ : Fact (0 < μ)]

section Family

variable {Ω : Type*} {M N : ℕ} (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (fr : Ω → ℝ)
  (τ : DType m L) (hτ : ∀ ω, τ.Fits (D ω) (fr ω)) (hfr : ∀ ω, 0 < fr ω) {J : Ω → ℝ}
  (hJ0 : ∀ ω, 0 ≤ J ω) (hJ : ∀ ω p, |(D ω).ε p| ≤ J ω) (hH : ∀ ω, (D ω).Himp.IsHermitian)
  (hpar : ∀ ω, parity (Fin m) * (D ω).Himp = (D ω).Himp * parity (Fin m))
  (P : Fin M → Fin m × Fin N) (ι : Fin M ↪ Fin L)
  (hP : ∀ ω, LinearIndependent ℂ ((D ω).kvec ∘ P)) (β : Ω → ℝ) (τc Tc : ℝ)

variable {S₀ : Set (Ω → ℂ)}

lemma sc_tw (b : Bool) (s : Fin 2) {x : Ω → ℂ} (hx : x ∈ S₀) :
    SC Z μ S₀ {fun ω => DarkForm.tw b (DarkForm.phm s * x ω)} 4 := by
  have h := (sc_gauss (Z := Z) (μ := μ) (S := S₀) (DarkForm.phm_gauss s)
    ((DarkForm.phm_norm s).le.trans one_le_two)).mul (SC.mem hx)
  cases b
  · exact h.star
  · exact h.le (by omega)

/-- **Size of the coefficients** of the Majorana operators of `S`. -/
lemma sc_coIn (hLZ : L + 1 ≤ Z) (hnZ : m + L ≤ Z) (hO : ovIn D τ P ι hP ⊆ S₀)
    {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) (hSZ : S.card ≤ Z) :
    SC Z μ S₀ (coIn D fr τ hτ P ι hP S) 30 := by
  have haL : τ.a ≤ L := τ.le
  have hov : ∀ j k, (fun ω => ⟪τ.basis (D ω) j, (D ω).rot P ι (hP ω) (ι k)⟫_ℂ) ∈ S₀ :=
    fun j k => hO (.inl ⟨j, k, rfl⟩)
  refine (SC.biUnion (e := 1) (c := 26) S (by rwa [pow_one]) fun q hq => ?_).le (by norm_num)
  have hq' := Finset.mem_powerset.mp hS hq
  have h0 : SC Z μ S₀ {fun _ : Ω => (0 : ℂ)} 4 := sc_zero.le (by omega)
  have hB : ∀ j, SC Z μ S₀ {fun ω => famB D fr τ hτ P ι hP ω q j} 4 := fun j => by
    obtain ⟨α | p, s⟩ := q
    · refine Fin.addCases (fun α' => ?_) (fun k => ?_) j
      · have e : (fun ω => famB D fr τ hτ P ι hP ω (.inl α, s) (Fin.castAdd τ.a α')) =
            fun _ => if α' = α then DarkForm.phm s else 0 := by
          funext ω; exact (τ.form (hτ ω)).brV_imp_imp _ α α' s
        rw [e]
        refine (sc_gauss ?_ ?_).le (by omega) <;> split_ifs
        exacts [DarkForm.phm_gauss s, gauss.zero_mem, (DarkForm.phm_norm s).le.trans one_le_two,
          by simp]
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
        rw [e]; exact sc_tw _ _ (hov _ _)
  have hD : ∀ j, SC Z μ S₀ {fun ω => famD D fr τ hτ P ι hP ω q j} 4 := fun j => by
    obtain ⟨α | p, s⟩ := q
    · exact h0
    · obtain ⟨k, rfl⟩ := mem_frameSet_inr hq'
      exact sc_tw (τ.sd j) s (hov (hi τ.a j) k)
  have c1 : Fintype.card (Fin (m + τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin (L - τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  exact (((SC.range c1 hB).union (SC.range c1 fun j => (hB j).star)).union
    ((SC.range c2 hD).union (SC.range c2 fun j => (hD j).star))).le (by norm_num)

variable (x : Ω → ℕ → Cfg (τ.a * 2)) (Ms : ℕ) (sh : ℕ → List (Fin (τ.a * 2)))

lemma sc_smul_ent {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {X : Ω → Matrix κ₁ κ₂ ℂ}
    (h1 : Fintype.card κ₁ ≤ Z ^ 1) (h2 : Fintype.card κ₂ ≤ Z ^ 1)
    (hb : (fun ω => (β ω : ℂ)) ∈ S₀) (hX : mEnt X ⊆ S₀) :
    SC Z μ S₀ (mEnt fun ω => (β ω : ℂ) • X ω) 3 := sc_smulM h1 h2 hb hX

lemma sc_times (hβ : ∀ ω, μ ≤ β ω) (hb : (fun ω => (β ω : ℂ)) ∈ S₀)
    (hT : timesIn τ x Ms sh ⊆ S₀) (hMs : Ms ≤ Z) (hK : ∀ j < Ms, (sh j).length ≤ Z) :
    SC Z μ S₀ {z | ∃ j < Ms, ∃ l < (sh j).length, z = fun ω =>
      (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)} 3 := by
  have h1 : ∀ j ∈ Finset.range Ms, SC Z μ S₀ (⋃ l ∈ Finset.range (sh j).length,
      {fun ω => (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)}) 2 := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    refine SC.biUnion (S := S₀) (e := 1) (c := 1) (Finset.range (sh j).length)
      (T := fun l => {fun ω => (cfgTime (cfgS (β ω) (x ω j)) l : ℂ)})
      (by rw [Finset.card_range, pow_one]; exact hK j hj') fun l hl => ?_
    simp only [cfgTime_cfgS, Complex.ofReal_div]
    exact sc_div (hT ⟨j, hj', l, Finset.mem_range.mp hl, rfl⟩) hb fun ω => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hμ.out.le.trans (hβ ω))]; exact hβ ω
  refine (SC.biUnion (e := 1) (Finset.range Ms) (by rwa [Finset.card_range, pow_one]) h1).sub
    subset_rfl ?_
  rintro _ ⟨j, hj, l, hl, rfl⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
    (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hl)) rfl)

/-- **Size of the arrays of a run** from the entries of the model, the inverse temperature and the
    jump times. -/
theorem sc_famArr (hβ : ∀ ω, μ ≤ β ω) {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) (hμ1 : μ ≤ 1)
    (hG : ∀ ω k, μ ≤ ‖τ.gsw (D ω) k‖ ^ 2)
    (hR : ∀ ω (j : Fin τ.a), τ.zr j ≠ true → μ ≤ ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2)
    (hPG : ∀ ω k, μ ≤ ‖(D ω).gsv P k‖ ^ 2) (hLZ : L + 1 ≤ Z) (hnZ : S.card + (m + L) ≤ Z)
    (hMZ : M ≤ Z) (hNZ : N ≤ Z) (hlZ : linN m L ≤ Z) (h4Z : 4 ^ S.card ≤ Z)
    (hdZ : Fintype.card (τ.Cut τc Tc) ≤ Z) (hMs : Ms ≤ Z) (hK : ∀ j < Ms, (sh j).length ≤ Z) :
    SC Z μ (runIn D A B τ β x Ms sh)
      ((famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).inp
        (fun j ω => cfgS (β ω) (x ω j)) Ms sh) 1000 := by
  set S0 := runIn D A B τ β x Ms sh
  have haL : τ.a ≤ L := τ.le
  have hmod : modelIn D A B ⊆ S0 := fun z hz => .inl (.inl hz)
  have hb0 : (fun ω => (β ω : ℂ)) ∈ S0 := .inl (.inr rfl)
  have ht0 : timesIn τ x Ms sh ⊆ S0 := fun z hz => .inr hz
  have hlen : ∀ s : Fin (terms (ord S)).length, (terms (ord S))[s].length = S.card := fun s =>
    (length_of_mem_terms (List.getElem_mem s.2)).trans (length_ord S)
  have hmem : ∀ s : Fin (terms (ord S)).length, ∀ t ∈ (terms (ord S))[s], t.1 ∈ S := fun s t ht =>
    mem_ord.mp (mem_of_mem_terms (List.getElem_mem s.2) t ht)
  have hdc : Fintype.card (τ.Cut τc Tc) ≤ Z ^ 1 := by rwa [pow_one]
  have hLa : Fintype.card (Fin (L - τ.a)) ≤ Z ^ 1 := by rw [pow_one, Fintype.card_fin]; omega
  refine ((sc_basis D A B fr τ hτ hLZ hμ1 hG hmod).bind (c' := 900) fun S1 s1 g1 => ?_).le
    (by norm_num)
  refine ((sc_mats D A B τ hLZ (by omega) (hmod.trans s1) g1).bind (c' := 850)
    fun S2 s2 g2 => ?_).le (by norm_num)
  refine ((sc_dkIn D fr τ hτ hLZ hμ1 hR g2).bind (c' := 800) fun S3 s3 g3 => ?_).le (by norm_num)
  have s03 : S0 ⊆ S3 := s1.trans (s2.trans s3)
  refine ((sc_overlap D A B τ hLZ hμ1 P ι hP hMZ hNZ hPG (hmod.trans s03)
    (g1.trans (s2.trans s3))).bind (c' := 700) fun S4 s4 g4 => ?_).le (by norm_num)
  have s04 : S0 ⊆ S4 := s03.trans s4
  have hM4 : maIn D τ ⊆ S4 := g2.trans (s3.trans s4)
  refine (((brightH_slin D A B fr τ hτ hfr hJ0 hJ hH hpar (by rw [pow_one]; omega)
    (hmod.trans s04) hM4).size (by rwa [pow_one]) hdc
    (Subtype.val : τ.Cut τc Tc → Occ m τ.a)).bind (c' := 650) fun S5 s5 g5 => ?_).le (by norm_num)
  refine ((sc_smul_ent β hdc hdc (s5 (s04 hb0)) g5).bind (c' := 600) fun S6 s6 g6 => ?_).le
    (by norm_num)
  have s46 : S4 ⊆ S6 := s5.trans s6
  refine ((sc_hDark D fr τ hτ hLZ (hM4.trans s46)).bind (c' := 550) fun S7 s7 g7 => ?_).le
    (by norm_num)
  have s47 : S4 ⊆ S7 := s46.trans s7
  refine ((sc_smul_ent β hLa hLa (s47 (s04 hb0)) g7).bind (c' := 500) fun S8 s8 g8 => ?_).le
    (by norm_num)
  have s48 : S4 ⊆ S8 := s47.trans s8
  let W : Fin (τ.a * 2) → Ω → Matrix (τ.Cut τc Tc) (τ.Cut τc Tc) ℂ := fun b _ =>
    (τ.vBc b).submatrix Subtype.val Subtype.val
  have hvB : ∀ b, ‖(τ.vBc b : Op m τ.a)‖ ≤ 1 := fun b => by
    unfold KType.vBc
    split_ifs
    · refine (l2_opNorm_mul _ _).trans (mul_le_one_of ?_ (norm_nonneg _) norm_pb_le)
      rw [l2_opNorm_conjTranspose]; exact (gn_cs _ _).2
    · exact (l2_opNorm_mul _ _).trans (mul_le_one_of norm_pb_le (norm_nonneg _) (gn_cs _ _).2)
  have c9 : SC Z μ S8 (⋃ b ∈ (Finset.univ : Finset (Fin (τ.a * 2))), mEnt (W b)) 4 := by
    refine (SC.biUnion (S := S8) (e := 2) (c := 2) (Finset.univ : Finset (Fin (τ.a * 2)))
      (T := fun b => mEnt (W b)) ?_ fun b _ => ?_)
    · rw [Finset.card_univ, Fintype.card_fin]
      exact mul_size (c := 1) (by rw [pow_one]; omega) (two_size Z) (by norm_num)
    · exact sc_const (e := 1) hdc hdc (fun i j => τ.gmat_vBc b _ _)
        fun i j => (norm_apply_le_l2_opNorm (τ.vBc b) _ _).trans (hvB b)
  refine (c9.bind (c' := 450) fun S9 s9 g9 => ?_).le (by norm_num)
  have s49 : S4 ⊆ S9 := s48.trans s9
  refine ((sc_coIn D fr τ hτ P ι hP hLZ (by omega) (g4.trans s49) hS (by omega)).bind (c' := 400)
    fun S10 s10 g10 => ?_).le (by norm_num)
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
  have hph1 : ‖Majorana.hph S‖ ≤ 1 := by unfold Majorana.hph; split_ifs <;> simp
  have c11 : SC Z μ S10 (⋃ s : Fin (terms (ord S)).length,
      mEnt ((famArr D fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc S).O₁ s)) 71 := by
    refine SC.iUnion (S := S10) (e := 1) (c := 70)
      (by rw [Fintype.card_fin, length_terms, length_ord, pow_one]; exact h4Z) fun s => ?_
    exact sc_brT (S := S10) (Subtype.val : τ.Cut τc Tc → Occ m τ.a) hph hph1
      (famB D fr τ hτ P ι hP) (terms (ord S))[s] (fun t ht => (hco t.1 (hmem s t ht)).1) hdc
      (by rw [hlen s, pow_one]; omega)
  refine (c11.bind (c' := 300) fun S11 s11 g11 => ?_).le (by norm_num)
  have s411 : S4 ⊆ S11 := s49.trans (s10.trans s11)
  refine ((sc_times τ β x Ms sh hβ (s411 (s04 hb0)) (ht0.trans (s04.trans s411)) hMs hK).bind
    (c' := 100) fun S12 s12 g12 => ?_).le (by norm_num)
  refine ((sc_one (S := S12)).bind (c' := 0) fun S13 s13 g13 => .of_subset ?_ 0).le (by norm_num)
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

/-- **Size of one statics run from the entries of the model.** The family, the estimate `monoEst`
    and the accuracy are those of `cost_monoEst`. The pivots of the Krylov basis (`hG`) and of the
    frame (`hPG`), the nonzero squared dark couplings (`hR`) and `β` are at least `μ`, and `Z`
    bounds the dimensions, the number and the orders of the samples, and the numbers of Taylor
    terms. The inputs (`runIn`) are the levels, the hybridizations, the entries of `H_imp`, `β` and
    the jump times. -/
theorem sc_monoEst (hβ : ∀ ω, 0 < β ω) {S : Finset ((Fin m ⊕ Fin L) × Fin 2)}
    (hS : S ∈ (frameSet (m := m) ι).powerset) (i : ℕ)
    (x : Ω → cfgSpace ((Fin m ⊕ Fin L) × Fin 2) (τ.a * 2)) (Ms : ℕ)
    (sh : ℕ → List (Fin (τ.a * 2))) {K : ℕ} {X Y g ε : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hX : ∀ ω, β ω * (‖(D ω).Himp‖ + (D ω).v + J ω) ≤ X) (hY : ∀ ω, β ω * fr ω ≤ Y)
    (hsh : ∀ j < Ms, ∀ ω, List.ofFn (x ω (S, i) j).2.1 = sh j) (hK : ∀ j < Ms, (sh j).length ≤ K)
    (hsim : ∀ j < Ms, ∀ ω, (x ω (S, i) j).2.2 ∈ simplex (x ω (S, i) j).1 (β ω))
    (hgap : ∀ ω, g ≤ gap (β ω) (τ.form (hτ ω)).vw)
    (hgood : ∀ ω, gap (β ω) (τ.form (hτ ω)).vw / 2 < empMean
      (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).Aref τc Tc)
      (fun b => ((τ.form (hτ ω)).vB b ⊗ₖ (τ.form (hτ ω)).vD b).submatrix
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc)
        (((τ.form (hτ ω)).split (hfr ω) (hJ0 ω) (hJ ω) (hH ω) (hpar ω)).inc τc Tc))
      (τ.form (hτ ω)).vw (β ω) 1 (fun j y => y j) Ms (x ω (S, i)))
    (hμ1 : μ ≤ 3 / 4) (hβμ : ∀ ω, μ ≤ β ω)
    (hμg : μ ≤ g / 4 * Real.exp (-(((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y)))
    (hG : ∀ ω k, μ ≤ ‖τ.gsw (D ω) k‖ ^ 2)
    (hR : ∀ ω (j : Fin τ.a), τ.zr j ≠ true → μ ≤ ∑ k : Fin (L - τ.a),
      ‖bathMat (D ω) (τ.basis (D ω)) (lo τ.le j) (hi τ.a k)‖ ^ 2)
    (hPG : ∀ ω k, μ ≤ ‖(D ω).gsv P k‖ ^ 2) (hLZ : L + 1 ≤ Z) (hnZ : S.card + (m + L) ≤ Z)
    (hMZ : M ≤ Z) (hNZ : N ≤ Z) (hlZ : linN m L ≤ Z) (h4Z : 4 ^ S.card ≤ Z)
    (hdZ : Fintype.card (τ.Cut τc Tc) ≤ Z) (hMs : Ms ≤ Z) (hKZ : L + K + S.card ≤ Z)
    (hBZ : ((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y + 2 ≤ Z)
    (hRZ : 2 * (K + 3 * (((L : ℝ) ^ 2 + L + 1) * X + 2 * m * Y) + 1 +
      Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε))) + 2 ≤ Z)
    (hWZ : 2 * (12 * ((L : ℝ) + K + S.card + 1) ^ 2 * ((L : ℝ) ^ 2 * X + 2) +
      Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε))) + 2 ≤ Z)
    (hGZ : 2 * (((L : ℝ) + 1) ^ 2 + (L + 2) * ((L : ℝ) ^ 2 * X + 1) +
      Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε))) + 2 ≤ Z) :
    ∃ z : Ω → ℂ, SC Z μ (runIn D A B τ β (fun ω => x ω (S, i)) Ms sh) {z} 5000 ∧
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
  have hq : ((terms (ord S)).length : ℝ) = 4 ^ S.card := by
    rw [length_terms, length_ord]; push_cast; rfl
  have hLa : ((L - τ.a : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
  have hLa0 : (0 : ℝ) ≤ ((L - τ.a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set e₀ : ℝ := g ^ 2 * ε / (84 * (4 ^ S.card + 1) ^ 2) with he₀
  have hloge : Real.log (1 / e₀) = Real.log (84 * (4 ^ S.card + 1) ^ 2 / (g ^ 2 * ε)) := by
    rw [he₀, one_div_div]
  obtain ⟨z, h1, h3⟩ := sc_run (Z := Z) (μ := μ) (e := e₀) E c Ms sh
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
    one_le_two hμ1 (by rw [one_mul]; exact hμg) hdZ (by omega) hMs
    (by rw [Fintype.card_fin, length_terms, length_ord]; exact h4Z) (by rw [one_mul]; exact hBZ)
    (by
      rw [one_mul]
      have : 0 ≤ (12 * ((L : ℝ) + K + S.card + 1) ^ 2 - 1) * ((L : ℝ) ^ 2 * X + 2) := by
        have h5 : (1 : ℝ) ≤ ((L : ℝ) + K + S.card + 1) ^ 2 :=
          one_le_pow₀ (by have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _; linarith)
        exact mul_nonneg (by linarith) (by positivity)
      have h6 : 0 ≤ Real.log (84 * ((4 : ℝ) ^ S.card + 1) ^ 2 / (g ^ 2 * ε)) :=
        Real.log_nonneg (by
          rw [le_div_iff₀ (by positivity)]
          have h9 : g ^ 2 * ε ≤ 1 := by
            have : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
            nlinarith
          have h10 : (1 : ℝ) ≤ ((4 : ℝ) ^ S.card + 1) ^ 2 :=
            one_le_pow₀ (le_add_of_nonneg_left (by positivity))
          linarith)
      nlinarith)
    (by rw [he₀, Fintype.card_fin, hq]; simp)
    (by rw [one_mul, chOrder, hloge]; exact hRZ)
    (by
      rw [one_mul, wOrder, hloge]
      refine le_trans ?_ hWZ
      push_cast
      have : (((L - τ.a : ℕ) : ℝ) + (K + S.card) + 1) ≤ (L : ℝ) + K + S.card + 1 := by linarith
      gcongr)
    (by
      rw [one_mul, gtOrder, hloge]
      refine le_trans ?_ hGZ
      gcongr)
  have hph : star (Majorana.hph S) ∈ gauss := by
    refine star_mem_gauss ?_
    unfold Majorana.hph; split_ifs
    exacts [gauss.one_mem, I_mem_gauss]
  refine ⟨fun ω => star (Majorana.hph S) * z ω,
    ((sc_famArr D A B fr τ hτ hfr hJ0 hJ hH hpar P ι hP β τc Tc (fun ω => x ω (S, i)) Ms sh hβμ hS
      (by linarith) hG hR hPG hLZ hnZ hMZ hNZ hlZ h4Z hdZ hMs
      fun j hj => (hK j hj).trans (by omega)).bind fun S' s1 g1 =>
        (sc_gauss hph (by rw [norm_star]; unfold Majorana.hph; split_ifs <;> simp)).mul
          (h1.sub g1 subset_rfl)).le (by norm_num), fun ω => ?_⟩
  · have h4 : ‖star (Majorana.hph S)‖ = 1 := by unfold Majorana.hph; split_ifs <;> simp
    show ‖star (Majorana.hph S) * z ω - star (Majorana.hph S) * _‖ ≤ ε
    rw [← mul_sub, norm_mul, h4, one_mul]
    exact (congrArg (fun r : ℝ => ‖z ω - (r : ℂ)‖) (hmu ω)).symm.le.trans (h3 ω)

end Family

end ImpurityComplexity.Jiang
