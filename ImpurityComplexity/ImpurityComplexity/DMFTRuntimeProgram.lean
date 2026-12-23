import ImpurityComplexity.DMFTRuntimeKernel

/-!
# The program for operators at any points of the contour

`sparse_values_leg` computes numerator and denominator of the auxiliary correlator with operators on
the imaginary leg, by the sparse evolution of `sparse_values`. `leg_core` is the program of
`prop_modes` for such correlators and constant Hamiltonians: with `M` nodes and one fold it takes
`2^m 4^(m (M + 1)) X^K` steps, and `X^K` bits suffice, `X = 2 (m + 1) L (1 + B) Q/δ`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m P : ℕ} {J : Type*} [Fintype J] [LinearOrder J]

section stages
variable {Ω : Type*} {S : Set (Ω → ℂ)} {R μ q : ℝ} {G' : Ω → Fam J m} {β : Ω → ℝ}

/-- The input numbers of a piece of the imaginary leg. -/
def legIn (i : Ω → ILeg m) : Set (Ω → ℂ) :=
  {fun ω => ((i ω).t : ℂ)} ∪ mEnt fun ω => (i ω).A

variable (P) in
/-- A piece of the imaginary leg in the auxiliary model of the instance. -/
noncomputable def stageI (G' : Ω → Fam J m) (β : Ω → ℝ) (h₀ : Ω → IOp m) (i : Ω → ILeg m) :
    Stage Ω (AuxIxF m P J) where
  t ω := (i ω).t
  G ω := auxGenF (G' ω) P (β ω) false (h₀ ω) fun _ => 1
  X ω := ext _ (dr (sp (pp m)) (i ω).o (0 : Fin (P + 1)) (eo (i ω).A true (i ω).o))

lemma auxValI_evoV (G' : Ω → Fam J m) (β : Ω → ℝ) (h₀ : Ω → IOp m) (I : List (Ω → ILeg m))
    (l : List (Ω → FStep m P)) (ω : Ω) :
    auxValI (G' ω) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω) =
      vL m P J ⬝ᵥ (evo (l.map (stageV G' β) ++ I.map (stageI P G' β h₀)) ω *ᵥ vR m P J) := by
  have : auxProdI (G' ω) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω) =
      evo (l.map (stageV G' β) ++ I.map (stageI P G' β h₀)) ω := by
    rw [auxProdI, evo, List.foldr_append, List.foldr_map, List.foldr_map, List.foldr_map,
      List.foldr_map]
    rfl
  rw [auxValI, this]; rfl

/-- **Numerator and denominator with operators on the imaginary leg.** As `sparse_values`, with `J +
    1` pieces of the contour in all. -/
theorem sparse_values_leg (K : NKnown G' S β q R μ) (hβ0 : ∀ ω, 0 ≤ β ω)
    (hβ : (fun ω => (β ω : ℂ)) ∈ S) {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ S)
    {l : List (Ω → FStep m P)} (hl : ∀ s ∈ l, stepIn s ⊆ S ∧ SameKind s)
    {I : List (Ω → ILeg m)} (hI : ∀ i ∈ I, legIn i ⊆ S ∧ ∃ o, ∀ ω, (i ω).o = o)
    (hI0 : I ≠ []) {N κ C D E n : ℕ} (hn : l.length + I.length = n + 1)
    (hN : Fintype.card (AuxIxF m P J) = N) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) (hE : N ≤ 2 ^ E) {B T δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ‖h₀ ω‖ ≤ B) (h2 : ∀ ω, ∀ s ∈ l, ‖(s ω).h‖ ≤ B ∧ ‖(s ω).A‖ ≤ 1)
    (h2' : ∀ ω, ∀ i ∈ I, ‖(i ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum + β ω ≤ T)
    (h3' : ∀ ω, (I.map fun i => (i ω).t).sum = β ω)
    (hR : evR N P m κ C (n + 1) B (q * (1 + q)) (gB P κ C B q) T ≤ R) :
    ∃ za zb : Ω → ℂ, DComputes R μ S ({za} ∪ {zb}) (valK N P m κ C n (gB P κ C B q) T δ)
        (valD N m D E n (gB P κ C B q) T δ) ∧
      ∀ ω, ‖za ω - auxValI (G' ω) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF (G' ω) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · refine ⟨fun _ => 0, fun _ => 0, ?_, fun ω => hΩ.elim ω⟩
    exact ⟨[((fun _ => 0), 0)], by simp [valK], ⟨by
      have := LOp.const (Ω := Ω) (μ := μ) (S := in0 S) 0 0 0
      simpa using this, trivial⟩, fun t ht => .inr ⟨0, by
        rcases ht with ht | ht <;> simp [Set.mem_singleton_iff.mp ht]⟩, by
          intro z hz; exact ⟨by simp [List.mem_singleton.mp hz], fun ω => hΩ.elim ω⟩⟩
  set g := gB P κ C B q with hgdef
  have h1R := K.one_le_R
  have hq := K.one_le
  have hr0 : 0 ≤ q * (1 + q) := by linarith [K.one_le_r]
  have hg : 0 ≤ g := by rw [hgdef]; unfold gB; positivity
  have ht0 : ∀ ω, 0 ≤ (l.map fun s => (s ω).t).sum := fun ω => List.sum_nonneg (by
    intro x hx; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact (s ω).t_nonneg)
  have hT : 0 ≤ T := le_trans (add_nonneg (ht0 ω₀) (hβ0 ω₀)) (h3 ω₀)
  have hcg := cgen_ge (P := P) (m := m) (κ := κ) (C := C) hB hr0
  have hcX : (1 : ℝ) ≤ 1 + 2 ^ m := by
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    linarith
  have hln : l.length ≤ n := by
    have := List.length_pos_iff.mpr hI0
    omega
  set Cf : Set (Ω → ℂ) := {z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
    coefs P G' β false fun _ _ => 1 with hCf
  have c1 : DComputes R μ S {fun _ : Ω => (1 : ℂ)} 1 0 := dcost_gauss gauss.one_mem (by simpa)
  have c2 : ∀ S₁, S ⊆ S₁ → {fun _ : Ω => (1 : ℂ)} ⊆ S₁ → DComputes R μ S₁ Cf
      ((n + 1) * ((κ + 2 * (C * κ)) * 12)) 5 := by
    intro S₁ s1 s2
    refine ((DComputes.list l fun s hs => dcost_coefs hκ hC (K.mono s1) true
      (fun α => s1 ((hl s hs).1 (.inr (.inr (.inr ⟨α, rfl⟩))))) fun ω => (s ω).lam_le).union
        (dcost_coefs hκ hC (K.mono s1) false (fun _ => sub_single.mp s2)
          fun _ _ => by simp)).le ?_ le_rfl
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have cv : ∀ S' : Set (Ω → ℂ), DComputes R μ S'
      (vEnt (fun _ => vL m P J) ∪ vEnt fun _ => vR m P J) (2 * N) 0 := fun S' => by
    have e1 := DComputes.range (S := S') (R := R) (μ := μ) fun x =>
      dcost_gauss (vL_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vL m P J) x).trans (norm_vL.trans h1R))
    have e2 := DComputes.range (S := S') (R := R) (μ := μ) fun x =>
      dcost_gauss (vR_mem (m := m) (P := P) (J := J) x)
        ((norm_le_pi_norm (vR m P J) x).trans (norm_vR.trans h1R))
    rw [hN, mul_one] at e1 e2
    exact (e1.union e2).le (by omega) le_rfl
  have hst0 : ∀ ω, 0 ≤ (stageV₀ P G' β h₀).t ω ∧ ‖(stageV₀ P G' β h₀).G ω‖ ≤ g ∧
      ‖(stageV₀ P G' β h₀).X ω‖ ≤ 1 := fun ω =>
    ⟨hβ0 ω, norm_gen_leB hκ hC K false ω (fun _ => by simp) (h1 ω), by
      show ‖ext _ _‖ ≤ 1
      rw [prep_op]; exact norm_one_matrix_le⟩
  have hstage : ∀ s ∈ l.map (stageV G' β) ++ I.map (stageI P G' β h₀), ∀ ω,
      0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ 1 := by
    intro s hs ω
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(s' ω).t_nonneg, norm_gen_leB hκ hC K true ω (s' ω).lam_le (h2 ω s' hs').1,
        (norm_opPart_le (Mode P J) _ _ _ _).trans (h2 ω s' hs').2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      exact ⟨(i ω).t_nonneg, norm_gen_leB hκ hC K false ω (fun _ => by simp) (h1 ω),
        (norm_opPart_le (Mode P J) _ _ _ _).trans (h2' ω i hi)⟩
  have hap0 : ∀ S₂, S ⊆ S₂ → Cf ⊆ S₂ → (fun ω => ((stageV₀ P G' β h₀).t ω : ℂ)) ∈ S₂ ∧
      Applies R μ S₂ (stageV₀ P G' β h₀).G (kgen N P m κ C) (D + 5)
        (cgen P m κ C B (q * (1 + q))) ∧
      Applies R μ S₂ (stageV₀ P G' β h₀).X (kop N m) (2 + m) (1 + 2 ^ m) := by
    intro S₂ s1 s2
    refine ⟨s1 hβ, applies_gen hκ hC (K.mono s1) false (hh.trans s1) (fun _ _ => by simp)
      (fun x hx => s2 (.inr hx)) hB h1 hN hD1 hD2 hD3, ?_⟩
    have e : (stageV₀ P G' β h₀).X =
        fun _ => (1 : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) := by
      funext ω; exact prep_op
    rw [e]
    exact (Applies.one.mono subset_rfl (Nat.zero_le _) (Nat.zero_le _)).weaken hcX
  have happ : ∀ S₂, S ⊆ S₂ → Cf ⊆ S₂ →
      ∀ s ∈ l.map (stageV G' β) ++ I.map (stageI P G' β h₀), (fun ω => (s.t ω : ℂ)) ∈ S₂ ∧
        Applies R μ S₂ s.G (kgen N P m κ C) (D + 5) (cgen P m κ C B (q * (1 + q))) ∧
          Applies R μ S₂ s.X (kop N m) (2 + m) (1 + 2 ^ m) := by
    intro S₂ s1 s2 s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      obtain ⟨k1, left, o, k, hk⟩ := hl s' hs'
      refine ⟨s1 (k1 (.inl rfl)), applies_gen hκ hC (K.mono s1) true
        ((show mEnt (fun ω => (s' ω).h) ⊆ S from fun x hx => k1 (.inr (.inl hx))).trans s1)
        (fun ω => (s' ω).lam_le) (fun x hx => s2 (.inl ⟨s', hs', hx⟩)) hB
        (fun ω => (h2 ω s' hs').1) hN hD1 hD2 hD3, ?_⟩
      have e : (stageV G' β s').X = fun ω => opPart P m (Mode P J) left o k (s' ω).A := by
        funext ω
        obtain ⟨e1, e2, e3⟩ := hk ω
        show ext _ (dr _ (s' ω).o (s' ω).fold (eo (s' ω).A (s' ω).left (s' ω).o)) = _
        rw [e1, e2, e3]; rfl
      rw [e]
      exact applies_op left o k
        ((show mEnt (fun ω => (s' ω).A) ⊆ S from fun x hx => k1 (.inr (.inr (.inl hx)))).trans s1)
        (fun ω i j => Quench.entry_le (h2 ω s' hs').2 i j) h1R hN
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      obtain ⟨k1, o, hk⟩ := hI i hi
      refine ⟨s1 (k1 (.inl rfl)), applies_gen hκ hC (K.mono s1) false (hh.trans s1)
        (fun _ _ => by simp) (fun x hx => s2 (.inr hx)) hB h1 hN hD1 hD2 hD3, ?_⟩
      have e : (stageI P G' β h₀ i).X = fun ω => opPart P m (Mode P J) true o 0 (i ω).A := by
        funext ω
        show ext _ (dr _ (i ω).o (0 : Fin (P + 1)) (eo (i ω).A true (i ω).o)) = _
        rw [hk ω]; rfl
      rw [e]
      exact applies_op true o 0
        ((show mEnt (fun ω => (i ω).A) ⊆ S from fun x hx => k1 (.inr hx)).trans s1)
        (fun ω i' j => Quench.entry_le (h2' ω i hi) i' j) h1R hN
  have hv1 : ∀ _ : Ω, ‖vL m P J‖ ≤ 1 := fun _ => norm_vL
  have hw1 : ∀ _ : Ω, ‖vR m P J‖ ≤ 1 := fun _ => norm_vR
  have hsum : ∀ ω, ((l.map (stageV G' β) ++ I.map (stageI P G' β h₀)).map fun s => s.t ω).sum =
      (l.map fun s => (s ω).t).sum + β ω := fun ω => by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, ← h3' ω]
    rfl
  have hR' : evR N P m κ C 1 B (q * (1 + q)) g T ≤ R := by
    refine le_trans ?_ hR
    unfold evR evC
    have b1 : (1 : ℝ) ≤ N := by
      rw [← hN]; exact_mod_cast Fintype.card_pos (α := AuxIxF m P J)
    have b2 : 1 ≤ 3 * (N * cgen P m κ C B (q * (1 + q))) := by
      have := one_le_mul_of_one_le_of_one_le b1 hcg; linarith
    have b3 := one_le_mul_of_one_le_of_one_le hcX (one_le_pow₀ (n := evn g T) b2)
    have b4 := pow_le_pow_right₀ b3 (show 1 ≤ n + 1 by omega)
    gcongr
  unfold evR at hR hR'
  have hne : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆
      (Set.univ : Set (Ω → ℂ)) := Set.subset_univ _
  have ca := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      (l.map (stageV G' β) ++ I.map (stageI P G' β h₀)) (J := n + 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      (by simpa using hn) hg hT hδ hδ1 (fun ω s hs => hstage s hs ω)
      (fun ω => by rw [hsum]; exact h3 ω) (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx))
      hv1 hw1 (happ S₂ s1 s2) (hN.le.trans hE) (by rw [hN]; exact hR) hcg hcX
  have cb := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      [stageV₀ P G' β h₀] (J := 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      rfl hg hT hδ hδ1 (fun ω s hs => by rw [List.mem_singleton.mp hs]; exact hst0 ω)
      (fun ω => by
        rw [List.map_cons, List.map_nil, List.sum_singleton]
        exact le_trans (le_add_of_nonneg_left (ht0 ω)) (h3 ω))
      (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx)) hv1 hw1
      (fun s hs => by rw [List.mem_singleton.mp hs]; exact hap0 S₂ s1 s2) (hN.le.trans hE)
      (by rw [hN]; exact hR') hcg hcX
  rw [hN] at ca cb
  have hm := evr_mono (N := N) (show 1 ≤ n + 1 by omega) g T δ
  set za := evz (l.map (stageV G' β) ++ I.map (stageI P G' β h₀)) (fun _ => vL m P J)
    (fun _ => vR m P J) (n + 1) g T δ
  set zb := evz [stageV₀ P G' β h₀] (fun _ => vL m P J) (fun _ => vR m P J) 1 g T δ
  have run : ∀ S₂, S ⊆ S₂ → Cf ⊆ S₂ →
      vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂ →
        DComputes R μ S₂ ({za} ∪ {zb}) (2 * evK N P m κ C (n + 1) g T δ)
          (evD N m D E (n + 1) g T δ) := by
    intro S₂ s1 s2 s3
    have cb' : DComputes R μ S₂ {zb} (evK N P m κ C (n + 1) g T δ)
        (evD N m D E (n + 1) g T δ) := by
      refine (cb S₂ s1 s2 s3).1.le ?_ ?_
      · unfold evK
        gcongr
        omega
      · unfold evD
        gcongr
        omega
    exact (DComputes.union (ca S₂ s1 s2 s3).1 cb').le (by unfold evK; omega) le_rfl
  refine ⟨za, zb, ?_, fun ω => ⟨?_, ?_⟩⟩
  · refine (c1.bind fun S₁ s1 g1 => (c2 S₁ s1 g1).bind fun S₂ s2 g2 =>
      (cv S₂).bind fun S₃ s3 g3 => run S₃ (s1.trans (s2.trans s3)) (g2.trans s3) g3).le
        le_rfl (le_of_eq ?_)
    unfold valD; omega
  · rw [auxValI_evoV]
    exact (ca Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω
  · have := auxValF_evoV G' β h₀ ([] : List (Ω → FStep m P)) ω
    rw [List.map_nil, List.map_nil, List.nil_append] at this
    rw [this]
    exact (cb Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω

end stages

/-! ## Cost and bits -/

/-- **The program for operators at any points of the contour.** Let a family `Ω` of instances
    consist of `β`, the nodes and weights of a quadrature with `M` nodes (`NodeData₀`), a
    Hamiltonian `h₀`, steps `l` on the folds and pieces `I` of the imaginary leg with operators, `2
    n + 1` in all, and let `S₀` contain the inputs. If the auxiliary denominators are not small and
    the numerators at most twice as large, one program computes the auxiliary correlators up to
    `δ/4` in at most `2^m 4^((P + 1) m (M + 1)) X^K` steps, `X = (n + 1)(P + 1)(m + 1) L (1 + B)
    Q/δ`, and every run rounded to `2^{-b}`, `b ≤ X^K`, stays within `δ/2` of the exact run. -/
theorem leg_core : ∃ K : ℕ, ∀ (m P M n : ℕ) (T L δ Q B : ℝ), 0 ≤ T → 1 ≤ L → 0 < δ → δ < 1 / 2 →
    1 ≤ Q → (M : ℝ) ≤ Q → 0 ≤ B → ∀ (Ω : Type u) (β : Ω → ℝ) (z : Ω → Fin M → ℂ)
      (W : Ω → Fin M → Matrix (Fin m) (Fin m) ℂ) (h₀ : Ω → IOp m) (l : List (Ω → FStep m P))
      (I : List (Ω → ILeg m)) (S₀ : Set (Ω → ℂ)), NodeData₀ P T L Q β z W →
      (∀ ω, ‖h₀ ω‖ ≤ B) → modeInputs (P := P) β z W h₀ [] 0 ⊆ S₀ →
      (∀ x ∈ S₀, ∀ ω, ‖x ω‖ ≤ Q * (1 + Q) + B + L + 3) →
      (∀ s ∈ l, stepIn s ⊆ S₀ ∧ SameKind s) → (∀ i ∈ I, legIn i ⊆ S₀ ∧ ∃ o, ∀ ω, (i ω).o = o) →
      I ≠ [] → l.length + I.length = 2 * n + 1 →
      (∀ ω, ∀ s ∈ l, ‖(s ω).h‖ ≤ B ∧ ‖(s ω).A‖ ≤ 1) → (∀ ω, ∀ i ∈ I, ‖(i ω).A‖ ≤ 1) →
      (∀ ω, (l.map fun s => (s ω).t).sum ≤ T) → (∀ ω, (I.map fun i => (i ω).t).sum = β ω) →
      (∀ ω, Real.exp (-β ω * ‖h₀ ω‖) / 2 ≤
          ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ∧
        ‖auxValI (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω)‖ ≤
          2 * ‖auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P))‖) →
      ∃ (out : Ω → ℂ) (k b : ℕ), LevelBits S₀ {out} k b (δ / 2) ∧
        (∀ x ∈ S₀, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
        (k : ℝ) ≤ 2 ^ m * 4 ^ ((P + 1) * (m * (M + 1))) *
          ((n + 1) * (P + 1) * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        (b : ℝ) ≤ ((n + 1) * (P + 1) * (m + 1) * L * (1 + B) * Q / δ) ^ K ∧
        ∀ ω, ‖out ω - sgnF (l.map fun s => s ω) *
          (auxValI (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω) /
            auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))‖ ≤ δ / 4 := by
  obtain ⟨K, hK⟩ := MPar.poly
  refine ⟨K, fun m P M n T L δ Q B hT hL hδ hδ2 hQ hM hB Ω β z W h₀ l I S₀ A hhB hS₀ hin hl hI hI0
    hn h2 h2' h3 h3' hT0 => ?_⟩
  let θ : MPar := ⟨n, P, m, M, L, δ, Q, B, 0, hL, hδ, hδ2, hQ, hM, hB, le_rfl⟩
  have hNs1 : θ.Ns = 1 := by
    show ⌈32 * ((P : ℝ) + 1) * 0 * (1 + m * (4 * Q + 2)) * L ^ 2 / δ⌉₊ + 1 = 1
    simp
  have hJ : θ.J = 2 * n := by
    show n * (θ.Ns + 1) = 2 * n
    rw [hNs1]; ring
  obtain ⟨h1R, hR1, hR2⟩ := θ.one_le_R
  obtain ⟨d1, d2, d3⟩ := θ.D_ok
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hTL : ∀ ω, T ≤ L ∧ β ω ≤ L ∧ T + β ω ≤ L := fun ω => by
    have h1 := A.len ω
    have h2 := A.β_nonneg ω
    have h3 : 0 ≤ P * T := mul_nonneg hP hT
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hq0 : 0 ≤ Q * (1 + Q) := by nlinarith
  have hqR : Q * (1 + Q) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : θ.Q * (1 + θ.Q) = Q * (1 + Q) := rfl
    linarith
  have hKn : NKnown (fun ω => nodeFam (z ω) (W ω)) S₀ β Q θ.R θ.μ :=
    (A.known (h₀ := h₀) (l := ([] : List (Ω → FLeg m P))) hQ hqR 0).mono hS₀
  have hz := θ.z₀_pos
  obtain ⟨za, zb, hc, hval⟩ := sparse_values_leg (P := P) (E := θ.E) (D := θ.D) (T := L)
    (δ := θ.δ') (n := θ.J) hKn A.β_nonneg (hS₀ (.inl rfl)) (h₀ := h₀)
    (fun x hx => hS₀ (.inr (.inr (.inr (.inr (.inl hx)))))) hl hI hI0 (by rw [hJ]; exact hn)
    (card_auxG m P M m) (card_mode m P M) rfl d1 d2 d3 θ.N_eq.le hB θ.δ'_pos θ.δ'_lt hhB h2 h2'
    (fun ω => by linarith [h3 ω, (hTL ω).2.2]) h3' hR1
  obtain ⟨-, c₀', hc₀', hsgn'⟩ := sgn_const l fun s hs => (hl s hs).2
  obtain ⟨c₀, hc₀, hs1, hsgn⟩ : ∃ c₀ ∈ gauss, ‖c₀‖ ≤ 1 ∧
      ∀ ω, sgnF (l.map fun s => s ω) = c₀ := by
    by_cases h : ‖c₀'‖ ≤ 1
    · exact ⟨c₀', hc₀', h, hsgn'⟩
    · refine ⟨1, gauss.one_mem, by simp, fun ω => absurd ?_ h⟩
      rw [← hsgn' ω]; exact (norm_sgnF _).le
  have key : ∀ ω, θ.μ ≤ ‖zb ω‖ ∧ ‖za ω / zb ω‖ ≤ 3 ∧
      ‖c₀ * (za ω / zb ω) - sgnF (l.map fun s => s ω) *
        (auxValI (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) (I.map fun i => i ω) (l.map fun s => s ω) /
          auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) ([] : List (FStep m P)))‖ ≤
            δ / 4 := fun ω => by
    obtain ⟨a1, a2⟩ := hT0 ω
    obtain ⟨b, hb⟩ : ∃ b, b = auxValF (nodeFam (z ω) (W ω)) (β ω) (h₀ ω)
      ([] : List (FStep m P)) := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = auxValI (nodeFam (z ω) (W ω)) (β ω) (h₀ ω) (I.map fun i => i ω)
      (l.map fun s => s ω) := ⟨_, rfl⟩
    have v1 := (hval ω).1
    have v2 := (hval ω).2
    rw [← hb] at a1 a2 v2 ⊢
    rw [← ha] at a2 v1 ⊢
    have hz2 : θ.z₀ ≤ ‖b‖ := by
      refine le_trans ?_ a1
      unfold MPar.z₀
      gcongr ?_ / 2
      refine Real.exp_le_exp.mpr ?_
      have h5 : β ω * ‖h₀ ω‖ ≤ L * B :=
        mul_le_mul (hTL ω).2.1 (hhB ω) (norm_nonneg _) (by linarith)
      show -(L * B) ≤ _
      linarith
    have hδ4 : δ / 4 < 1 / 2 := by linarith
    obtain ⟨e1, e2⟩ := norm_div_sub_div_le hz (show 0 < δ / 4 by positivity) hδ4 hz2 a2 v1 v2
    have hb0 : 0 < ‖b‖ := hz.trans_le hz2
    have hab : ‖a / b‖ ≤ 2 := by rw [norm_div, div_le_iff₀ hb0]; exact a2
    have hzb : θ.μ ≤ ‖zb ω‖ := by
      have h1 := norm_sub_norm_le b (zb ω)
      rw [norm_sub_rev] at h1
      have h3 : θ.δ' ≤ θ.z₀ / 2 := by
        have : θ.δ' = θ.z₀ * (δ / 4) / 8 := rfl
        rw [this]; nlinarith
      unfold MPar.μ; linarith
    refine ⟨hzb, ?_, ?_⟩
    · have := norm_sub_norm_le (za ω / zb ω) (a / b)
      linarith
    · rw [hsgn ω, ← mul_sub, norm_mul]
      exact (mul_le_mul hs1 e2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
  have h3R : (3 : ℝ) ≤ θ.R := by
    have e1 : 0 ≤ θ.B := hB
    have e2 : 1 ≤ θ.L := hL
    have e3 : 0 ≤ θ.Q * (1 + θ.Q) := hq0
    linarith
  have hprog : DComputes θ.R θ.μ S₀ {fun ω => c₀ * (za ω / zb ω)} θ.k θ.d :=
    hc.bind (k' := 3) (d' := 2) fun S₁ _ g1 =>
      (((dcost_gauss hc₀ (hs1.trans h1R)).le le_rfl (Nat.zero_le _)).mul
        (dcost_div (g1 (.inl rfl)) (g1 (.inr rfl)) (fun ω => (key ω).1)
          fun ω => (key ω).2.1.trans h3R) fun ω => by
            rw [norm_mul]
            exact (mul_le_mul hs1 (key ω).2.1 (norm_nonneg _) zero_le_one).trans
              (by linarith)).le (by omega) le_rfl
  have hinR : ∀ x ∈ S₀, ∀ ω, ‖x ω‖ ≤ θ.R := fun x hx ω => (hin x hx ω).trans hR2
  have hd0 : θ.d ≠ 0 := by unfold MPar.d; omega
  have hBit := hprog.levelBits hinR h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith) hd0
  obtain ⟨-, hpow⟩ := bits_spec θ.d h1R θ.μ_pos θ.μ_le (show 0 < δ / 2 by positivity)
    (by linarith)
  obtain ⟨k1, k2, -⟩ := hK θ
  have hX : θ.X = (n + 1) * (P + 1) * (m + 1) * L * (1 + B) * Q / δ := by
    show ((n : ℝ) + 1) * (P + 1) * (m + 1) * L * (1 + B) * (1 + 0) * Q / δ = _
    rw [add_zero, mul_one]
  rw [hX] at k1 k2
  refine ⟨fun ω => c₀ * (za ω / zb ω), θ.k, θ.b, hBit,
    fun x hx ω => (hinR x hx ω).trans (hpow hd0), ?_, k2, fun ω => (key ω).2.2⟩
  have eN : (θ.N : ℝ) = 4 ^ ((P + 1) * (m * (M + 1))) := by
    have : θ.N = 4 ^ ((P + 1) * (m * (M + 1))) := by
      show 4 ^ ((P + 1) * (m + M * m)) = _
      congr 1; ring
    rw [this]; push_cast; rfl
  rw [eN] at k1
  exact k1

end ImpurityComplexity.Folds
