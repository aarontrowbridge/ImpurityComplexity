import ImpurityComplexity.ModesDenseModel

/-!
# Numerator and denominator for sparse impurity Hamiltonians

`sparse_valuesS` is `sparse_values` with at most `S` entries in every row and column of the impurity
Hamiltonians and external operators, at fixed positions: the number of steps `valKS` contains `S`
in place of `2^m`. `MPar.kS_le` and `MPar.poly_S` bound it by `S N X^K`.
-/

namespace ImpurityComplexity.Folds

set_option linter.unusedSectionVars false

open Matrix hiding ext
open NormedSpace DiscreteModel Thermofield Exchange Sectorial Arith ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

/-- Steps of one evolution with `J` stages, with at most `S` entries in a row. -/
noncomputable def evKS (N P S κ C J : ℕ) (g T δ : ℝ) : ℕ :=
  J * (evn g T * (3 + evr N J g T δ * (kgenS N P S κ C + 2 * N + 2)) + kopS N S) + (2 * N + 1)

/-- Steps for numerator and denominator with `J` steps of the contour. -/
noncomputable def valKS (N P S κ C J : ℕ) (g T δ : ℝ) : ℕ :=
  1 + ((J + 1) * ((κ + 2 * (C * κ)) * 12) + (2 * N + 2 * evKS N P S κ C (J + 1) g T δ))

section values
variable {m P S : ℕ} {J : Type*} [Fintype J] [LinearOrder J]
variable {Ω : Type*} {U : Set (Ω → ℂ)} {R μ q : ℝ} {G' : Ω → Fam J m} {β : Ω → ℝ}

/-- **Numerator and denominator for sparse Hamiltonians.** As `sparse_values`; the Hamiltonians
    `h₀` and those of the steps, and the external operators, have at most `U` entries in every row
    and column, at positions that do not depend on the instance. The number of steps `valKS` does
    not contain `2^m`. -/
theorem sparse_valuesS (hS : S ≤ 2 ^ m) (K : NKnown G' U β q R μ) (hβ0 : ∀ ω, 0 ≤ β ω)
    (hβ : (fun ω => (β ω : ℂ)) ∈ U) {h₀ : Ω → IOp m} (hh : mEnt h₀ ⊆ U)
    {l : List (Ω → FStep m P)} (hl : ∀ s ∈ l, stepIn s ⊆ U ∧ SameKind s) {N κ C D E : ℕ}
    (hs₀ : ∃ Z, Pat S Z ∧ ∀ ω, SuppIn Z (h₀ ω))
    (hsl : ∀ s ∈ l, (∃ Z, Pat S Z ∧ ∀ ω, SuppIn Z (s ω).h) ∧ ∃ Z, Pat S Z ∧ ∀ ω, SuppIn Z (s ω).A)
    (hN : Fintype.card (AuxIxF m P J) = N) (hκ : Fintype.card (Mode P J) = κ)
    (hC : (P + 1) * (4 * m) = C) (hD1 : 2 * (P + 1) * 2 ^ m ≤ 2 ^ D) (hD2 : κ ≤ 2 ^ D)
    (hD3 : C * κ ≤ 2 ^ D) (hE : N ≤ 2 ^ E) {B T δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1)
    (h1 : ∀ ω, ‖h₀ ω‖ ≤ B) (h2 : ∀ ω, ∀ s ∈ l, ‖(s ω).h‖ ≤ B ∧ ‖(s ω).A‖ ≤ 1)
    (h3 : ∀ ω, (l.map fun s => (s ω).t).sum + β ω ≤ T)
    (hR : evR N P m κ C (l.length + 1) B (q * (1 + q)) (gB P κ C B q) T ≤ R) :
    ∃ za zb : Ω → ℂ, DComputes R μ U ({za} ∪ {zb}) (valKS N P S κ C l.length (gB P κ C B q) T δ)
        (valD N m D E l.length (gB P κ C B q) T δ) ∧
      ∀ ω, ‖za ω - auxValF (G' ω) (β ω) (h₀ ω) (l.map fun s => s ω)‖ ≤ δ ∧
        ‖zb ω - auxValF (G' ω) (β ω) (h₀ ω) ([] : List (FStep m P))‖ ≤ δ := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · refine ⟨fun _ => 0, fun _ => 0, ?_, fun ω => hΩ.elim ω⟩
    exact ⟨[((fun _ => 0), 0)], by simp [valKS], ⟨by
      have := LOp.const (Ω := Ω) (μ := μ) (S := in0 U) 0 0 0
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
  have c1 : DComputes R μ U {fun _ : Ω => (1 : ℂ)} 1 0 := dcost_gauss gauss.one_mem (by simpa)
  have c2 : ∀ S₁, U ⊆ S₁ → {fun _ : Ω => (1 : ℂ)} ⊆ S₁ → DComputes R μ S₁
      ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ((l.length + 1) * ((κ + 2 * (C * κ)) * 12)) 5 := by
    intro S₁ s1 s2
    refine ((DComputes.list l fun s hs => dcost_coefs hκ hC (K.mono s1) true
      (fun α => s1 ((hl s hs).1 (.inr (.inr (.inr ⟨α, rfl⟩))))) fun ω => (s ω).lam_le).union
        (dcost_coefs hκ hC (K.mono s1) false (fun _ => sub_single.mp s2)
          fun _ _ => by simp)).le (le_of_eq ?_) le_rfl
    ring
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
  have hstage : ∀ s ∈ l.map (stageV G' β) ++ [stageV₀ P G' β h₀], ∀ ω,
      0 ≤ s.t ω ∧ ‖s.G ω‖ ≤ g ∧ ‖s.X ω‖ ≤ 1 := by
    intro s hs ω
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      exact ⟨(s' ω).t_nonneg, norm_gen_leB hκ hC K true ω (s' ω).lam_le (h2 ω s' hs').1,
        (norm_opPart_le (Mode P J) _ _ _ _).trans (h2 ω s' hs').2⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨hβ0 ω, norm_gen_leB hκ hC K false ω (fun _ => by simp) (h1 ω), by
        show ‖ext _ _‖ ≤ 1
        rw [prep_op]; exact norm_one_matrix_le⟩
  have happ : ∀ S₂, U ⊆ S₂ → ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ⊆ S₂ →
      ∀ s ∈ l.map (stageV G' β) ++ [stageV₀ P G' β h₀], (fun ω => (s.t ω : ℂ)) ∈ S₂ ∧
        Applies R μ S₂ s.G (kgenS N P S κ C) (D + 5) (cgen P m κ C B (q * (1 + q))) ∧
          Applies R μ S₂ s.X (kopS N S) (2 + m) (1 + 2 ^ m) := by
    intro S₂ s1 s2 s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      obtain ⟨k1, left, o, k, hk⟩ := hl s' hs'
      obtain ⟨⟨Z, hZ, hsZ⟩, ZA, hZA, hsA⟩ := hsl s' hs'
      refine ⟨s1 (k1 (.inl rfl)), applies_genS hκ hC hZ hS (K.mono s1) true
        ((show mEnt (fun ω => (s' ω).h) ⊆ U from fun x hx => k1 (.inr (.inl hx))).trans s1) hsZ
        (fun ω => (s' ω).lam_le) (fun x hx => s2 (.inl ⟨s', hs', hx⟩)) hB
        (fun ω => (h2 ω s' hs').1) hN hD1 hD2 hD3, ?_⟩
      have e : (stageV G' β s').X = fun ω => opPart P m (Mode P J) left o k (s' ω).A := by
        funext ω
        obtain ⟨e1, e2, e3⟩ := hk ω
        show ext _ (dr _ (s' ω).o (s' ω).fold (eo (s' ω).A (s' ω).left (s' ω).o)) = _
        rw [e1, e2, e3]; rfl
      rw [e]
      exact applies_opS hZA hS left o k
        ((show mEnt (fun ω => (s' ω).A) ⊆ U from fun x hx => k1 (.inr (.inr (.inl hx)))).trans s1)
        hsA
        (fun ω i j => Quench.entry_le (h2 ω s' hs').2 i j) h1R hN
    · rw [List.mem_singleton.mp hs]
      obtain ⟨Z, hZ, hsZ⟩ := hs₀
      refine ⟨s1 hβ, applies_genS hκ hC hZ hS (K.mono s1) false (hh.trans s1) hsZ
        (fun _ _ => by simp)
        (fun x hx => s2 (.inr hx)) hB h1 hN hD1 hD2 hD3, ?_⟩
      have e : (stageV₀ P G' β h₀).X = fun _ => (1 : Matrix (AuxIxF m P J) (AuxIxF m P J) ℂ) := by
        funext ω; exact prep_op
      rw [e]
      exact (Applies.one.mono subset_rfl (Nat.zero_le _) (Nat.zero_le _)).weaken hcX
  have hv1 : ∀ _ : Ω, ‖vL m P J‖ ≤ 1 := fun _ => norm_vL
  have hw1 : ∀ _ : Ω, ‖vR m P J‖ ≤ 1 := fun _ => norm_vR
  have hsum : ∀ ω, ((l.map (stageV G' β) ++ [stageV₀ P G' β h₀]).map fun s => s.t ω).sum =
      (l.map fun s => (s ω).t).sum + β ω := fun ω => by
    rw [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_singleton]
    rfl
  have hR' : evR N P m κ C 1 B (q * (1 + q)) g T ≤ R := by
    refine le_trans ?_ hR
    unfold evR evC
    have b1 : (1 : ℝ) ≤ N := by
      rw [← hN]; exact_mod_cast Fintype.card_pos (α := AuxIxF m P J)
    have b2 : 1 ≤ 3 * (N * cgen P m κ C B (q * (1 + q))) := by
      have := one_le_mul_of_one_le_of_one_le b1 hcg; linarith
    have b3 := one_le_mul_of_one_le_of_one_le hcX (one_le_pow₀ (n := evn g T) b2)
    have b4 := pow_le_pow_right₀ b3 (show 1 ≤ l.length + 1 by omega)
    gcongr
  unfold evR at hR hR'
  have hne : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆
      (Set.univ : Set (Ω → ℂ)) := Set.subset_univ _
  have ca := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) (J := l.length + 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      (by simp) hg hT hδ hδ1 (fun ω s hs => hstage s hs ω)
      (fun ω => by rw [hsum]; exact h3 ω) (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx))
      hv1 hw1 (happ S₂ s1 s2) (hN.le.trans hE) (by rw [hN]; exact hR) hcg hcX
  have cb := fun (S₂ : Set (Ω → ℂ)) s1 s2
      (s3 : vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂) =>
    sparse_evolution (R := R) (μ := μ) (S := S₂)
      [stageV₀ P G' β h₀] (J := 1)
      (v := fun _ => vL m P J) (w := fun _ => vR m P J) (g := g) (T := T) (δ := δ)
      rfl hg hT hδ hδ1 (fun ω s hs => hstage s (List.mem_append_right _ hs) ω)
      (fun ω => by
        rw [List.map_cons, List.map_nil, List.sum_singleton]
        exact le_trans (le_add_of_nonneg_left (ht0 ω)) (h3 ω))
      (fun x hx => s3 (.inl hx)) (fun x hx => s3 (.inr hx)) hv1 hw1
      (fun s hs => happ S₂ s1 s2 s (List.mem_append_right _ hs)) (hN.le.trans hE)
      (by rw [hN]; exact hR') hcg hcX
  rw [hN] at ca cb
  have hm := evr_mono (N := N) (show 1 ≤ l.length + 1 by omega) g T δ
  set za := evz (l.map (stageV G' β) ++ [stageV₀ P G' β h₀]) (fun _ => vL m P J)
    (fun _ => vR m P J) (l.length + 1) g T δ
  set zb := evz [stageV₀ P G' β h₀] (fun _ => vL m P J) (fun _ => vR m P J) 1 g T δ
  have run : ∀ S₂, U ⊆ S₂ → ({z | ∃ s ∈ l, z ∈ coefs P G' β true fun ω => (s ω).lam} ∪
        coefs P G' β false fun _ _ => 1) ⊆ S₂ →
      vEnt (fun _ : Ω => vL m P J) ∪ vEnt (fun _ : Ω => vR m P J) ⊆ S₂ →
        DComputes R μ S₂ ({za} ∪ {zb}) (2 * evKS N P S κ C (l.length + 1) g T δ)
          (evD N m D E (l.length + 1) g T δ) := by
    intro S₂ s1 s2 s3
    have cb' : DComputes R μ S₂ {zb} (evKS N P S κ C (l.length + 1) g T δ)
        (evD N m D E (l.length + 1) g T δ) := by
      refine (cb S₂ s1 s2 s3).1.le ?_ ?_
      · unfold evKS
        gcongr
        omega
      · unfold evD
        gcongr
        omega
    exact (DComputes.union (ca S₂ s1 s2 s3).1 cb').le (by unfold evKS; omega) le_rfl
  refine ⟨za, zb, ?_, fun ω => ⟨?_, ?_⟩⟩
  · refine (c1.bind fun S₁ s1 g1 => (c2 S₁ s1 g1).bind fun S₂ s2 g2 =>
      (cv S₂).bind fun S₃ s3 g3 => run S₃ (s1.trans (s2.trans s3)) (g2.trans s3) g3).le
        le_rfl (le_of_eq ?_)
    unfold valD; omega
  · rw [auxValF_evoV]
    exact (ca Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω
  · have := auxValF_evoV G' β h₀ ([] : List (Ω → FStep m P)) ω
    rw [List.map_nil, List.map_nil, List.nil_append] at this
    rw [this]
    exact (cb Set.univ (Set.subset_univ _) (Set.subset_univ _) hne).2 ω

end values

/-! ## The count -/

namespace MPar
variable (θ : MPar)

/-- Steps of the program with at most `S` entries in a row. -/
noncomputable def kS (S : ℕ) : ℕ := valKS θ.N θ.P S θ.κ θ.C θ.J θ.g θ.L θ.δ' + 3

/-- **The number of steps** is at most `S N F`. -/
lemma kS_le {S : ℕ} (hS : 1 ≤ S) : (θ.kS S : ℝ) ≤ S * θ.N * θ.F := by
  have hN : (1 : ℝ) ≤ θ.N := by
    have : 1 ≤ θ.N := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this
  have hm : (1 : ℝ) ≤ S := by exact_mod_cast hS
  obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = evn θ.g θ.L := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = evr θ.N (θ.J + 1) θ.g θ.L θ.δ' := ⟨_, rfl⟩
  have hn0 : 0 ≤ n' := hn' ▸ Nat.cast_nonneg _
  have hr0 : 0 ≤ r := hr ▸ Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ θ.κ := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ θ.C := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ θ.P := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ θ.J := Nat.cast_nonneg _
  have e : (θ.kS S : ℝ) = 1 + ((θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12) + (2 * θ.N +
      2 * ((θ.J + 1) * (n' * (3 + r * (θ.N * (8 * (θ.P + 1) * S + 4 * θ.κ +
        8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2)) + θ.N * (4 * S + 1)) + (2 * θ.N + 1)))) + 3 := by
    rw [kS, valKS, evKS, kgenS, kopS, hn', hr]; push_cast; ring
  rw [e, F, ← hn', ← hr]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = S * θ.N := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le hm hN
  have hNA : (θ.N : ℝ) ≤ A := hA ▸ le_mul_of_one_le_left (by linarith) hm
  have b1 : (θ.N : ℝ) * (8 * (θ.P + 1) * S + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2 ≤
      A * (8 * (θ.P + 1) + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7 + 4) := by
    have c1 : (θ.N : ℝ) * (4 * θ.κ + 8 * (θ.C * θ.κ) + 7) ≤
        A * (4 * θ.κ + 8 * (θ.C * θ.κ) + 7) := by gcongr
    have c2 : (θ.N : ℝ) * (8 * (θ.P + 1) * S) = A * (8 * (θ.P + 1)) := by rw [hA]; ring
    linarith
  have b2 : (θ.N : ℝ) * (4 * S + 1) ≤ A * 5 := by
    have : (θ.N : ℝ) * (4 * S) = A * 4 := by rw [hA]; ring
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 8 * (θ.P + 1) + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7 + 4 := ⟨_, rfl⟩
  rw [← hG] at b1 ⊢
  have b3 : n' * (3 + r * (θ.N * (8 * (θ.P + 1) * S + 4 * θ.κ + 8 * (θ.C * θ.κ) + 7) +
      2 * θ.N + 2)) ≤ A * (n' * (3 + r * G)) := by
    calc _ ≤ n' * (3 * A + r * (A * G)) := by gcongr; linarith
      _ = _ := by ring
  have b4 : (θ.J + 1) * (n' * (3 + r * (θ.N * (8 * (θ.P + 1) * S + 4 * θ.κ +
      8 * (θ.C * θ.κ) + 7) + 2 * θ.N + 2)) + θ.N * (4 * S + 1)) ≤
        A * ((θ.J + 1) * (n' * (3 + r * G) + 5)) := by
    calc _ ≤ (θ.J + 1) * (A * (n' * (3 + r * G)) + A * 5) := by gcongr
      _ = _ := by ring
  have b5 : (θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12) ≤
      A * ((θ.J + 1) * ((θ.κ + 2 * (θ.C * θ.κ)) * 12)) :=
    le_mul_of_one_le_left (by positivity) hA1
  linarith

/-- The factor `F` is polynomial in `X`. -/
lemma poly_F : PolyLe X fun θ : MPar => θ.F := by
  have hX : ∀ θ : MPar, 2 ≤ θ.X := fun θ => θ.le_X.1
  have c : ∀ {c : ℝ}, 0 ≤ c → PolyLe X fun _ => c := .const hX
  have c1 := c zero_le_one
  have c2 := c zero_le_two
  have c3 := c (by norm_num : (0 : ℝ) ≤ 3)
  have c4 := c (by norm_num : (0 : ℝ) ≤ 4)
  have c5 := c (by norm_num : (0 : ℝ) ≤ 5)
  have c7 := c (by norm_num : (0 : ℝ) ≤ 7)
  have c8 := c (by norm_num : (0 : ℝ) ≤ 8)
  have c12 := c (by norm_num : (0 : ℝ) ≤ 12)
  have c32 := c (by norm_num : (0 : ℝ) ≤ 32)
  have pn : PolyLe X fun θ => (θ.n : ℝ) := .of_le fun θ => ⟨Nat.cast_nonneg _, by
    linarith [θ.le_X.2.1]⟩
  have pP : PolyLe X fun θ => (θ.P : ℝ) + 1 := .of_le fun θ => ⟨by positivity, θ.le_X.2.2.1⟩
  have pm : PolyLe X fun θ => (θ.m : ℝ) := .of_le fun θ => ⟨Nat.cast_nonneg _, by
    linarith [θ.le_X.2.2.2.1]⟩
  have pL : PolyLe X fun θ => θ.L := .of_le fun θ => ⟨by linarith [θ.L_ge], θ.le_X.2.2.2.2.1⟩
  have pB : PolyLe X fun θ => θ.B := .of_le fun θ => ⟨θ.B_nonneg, by
    linarith [θ.le_X.2.2.2.2.2.1]⟩
  have pℓ : PolyLe X fun θ => θ.ℓ := .of_le fun θ => ⟨θ.ℓ_nonneg, by
    linarith [θ.le_X.2.2.2.2.2.2.1]⟩
  have pQ : PolyLe X fun θ => θ.Q := .of_le fun θ => ⟨by linarith [θ.Q_ge],
    θ.le_X.2.2.2.2.2.2.2.1⟩
  have pδ : PolyLe X fun θ => 1 / θ.δ := .of_le fun θ => ⟨by have := θ.δ_pos; positivity,
    θ.le_X.2.2.2.2.2.2.2.2⟩
  have pM : PolyLe X fun θ => (θ.M : ℝ) := pQ.mono fun θ => ⟨Nat.cast_nonneg _, θ.M_le⟩
  have pr : PolyLe X fun θ => θ.Q * (1 + θ.Q) := pQ.mul hX (c1.add hX pQ)
  have pκ : PolyLe X fun θ => (θ.κ : ℝ) := by
    refine (pP.mul hX (c2.mul hX (pM.mul hX pm))).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [κ]; push_cast; ring
  have pC : PolyLe X fun θ => (θ.C : ℝ) := by
    refine (pP.mul hX (c4.mul hX pm)).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [C]; push_cast; ring
  have pCκ := pC.mul hX pκ
  have pE : PolyLe X fun θ => (θ.E : ℝ) := by
    refine (c2.mul hX (pP.mul hX (pm.add hX (pM.mul hX pm)))).mono fun θ =>
      ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [E]; push_cast; ring
  have pNs : PolyLe X fun θ => (θ.Ns : ℝ) := by
    have h1 := ((((c32.mul hX pP).mul hX pℓ).mul hX (c1.add hX (pm.mul hX ((c4.mul hX pQ).add hX
      c2)))).mul hX (pL.pow hX 2)).mul hX pδ
    refine ((h1.ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [Ns, div_eq_mul_one_div]; push_cast; rfl
  have pJ : PolyLe X fun θ => (θ.J : ℝ) := by
    refine (pn.mul hX (pNs.add hX c1)).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [J]; push_cast; ring
  have pg : PolyLe X fun θ => θ.g :=
    ((c2.mul hX pP).mul hX pB).add hX ((pκ.mul hX pQ).add hX (pCκ.mul hX (c1.add hX pr)))
  have pevn : PolyLe X fun θ => (evn θ.g θ.L : ℝ) := by
    refine (((pg.mul hX pL).ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [evn]; push_cast; ring
  have pLB := pL.mul hX pB
  have pord : PolyLe X fun θ => order θ.N (θ.J + 1) θ.g θ.L 1 1 θ.δ' := by
    refine ((((c2.mul hX (pE.add hX c1)).add hX (pJ.add hX c1)).add hX (c2.mul hX (pg.mul hX
      pL))).add hX (c2.add hX ((pLB.add hX c5).add hX pδ))).mono fun θ => ⟨?_, ?_⟩
    · have := (order_spec (N := θ.N) (J := θ.J + 1) (n := 0)
        (R := ⌈2 * order θ.N (θ.J + 1) θ.g θ.L 1 1 θ.δ' + 1⌉₊) (g := θ.g) (T := θ.L)
        (mul_nonneg θ.g_nonneg (by linarith [θ.L_ge])) (x := 1) (V := 1) le_rfl le_rfl θ.δ'_pos
        θ.δ'_lt (by
          have := mul_nonneg θ.g_nonneg (by linarith [θ.L_ge] : 0 ≤ θ.L)
          push_cast; linarith) (Nat.le_ceil _)).1
      exact this
    · have hN1 : (1 : ℝ) ≤ θ.N := by
        have : 1 ≤ θ.N := Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast this
      have h1 : Real.log (θ.N + 1) ≤ θ.E + 1 := by
        have h2 : (θ.N : ℝ) + 1 ≤ 2 ^ (θ.E + 1) := by
          have : (θ.N : ℝ) = 2 ^ θ.E := by rw [N_eq]; push_cast; rfl
          rw [pow_succ, ← this]; linarith
        refine (Real.log_le_log (by positivity) h2).trans ?_
        rw [Real.log_pow]
        have := Real.log_two_lt_d9
        have h3 : (0 : ℝ) ≤ ((θ.E + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4 : ((θ.E + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((θ.E + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith
        push_cast at h4 ⊢; linarith
      have h2 : Real.log (1 / θ.δ') ≤ θ.L * θ.B + 5 + 1 / θ.δ := by
        have hδ := θ.δ_pos
        have e1 : 1 / θ.δ' = 2 ^ 6 * Real.exp (θ.L * θ.B) * (1 / θ.δ) := by
          rw [δ', z₀, Real.exp_neg]; field_simp; norm_num
        rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_exp, Real.log_pow]
        have h3 := Real.log_two_lt_d9
        have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 / θ.δ by positivity)
        push_cast; linarith
      unfold order
      rw [Real.log_one]
      push_cast
      linarith
  have pevr : PolyLe X fun θ => (evr θ.N (θ.J + 1) θ.g θ.L θ.δ' : ℝ) := by
    refine (((c2.mul hX pord).ceil hX).add hX c1).mono fun θ => ⟨Nat.cast_nonneg _, le_of_eq ?_⟩
    rw [evr]; push_cast; ring
  have pJ1 := pJ.add hX c1
  have t1 := pJ1.mul hX ((pκ.add hX (c2.mul hX pCκ)).mul hX c12)
  have t2 := ((((c8.mul hX pP).add hX (c4.mul hX pκ)).add hX (c8.mul hX pCκ)).add hX c7).add hX c4
  have t3 := pJ1.mul hX ((pevn.mul hX (c3.add hX (pevr.mul hX t2))).add hX c5)
  exact (((c1.add hX t1).add hX c2).add hX (c2.mul hX (t3.add hX c3))).add hX c3
/-- **Cost for sparse Hamiltonians, bits and time steps are polynomial**: the number of steps is at
    most `S N X^K`. -/
theorem poly_S : ∃ K : ℕ, ∀ θ : MPar, (∀ S : ℕ, 1 ≤ S → (θ.kS S : ℝ) ≤ S * θ.N * θ.X ^ K) ∧
    (θ.b : ℝ) ≤ θ.X ^ K ∧ (θ.Ns : ℝ) ≤ θ.X ^ K := by
  obtain ⟨K₁, h₁⟩ := poly_F
  obtain ⟨K₂, h₂⟩ := poly
  refine ⟨max K₁ K₂, fun θ => ?_⟩
  have hX : 1 ≤ θ.X := by linarith [θ.le_X.1]
  have e1 := pow_le_pow_right₀ hX (le_max_left K₁ K₂)
  have e2 := pow_le_pow_right₀ hX (le_max_right K₁ K₂)
  exact ⟨fun S hS => (θ.kS_le hS).trans
    (mul_le_mul_of_nonneg_left ((h₁ θ).2.trans e1) (by positivity)), (h₂ θ).2.1.trans e2,
      (h₂ θ).2.2.trans e2⟩

end MPar

end ImpurityComplexity.Folds
