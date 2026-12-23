import ImpurityComplexity.GroundModel

/-!
# Exchange of the bath in the model for the ground state

`model_error`: the auxiliary correlator of the model is close to the truncated correlator of a
discrete bath, for a state prepared with orbitals that are orthonormal in that bath.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Exchange DiscreteModel ComplexConjugate
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L M n₀ K : ℕ} {D : DiscreteModel m L} {E : ℝ} {h : IOp m} {t u : ℝ}

lemma norm_few_le {i : Type*} [Fintype i] [DecidableEq i] (X : Matrix (St i L) (St i L) ℂ) :
    ‖few K X‖ ≤ ‖X‖ := norm_sub_le X _ Subtype.val_injective

lemma few_herm {i : Type*} [Fintype i] [DecidableEq i] {X : Matrix (St i L) (St i L) ℂ} (hX : X.IsHermitian) :
    (few K X).IsHermitian := by
  show (few K X)ᴴ = few K X
  rw [few, conjTranspose_submatrix, hX.eq]

lemma evol_herm (hh1 : h.IsHermitian) (hh : HasPar (parity (Fin m)) h false) (ht : 0 ≤ t) (A : IOp m) (o : Bool)
    (hA : HasPar (parity (Fin m)) A o) :
    (HS (fun p => |D.ε p|) (gamp D E n₀) (evolStep M n₀ h hh ht A o hA)).IsHermitian := by
  refine HS_herm _ _ ?_
  show (ext (Fin M) h)ᴴ = ext (Fin M) h
  rw [ext_H, hh1.eq]

lemma swap_herm (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (hu : 0 < u) (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (B : IOp m)
    (o : Bool) (hB : HasPar (parity (Fin m)) B o) :
    (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU B o hB)).IsHermitian :=
  HS_herm _ _ (by show (0 : Matrix (Occ m M) (Occ m M) ℂ)ᴴ = 0; simp)

lemma norm_fext_le {A : IOp m} (hA : ‖A‖ ≤ 1) : ‖few K (ext (Fin L) (ext (Fin M) A))‖ ≤ 1 :=
  (norm_few_le _).trans ((Exchange.norm_ext_le _).trans ((Exchange.norm_ext_le _).trans hA))

/-- **Orbitals that differ a little.** Only the swap differs. -/
lemma swap_change (hh1 : h.IsHermitian) {U U₁ : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u) (hh : HasPar (parity (Fin m)) h false)
    (ht : 0 ≤ t) {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (o o' : Bool)
    {ρ : Matrix (Few (Occ m M) L K) (Few (Occ m M) L K) ℂ} (hρ : TrOne ρ) {κ : ℝ}
    (hκ : ‖HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')) -
      HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ) :
    ‖(kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U hu hU hh ht A B o o') ρ).trace -
      (kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U₁ hu hU₁ hh ht A B o o') ρ).trace‖ ≤
        2 * (κ * (Real.pi / 2 * u)) := by
  set X := few K (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')))
  set Y := few K (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o')))
  set H1 := few K (HS (fun p => |D.ε p|) (gamp D E n₀) (evolStep M n₀ h hh ht (part A o) o (part_par A o)))
  set fA := few K (ext (Fin L) (ext (Fin M) (part A o)))
  set fB := few K (ext (Fin L) (ext (Fin M) (part B o')))
  have hX : X.IsHermitian := few_herm (swap_herm U hu hU _ _ _)
  have hY : Y.IsHermitian := few_herm (swap_herm U₁ hu hU₁ _ _ _)
  have hH1 : H1.IsHermitian := few_herm (evol_herm hh1 hh ht _ _ _)
  set Z := exp ((Complex.I * t) • H1) * fA * stepE H1 t * fB
  have hZ : ‖Z‖ ≤ 1 := by
    have p1 := norm_expI hH1 t
    have p2 := norm_fext_le (L := L) (M := M) (K := K) (norm_part_le hA o)
    have p3 := norm_stepE hH1 t
    have p4 := norm_fext_le (L := L) (M := M) (K := K) (norm_part_le hB o')
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_one' ((norm_mul_le _ _).trans (mul_le_one' ((norm_mul_le _ _).trans
      (mul_le_one' p1 (norm_nonneg _) p2)) (norm_nonneg _) p3)) (norm_nonneg _) p4
  have e : ∀ W : Matrix (Few (Occ m M) L K) (Few (Occ m M) L K) ℂ, W.IsHermitian →
      (fA * (stepE H1 t * (fB * (stepE W (Real.pi / 2 * u) * ρ * exp ((Complex.I * (Real.pi / 2 * u : ℝ)) • W))) *
        exp ((Complex.I * t) • H1))).trace =
      (Z * (stepE W (Real.pi / 2 * u) * ρ * exp ((Complex.I * (Real.pi / 2 * u : ℝ)) • W))).trace := by
    intro W _
    rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    simp only [Z, Matrix.mul_assoc]
  have h1 : (kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U hu hU hh ht A B o o') ρ).trace =
      (fA * (stepE H1 t * (fB * (stepE X (Real.pi / 2 * u) * ρ * exp ((Complex.I * (Real.pi / 2 * u : ℝ)) • X))) *
        exp ((Complex.I * t) • H1))).trace := rfl
  have h2 : (kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U₁ hu hU₁ hh ht A B o o') ρ).trace =
      (fA * (stepE H1 t * (fB * (stepE Y (Real.pi / 2 * u) * ρ * exp ((Complex.I * (Real.pi / 2 * u : ℝ)) • Y))) *
        exp ((Complex.I * t) • H1))).trace := rfl
  rw [h1, h2, e X hX, e Y hY]
  have hd : ‖X - Y‖ ≤ κ := by
    have e2 : X - Y = few K (HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')) -
        HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))) := by
      ext a b; rfl
    rw [e2]; exact (norm_few_le _).trans hκ
  exact trace_conj_sub_le hX hY hρ hZ (by positivity) hd

/-- **The auxiliary model is close to the truncated dynamics of the discrete bath**, for one choice of
    parities. `U₁` gives orthonormal orbitals in the bath; the model uses `U`. -/
theorem model_error (hh1 : h.IsHermitian) {U U₁ : Matrix (Fin M) (Fin (Nch m n₀)) ℂ} (hu : 0 < u)
    (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (hU₁ : ∀ c, ∑ a, ‖U₁ a c‖ ≤ u) (hh : HasPar (parity (Fin m)) h false)
    (ht : 0 ≤ t) {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (o o' : Bool) (hK : 0 < K)
    {σ : Matrix (Occ m M) (Occ m M) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {q : List (ℂ × ℂ)} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {T η κ : ℝ} (hT : t ≤ T) (hη : 0 ≤ η)
    (hc : Close0 (qFam (fun p => |D.ε p|) (gamp D E n₀)) (ruleG Γ q E n₀) T η)
    (hκ : ‖HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U hu hU (part B o') o' (part_par B o')) -
      HS (fun p => |D.ε p|) (gamp D E n₀) (swapStep U₁ hu hU₁ (part B o') o' (part_par B o'))‖ ≤ κ) :
    ‖qsec (· = 0) (ruleG Γ q E n₀) (σ ⊗ₖ zeroK K) (groundS U hu hU hh ht A B o o') -
      (kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U₁ hu hU₁ hh ht A B o o')
        (few K (σ ⊗ₖ vacB L))).trace‖ ≤
      Real.exp (η * (4 * Nch m n₀ * (T + Real.pi / 2 * u)) ^ 2) - 1 + 2 * (κ * (Real.pi / 2 * u)) := by
  have hl : ∀ s ∈ groundS U hu hU hh ht A B o o', s.h.IsHermitian ∧ ‖s.A‖ ≤ 1 := by
    intro s hs
    simp only [groundS, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨by show (ext (Fin M) h)ᴴ = ext (Fin M) h; rw [ext_H, hh1.eq],
        (Exchange.norm_ext_le _).trans (norm_part_le hA o)⟩
    · exact ⟨by show (0 : Matrix (Occ m M) (Occ m M) ℂ)ᴴ = 0; simp,
        (Exchange.norm_ext_le _).trans (norm_part_le hB o')⟩
  rw [← qaux_zero_eq_qsec]
  have h2 := counter_corr (K := K) aP_par (fun p => |D.ε p|) (gamp D E n₀)
    (groundS U hu hU hh ht A B o o') (fun s hs => (hl s hs).1) σ
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have h3 := quench_exchange (e := fun p => |D.ε p|) (f := gamp D E n₀) (G' := ruleG Γ q E n₀)
    (trOne_vac (L := L) (hσ.kronecker (zeroK_psd K))
      (by rw [trace_kronecker, hσ1, trace_zeroK hK, one_mul])) (cP_par aP_par)
    ((groundS U hu hU hh ht A B o o').map (cstep K)) (T := T) (T' := T + Real.pi / 2 * u) (by
      intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      refine ⟨?_, (norm_kron_one_le _).trans (hl r hr).2⟩
      show (r.h ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ = _
      rw [conjTranspose_kronecker, (hl r hr).1, conjTranspose_one]; rfl) (by
      simp only [groundS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, QStep.dur, evolStep,
        swapStep, cstep, ↓reduceIte, Bool.false_eq_true]; linarith) (by
      simp only [groundS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evolStep, swapStep, cstep]
      linarith) hη hc
  rw [h2] at h3
  have h4 := swap_change (K := K) hh1 hu hU hU₁ hh ht hA hB o o' (few_vac hK hσ hσ1) hκ
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        ((kstate K (fun p => |D.ε p|) (gamp D E n₀) (groundS U hu hU hh ht A B o o')
          (few K (σ ⊗ₖ vacB L))).trace) _
    _ ≤ _ := add_le_add h3 h4

end ImpurityComplexity.Quench
