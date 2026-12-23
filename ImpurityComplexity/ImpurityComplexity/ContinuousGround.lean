import ImpurityComplexity.ContinuousGroundLimit
import ImpurityComplexity.ContinuousGap
import ImpurityComplexity.GappedSquaringModel

/-!
# Theorem 2 for the ground state of the continuous Hamiltonian

`contCorr Γ Δ E h A B t = Tr (P₀ e^{iHt} A e^{-iHt} B) / Tr P₀` for the Hamiltonian `H` of the
impurity `h` in the continuous bath with density `Γ` and the projection `P₀` onto its ground space.
`HasContGap.ground_finite`: with a gap the ground space has a positive finite dimension.
`HasContGap.isGroundLimit`: `contCorr` is the limit of the ground-state correlators over discrete
baths. `theorem_two_ground`, `theorem_two_ground_bits` and `theorem_two_ground_cost` are Theorem 2
for this number: if the spectrum of `H` has a gap, the algorithm computes `contCorr`.
-/

namespace ImpurityComplexity.ContGap

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open MeasureTheory ComplexConjugate ContinuousLinearMap GappedHam ContFock Quench Exchange
open DiscreteModel Sectorial Thermofield Arith
open scoped InnerProductSpace ENNReal Kronecker Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

variable {m n : ℕ} {Δ E : ℝ} {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ} {h : IOp m} {g : ℝ}
  {V : Fin m → Quantum n Δ E → ℂ}

/-- **The ground-state correlator of the continuous model**,
    `Tr (P₀ e^{iHt} A e^{-iHt} B) / Tr P₀`, where `H` is the Hamiltonian of the impurity `h` in the
    continuous bath with density `Γ` and `P₀` the projection onto its ground space. -/
noncomputable def contCorr (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h A B : IOp m) (t : ℝ) :
    ℂ := groundCorr (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ)) (kr A 1) (kr B 1) t

/-! ## Discrete baths and the impurity operators -/

/-- `exists_model` with an isometry that leaves the impurity alone, and with the bound of the
    bounded part of the discrete Hamiltonian. -/
theorem exists_model_lift (hΔ : 0 < Δ) (hh : h.IsHermitian) (hV : IsAmp Γ V)
    (hi : Integrable fun x : ℝ => Γ x) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) {κ : ℝ} (hκ : 0 < κ)
    {ι : Type*} [Fintype ι] (χ : ι → Space m n Δ E) :
    ∃ (L : ℕ) (D : DiscreteModel m L)
      (J₀ : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] FockSp (qMeas n Δ E)),
      D.Himp = h ∧ Approx D Γ Δ E κ ∧
      IsModel (contHam h V) ‖kr h 1 + contHyb V‖ κ (op (HQ D)) (lift J₀) ∧
      (∀ φ, ‖op (imp D.Himp + D.Hhyb) φ‖ ≤ ‖kr h 1 + contHyb V‖ * ‖φ‖) ∧
      ∀ i, ∃ φ, ‖lift J₀ φ - χ i‖ ≤ κ := by
  classical
  -- the width of the grid
  obtain ⟨η, hη, h1, h2⟩ : ∃ η > 0, η * strength V ≤ κ ∧ η * Δ⁻¹ * (1 + ‖bddPart h V‖) ≤ κ := by
    have hs := strength_nonneg (V := V)
    refine ⟨min (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖))), by positivity, ?_, ?_⟩
    · have h3 := min_le_left (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖)))
      rw [le_div_iff₀ (by positivity)] at h3
      refine le_trans ?_ h3
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have h3 := min_le_right (κ / (strength V + 1)) (κ / (Δ⁻¹ * (1 + ‖bddPart h V‖)))
      rw [le_div_iff₀ (by positivity)] at h3
      rw [mul_assoc]; exact h3
  -- the states that the modes contain
  set N : ℝ := (Fintype.card (Finset (Fin m)) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hreach : ∀ x : Finset (Fin m) × ι, ∃ s, Reaches s (κ / N) (χ x.2 x.1) := fun x =>
    (reach_eq_top (μ := qMeas n Δ E) ▸ Submodule.mem_top : χ x.2 x.1 ∈ reach _) _ (by positivity)
  choose s hs using hreach
  let t : Finset (Lp ℂ 2 (qMeas n Δ E)) := (Finset.univ.biUnion s) ∪
    (Finset.univ.image fun α => toL2 _ (partC V α)) ∪ Finset.univ.image fun α => toL2 _ (holeC V α)
  obtain ⟨L, ε, u, hu, heig, hspan⟩ := exists_modes (μ := qMeas n Δ E)
    (measurable_gridQ (n := n) (Δ := Δ) (E := E) (η := η)) (gridQ_le hΔ hη) (finite_gridQ hΔ hη)
    fun g : t => (g : Lp ℂ 2 (qMeas n Δ E))
  have ht : Contains u t := fun g hg => hspan ⟨g, hg⟩
  have hD : IsDisc Δ E η V ε u := by
    refine ⟨hu, ae_all_iff.mpr fun p => eigen_ae _ _ (heig p), fun α => ht _ ?_, fun α => ht _ ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ α)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  have hM := isModel_disc hΔ hη hD hh hV.memLp
  refine ⟨L, disc h V ε u, modes u, rfl, (approx_disc hΔ hη hD hV hi h0).mono h1, ?_, ?_, ?_⟩
  · exact ⟨hM.sa, hM.lower, hM.iso, hM.mem, fun φ => (hM.close φ).trans
      (mul_le_mul_of_nonneg_right h2 (by positivity))⟩
  · intro φ
    have h3 := acts_bddPart (h := h) hΔ hη hD hV.memLp φ
    have h4 := (bddPart h V).le_opNorm (lift (modes u) φ)
    rw [h3, hM.iso, hM.iso] at h4
    exact h4
  · intro i
    have h3 : ∀ S, ∃ φ, ‖modes u φ - χ i S‖ ≤ κ / N := fun S =>
      (hs (S, i)).mono (t := t) (fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(S, i), Finset.mem_univ _, hg⟩))) L u ht
    choose φ hφ using h3
    refine ⟨WithLp.toLp 2 fun x => φ x.1 x.2, ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) hκ.le).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    calc _ ≤ ∑ _S : Finset (Fin m), (κ / N) ^ 2 := Finset.sum_le_sum fun S _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hφ S) 2
      _ = κ ^ 2 / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]; field_simp
      _ ≤ κ ^ 2 := div_le_self (by positivity) hN1

/-- An impurity operator commutes with the energy of the bath, so it changes the energy of a state
    by a bounded factor. -/
lemma imp_actsAs {L : ℕ} {D : DiscreteModel m L}
    {J₀ : EuclideanSpace ℂ (Finset (Fin L)) →L[ℂ] FockSp (qMeas n Δ E)} {W : ℝ} (hW : 0 ≤ W)
    (h1 : ∀ φ, ‖op (imp D.Himp + D.Hhyb) φ‖ ≤ W * ‖φ‖) (A : IOp m) :
    ActsAs (op (HQ D)) (lift J₀) (kr A 1) (op (imp A)) (‖A‖ * (1 + 2 * W)) := by
  refine ⟨Acts.one.kr A, fun φ => ?_⟩
  have hsplit : ∀ φ, op (HQ D) φ = op (imp D.Himp + D.Hhyb) φ + op D.Eb φ := fun φ => by
    rw [HQ_split]; rfl
  have hcomm : op D.Eb (op (imp A) φ) = op (imp A) (op D.Eb φ) := by
    have e : D.Eb * imp A = imp A * D.Eb := by
      have h2 : D.Eb = (1 : IOp m) ⊗ₖ diagonal fun T => ((D.en T : ℝ) : ℂ) := by
        rw [Eb, ← diagonal_one, diagonal_kronecker_diagonal]; simp
      rw [h2, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one]
    have h3 : op D.Eb * op (imp A) = op (imp A) * op D.Eb := by
      rw [← map_mul, ← map_mul, e]
    exact congrArg (fun X : EuclideanSpace ℂ (Occ m L) →L[ℂ] _ => X φ) h3
  have hA : ∀ ψ : EuclideanSpace ℂ (Occ m L), ‖op (imp A) ψ‖ ≤ ‖A‖ * ‖ψ‖ := fun ψ =>
    ((op (imp A)).le_opNorm ψ).trans (mul_le_mul_of_nonneg_right (norm_op_imp_le A)
      (norm_nonneg _))
  have hE : ‖op D.Eb φ‖ ≤ ‖op (HQ D) φ‖ + W * ‖φ‖ := by
    have h2 : op D.Eb φ = op (HQ D) φ - op (imp D.Himp + D.Hhyb) φ := by rw [hsplit]; abel
    rw [h2]; exact (_root_.norm_sub_le _ _).trans (add_le_add_right (h1 φ) _)
  have h2 : ‖op (HQ D) (op (imp A) φ)‖ ≤ W * (‖A‖ * ‖φ‖) +
      ‖A‖ * (‖op (HQ D) φ‖ + W * ‖φ‖) := by
    rw [hsplit, hcomm]
    refine norm_add_le_of_le ((h1 _).trans (mul_le_mul_of_nonneg_left (hA φ) hW)) ?_
    exact (hA _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
  have h3 := hA φ
  have h4 : 0 ≤ ‖A‖ * W * ‖op (HQ D) φ‖ := by positivity
  nlinarith

/-- The clusters of all discrete baths close to `Γ` have a bounded dimension. -/
theorem cluster_rank_le (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E)
    (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) :
    ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (L : ℕ) (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ∀ P₀ e₀ g', 0 ≤ g' → IsCluster (op (HQ D)) P₀ e₀ ε g' → hs P₀ ≤ N := by
  obtain ⟨Λ, hΛ0, h2⟩ := exists_upper h1
  obtain ⟨M₁, K₁, S₁, C₁, ε₁, -, hC₁, hε₁, hε₁1, H₁⟩ := capture (h := h) (κ := Δ / 2) (b := Λ + 1)
    hi hp h0 hΔ hE hh h1 h2 hΛ0 (by positivity) (by linarith) (by positivity)
    (show (0 : ℝ) < 1 / 8 by norm_num)
  set ε := min (min ε₁ (1 / 2)) (min (Δ / 2) (1 / (8 * (1 + C₁)))) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have b1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : ε ≤ Δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have b4 : (1 + C₁) * ε ≤ 1 / 8 := by
    have h3 : ε ≤ 1 / (8 * (1 + C₁)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  refine ⟨Fintype.card (Kept m M₁ K₁), ε, hε0, fun L D hD hA P₀ e₀ g' hg' hC => ?_⟩
  have hB : D.Bounds Δ E Λ (vΓ Γ) := bounds_of hA (b1.trans hε₁1) hΔ hE
    (by rw [hD]; exact h1) (by rw [hD]; exact h2)
  have hnear := nearLow_cluster (κ := Δ / 2) (b := Λ + 1) hB hC hg' b2 b3 le_rfl
  obtain ⟨J, hJ, -, hJc⟩ := H₁ L D hD (hA.mono b1)
  have hrank : Module.finrank ℂ (LinearMap.range
      (P₀ : EuclideanSpace ℂ (Occ m L) →ₗ[ℂ] EuclideanSpace ℂ (Occ m L))) ≤
        Fintype.card (Kept m M₁ K₁) := by
    refine (rank_le (P' := 1) (adjoint J) fun ψ hψ => ?_).trans ?_
    · have h3 := (hJc ε e₀ (P₀ ψ) hε0.le (hnear ψ)).1
      rw [show adjoint J (P₀ ψ) = 0 from hψ, map_zero, sub_zero] at h3
      have h4 : (1 / 8 + C₁ * ε) * ‖P₀ ψ‖ ≤ 1 / 2 * ‖P₀ ψ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact norm_le_zero_iff.mp (by linarith)
    · exact (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace])
  have h3 : hs P₀ = Module.finrank ℂ (LinearMap.range
      (P₀ : EuclideanSpace ℂ (Occ m L) →ₗ[ℂ] EuclideanSpace ℂ (Occ m L))) := by
    have := (hs_proj hC.sa hC.idem).trans (tr_proj hC.idem)
    exact_mod_cast this
  rw [h3]; exact_mod_cast hrank

/-! ## The ground space -/

/-- A space in which all orthonormal families have at most `N` elements is finite-dimensional. -/
lemma finite_of_orthonormal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : Submodule ℂ F) (N : ℕ)
    (H : ∀ (k : ℕ) (v : Fin k → F), Orthonormal ℂ v → (∀ i, v i ∈ K) → k ≤ N) :
    FiniteDimensional ℂ K := by
  have h1 : Module.rank ℂ K ≤ N := by
    refine _root_.rank_le fun s hs => ?_
    let S : Submodule ℂ K := Submodule.span ℂ (s : Set K)
    have : FiniteDimensional ℂ S := FiniteDimensional.span_finset ℂ s
    have h2 : Module.finrank ℂ S = s.card := finrank_span_finset_eq_card hs
    let b := stdOrthonormalBasis ℂ S
    rw [← h2]
    refine H _ (fun i => ((b i : K) : F)) ?_ fun i => (b i : K).2
    exact (b.orthonormal.comp_linearIsometry S.subtypeₗᵢ).comp_linearIsometry K.subtypeₗᵢ
  exact Module.rank_lt_aleph0_iff.mp (h1.trans_lt (Cardinal.natCast_lt_aleph0))

/-- **The ground space of the continuous model is finite-dimensional**, for any amplitudes that
    belong to `Γ`. -/
theorem finiteDimensional_ground (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) (hV : IsAmp Γ V)
    (hg : 0 < g) (H : HasSpecGap (contHam h V) g) :
    FiniteDimensional ℂ (groundSpace (contHam h V)) := by
  obtain ⟨N, ε, hε, hN⟩ := cluster_rank_le hi hp h0 hΔ hE hh h1
  refine finite_of_orthonormal _ N fun k v hv hvK => ?_
  by_contra hcon
  push Not at hcon
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le N).trans_lt hcon
  have hS := contHam_semiBdd h1.1 V
  set δ : ℝ := 1 / (2 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨κ₁, hκ₁, H₁⟩ := ground_reach (g' := g / 2) hS (opNorm_nonneg _) H (by positivity) hδ0
  obtain ⟨κ₂, hκ₂, χ, H₂⟩ := hS.exists_cluster_lowest (opNorm_nonneg _) H (g' := g / 2)
    (by positivity) (by linarith) hε
  obtain ⟨L, D, J₀, hD, hA, hM, -, hφ⟩ := exists_model_lift hΔ h1.1 hV hi h0
    (lt_min (lt_min hκ₁ hκ₂) hε) (Sum.elim v fun _ : Unit => χ)
  obtain ⟨P₀, hC, -⟩ := H₂ (hM.weaken ((min_le_left _ _).trans (min_le_right _ _)))
    ((hφ (Sum.inr ())).imp fun φ hφ => hφ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h2 := hN L D hD (hA.mono (min_le_right _ _)) P₀ _ _ (by positivity) hC
  have h3 := card_le_rank hM hC.sa hC.idem hv (δ := δ) fun i =>
    H₁ (hM.weaken ((min_le_left _ _).trans (min_le_left _ _))) hC _ (hvK i) (hv.1 i)
      ((hφ (Sum.inl i)).imp fun φ hφ => hφ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 : (k : ℝ) * (1 - δ) = k - 1 / 2 := by rw [hδ]; field_simp
  have h5 : (N : ℝ) + 1 ≤ k := by exact_mod_cast hcon
  linarith

/-- **The ground space of a gapped continuous model has a positive finite dimension.** -/
theorem HasContGap.ground_finite (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) (hg : 0 < g)
    (H : HasContGap Γ Δ E h g) :
    FiniteDimensional ℂ (groundSpace (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ))) ∧
      groundSpace (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ)) ≠ ⊥ :=
  ⟨finiteDimensional_ground hi hp h0 hΔ hE hh h1 (isAmp_sqrt hi hp) hg H,
    ground_ne_bot (contHam_semiBdd h1.1 _) H hg⟩

/-! ## The correlator -/

/-- **The limit over discrete baths is the correlator of the continuous model**, for any amplitudes
    that belong to `Γ`. -/
theorem IsGroundLimit.eq_groundCorr (hi : Integrable fun x : ℝ => Γ x)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) (hV : IsAmp Γ V)
    (hg : 0 < g) (H : HasSpecGap (contHam h V) g) {A B : IOp m} {t : ℝ} {c : ℂ}
    (hc : IsGroundLimit Γ Δ E h g A B t c) :
    c = groundCorr (contHam h V) (kr A 1) (kr B 1) t := by
  have := finiteDimensional_ground hi hp h0 hΔ hE hh h1 hV hg H
  have hS := contHam_semiBdd h1.1 V
  set W := ‖kr h 1 + contHyb V‖ with hWdef
  have hW0 : 0 ≤ W := opNorm_nonneg _
  have h3 : 0 < min g Δ := lt_min hg hΔ
  have h4 := min_le_left g Δ
  have h5 := min_le_right g Δ
  set g' := min g Δ / 2 with hg'
  have hg'0 : 0 < g' := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨w₁, hw₁, ε₁, hε₁, hlim⟩ := hc g' hg'0 (by linarith) (by linarith) (ε / 2) (by positivity)
  set C := max ‖A‖ ‖B‖ * (1 + 2 * W) with hC
  obtain ⟨κ₂, hκ₂, w₂, hw₂, H₂⟩ := groundCorr_close hS hW0 H hg hg'0 (kr A 1) (kr B 1) t
    (C := C) (by positivity) (show 0 < ε / 2 by positivity)
  obtain ⟨κ₃, hκ₃, χ, H₃⟩ := hS.exists_cluster_lowest hW0 H (g' := g') hg'0 (by linarith)
    (lt_min hw₁ hw₂)
  obtain ⟨L, D, J₀, hD, hA, hM, hb, hφ⟩ := exists_model_lift hΔ h1.1 hV hi h0
    (lt_min (lt_min hκ₂ hκ₃) hε₁) (Sum.elim (fun i =>
      (stdOrthonormalBasis ℂ (groundSpace (contHam h V)) i : Space m n Δ E)) fun _ : Unit => χ)
  obtain ⟨P₀, hC₀, hP0⟩ := H₃ (hM.weaken ((min_le_left _ _).trans (min_le_right _ _)))
    ((hφ (Sum.inr ())).imp fun φ hφ => hφ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hact : ∀ A' : IOp m, ‖A'‖ ≤ max ‖A‖ ‖B‖ →
      ActsAs (op (HQ D)) (lift J₀) (kr A' 1) (op (imp A')) C := fun A' hA' => by
    have h6 := imp_actsAs (J₀ := J₀) hW0 hb A'
    exact ⟨h6.eq, fun φ => (h6.le φ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA' (by positivity)) (by positivity))⟩
  have k1 := H₂ (hM.weaken ((min_le_left _ _).trans (min_le_left _ _)))
    (hC₀.mono (min_le_right _ _) le_rfl)
    (fun i => (hφ (Sum.inl i)).imp fun φ hφ =>
      hφ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hact A (le_max_left _ _)) (hact B (le_max_right _ _))
  have hC₁ : IsCluster (op D.Ham) P₀ (lowest (contHam h V) + D.eb) w₁ g' := by
    rw [op_ham]; exact (hC₀.mono (min_le_left _ _) le_rfl).unshift
  have k2 := (hlim L D hD (hA.mono (min_le_right _ _))).2 P₀ _ hC₁ hP0
  have k3 : corr D.Ham (imp A) (imp B) P₀ t = tr (P₀ * (evol (op (HQ D)) (-t) * op (imp A) *
      evol (op (HQ D)) t * op (imp B))) / tr P₀ := by
    have h6 : D.Ham = HQ D + ((D.eb : ℝ) : ℂ) • 1 := by rw [HQ, sub_add_cancel]
    conv_lhs => rw [h6]
    rw [corr_shift]; rfl
  rw [k3] at k2
  rw [dist_eq_norm]
  set z := tr (P₀ * (evol (op (HQ D)) (-t) * op (imp A) * evol (op (HQ D)) t * op (imp B))) /
    tr P₀
  calc _ = ‖(z - groundCorr (contHam h V) (kr A 1) (kr B 1) t) - (z - c)‖ := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := norm_sub_le_of_le k1 k2
    _ = ε := add_halves ε

/-- **The correlator of the continuous model is the limit over discrete baths.** -/
theorem HasContGap.isGroundLimit {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) (hh : HasPar (parity (Fin m)) h false) (h1 : h.PosSemidef) (hg : 0 < g)
    (H : HasContGap Γ Δ E h g) {A B : IOp m} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (t : ℝ) :
    IsGroundLimit Γ Δ E h g A B t (contCorr Γ Δ E h A B t) := by
  have hi := integrable_sectorial G
  obtain ⟨Λ, hΛ0, h2⟩ := exists_upper h1
  obtain ⟨_, _, H'⟩ := theorem_two_continuous (m := m) G hp h0 hΔ hE hΛ0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ :=
    H' |t| g (1 / 4) (abs_nonneg t) hg (by norm_num) (by norm_num) h hh h1 h2 H
  obtain ⟨c, hc1, -, -⟩ := hc A B hA hB t le_rfl
  have e := IsGroundLimit.eq_groundCorr hi hp h0 hΔ hE hh h1 (isAmp_sqrt hi hp) hg H hc1
  rw [contCorr, ← e]; exact hc1

/-! ## Theorem 2 -/

/-- **Theorem 2.** Let `Γ ≥ 0` be sectorial and zero outside the band `Δ ≤ |ω| ≤ E`, `Δ > 0`. There
    is a constant `K` such that for all `T ≥ 0`, `g > 0`, `δ < 1/2` and even impurity Hamiltonians
    `0 ≤ h ≤ Λ` for which the lowest point of the spectrum of the continuous Hamiltonian `H` is
    separated from the rest by at least `g` (`HasContGap`), with `X = (2 + T + 1/g)/δ`: the ground
    space of `H` is finite-dimensional and not zero, and one auxiliary model with the sizes of
    `theorem_two` gives the ground-state correlators
    `contCorr Γ Δ E h A B t = Tr (P₀ e^{iHt} A e^{-iHt} B) / Tr P₀` to error `δ`, for all `‖A‖, ‖B‖
    ≤ 1` and `|t| ≤ T`. -/
theorem theorem_two_ground {S : Finset ℝ} {s C r a : ℝ} (G : IsSectorial Γ S s C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∀ (h : IOp m) (hh : HasPar (parity (Fin m)) h false), h.PosSemidef →
        ((Λ : ℂ) • 1 - h).PosSemidef → HasContGap Γ Δ E h g →
        (FiniteDimensional ℂ (groundSpace (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ))) ∧
          groundSpace (contHam h (sqrtAmp (Δ := Δ) (E := E) Γ)) ≠ ⊥) ∧
        ∃ (n₀ M k : ℕ) (U : Matrix (Fin M) (Fin (Nch m n₀)) ℂ) (u : ℝ) (hu : 0 < u)
          (hU : ∀ c, ∑ a, ‖U a c‖ ≤ u) (q : List (ℂ × ℂ))
          (σ : Matrix (Kept m M k) (Kept m M k) ℂ),
          (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
          (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
          (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
          u ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
            ((2 + T + 1 / g) / δ) ^ K ∧
          σ.PosSemidef ∧ σ.trace = 1 ∧
          ∀ A B : IOp m, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → ∀ t : ℝ, |t| ≤ T →
            ‖contCorr Γ Δ E h A B t - auxGroundR Γ q E k U hu hU h hh (fill k σ) A B t‖ ≤ δ := by
  have hi := integrable_sectorial G
  obtain ⟨K, hK, H⟩ := theorem_two_continuous (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 h hh h1 h2 hgap =>
    ⟨hgap.ground_finite hi hp h0 hΔ hE hh h1 hg, ?_⟩⟩
  obtain ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8, hc⟩ :=
    H T g δ hT hg hδ hδ2 h hh h1 h2 hgap
  refine ⟨n₀, M, k, U, u, hu, hU, q, σ, s1, s2, s3, s4, s5, s6, s7, s8, fun A B hA hB t ht => ?_⟩
  obtain ⟨c, hc1, -, hc2⟩ := hc A B hA hB t ht
  rwa [IsGroundLimit.eq_groundCorr hi hp h0 hΔ hE hh h1 (isAmp_sqrt hi hp) hg hgap hc1] at hc2

universe u

/-- **The bit complexity of Theorem 2.** Let `Γ ≥ 0` be sectorial and zero outside the band
    `Δ ≤ |ω| ≤ E`, `Δ > 0`, and `Λ ≥ 0`. There is `K` such that for all `T ≥ 0`, `g > 0` and `δ <
    1/2`, with `X = (2 + T + 1/g)/δ`, there are `n₀, k ≤ K log X` and a rule `q` with at most `K
    log² X` nodes, whose weights and values of `Γ` are at most `X^K`, for which one program with at
    most `X^K` steps, rounded to at most `X^K (1 + K log X)` bits after the point, computes for all
    instances `ClusterFam Λ T` for which the spectrum of the continuous Hamiltonian has a gap `g`
    the ground-state correlator `contCorr` up to `2δ`, and up to `3δ` with rounding. The inputs are
    the times, `E`, `π`, the entries of `h`, `A`, `B`, and for each node its position, its weight
    and the entries of `Γ`. -/
theorem theorem_two_ground_bits {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        GoodNodes S σ (((2 + T + 1 / g) / δ) ^ K) q ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        (∀ p ∈ q, ‖p.2‖ ≤ ((2 + T + 1 / g) / δ) ^ K ∧
          ∀ α α', ‖Γ p.1 α α'‖ ≤ ((2 + T + 1 / g) / δ) ^ K) ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasContGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n b : ℕ), BitComputes (groundIn Γ q E h A B t) {z} n b δ ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            (b : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K * (1 + K * Real.log ((2 + T + 1 / g) / δ)) ∧
            (∀ x ∈ groundIn Γ q E h A B t, ∀ ω, ‖x ω‖ ≤ 2 ^ b) ∧
            ∀ ω, ‖contCorr Γ Δ E (h ω) (A ω) (B ω) (t ω) - z ω‖ ≤ 2 * δ := by
  have hi := integrable_sectorial G
  obtain ⟨K, hK, H⟩ := theorem_two_continuous_bits.{u} (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6, c7, c8⟩ := H T g δ hT hg hδ hδ2
  refine ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6, c7, fun Ω h A B t hF hgap => ?_⟩
  obtain ⟨z, n, b, d1, d2, d3, d4, hcorr⟩ := c8 Ω h A B t hF hgap
  refine ⟨z, n, b, d1, d2, d3, d4, fun ω => ?_⟩
  obtain ⟨c, hc1, -, hc2⟩ := hcorr ω
  rwa [IsGroundLimit.eq_groundCorr hi hp h0 hΔ hE (hF.even ω) (hF.pos ω) (isAmp_sqrt hi hp) hg
    (hgap ω) hc1] at hc2

/-- **The cost of Theorem 2**: the operation count alone. One program for all instances with a gap
    `g` of the spectrum of the continuous Hamiltonian computes the ground-state correlators
    `contCorr` up to `2δ` in at most `X^K` operations, `X = (2 + T + 1/g)/δ`. -/
theorem theorem_two_ground_cost {S : Finset ℝ} {σ Cs r a : ℝ} (G : IsSectorial Γ S σ Cs r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ)
    (hE : Δ ≤ E) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T g δ : ℝ, 0 ≤ T → 0 < g → 0 < δ → δ < 1 / 2 →
      ∃ (n₀ M k : ℕ) (q : List (ℂ × ℂ)),
        (n₀ : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧ M ≤ Nch m n₀ ∧
        (k : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ∧
        (q.length : ℝ) ≤ K * Real.log ((2 + T + 1 / g) / δ) ^ 2 ∧
        (Fintype.card (Sec (· = 0) (Occ m M) (Lex (Fin q.length × Fin m)) k) : ℝ) ≤
          ((2 + T + 1 / g) / δ) ^ K ∧
        ∀ (Ω : Type u) (h A B : Ω → IOp m) (t : Ω → ℝ), ClusterFam Λ T h A B t →
          (∀ ω, HasContGap Γ Δ E (h ω) g) →
          ∃ (z : Ω → ℂ) (n : ℕ), Computes (groundIn Γ q E h A B t) {z} n ∧
            (n : ℝ) ≤ ((2 + T + 1 / g) / δ) ^ K ∧
            ∀ ω, ‖contCorr Γ Δ E (h ω) (A ω) (B ω) (t ω) - z ω‖ ≤ 2 * δ := by
  have hi := integrable_sectorial G
  obtain ⟨K, hK, H⟩ := theorem_two_continuous_cost.{u} (m := m) G hp h0 hΔ hE hΛ
  refine ⟨K, hK, fun T g δ hT hg hδ hδ2 => ?_⟩
  obtain ⟨n₀, M, k, q, c1, c2, c3, c4, c5, c6⟩ := H T g δ hT hg hδ hδ2
  refine ⟨n₀, M, k, q, c1, c2, c3, c4, c5, fun Ω h A B t hF hgap => ?_⟩
  obtain ⟨z, n, d1, d2, hcorr⟩ := c6 Ω h A B t hF hgap
  refine ⟨z, n, d1, d2, fun ω => ?_⟩
  obtain ⟨c, hc1, -, hc2⟩ := hcorr ω
  rwa [IsGroundLimit.eq_groundCorr hi hp h0 hΔ hE (hF.even ω) (hF.pos ω) (isAmp_sqrt hi hp) hg
    (hgap ω) hc1] at hc2

end ImpurityComplexity.ContGap
