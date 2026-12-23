import ImpurityComplexity.QuenchCutoff
import ImpurityComplexity.QuenchApprox

/-!
# The correlator after a quench into a continuous bath

`quenchCorr` is `Tr[(σ ⊗ |Ω⟩⟨Ω|) e^{iHt} A e^{-iH(t-t')} B e^{-iHt'}]` for a discrete bath, with `Ω`
the ground state of the bath. `IsQuench` defines it for a continuous bath as the limit of discrete
ones. `quench_aux_close`: auxiliary modes that reproduce the bath kernel reproduce the correlator.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix hiding ext
open ModeWords hiding sg
open NormedSpace Thermofield Exchange DiscreteModel Filter Topology MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ} {Δ E : ℝ}

/-- The correlator after a quench, for a discrete bath. -/
noncomputable def quenchCorr (D : DiscreteModel m L) (σ A B : IOp m) (t t' : ℝ) : ℂ :=
  ((σ ⊗ₖ vacB L) * exp ((Complex.I * t) • D.Ham) * imp A * exp ((-(Complex.I * (t - t'))) • D.Ham) *
    imp B * exp ((-(Complex.I * t')) • D.Ham)).trace

lemma exp_HQ (D : DiscreteModel m L) (z : ℂ) :
    exp (z • HQ D) = Complex.exp (-(z * D.eb)) • exp (z • D.Ham) := by
  have e : z • HQ D = (-(z * D.eb)) • (1 : Matrix (Occ m L) (Occ m L) ℂ) + z • D.Ham := by
    rw [HQ, smul_sub, smul_smul]; module
  have h1 : exp ((-(z * D.eb)) • (1 : Matrix (Occ m L) (Occ m L) ℂ)) =
      Complex.exp (-(z * D.eb)) • 1 := by
    rw [← diagonal_one, ← diagonal_smul, exp_diagonal, ← diagonal_smul]
    congr 1; funext x; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), h1, smul_mul_assoc,
    one_mul]

section two
variable {D : DiscreteModel m L} (hh : HasPar (parity (Fin m)) D.Himp false) {A B : IOp m}
  {o o' : Bool} (hA : HasPar (parity (Fin m)) A o) (hB : HasPar (parity (Fin m)) B o') {u t' : ℝ}
  (hu : 0 ≤ u) (ht : 0 ≤ t')

lemma quenchCorr_eq (σ : IOp m) : qcorr (fun p => |D.ε p|) (amp1 D) σ (twoSteps hh hA hB hu ht) =
    quenchCorr D σ A B (t' + u) t' := by
  rw [qcorr_two]
  simp only [exp_HQ, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have e1 : ∀ x : ℂ, Complex.exp (-(Complex.I * u * D.eb)) * (Complex.exp (-(Complex.I * t' * D.eb)) *
      (Complex.exp (-(-(Complex.I * t') * D.eb)) * (Complex.exp (-(-(Complex.I * u) * D.eb)) * x))) = x := by
    intro x
    simp only [← mul_assoc, ← Complex.exp_add]
    ring_nf; simp
  rw [e1, quenchCorr]
  have e2 : (Complex.I * ((t' + u : ℝ) : ℂ)) • D.Ham =
      (Complex.I * t') • D.Ham + (Complex.I * u) • D.Ham := by push_cast; module
  have e3 : (-(Complex.I * (((t' + u : ℝ) : ℂ) - t'))) • D.Ham = (-(Complex.I * u)) • D.Ham := by
    push_cast; congr 1; ring
  rw [e2, e3, Matrix.exp_add_of_commute _ _ (((Commute.refl D.Ham).smul_left _).smul_right _)]
  have cyc : ∀ a b c d e f g h : Matrix (Occ m L) (Occ m L) ℂ,
      (a * (b * (c * (d * e * f)) * g)).trace = (e * (f * g) * a * b * c * d).trace := by
    intro a b c d e f g _
    rw [show a * (b * (c * (d * e * f)) * g) = (a * b * c * d) * (e * (f * g)) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact cyc _ _ _ _ _ _ _ 1

end two

/-! ## States -/

section states
variable {a : Type*} [Fintype a] [DecidableEq a]

lemma vacB_psd (L : ℕ) : (vacB L).PosSemidef := by
  have : vacB L = diagonal fun S => if S = ∅ then (1 : ℂ) else 0 := by
    ext S T; by_cases h : S = T
    · subst h; by_cases h : S = ∅ <;> simp [vacB, h, eq_comm]
    · rw [diagonal_apply_ne _ h, vacB, Matrix.single_apply, ite_eq_right]
      rintro ⟨rfl, rfl⟩; exact h rfl
  rw [this, posSemidef_diagonal_iff]
  intro S; split_ifs <;> simp

lemma zeroK_psd (K : ℕ) : (zeroK K).PosSemidef := by
  have : zeroK K = diagonal fun k => if k.val = 0 then (1 : ℂ) else 0 := by
    ext k k'; by_cases h : k = k'
    · subst h; simp [zeroK]
    · rw [diagonal_apply_ne _ h, zeroK, ite_eq_right]
      rintro ⟨h1, h2⟩; exact h (Fin.ext (h1.trans h2.symm))
  rw [this, posSemidef_diagonal_iff]
  intro S; split_ifs <;> simp

lemma trace_zeroK {K : ℕ} (hK : 0 < K) : (zeroK K).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single ⟨0, hK⟩]
  · simp [zeroK]
  · intro k _ hk
    have : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [zeroK, this]
  · simp

lemma trOne_vac {σ : Matrix a a ℂ} (hσ : σ.PosSemidef) (h1 : σ.trace = 1) : TrOne (σ ⊗ₖ vacB L) :=
  trOne_density (hσ.kronecker (vacB_psd L)) (by rw [trace_kronecker, h1, trace_vacB, one_mul])
end states

/-! ## The limit -/

/-- `c` is the correlator after a quench into the bath with density `Γ`: the limit over discrete
    baths in the band. -/
def IsQuench (Γ : ℂ → Matrix (Fin m) (Fin m) ℂ) (Δ E : ℝ) (h σ A B : IOp m) (t t' : ℝ) (c : ℂ) :
    Prop := ∀ κ > 0, ∃ ε > 0, ∀ L (D : DiscreteModel m L), D.Himp = h → Approx D Γ Δ E ε →
      ‖quenchCorr D σ A B t t' - c‖ ≤ κ

variable {Γ : ℂ → Matrix (Fin m) (Fin m) ℂ}

/-- A number attached to discrete baths that is determined to any precision by closeness to `Γ` has a
    limit. -/
lemma exists_limit_approx (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E) (h : IOp m)
    (P : ∀ L, DiscreteModel m L → ℂ)
    (hP : ∀ κ > 0, ∃ z : ℂ, ∃ ε > 0, ∀ L D, D.Himp = h → Approx D Γ Δ E ε → ‖P L D - z‖ ≤ κ) :
    ∃ c : ℂ, ∀ κ > 0, ∃ ε > 0, ∀ L D, D.Himp = h → Approx D Γ Δ E ε → ‖P L D - c‖ ≤ κ := by
  choose! z ε hε hz using hP
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hcauchy : CauchySeq fun n : ℕ => z (1 / (n + 1)) := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n k N hn' hk'
      obtain ⟨L, D, hD1, hD⟩ := exists_approx hi hp h0 hΔ hE (lt_min (hε _ (hn n)) (hε _ (hn k))) h
      have a1 := hz _ (hn n) L D hD1 (hD.mono (min_le_left _ _))
      have a2 := hz _ (hn k) L D hD1 (hD.mono (min_le_right _ _))
      have b : ∀ j : ℕ, N ≤ j → (1 : ℝ) / (j + 1) ≤ 1 / (N + 1) := fun j hj => by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [dist_eq_norm]
      calc _ = ‖(P L D - z (1 / (k + 1))) - (P L D - z (1 / (n + 1)))‖ := by congr 1; ring
        _ ≤ 1 / (N + 1) + 1 / (N + 1) := norm_sub_le_of_le (a2.trans (b k hk')) (a1.trans (b n hn'))
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun κ hκ => ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) (κ / 2) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_one_div_lt (show (0 : ℝ) < κ / 2 by positivity)
  set n := max N N' with hndef
  refine ⟨ε (1 / (n + 1)), hε _ (hn n), fun L D hD1 hD => ?_⟩
  have a1 := hz _ (hn n) L D hD1 hD
  have a2 := hN n (le_max_left _ _)
  rw [dist_eq_norm] at a2
  have a3 : (1 : ℝ) / (n + 1) ≤ 1 / (N' + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (N' : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
    linarith
  calc _ = ‖(P L D - z (1 / (n + 1))) + (z (1 / (n + 1)) - c)‖ := by congr 1; ring
    _ ≤ 1 / (n + 1) + κ / 2 := norm_add_le_of_le a1 a2.le
    _ ≤ κ := by linarith

lemma IsQuench.unique (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (h0 : ∀ x : ℝ, ¬ Band Δ E x → Γ x = 0) (hΔ : 0 < Δ) (hE : Δ ≤ E) {h σ A B : IOp m} {t t' : ℝ}
    {c c' : ℂ} (hc : IsQuench Γ Δ E h σ A B t t' c) (hc' : IsQuench Γ Δ E h σ A B t t' c') :
    c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨ε, hε, h1⟩ := hc (κ / 2) (by positivity)
  obtain ⟨ε', hε', h2⟩ := hc' (κ / 2) (by positivity)
  obtain ⟨L, D, hD1, hD⟩ := exists_approx hi hp h0 hΔ hE (lt_min hε hε') h
  have a1 := h1 L D hD1 (hD.mono (min_le_left _ _))
  have a2 := h2 L D hD1 (hD.mono (min_le_right _ _))
  rw [dist_eq_norm]
  calc _ = ‖(quenchCorr D σ A B t t' - c') - (quenchCorr D σ A B t t' - c)‖ := by congr 1; ring
    _ ≤ κ / 2 + κ / 2 := norm_sub_le_of_le a2 a1
    _ = κ := by ring

end ImpurityComplexity.Quench
