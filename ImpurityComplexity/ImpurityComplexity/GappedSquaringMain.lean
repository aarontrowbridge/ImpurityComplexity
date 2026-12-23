import ImpurityComplexity.GappedSquaringCost

/-!
# One program for the ground-state correlator of gapped discrete baths

`gapped_sq_bcost`: the parts of `GappedSquaringCost`, assembled. For every family of models with
`0 ≤ H_imp ≤ Λ`, levels `Δ ≤ |ε_p| ≤ W` of any signs and couplings `≤ v`, for all impurity
operators of norm at most `1` and all times `|t| ≤ T`, one program with `gapSteps` operations
computes the ground-state correlator up to `δ/2`. Its values are at most `gapVal` and its divisors
at least `min(g,1)/d`. The numbers of squarings enter through four explicit conditions.
-/

namespace ImpurityComplexity.Quench

set_option linter.unusedSectionVars false

open Matrix NormedSpace Arith DiscreteModel GappedHam Power Exchange ContinuousLinearMap
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {m L : ℕ}

/-- A bound for all values of the program: `I` numbers of the data of modulus at most `c₀`, impurity
    dimension `F`, dimension `d`, truncated Hamiltonian `≤ h`, gap `g`, times `≤ T`. -/
noncomputable def gapVal (I F d : ℕ) (c₀ h g T : ℝ) : ℝ :=
  4 * (I + 1) * c₀ + F * F + 4 * (d : ℝ) ^ 2 * (h + g + 4) + T + 1 / min g 1

/-- Operations of the program: `k` squarings for the lowest energy, `N` steps of the sign
    iteration, `s` squarings and the Taylor order `R'` for the evolution. -/
def gapSteps (I F d k N s R' : ℕ) : ℕ :=
  hamCost I d + (d * d * (3 * (F * F) + 1) + (d * d * (3 * (F * F) + 1) + (lowCost d k N +
    (evCost d s R' + (d * d * 1 + (d * d * (2 * d + 1) + (d * d * (2 * d + 1) +
      (d * d * (2 * d + 1) + (d * d * (2 * d + 1) + ((d * (0 + 1) + 1) +
        ((d * (0 + 1) + 1) + 1)))))))))))

/-- The trace of the program in terms of approximate evolution `V` and low-energy state. -/
lemma corr_trace_close {ι : Type*} [Fintype ι] [DecidableEq ι] {H XA XB V X σ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {t e η : ℝ} (hA : ‖XA‖ ≤ 1) (hB : ‖XB‖ ≤ 1) (hV2 : ‖V‖ ≤ 2)
    (hV : ‖V - exp ((-(Complex.I * (t : ℂ))) • H)‖ ≤ e)
    (h1 : ∀ Y, ‖(sgnState X * Y).trace‖ ≤ ‖Y‖)
    (h2 : ∀ Y, ‖((sgnState X - σ) * Y).trace‖ ≤ η * ‖Y‖) (hη : 0 ≤ η) :
    ‖((1 + X) * (Vᴴ * XA * V * XB)).trace / (1 + X).trace - (XA * (exp ((-(Complex.I * (t : ℂ)))
      • H) * (XB * σ) * exp ((Complex.I * (t : ℂ)) • H))).trace‖ ≤ 3 * e + η := by
  set U := exp ((-(Complex.I * (t : ℂ))) • H) with hU
  set U' := exp ((Complex.I * (t : ℂ)) • H) with hU'
  have he : 0 ≤ e := (norm_nonneg _).trans hV
  have eU : Uᴴ = U' := by
    rw [hU, hU', ← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq]
    congr 2; simp
  have nU' : ‖U'‖ ≤ 1 := norm_unitary hH t
  have nU : ‖U‖ ≤ 1 := by rw [← l2_opNorm_conjTranspose, eU]; exact nU'
  have hV' : ‖Vᴴ - U'‖ ≤ e := by
    rw [← eU, ← conjTranspose_sub, l2_opNorm_conjTranspose]; exact hV
  have m4 : ∀ {P Q S T : Matrix ι ι ℂ} {p q r w : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r → ‖P‖ ≤ p → ‖Q‖ ≤ q →
      ‖S‖ ≤ r → ‖T‖ ≤ w → ‖P * Q * S * T‖ ≤ p * q * r * w := by
    intro P Q S T p q r w hp hq hr n1 n2 n3 n4
    have a1 := (norm_mul_le P Q).trans (mul_le_mul n1 n2 (norm_nonneg _) hp)
    have a2 := (norm_mul_le (P * Q) S).trans (mul_le_mul a1 n3 (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul a2 n4 (norm_nonneg _) (by positivity))
  set Y := Vᴴ * XA * V * XB with hY
  set Y' := U' * XA * U * XB with hY'
  have hYY : ‖Y - Y'‖ ≤ 3 * e := by
    have e1 : Y - Y' = (Vᴴ - U') * XA * V * XB + U' * XA * (V - U) * XB := by
      rw [hY, hY']; noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (m4 he zero_le_one zero_le_two hV' hA hV2 hB)
      (m4 zero_le_one zero_le_one he nU' hA hV hB)).trans (le_of_eq (by ring)))
  have hY1 : ‖Y'‖ ≤ 1 :=
    (m4 zero_le_one zero_le_one zero_le_one nU' hA nU hB).trans (le_of_eq (by norm_num))
  have e2 : ((1 + X) * Y).trace / (1 + X).trace = (sgnState X * Y).trace := by
    rw [sgnState, Matrix.smul_mul, trace_smul, smul_eq_mul, div_eq_inv_mul]
  have e3 : (XA * (U * (XB * σ) * U')).trace = (σ * Y').trace := by rw [trace_cyc]
  have e4 : (sgnState X * Y).trace - (σ * Y').trace =
      (sgnState X * (Y - Y')).trace + ((sgnState X - σ) * Y').trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub]; ring
  rw [e2, e3, e4]
  refine (norm_add_le _ _).trans (add_le_add ((h1 _).trans hYY) ((h2 _).trans ?_))
  exact mul_le_of_le_one_right hη hY1

variable {Ω : Type*}

set_option maxHeartbeats 1000000 in
/-- **Gapped discrete baths with squarings only.** One program for all models with `0 ≤ H_imp ≤ Λ`,
    all signs of the levels and all times `|t| ≤ T`. -/
theorem gapped_sq_bcost {Δ W Λ v g T δ ℓ : ℝ} (hΔ : 0 < Δ) (hΔW : Δ ≤ W) (hΛ : 0 ≤ Λ)
    (hv : 0 < v) (hg : 0 < g) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (hℓ : 4 ≤ ℓ) {K : ℕ}
    (hK : cutoffConst Δ W Λ v * (ℓ / Real.log ℓ) ≤ K)
    (hτ : (1 + v * T + v / g) * Real.exp (-ℓ) ≤ δ / 54) {h : ℝ} (hh : h = Λ + W * K + v)
    {k N s R' : ℕ} (hk : Fintype.card (Kept m L K) * Real.exp (-(2 ^ k * (g / (48 * (h + g))))) ≤
      g / (48 * (h + g)))
    (hN : 2 * Fintype.card (Kept m L K) * Real.exp (-(2 ^ N * (g / (64 * (h + g))) ^ 2)) ≤ δ / 8)
    (hs : T * h ≤ 2 ^ s) (hR' : 2 * 3 ^ (s + 1) ≤ δ / 24 * 2 ^ R')
    (D : Ω → DiscreteModel m L) (A B : Ω → IOp m) (t : Ω → ℝ) (hD : ∀ ω, (D ω).Bounds Δ W Λ v)
    (hA : ∀ ω, ‖A ω‖ ≤ 1) (hB : ∀ ω, ‖B ω‖ ≤ 1) (ht : ∀ ω, |t ω| ≤ T) :
    ∃ z : Ω → ℂ, BComputes (gapVal (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
        (Fintype.card (Kept m L K)) (Λ + v + W) h g T) (min g 1 / Fintype.card (Kept m L K))
        (gapInS D A B t) {z} (gapSteps (Fintype.card (Ix m L)) (Fintype.card (Finset (Fin m)))
          (Fintype.card (Kept m L K)) k N s R') ∧
      (∀ x ∈ gapInS D A B t, ∀ ω, ‖x ω‖ ≤ gapVal (Fintype.card (Ix m L))
        (Fintype.card (Finset (Fin m))) (Fintype.card (Kept m L K)) (Λ + v + W) h g T) ∧
      ∀ ω P₀ e₀, IsGround (op (D ω).Ham) P₀ e₀ g → P₀ ≠ 0 →
        ‖z ω - corr (D ω).Ham (imp (A ω)) (imp (B ω)) P₀ (t ω)‖ ≤ δ / 2 := by
  set d := Fintype.card (Kept m L K) with hd
  set F := Fintype.card (Finset (Fin m)) with hF
  set I := Fintype.card (Ix m L) with hI
  set c₀ := Λ + v + W with hc₀
  set R := gapVal I F d c₀ h g T with hR
  set μ := min g 1 / d with hμ
  have hW : 0 ≤ W := hΔ.le.trans hΔW
  have hK1 : 0 < K := by
    have hl : 0 < ℓ / Real.log ℓ := div_pos (by linarith) (Real.log_pos (by linarith))
    exact_mod_cast (mul_pos (cutoffConst_pos hΔ hΔW hv.le) hl).trans_le hK
  have : Nonempty (Kept m L K) := ⟨⟨(∅, ∅), by simpa using hK1⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hhg : 0 < h + g := by linarith
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  -- the inputs
  set S₀ := gapInS D A B t with hS₀
  have iH : mEnt (fun ω => (D ω).Himp) ⊆ S₀ := fun x hx => by simp [hS₀, gapInS, gapIn, hx]
  have iV : mEnt (fun ω => Matrix.of (D ω).V) ⊆ S₀ :=
    fun x hx => by simp [hS₀, gapInS, gapIn, hx]
  have iε : vEnt (fun ω p => ((D ω).ε p : ℂ)) ⊆ S₀ :=
    fun x hx => by simp [hS₀, gapInS, gapIn, hx]
  have iA : mEnt A ⊆ S₀ := fun x hx => by simp [hS₀, gapInS, gapIn, hx]
  have iB : mEnt B ⊆ S₀ := fun x hx => by simp [hS₀, gapInS, gapIn, hx]
  have it : (fun ω => (t ω : ℂ)) ∈ S₀ := by simp [hS₀, gapInS, gapIn]
  have iσ : vEnt (fun ω p => sgnBit (D ω) p) ⊆ S₀ := fun x hx => by simp [hS₀, gapInS, hx]
  -- the bounds on the values
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hmg0 : 0 < min g 1 := lt_min hg one_pos
  have p1 : 0 ≤ 4 * ((I : ℝ) + 1) * c₀ := by positivity
  have p2 : (0 : ℝ) ≤ F * F := by positivity
  have p3 : 0 ≤ 4 * (d : ℝ) ^ 2 * (h + g + 4) := by positivity
  have p4 : 0 < 1 / min g 1 := by positivity
  have hRe : R = 4 * (I + 1) * c₀ + F * F + 4 * (d : ℝ) ^ 2 * (h + g + 4) + T + 1 / min g 1 := rfl
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := le_self_pow₀ hd1 two_ne_zero
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := hd1.trans hdd
  have r0 : (d : ℝ) ^ 2 * (h + g + 4) * 4 ≤ R := by rw [hRe]; linarith
  have q1 : 0 ≤ (d : ℝ) ^ 2 * h := by positivity
  have q2 : 0 ≤ (d : ℝ) ^ 2 * g := by positivity
  have q3 : (d : ℝ) ^ 2 * (h + g + 4) = (d : ℝ) ^ 2 * h + (d : ℝ) ^ 2 * g + 4 * (d : ℝ) ^ 2 := by
    ring
  have r16 : 16 * (d : ℝ) ^ 2 ≤ R := by linarith
  have r16d : 16 * (d : ℝ) ≤ R := by linarith
  have h1R : 1 ≤ R := by linarith
  have q4 : 0 ≤ (I : ℝ) * c₀ := by positivity
  have q5 : 4 * ((I : ℝ) + 1) * c₀ = 4 * (I * c₀) + 4 * c₀ := by ring
  have hcR : c₀ ≤ R := by linarith
  have hIR : I * (4 * c₀) ≤ R := by
    have : (I : ℝ) * (4 * c₀) = 4 * (I * c₀) := by ring
    linarith
  have hFR : (F : ℝ) * F ≤ R := by rw [hRe]; linarith
  have hTR : T ≤ R := by rw [hRe]; linarith
  have hgR : 1 / min g 1 ≤ R := by rw [hRe]; linarith
  have hμd : μ * d = min g 1 := by rw [hμ]; field_simp
  have hμg : μ ≤ g := by
    have : μ ≤ min g 1 := by rw [← hμd]; exact le_mul_of_one_le_right (by positivity) hd1
    exact this.trans (min_le_left _ _)
  have hμ1 : μ * d ≤ 1 := by rw [hμd]; exact min_le_right _ _
  have hμ1' : μ ≤ 1 := by
    rw [hμ, div_le_one (by linarith)]; exact (min_le_right _ _).trans hd1
  have hdat : ∀ ω a, ‖dat (D ω) a‖ ≤ c₀ := fun ω a => norm_dat_le (hD ω) a
  have hin : ∀ x ∈ S₀, ∀ ω, ‖x ω‖ ≤ R := by
    rintro x ((((((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx) | ⟨p, rfl⟩) ω
    · exact (hdat ω (.inl p)).trans hcR
    · exact (hdat ω (.inr (.inl p))).trans hcR
    · exact (hdat ω (.inr (.inr (.inr p)))).trans hcR
    · exact (entry_le (hA ω) p.1 p.2).trans h1R
    · exact (entry_le (hB ω) p.1 p.2).trans h1R
    · rw [Set.mem_singleton_iff.mp hx, Complex.norm_real, Real.norm_eq_abs]
      exact (ht ω).trans hTR
    · refine le_trans ?_ h1R
      simp only [sgnBit]; split_ifs <;> simp
  -- the constants of the program
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show h + g < 2 * (h + g) by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show g / 4 < 5 * g / 16 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show 1 / (4 * (h + g)) < 1 / (2 * (h + g)) by
    gcongr; norm_num)
  have hρ0 : (0 : ℝ) < ρ := lt_trans (by positivity) hρ1
  have rc : 2 * (d : ℝ) ^ 2 * ((c : ℝ) + 2) ≤ R := by
    have := mul_le_mul_of_nonneg_left hc2.le (by positivity : 0 ≤ 2 * (d : ℝ) ^ 2)
    have e : 2 * (d : ℝ) ^ 2 * (2 * (h + g)) = 4 * ((d : ℝ) ^ 2 * h + (d : ℝ) ^ 2 * g) := by ring
    have e2 : 2 * (d : ℝ) ^ 2 * ((c : ℝ) + 2) = 2 * (d : ℝ) ^ 2 * c + 4 * (d : ℝ) ^ 2 := by ring
    linarith
  have rdh : (d : ℝ) * (h * (d * 1)) ≤ R := by
    have : (d : ℝ) * (h * (d * 1)) = (d : ℝ) ^ 2 * h := by ring
    linarith
  have hρR : (ρ : ℝ) ≤ R := by
    refine hρ2.le.trans (le_trans ?_ hgR)
    exact one_div_le_one_div_of_le hmg0 ((min_le_left _ _).trans (by linarith))
  -- the matrices
  set H : Ω → Matrix (Kept m L K) (Kept m L K) ℂ := fun ω => keep K (HQ (D ω)) with hHdef
  have hHh : ∀ ω, (H ω).IsHermitian := fun ω => (HQ_herm (hD ω)).submatrix _
  have hHn : ∀ ω, ‖H ω‖ ≤ h := fun ω => by rw [hh]; exact norm_keep_HQ_le (hD ω) K
  set XA : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => keep K (imp (A ω) : Matrix (Occ m L) (Occ m L) ℂ) with hXA
  set XB : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => keep K (imp (B ω) : Matrix (Occ m L) (Occ m L) ℂ) with hXB
  have nA : ∀ ω, ‖XA ω‖ ≤ 1 := fun ω => (norm_keep_le K _).trans ((norm_imp_le _).trans (hA ω))
  have nB : ∀ ω, ‖XB ω‖ ≤ 1 := fun ω => (norm_keep_le K _).trans ((norm_imp_le _).trans (hB ω))
  set V : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' s with hVdef
  have hVs : ∀ ω, (∀ j ≤ s, ‖sqExp (H ω) (-(Complex.I * (t ω : ℂ))) s R' j‖ ≤ 2) ∧
      ‖V ω - exp ((-(Complex.I * (t ω : ℂ))) • H ω)‖ ≤ δ / 24 := fun ω =>
    sqExp_close (hHh ω) ((mul_le_mul (ht ω) (hHn ω) (norm_nonneg _) hT).trans hs) (by positivity)
      (by linarith) hR'
  have nV : ∀ ω, ‖V ω‖ ≤ 2 := fun ω => (hVs ω).1 s le_rfl
  -- the threshold lies in the gap
  have hθ : ∀ ω l, IsLowest (op (H ω)) l → ∃ θ : ℝ,
      (H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ) = (θ : ℂ) ∧ l + g / 4 ≤ θ ∧
        θ ≤ l + 7 * g / 16 ∧ |θ| ≤ h + g / 2 := by
    intro ω l hl
    have hl1 := (abs_lowest_le hl).trans (hHn ω)
    obtain ⟨hl2, hl3⟩ := abs_le.mp hl1
    have hκ0 : 0 ≤ g / (48 * (h + g)) := by positivity
    have hκ1 : g / (48 * (h + g)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    obtain ⟨e, e1, e2, e3⟩ := energy_estimate (hHh ω) hl ((hHn ω).trans (by linarith : h ≤ (c : ℝ)))
      (by linarith) hκ0 hκ1 (r := 2 ^ k) (by
        refine le_trans (mul_le_mul_of_nonneg_left (pow_le_exp hκ1 (2 ^ k)) (Nat.cast_nonneg _)) ?_
        push_cast; exact hk)
    have e4 : 2 * (g / (48 * (h + g))) * ((c : ℝ) - l) ≤ g / 8 := by
      have : (c : ℝ) - l ≤ 3 * (h + g) := by linarith
      calc _ ≤ 2 * (g / (48 * (h + g))) * (3 * (h + g)) := by gcongr
        _ = g / 8 := by field_simp; ring
    refine ⟨e + q, by rw [e1]; push_cast; rfl, by linarith, by linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have low : ∀ ω, ∃ l, IsLowest (op (H ω)) l := fun ω => by
    obtain ⟨l, -, hl, -⟩ := exists_spectral_matrix (hHh ω) g; exact ⟨l, hl⟩
  have hstart : ∀ ω (θ : ℝ), (H ω * powState c (H ω) (2 ^ k)).trace + (q : ℂ) = (θ : ℂ) →
      sgnStart (H ω) c (2 ^ k) q ρ = (((ρ : ℝ)) : ℂ) • ((θ : ℂ) • 1 - H ω) := by
    intro ω θ hθ; rw [sgnStart, hθ]; norm_cast
  have hnorm : ∀ ω (θ : ℝ), |θ| ≤ h + g / 2 → (ρ : ℝ) * (|θ| + ‖H ω‖) ≤ 1 := by
    intro ω θ hθ
    calc (ρ : ℝ) * (|θ| + ‖H ω‖) ≤ 1 / (2 * (h + g)) * (2 * (h + g)) :=
          mul_le_mul hρ2.le (by linarith [hHn ω]) (by positivity) (by positivity)
      _ = 1 := by field_simp
  set X : Ω → Matrix (Kept m L K) (Kept m L K) ℂ :=
    fun ω => sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) N with hXdef
  have hXb : ∀ ω j, ‖sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) j‖ ≤ 1 ∧
      1 ≤ ‖(1 + sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) j).trace‖ ∧
      ∀ Y, ‖(sgnState (sgnMat (sgnStart (H ω) c (2 ^ k) q ρ) j) * Y).trace‖ ≤ ‖Y‖ := by
    intro ω j
    obtain ⟨l, hl⟩ := low ω
    obtain ⟨θ, e1, e2, -, e4⟩ := hθ ω l hl
    exact sign_bounds (hHh ω) hl hρ0 (by linarith) (hnorm ω θ e4) j (by rw [hstart ω θ e1])
  have nQ : ∀ ω, ‖1 + X ω‖ ≤ 2 := fun ω => (norm_add_le _ _).trans
    ((add_le_add norm_one_matrix_le (hXb ω N).1).trans (by norm_num))
  have nVA : ∀ ω, ‖(V ω)ᴴ * XA ω‖ ≤ 2 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul ((l2_opNorm_conjTranspose _).trans_le (nV ω)) (nA ω) (norm_nonneg _)
      zero_le_two).trans (by norm_num))
  have nVAV : ∀ ω, ‖(V ω)ᴴ * XA ω * V ω‖ ≤ 4 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (nVA ω) (nV ω) (norm_nonneg _) zero_le_two).trans (by norm_num))
  have nY : ∀ ω, ‖(V ω)ᴴ * XA ω * V ω * XB ω‖ ≤ 4 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (nVAV ω) (nB ω) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have nZ : ∀ ω, ‖(1 + X ω) * ((V ω)ᴴ * XA ω * V ω * XB ω)‖ ≤ 8 := fun ω => (norm_mul_le _ _).trans
    ((mul_le_mul (nQ ω) (nY ω) (norm_nonneg _) zero_le_two).trans (by norm_num))
  refine ⟨fun ω => ((1 + X ω) * ((V ω)ᴴ * XA ω * V ω * XB ω)).trace / (1 + X ω).trace, ?_, hin,
    fun ω P₀ e₀ hG h0 => ?_⟩
  · -- the program
    refine (bcost_keepHQ_sgn K iH iV iε iσ hdat (by linarith) hcR hIR).bind fun S₁ s1 g1 => ?_
    refine (bcost_keepImp K (iA.trans s1) hA h1R hFR).bind fun S₂ s2 g2 => ?_
    refine (bcost_keepImp K (iB.trans (s1.trans s2)) hB h1R hFR).bind fun S₃ s3 g3 => ?_
    refine (bcost_low (g1.trans (s2.trans s3)) c q ρ k N hg hh0 hHh hHn hc1.le (by linarith)
      (by linarith) hρ0.le hρR (fun ω => ?_) (fun ω j => (hXb ω j).1) rc hμ1 hμg).bind
        fun S₄ s4 g4 => ?_
    · obtain ⟨l, hl⟩ := low ω
      obtain ⟨θ, e1, -, -, e4⟩ := hθ ω l hl
      rw [e1, Complex.norm_real, Real.norm_eq_abs]; linarith
    refine (bcost_sqExp (g1.trans (s2.trans (s3.trans s4)))
      ((s1.trans (s2.trans (s3.trans s4))) it) ht hHn hs (fun ω => (hVs ω).1) h1R hTR
      (by linarith) rdh).bind fun S₅ s5 g5 => ?_
    refine (bcost_conjT g5 nV (by linarith)).bind fun S₆ s6 g6 => ?_
    refine (bcost_matmul g6 (g2.trans (s3.trans (s4.trans (s5.trans s6)))) (p := 2) (q := 1)
      (fun ω => (l2_opNorm_conjTranspose _).trans_le (nV ω)) nA (by linarith)).bind
        fun S₇ s7 g7 => ?_
    refine (bcost_matmul g7 (g5.trans (s6.trans s7)) nVA nV (by linarith)).bind fun S₈ s8 g8 => ?_
    refine (bcost_matmul g8 (g3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))) nVAV nB
      (by linarith)).bind fun S₉ s9 g9 => ?_
    have g4' : mEnt (fun ω => 1 + X ω) ⊆ S₉ :=
      g4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))
    refine (bcost_matmul g4' g9 nQ nY (by linarith)).bind fun S₁₀ s10 g10 => ?_
    refine (bcost_trace g10 nZ (by linarith)).bind fun S₁₁ s11 g11 => ?_
    refine (bcost_trace (g4'.trans (s10.trans s11)) nQ (by linarith)).bind fun S₁₂ s12 g12 => ?_
    refine .op (.div (s12 (sub_single.mp g11)) (sub_single.mp g12) fun ω =>
      hμ1'.trans (hXb ω N).2.1) fun ω => ?_
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) (hXb ω N).2.1).trans ?_
    have h3 : ‖((1 + X ω) * ((V ω)ᴴ * XA ω * V ω * XB ω)).trace‖ ≤ d * 8 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (8 : ℝ)) fun i _ =>
        entry_le (nZ ω) i i).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  · -- the error
    set τ := Real.exp (-ℓ) with hτdef
    have hτ0 : 0 < τ := Real.exp_pos _
    have hvg : 0 ≤ v / g := by positivity
    have hvT : 0 ≤ v * T := by positivity
    have hvτ : v * τ ≤ g / 108 := by
      have a1 : v / g * τ ≤ (1 + v * T + v / g) * τ :=
        mul_le_mul_of_nonneg_right (by linarith) hτ0.le
      have a2 : v * τ = g * (v / g * τ) := by field_simp
      have a3 := mul_le_mul_of_nonneg_left (show v / g * τ ≤ 1 / 108 by linarith) hg.le
      rw [a2]; linarith
    obtain ⟨l, Ph, hl, hP, hw, hcorr⟩ := trunc_data (hD ω) hG hg h0 hℓ hK (by linarith)
    obtain ⟨θ, e1, e2, e3, e4⟩ := hθ ω l hl
    set η : ℝ := 2 * d * Real.exp (-(2 ^ N * ((ρ : ℝ) * (g / 16)) ^ 2)) with hη
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η ≤ δ / 8 := by
      refine le_trans ?_ hN
      rw [hη]
      have a1 : g / (64 * (h + g)) ≤ (ρ : ℝ) * (g / 16) := by
        have : 1 / (4 * (h + g)) * (g / 16) ≤ (ρ : ℝ) * (g / 16) := by gcongr
        refine le_trans (le_of_eq ?_) this
        field_simp; norm_num
      gcongr
    have hc := corr_trace_close (X := X ω) (σ := Ph.trace⁻¹ • Ph) (hHh ω) (nA ω) (nB ω) (nV ω)
      (hVs ω).2 (hXb ω N).2.2 (fun Y => sign_state (w := 7 * (v * τ)) (hHh ω) hl hP hw hg hρ0
        (show 0 < g / 16 by positivity) (by linarith) (by linarith) (hnorm ω θ e4) N
        (by rw [hXdef]; simp only; rw [hstart ω θ e1]) Y) hη0
    have hc' := hcorr (A ω) (B ω) (hA ω) (hB ω) (t ω)
    have hc2 : 2 * τ * (2 + v * |t ω| + 2 * v / g) ≤ δ / 8 := by
      have a1 : v * |t ω| ≤ v * T := mul_le_mul_of_nonneg_left (ht ω) hv.le
      have a2 : 2 + v * |t ω| + 2 * v / g ≤ 2 * (1 + v * T + v / g) := by
        rw [mul_div_assoc]; linarith
      have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * τ)
      have e : 2 * τ * (2 * (1 + v * T + v / g)) = 4 * ((1 + v * T + v / g) * τ) := by ring
      linarith
    have key : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := fun a b c =>
      (norm_sub_le_norm_sub_add_norm_sub a c b).trans_eq (by rw [norm_sub_rev c b])
    refine (key _ _ _).trans ((add_le_add hc hc').trans ?_)
    linarith

end ImpurityComplexity.Quench
