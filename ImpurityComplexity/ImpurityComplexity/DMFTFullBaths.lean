import ImpurityComplexity.DMFTFullGreen

/-!
# Static baths as kernels of driven baths

The Green's function of one level is its hybridization function (`Sys.level_K`), so discrete baths
with matrix-valued weights `∑_p V_αp V̄_α'p` give kernels in `DB` (`DB.matrix_bath`), and so does a
continuous bath with a finite spectral measure in every channel (`DB.spec`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ}

/-! ### One level -/

/-- The Hamiltonian of a level. -/
def lvH (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (ω : ℂ)]

lemma heat_lvH (ω : ℝ) (z : ℂ) : heat (lvH ω) z = diagonal ![1, exp (-(z * ω))] := by
  have h : z • -lvH ω = diagonal ![0, -(z * ω)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvH, diagonal]
  rw [heat, h, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [NormedSpace.exp_zero]
  · simp [Complex.exp_eq_exp_ℂ]

lemma heis_low (ω : ℝ) (z : ℂ) : heis (lvH ω) z low = exp (-(I * z * ω)) • low := by
  rw [heis, heat_lvH, heat_lvH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [low, diagonal, Matrix.mul_apply]

lemma heis_lowH (ω : ℝ) (z : ℂ) : heis (lvH ω) z lowᴴ = exp (I * z * ω) • lowᴴ := by
  rw [heis, heat_lvH, heat_lvH, lowH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.mul_apply]

/-- The ordered trace of a pair of operators of one level. -/
lemma level_utr (C : Contour) (ω : ℝ) {τ τ' : ℝ} (hne : τ ≠ τ') (c c' : ℂ) :
    utr C (lvH ω) [⟨τ, c • low, false⟩, ⟨τ', c' • lowᴴ, false⟩] =
      c * c' * exp (-I * ω * (C.z τ - C.z τ')) * (if τ' ≤ τ then 1 else exp (-(C.β * ω))) := by
  have hb : heat (lvH ω) (C.β : ℂ) = diagonal ![1, exp (-(C.β * ω))] := heat_lvH ω _
  have e : exp (-(I * C.z τ * ω)) * exp (I * C.z τ' * ω) =
      exp (-I * ω * (C.z τ - C.z τ')) := by
    rw [← Complex.exp_add]; congr 1; ring
  have t1 : (diagonal ![(1 : ℂ), exp (-(C.β * ω))] * (low * lowᴴ)).trace = 1 := by
    rw [low_mul_lowH, diagonal_mul_diagonal, trace_diagonal]
    simp [Fin.sum_univ_two]
  have t2 : (diagonal ![(1 : ℂ), exp (-(C.β * ω))] * (lowᴴ * low)).trace = exp (-(C.β * ω)) := by
    rw [lowH_mul_low, diagonal_mul_diagonal, trace_diagonal]
    simp [Fin.sum_univ_two]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [utr, tsort_eq (s := [⟨τ', c' • lowᴴ, false⟩, ⟨τ, c • low, false⟩]) (List.Perm.swap _ _ _)
      (by simpa [SSorted] using h)]
    simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      heis_smul, heis_low, heis_lowH, hb, Matrix.smul_mul, Matrix.mul_smul, trace_smul, t2,
      smul_eq_mul]
    rw [ite_eq_right (not_le.mpr h), ← e]
    ring
  · rw [utr, tsort_eq (s := [⟨τ, c • low, false⟩, ⟨τ', c' • lowᴴ, false⟩]) (List.Perm.refl _)
      (by simpa [SSorted] using h)]
    simp only [prodH, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      heis_smul, heis_low, heis_lowH, hb, Matrix.smul_mul, Matrix.mul_smul, trace_smul, t1,
      smul_eq_mul]
    rw [ite_eq_left h.le, ← e]
    ring

/-- **The Green's function of a level** with amplitudes `v_α` is its hybridization function
    `v_α v̄_α' e^{-iω(z - z')} (θ(z, z') - n(ω))`. -/
lemma Sys.level_K (k : Kicks Cl) (ω : ℝ) (v : Fin m → ℂ) (hv : ∀ α, ‖v α‖ ≤ 1) :
    (Sys.level k ω v hv).K =ᵐ[nu2 Cl m] fun y => -(Cl.dz y.1.1 * Cl.dz y.2.1) *
      (v y.1.2 * conj (v y.2.2) * Hyb.level Cl (y.1.1, y.2.1) ω) := by
  set A := Sys.level k ω v hv
  filter_upwards [ae_avoid A] with y hy
  obtain ⟨h1, h2, hne⟩ := hy
  have hZ : (A.Z : ℂ) = 1 + exp (-(Cl.β * ω)) := by
    have h := A.trace_heat
    rw [← h]
    change (heat (lvH ω) (Cl.β : ℂ)).trace = _
    rw [heat_lvH, trace_diagonal]
    simp [Fin.sum_univ_two]
  have hc := Sys.cor_A A hne h1 h2 (A.a y.1.2) (A.a y.2.2)ᴴ
  rw [Sys.utr_triv A (fun _ => rfl) (dis_two A h1 h2 hne _ _ _ _)] at hc
  have hu : utr Cl.toContour A.H [⟨y.1.1, A.a y.1.2, false⟩, ⟨y.2.1, (A.a y.2.2)ᴴ, false⟩] =
      v y.1.2 * conj (v y.2.2) * exp (-I * ω * (Cl.z y.1.1 - Cl.z y.2.1)) *
        (if y.2.1 ≤ y.1.1 then 1 else exp (-(Cl.β * ω))) := by
    have e : (A.a y.2.2)ᴴ = (conj (v y.2.2)) • lowᴴ := by
      change (v y.2.2 • low)ᴴ = _
      rw [conjTranspose_smul]; rfl
    rw [e]
    exact level_utr Cl.toContour ω hne _ _
  rw [hu] at hc
  have hE : exp ((Cl.β * ω : ℝ) : ℂ) * exp (-((Cl.β * ω : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hE' : exp (-((Cl.β : ℂ) * ω)) = exp (-((Cl.β * ω : ℝ) : ℂ)) := by push_cast; rfl
  have hn : (fermiOcc Cl.β ω : ℂ) = (1 + exp ((Cl.β * ω : ℝ) : ℂ))⁻¹ := by
    rw [fermiOcc]; push_cast; rfl
  have hp1 : (1 : ℂ) + exp (-((Cl.β * ω : ℝ) : ℂ)) ≠ 0 := by
    rw [← hE', ← hZ]; exact_mod_cast A.Z_pos.ne'
  have hp2 : (1 : ℂ) + exp ((Cl.β * ω : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + Real.exp (Cl.β * ω) := by positivity
    exact_mod_cast this.ne'
  rw [Sys.K]
  congr 1
  change A.cor [⟨y.1.1, A.a y.1.2, true⟩, ⟨y.2.1, (A.a y.2.2)ᴴ, true⟩] / _ = _
  rw [hc, hZ, hE', Hyb.level, hn]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, not_le.mpr h, ite_true, ite_false]
    have : exp (-((Cl.β * ω : ℝ) : ℂ)) / (1 + exp (-((Cl.β * ω : ℝ) : ℂ))) =
        (1 + exp ((Cl.β * ω : ℝ) : ℂ))⁻¹ := by
      rw [div_eq_iff hp1, inv_mul_eq_div, eq_div_iff hp2]
      linear_combination hE
    rw [← this]
    ring
  · simp only [not_lt.mpr h.le, h.le, ite_true, ite_false]
    have : 1 / (1 + exp (-((Cl.β * ω : ℝ) : ℂ))) = 1 - (1 + exp ((Cl.β * ω : ℝ) : ℂ))⁻¹ := by
      rw [div_eq_iff hp1]
      field_simp
      linear_combination -hE
    rw [← this]
    ring

/-! ### Discrete and continuous baths -/

section
variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β}

/-- `K` agrees almost everywhere with a kernel of the cone, for all kicks. -/
def StatK (Cl : Closed) (K : Lab m → ℂ) : Prop :=
  ∀ k : Kicks Cl, ∃ K', Cone k m K' ∧ K' =ᵐ[nu2 Cl m] K

lemma StatK.zero : StatK Cl (0 : Lab m → ℂ) := fun _ => ⟨0, Cone.zero, Filter.EventuallyEq.rfl⟩

lemma StatK.add {K K' : Lab m → ℂ} (h : StatK Cl K) (h' : StatK Cl K') :
    StatK Cl (K + K') := fun k => by
  obtain ⟨A, a1, a2⟩ := h k
  obtain ⟨B, b1, b2⟩ := h' k
  exact ⟨A + B, a1.sum b1, a2.add b2⟩

lemma StatK.smul {K : Lab m → ℂ} (h : StatK Cl K) {r : ℝ} (hr : 0 ≤ r) :
    StatK Cl (r • K) := fun k => by
  obtain ⟨A, a1, a2⟩ := h k
  exact ⟨r • A, a1.smul hr, a2.const_smul r⟩

lemma StatK.sum {ι : Type*} (s : Finset ι) {K : ι → Lab m → ℂ} (h : ∀ i, StatK Cl (K i)) :
    StatK Cl (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using StatK.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- The kernel of a level with amplitudes `v_α` of any size. -/
def lvK (Cl : Closed) (ω : ℝ) (v : Fin m → ℂ) (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) *
    (v y.1.2 * conj (v y.2.2) * Hyb.level Cl (y.1.1, y.2.1) ω)

lemma StatK.level (ω : ℝ) (v : Fin m → ℂ) : StatK Cl (lvK Cl ω v) := by
  set c : ℝ := 1 + ∑ α, ‖v α‖
  have hc : 0 < c := by
    have : 0 ≤ ∑ α, ‖v α‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hv : ∀ α, ‖((c⁻¹ : ℝ) : ℂ) * v α‖ ≤ 1 := fun α => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc,
      mul_one]
    have := Finset.single_le_sum (f := fun α => ‖v α‖) (fun α _ => norm_nonneg _)
      (Finset.mem_univ α)
    linarith
  have h1 : StatK Cl (lvK Cl ω fun α => ((c⁻¹ : ℝ) : ℂ) * v α) := fun k =>
    ⟨_, Cone.single (Sys.level k ω _ hv), Sys.level_K k ω _ hv⟩
  have h2 := h1.smul (r := c ^ 2) (sq_nonneg c)
  have e : (c ^ 2) • lvK Cl ω (fun α => ((c⁻¹ : ℝ) : ℂ) * v α) = lvK Cl ω v := by
    funext y
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [Pi.smul_apply, Complex.real_smul, lvK, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  rwa [e] at h2

lemma StatK.db {K : Lab m → ℂ} (h : StatK (kel hT hβ) K) : DB hT hβ K := by
  intro δs hδs e he
  refine Eventually.of_forall fun J => ?_
  obtain ⟨K', hc, ha⟩ := h (Drive.kJ hT hβ hδs J)
  refine ⟨K', hc, ?_⟩
  have : knr (nu2 (kel hT hβ) m) (K' - K) = 0 := by
    rw [knr, integral_eq_zero_of_ae]
    filter_upwards [ha] with y hy
    simp [hy]
  rw [this]; exact he.le

lemma StatK.lim {K : Lab m → ℂ} (h : StatK Cl K) (k : Kicks Cl) : BathLim k K := by
  intro e he
  obtain ⟨K', hc, ha⟩ := h k
  refine ⟨K', hc, ?_⟩
  have : knr (nu2 Cl m) (K' - K) = 0 := by
    rw [knr, integral_eq_zero_of_ae]
    filter_upwards [ha] with y hy
    simp [hy]
  rw [this]; exact he.le

/-- The kernel of a discrete bath with levels `ω_p` and amplitudes `V_αp`, on any contour. -/
lemma StatK.matrix {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    StatK Cl (fun y : Lab m => -(Cl.dz y.1.1 * Cl.dz y.2.1) *
      ∑ p, V y.1.2 p * conj (V y.2.2 p) * Hyb.level Cl (y.1.1, y.2.1) (ω p)) := by
  have h := StatK.sum (Cl := Cl) Finset.univ fun p => StatK.level (ω p) fun α => V α p
  have e : ∑ p, lvK Cl (ω p) (fun α => V α p) = fun y : Lab m =>
      -(Cl.dz y.1.1 * Cl.dz y.2.1) *
        ∑ p, V y.1.2 p * conj (V y.2.2 p) * Hyb.level Cl (y.1.1, y.2.1) (ω p) := by
    funext y
    rw [Finset.sum_apply, Finset.mul_sum]
    rfl
  rwa [e] at h

/-- **Contour stability with several channels on any closed contour**, with any number of folds: the
    impurity `S₀` has a constant Hamiltonian, the exact kernel `K` is that of a discrete bath with
    levels `ω_p` and amplitudes `V_αp`, and `X` are admissible insertions. By
    `stability_labels` the same holds for `L¹` limits of such kernels. -/
theorem stability_channels {S₀ : Sys (Kicks.none Cl) m} (hs : S₀.Nil) {r : ℕ} (ω : Fin r → ℝ)
    (V : Fin m → Fin r → ℂ) {K K' : Lab m → ℂ}
    (hKd : K = fun y : Lab m => -(Cl.dz y.1.1 * Cl.dz y.2.1) *
      ∑ p, V y.1.2 p * conj (V y.2.2 p) * Hyb.level Cl (y.1.1, y.2.1) (ω p))
    (hK' : Integrable K' (nu2 Cl m)) (hε : knr (nu2 Cl m) (K' - K) ≤ 1 / 4)
    {X : List (Ins S₀.N)} (hX : Adx S₀ X) :
    S₀.Phi K' [] ≠ 0 ∧ ‖S₀.Phi K X / S₀.Phi K []‖ ≤ 1 ∧
      ‖S₀.Phi K' X / S₀.Phi K' [] - S₀.Phi K X / S₀.Phi K []‖ ≤
        4 * knr (nu2 Cl m) (K' - K) := by
  have h : StatK Cl K := by rw [hKd]; exact StatK.matrix ω V
  obtain ⟨A, a1, a2⟩ := h (Kicks.none Cl)
  exact stability_labels hs (a1.integrable.congr a2) hK' (h.lim _) hε hX

/-- **Discrete baths with several channels.** The kernel
    `∑_p V_αp V̄_α'p e^{-iω_p(z - z')} (θ(z, z') - n(ω_p))` of a discrete bath with levels `ω_p` and
    amplitudes `V_αp` is a kernel of a driven bath. -/
theorem DB.matrix_bath {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    DB hT hβ (fun y : Lab m => -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) *
      ∑ p, V y.1.2 p * conj (V y.2.2 p) * Hyb.level (kel hT hβ) (y.1.1, y.2.1) (ω p)) := by
  have h := StatK.sum (Cl := kel hT hβ) Finset.univ fun p => StatK.level (ω p) fun α => V α p
  have e : ∑ p, lvK (kel hT hβ) (ω p) (fun α => V α p) = fun y : Lab m =>
      -((kel hT hβ).dz y.1.1 * (kel hT hβ).dz y.2.1) *
        ∑ p, V y.1.2 p * conj (V y.2.2 p) * Hyb.level (kel hT hβ) (y.1.1, y.2.1) (ω p) := by
    funext y
    rw [Finset.sum_apply, Finset.mul_sum]
    rfl
  rw [e] at h
  exact h.db

/-- Equal discrete baths in all channels. -/
lemma StatK.labK_level (ω : ℝ) : StatK (kel hT hβ) (labK (m := m) (ker (kel hT hβ)
    fun q => Hyb.level (kel hT hβ) q ω)) := by
  have h := StatK.sum (Cl := kel hT hβ) Finset.univ fun β' : Fin m =>
    StatK.level ω fun α => if α = β' then (1 : ℂ) else 0
  have e : ∑ β' : Fin m, lvK (kel hT hβ) ω (fun α => if α = β' then (1 : ℂ) else 0) =
      labK (ker (kel hT hβ) fun q => Hyb.level (kel hT hβ) q ω) := by
    funext y
    rw [Finset.sum_apply]
    simp only [lvK, labK, ker]
    by_cases hy : y.1.2 = y.2.2
    · rw [ite_eq_left hy, Finset.sum_eq_single y.1.2]
      · simp [hy]
      · intro b _ hb; simp [hb.symm]
      · simp
    · rw [ite_eq_right hy, Finset.sum_eq_zero]
      intro b _
      by_cases h1 : y.1.2 = b
      · have h2 : ¬ y.2.2 = b := fun h2 => hy (h1.trans h2.symm)
        simp [h2]
      · simp [h1]
  rwa [e] at h

lemma labK_congr {κ κ' : ℝ × ℝ → ℂ} (h : κ =ᵐ[cm2 Cl] κ') :
    labK (m := m) κ =ᵐ[nu2 Cl m] labK κ' := by
  have h1 := (measurePreserving_fst_sepL (Cl := Cl) (m := m)).ae h
  filter_upwards [h1] with y hy
  simp only [labK]
  split_ifs
  · exact hy
  · rfl

/-- The hybridization function of a discrete bath, in every channel. -/
lemma DB.bath {W : ℝ} {Δ : L1C (kel hT hβ)} (h : Δ ∈ bathL1 (kel hT hβ) W) :
    DB hT hβ (labK (m := m) (ker (kel hT hβ) Δ)) := by
  obtain ⟨f, rfl, k, ω, Γ, hΓ, -, hf⟩ := h
  have h1 := StatK.sum (Cl := kel hT hβ) (m := m) Finset.univ fun p : Fin k =>
    (StatK.labK_level (ω p)).smul (hΓ p)
  refine h1.db.congr ?_
  have e : ∑ p, Γ p • labK (m := m) (ker (kel hT hβ) fun q => Hyb.level (kel hT hβ) q (ω p)) =
      labK (ker (kel hT hβ) fun q => ∑ p, (Γ p : ℂ) * Hyb.level (kel hT hβ) q (ω p)) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, labK, ker, Complex.real_smul]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp
  rw [e]
  refine labK_congr ?_
  filter_upwards [ker_inc (kel hT hβ) f, ae_mem_Icc (kel hT hβ)] with q hq hm
  rw [hq, kerOf]
  split_ifs
  rw [ker]
  congr 1
  have h2 := congrFun (congrFun hf ⟨q.1, hm.1⟩) ⟨q.2, hm.2⟩
  refine Eq.trans ?_ h2.symm
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Hyb.level, ← mul_assoc]
  rfl

/-- **The set of hybridization functions that give kernels of driven baths** is closed in
    `L¹(C × C)`. -/
theorem DB.closure {B : Set (L1C (kel hT hβ))}
    (hB : ∀ Δ ∈ B, DB hT hβ (labK (m := m) (ker (kel hT hβ) Δ))) :
    ∀ Δ ∈ _root_.closure B, DB hT hβ (labK (m := m) (ker (kel hT hβ) Δ)) := by
  intro Δ hΔ
  refine DB.limit (integrable_labK (integrable_kerL _ Δ)) fun e he => ?_
  obtain ⟨Δ', h1, h2⟩ := Metric.mem_closure_iff.mp hΔ (e / (m + 1)) (by positivity)
  refine ⟨labK (ker (kel hT hβ) Δ'), integrable_labK (integrable_kerL _ Δ'), hB Δ' h1, ?_⟩
  have e1 : labK (m := m) (ker (kel hT hβ) Δ') - labK (ker (kel hT hβ) Δ) =
      labK (ker (kel hT hβ) Δ' - ker (kel hT hβ) Δ) := by
    funext y; simp only [labK, Pi.sub_apply]; split_ifs <;> simp
  rw [e1, knr_labK ((integrable_kerL _ Δ').sub (integrable_kerL _ Δ)), knorm_ker_sub,
    norm_sub_rev, ← dist_eq_norm]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) * dist Δ Δ' ≤ m * (e / (m + 1)) := mul_le_mul_of_nonneg_left h2.le hm
    _ ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

/-- **Continuous baths** with a finite spectral measure `γ`, the same in all channels. -/
theorem DB.spec (γ : Measure ℝ) [IsFiniteMeasure γ] :
    DB hT hβ (labK (m := m) (ker (kel hT hβ) (specL1 (kel hT hβ) γ))) :=
  DB.closure (fun _ h => DB.bath h) _ (spec_mem_closure (kel hT hβ) γ)

end

end

end ImpurityComplexity.Hyb
