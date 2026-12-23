import ImpurityComplexity.DMFTFullBaths
import ImpurityComplexity.DMFTFull
import ImpurityComplexity.DriveProp

/-!
# Theorem 6 for driven impurities with several spin-orbitals

The impurity starts in the thermal state of its Hamiltonian at time `0`, evolves on the real
branches with a time-dependent parity-even Hamiltonian (`Drive.exists_of_hamiltonian`), and has `m`
spin-orbitals, each coupled to a bath of its own with the same hybridization function `Δ`, as in a
paramagnetic solution on the Bethe lattice. `drvFun` is its functional as an `ImpFun` with `c = m`:
the kernel `δ_αα' Δ` has the norm `m ‖Δ‖₁`. `dmft_driven_iterations`, `dmft_driven_fixed` and
`dmft_driven_converges` are parts (a) and (b) of the theorem with `L_Φ = 4 m t² (2T + β)²`.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {m : ℕ}

/-! ### Propagators of a time-dependent Hamiltonian -/

/-- **Every continuous parity-even drive gives a `Drive`**: propagators `u` on `[0, T]` with
    `u(0) = 1` and `u' = -i H(x) u`. -/
theorem Drive.exists_of_hamiltonian (S : Imp hT hβ m) (Hs : ℝ → Matrix S.N S.N ℂ)
    (hc : ContinuousOn Hs (Set.Icc 0 T)) (hH : ∀ x ∈ Set.Icc 0 T, (Hs x).IsHermitian)
    (hP : ∀ x ∈ Set.Icc 0 T, S.P * Hs x = Hs x * S.P) :
    ∃ D : Drive S, ∀ x ∈ Set.Icc 0 T,
      HasDerivWithinAt D.u ((-I) • (Hs x * D.u x)) (Set.Icc 0 T) x := by
  obtain ⟨-, V, h0, -, hV⟩ := Exchange.exists_isProp hT.le hc
  have hU := Exchange.sol_unitary hH h0 hV
  -- the parity commutes with the propagators, by uniqueness
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt
      (fun x => star (V x) * (S.P * V x * S.P)) 0 (Set.Icc 0 T) x := by
    intro x hx
    have h1 := (HasDerivWithinAt.star (hV x hx)).mul (((hV x hx).const_mul S.P).mul_const S.P)
    convert h1 using 1
    have e1 : star ((-I) • (Hs x * V x)) = I • ((V x)ᴴ * Hs x) := by
      rw [star_smul, star_eq_conjTranspose, conjTranspose_mul, (hH x hx).eq]
      simp
    rw [e1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, star_eq_conjTranspose]
    have e2 : (V x)ᴴ * Hs x * (S.P * V x * S.P) = (V x)ᴴ * (S.P * (Hs x * V x) * S.P) := by
      have := hP x hx
      calc (V x)ᴴ * Hs x * (S.P * V x * S.P) = (V x)ᴴ * ((Hs x * S.P) * V x * S.P) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [← this]; simp only [Matrix.mul_assoc]
    rw [e2, ← add_smul]
    simp
  have hconst : ∀ x ∈ Set.Icc (0 : ℝ) T, star (V x) * (S.P * V x * S.P) = 1 := by
    intro x hx
    have h1 := (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hd y hy).differentiableWithinAt) (fun y hy => ?_) hx
      (Set.left_mem_Icc.mpr hT.le)
    · rw [h1, h0]; simp [S.P_sq]
    · have h2 := (hd y hy).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc hT y hy)
      rw [h2]; ext; simp
  have hpar : ∀ x ∈ Set.Icc (0 : ℝ) T, S.P * V x = V x * S.P := by
    intro x hx
    have h1 := hconst x hx
    have h2 := unit_comm (hU x hx)
    rw [star_eq_conjTranspose] at h1
    have h3 : S.P * V x * S.P = V x := by
      calc S.P * V x * S.P = V x * (V x)ᴴ * (S.P * V x * S.P) := by rw [h2, Matrix.one_mul]
        _ = V x * ((V x)ᴴ * (S.P * V x * S.P)) := by rw [Matrix.mul_assoc]
        _ = V x := by rw [h1, Matrix.mul_one]
    calc S.P * V x = S.P * V x * (S.P * S.P) := by rw [S.P_sq, Matrix.mul_one]
      _ = S.P * V x * S.P * S.P := by simp only [Matrix.mul_assoc]
      _ = V x * S.P := by rw [h3]
  let pr : ℝ → ℝ := fun x => (Set.projIcc 0 T hT.le x : ℝ)
  have hpr : ∀ x, pr x ∈ Set.Icc 0 T := fun x => (Set.projIcc 0 T hT.le x).2
  have hpr' : ∀ x ∈ Set.Icc 0 T, pr x = x := fun x hx => by
    simp only [pr]; rw [Set.projIcc_of_mem hT.le hx]
  have hVc : ContinuousOn V (Set.Icc 0 T) := fun x hx => (hV x hx).continuousWithinAt
  refine ⟨⟨fun x => V (pr x), ?_, fun x => hU _ (hpr x), ?_, fun x => hpar _ (hpr x)⟩,
    fun x hx => ?_⟩
  · rw [hpr' 0 (Set.left_mem_Icc.mpr hT.le)]; exact h0
  · exact hVc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) hpr
  · change HasDerivWithinAt (fun x => V (pr x)) ((-I) • (Hs x * V (pr x))) (Set.Icc 0 T) x
    rw [hpr' x hx]
    exact (hV x hx).congr (fun y hy => by rw [hpr' y hy]) (by rw [hpr' x hx])

/-! ### The functional -/

namespace Drive

variable {S : Imp hT hβ m} (D : Drive S)

/-- The insertions `d(z) d†(z')` of the Green's function of the spin-orbital `α₀`. -/
def gi (S : Imp hT hβ m) (α₀ : Fin m) (q : CT (kel hT hβ) × CT (kel hT hβ)) : List (Ins S.N) :=
  greenIns (S.a α₀) q.1.1 q.2.1

lemma gi_adw (α₀ : Fin m) (q : CT (kel hT hβ) × CT (kel hT hβ)) : Adw S (gi S α₀ q) := by
  have hdd : ‖S.a α₀ * (S.a α₀)ᴴ‖ ≤ 1 := Sys.norm_mul_one (S.a_norm α₀) (S.norm_aH α₀)
  unfold gi greenIns
  split_ifs with h
  · refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by simp [Dis]⟩ <;>
      rw [List.mem_singleton] at hx <;> subst hx
    · simp only [Graded, Bool.false_eq_true, ite_false, one_smul]
      rw [← Matrix.mul_assoc, S.Pa, Matrix.neg_mul, Matrix.mul_assoc, S.PaH, Matrix.mul_neg,
        neg_neg, Matrix.mul_assoc]
    · exact hdd
    · exact q.1.2
  · refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by simpa [Dis] using h⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with rfl | rfl
    · simp only [Graded, ite_true, neg_one_smul]; exact S.Pa _
    · simp only [Graded, ite_true, neg_one_smul]; exact S.PaH _
    · exact S.a_norm _
    · exact S.norm_aH _
    · exact q.1.2
    · exact q.2.2

lemma measurable_Phi_of (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) (X : ℝ × ℝ → List (Ins S.N))
    (hX : ∀ q, ∀ x ∈ X q, ‖x.op‖ ≤ 1)
    (h2 : ∀ r : ℕ, Measurable fun q : (ℝ × ℝ) × (Fin r → Lab m) =>
      D.cor (X q.1 ++ bl S.blk q.2)) :
    Measurable fun q : ℝ × ℝ => D.Phi K (X q) :=
  measurable_phyb_param (D.base hs) hm hK X hX h2

lemma measurable_cor_plane (Tl : List ((ℝ × ℝ → ℝ) × Matrix S.N S.N ℂ × Bool))
    (hTl : ∀ e ∈ Tl, Measurable e.1) (r : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (Fin r → Lab m) =>
      D.cor ((Tl.map fun e => (⟨e.1 q.1, e.2.1, e.2.2⟩ : Ins S.N)) ++ bl S.blk q.2) :=
  D.measurable_cor (Ω := ℝ × ℝ) Tl hTl (fun α => (S.a α)ᴴ) S.a r

/-- The functional is measurable in the times of external insertions. -/
lemma measurable_Phi (hs : S.Nil) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) (Tl : List ((ℝ × ℝ → ℝ) × Matrix S.N S.N ℂ × Bool))
    (hTl : ∀ e ∈ Tl, Measurable e.1) (hn : ∀ e ∈ Tl, ‖e.2.1‖ ≤ 1) :
    Measurable fun q : ℝ × ℝ => D.Phi K (Tl.map fun e => (⟨e.1 q, e.2.1, e.2.2⟩ : Ins S.N)) :=
  D.measurable_Phi_of hs hm hK _ (fun q x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hn e he) (D.measurable_cor_plane Tl hTl)

lemma measurable_num_plane (hs : S.Nil) (α₀ : Fin m) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) :
    Measurable fun q : ℝ × ℝ => D.Phi K (greenIns (S.a α₀) q.1 q.2) := by
  have hdd : ‖S.a α₀ * (S.a α₀)ᴴ‖ ≤ 1 := Sys.norm_mul_one (S.a_norm α₀) (S.norm_aH α₀)
  have h1 := D.measurable_Phi hs hm hK [((fun q => q.1 : ℝ × ℝ → ℝ), S.a α₀ * (S.a α₀)ᴴ, false)]
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact measurable_fst)
    (fun e he => by rw [List.mem_singleton] at he; subst he; exact hdd)
  have h2 := D.measurable_Phi hs hm hK [((fun q => q.1 : ℝ × ℝ → ℝ), S.a α₀, true),
    ((fun q => q.2 : ℝ × ℝ → ℝ), (S.a α₀)ᴴ, true)]
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact measurable_fst
      · exact measurable_snd)
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact S.a_norm _
      · exact S.norm_aH _)
  simp only [List.map_cons, List.map_nil] at h1 h2
  have h3 : Measurable fun q : ℝ × ℝ => if q.1 = q.2 then
      D.Phi K [⟨q.1, S.a α₀ * (S.a α₀)ᴴ, false⟩]
      else D.Phi K [⟨q.1, S.a α₀, true⟩, ⟨q.2, (S.a α₀)ᴴ, true⟩] :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) h1 h2
  refine (congrArg Measurable (funext fun q => ?_)).mpr h3
  unfold greenIns
  split_ifs <;> rfl

lemma measurable_num (hs : S.Nil) (α₀ : Fin m) {K : Lab m → ℂ} (hm : Measurable K)
    (hK : Integrable K (nu2 (kel hT hβ) m)) : Measurable fun q => D.Phi K (gi S α₀ q) := by
  have hv : Measurable fun q : CT (kel hT hβ) × CT (kel hT hβ) => ((q.1.1 : ℝ), (q.2.1 : ℝ)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd)
  have h := (D.measurable_num_plane hs α₀ hm hK).comp hv
  exact h

lemma labK_sub (κ κ' : ℝ × ℝ → ℂ) : labK (m := m) (κ' - κ) = labK κ' - labK κ := by
  funext y; simp only [labK, Pi.sub_apply]; split_ifs <;> simp

/-- **The functional of the driven impurity** whose `m` spin-orbitals couple to equal baths. The
    kernel `δ_αα' K` has the norm `m ‖K‖₁`, so `c = m`. The Green's function is that of the
    spin-orbital `α₀`. -/
def drvFun (hs : S.Nil) (α₀ : Fin m) : ImpFun (kel hT hβ) where
  c := m
  c_pos := by exact_mod_cast Fin.pos α₀
  num K q := D.Phi (labK K) (gi S α₀ q)
  den K := D.Phi (labK K) []
  Z₀ := S.Z
  Z₀_pos := S.Z_pos
  den_zero := by
    have h : labK (m := m) (0 : ℝ × ℝ → ℂ) = 0 := by funext y; simp [labK]
    rw [h, Phi, phyb_zero, D.cor_nil]
  num_zero q := by
    have h : labK (m := m) (0 : ℝ × ℝ → ℂ) = 0 := by funext y; simp [labK]
    rw [h, Phi, phyb_zero]
    exact D.norm_cor (gi_adw α₀ q).norm
  num_meas K hm hK := D.measurable_num hs α₀ (measurable_labK hm) (integrable_labK hK)
  num_congr K K' h := funext fun q => phyb_congr (labK_congr h) _
  den_congr K K' h := phyb_congr (labK_congr h) _
  num_lip K K' hK hK' q := by
    have h := norm_phyb_sub_le (D.base hs) (gi_adw α₀ q).norm (integrable_labK (m := m) hK)
      (integrable_labK hK')
    rwa [← labK_sub, knr_labK hK, knr_labK (hK'.sub hK)] at h
  den_lip K K' hK hK' := by
    have h := norm_phyb_sub_le (D.base hs) (X := []) (by simp) (integrable_labK (m := m) hK)
      (integrable_labK hK')
    rwa [← labK_sub, knr_labK hK, knr_labK (hK'.sub hK)] at h

/-- The hybridization functions of driven baths, for `m` equal channels. -/
def baths (hT : 0 < T) (hβ : 0 ≤ β) (m : ℕ) : Set (L1C (kel hT hβ)) :=
  {Δ | DB hT hβ (labK (m := m) (ker (kel hT hβ) Δ))}

lemma drv_dominated (hs : S.Nil) (α₀ : Fin m) {Δ : L1C (kel hT hβ)} (h : Δ ∈ baths hT hβ m) :
    (D.drvFun hs α₀).Dominated (ker (kel hT hβ) Δ) := by
  have hK := integrable_kerL (kel hT hβ) Δ
  have hKl := integrable_labK (m := m) hK
  obtain ⟨Z, hZ, hZK, hdom⟩ := D.dom hs hKl h
  have hnil : Adw S [] := ⟨by simp, by simp, by simp, by simp [Dis]⟩
  refine ⟨Z, hZ, hZK, fun q => hdom _ (gi_adw α₀ q), fun K' hK' => ⟨fun q => ?_, ?_⟩⟩
  · have h1 := norm_phyb_add_sub_le (D.base hs) (gi_adw α₀ q).norm hKl
      ((integrable_labK hK').sub hKl) (B' := Z) fun a =>
        (Adw_labels (gi_adw α₀ q) a).mono fun u hu => hdom _ hu
    rwa [add_sub_cancel, ← labK_sub, knr_labK (hK'.sub hK)] at h1
  · have h1 := norm_phyb_add_sub_le (D.base hs) (X := []) (by simp) hKl
      ((integrable_labK hK').sub hKl) (B' := Z) fun a =>
        (Adw_labels hnil a).mono fun u hu => hdom _ hu
    rwa [add_sub_cancel, ← labK_sub, knr_labK (hK'.sub hK)] at h1

lemma ae_ne (Cl : Closed) : ∀ᵐ q ∂cm2 Cl, q.1 ≠ q.2 := by
  have hv : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), q.1 ≠ q.2 := by
    have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]
    have hsub : {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} := by ext; simp
    rw [hsub, Measure.prod_apply hmeas]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0
    rw [this, Real.volume_singleton]
  rw [cm2, cm, Measure.prod_restrict]
  exact ae_restrict_of_ae hv

lemma ker_smul_ae (Cl : Closed) (r : ℝ) (Δ : L1C Cl) :
    ker Cl (r • Δ : L1C Cl) =ᵐ[cm2 Cl] r • ker Cl Δ := by
  refine (ker_congr _ (Lp.coeFn_smul r _)).trans (Eventually.of_forall fun q => ?_)
  simp only [ker, Pi.smul_apply, Complex.real_smul]
  ring

/-- The Green's function of the functional is the entry `(α₀, α₀)` of the matrix of Green's
    functions. -/
lemma ker_green (hs : S.Nil) (α₀ : Fin m) (Δ : L1C (kel hT hβ)) :
    ker (kel hT hβ) (inc (kel hT hβ) ((D.drvFun hs α₀).green Δ)) =ᵐ[cm2 (kel hT hβ)]
      entry α₀ (D.gK (labK (ker (kel hT hβ) Δ))) := by
  filter_upwards [ker_congr _ (coe_inc (kel hT hβ) ((D.drvFun hs α₀).green Δ)),
    ae_ne (kel hT hβ), ae_mem_Icc (kel hT hβ)] with q hq hq2 hq3
  have h3 := extB_of_mem (kel hT hβ) ((D.drvFun hs α₀).green Δ) ⟨q.1, hq3.1⟩ ⟨q.2, hq3.2⟩
  have h4 : gi S α₀ (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩) = S.gr ((q.1, α₀), (q.2, α₀)) := by
    rw [gi, greenIns, ite_eq_right hq2]; rfl
  have h5 : ((D.drvFun hs α₀).green Δ).1 (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩) =
      D.Phi (labK (ker (kel hT hβ) Δ)) (gi S α₀ (⟨q.1, hq3.1⟩, ⟨q.2, hq3.2⟩)) /
        D.Phi (labK (ker (kel hT hβ) Δ)) [] := rfl
  rw [h4] at h5
  rw [hq, ker, entry, gK, ← h5, ← h3]

/-- **Step 2 for a driven impurity.** The self-consistency map sends hybridization functions of
    driven baths to hybridization functions of driven baths. -/
theorem drv_step (hs : S.Nil) (α₀ : Fin m) (t : ℝ) {Δ : L1C (kel hT hβ)}
    (h : Δ ∈ baths hT hβ m) :
    dmftMap (inc (kel hT hβ)) t (D.drvFun hs α₀).green Δ ∈ baths hT hβ m := by
  have hKm : Measurable (labK (m := m) (ker (kel hT hβ) Δ)) :=
    measurable_labK (measurable_kerL _ Δ)
  have hKl := integrable_labK (m := m) (integrable_kerL (kel hT hβ) Δ)
  have h1 := D.gK_db hs hKm hKl h
  have h2 := (h1.diag α₀ (D.measurable_gK hs hKm hKl) (D.integrable_gK hs hKm hKl h)).smul
    (sq_nonneg t)
  have e : ∀ κ : ℝ × ℝ → ℂ, (t ^ 2) • labK (m := m) κ = labK ((t ^ 2) • κ) := fun κ => by
    funext y; simp only [labK, Pi.smul_apply]; split_ifs <;> simp
  rw [diagK, e] at h2
  refine h2.congr (labK_congr ?_)
  exact ((ker_smul_ae _ (t ^ 2) _).trans ((D.ker_green hs α₀ Δ).const_smul (t ^ 2))).symm

end Drive

/-! ### The theorem -/

variable {S : Imp hT hβ m}

lemma arcLen_kel : arcLen (kel hT hβ) = 2 * T + β := arcLen_keldysh T β hT.le hβ _

/-- **Theorem 6(a) for a driven impurity with `m` spin-orbitals.** The impurity `S` has a finite
    dimension, starts in the thermal state of its Hamiltonian at time `0` at the inverse temperature
    `β ≥ 0`, and is driven with the propagators `D.u` of any continuous parity-even Hamiltonian up
    to the time `T > 0`; each of its `m` spin-orbitals couples to a bath with the same hybridization
    function `Δ ∈ L¹(C × C)`, and `G[Δ]` is the contour Green's function of the spin-orbital `α₀`.
    The exact iteration starts at the hybridization function of a bath (`Drive.baths`, which
    contains static discrete and continuous baths, and is closed in `L¹(C × C)`), and `Δt 0` is
    arbitrary. With `L_C = 2T + β`, `L_Φ = 4 m t² L_C²`, solver error at most `η` in the supremum
    norm, and the guard `m max(e₀, L_Φ^(R-1) e₀ + t² L_C² η ∑_{j<R-1} L_Φ^j) ≤ 1/4`, the errors in
    the double-integral norm obey `e_r ≤ L_Φ^r e₀ + t² L_C² η ∑_{j<r} L_Φ^j` for `r ≤ R`, and
    `‖G[Δt R] - G[Δ R]‖_∞ ≤ 4 m e_R` if `m e_R ≤ 1/4`. -/
theorem dmft_driven_iterations (D : Drive S) (hs : S.Nil) (α₀ : Fin m) {t η : ℝ} {R : ℕ}
    {Δ Δt : ℕ → L1C (kel hT hβ)} {Gt : ℕ → BM (CT (kel hT hβ))} (h0 : Δ 0 ∈ Drive.baths hT hβ m)
    (hΔ : ∀ r < R, Δ (r + 1) = t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green (Δ r)))
    (hGt : ∀ r < R, ‖Gt r - (D.drvFun hs α₀).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r))
    (hguard : m * max ‖Δt 0 - Δ 0‖ ((4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ (R - 1) * ‖Δt 0 - Δ 0‖ +
      t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range (R - 1), (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ≤ 1 / 4) :
    (∀ r ≤ R, Δ r ∈ Drive.baths hT hβ m) ∧
      (∀ r ≤ R, ‖Δt r - Δ r‖ ≤ (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * ‖Δt 0 - Δ 0‖ +
        t ^ 2 * (2 * T + β) ^ 2 * η *
          ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j) ∧
      (m * ‖Δt R - Δ R‖ ≤ 1 / 4 →
        ‖(D.drvFun hs α₀).green (Δt R) - (D.drvFun hs α₀).green (Δ R)‖ ≤
          4 * m * ‖Δt R - Δ R‖) := by
  have hc : (D.drvFun hs α₀).c = m := rfl
  have he : ∀ e₀ r, dmftError (D.drvFun hs α₀).c t (arcLen (kel hT hβ)) e₀ η r =
      (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ r * e₀ + t ^ 2 * (2 * T + β) ^ 2 * η *
        ∑ j ∈ Finset.range r, (4 * m * t ^ 2 * (2 * T + β) ^ 2) ^ j := by
    intro e₀ r
    simp only [dmftError, dmftRate, hc, arcLen_kel]
  have h := (D.drvFun hs α₀).finite_iterations (B := Drive.baths hT hβ m)
    (fun Δ h => D.drv_dominated hs α₀ h) (fun Δ h => D.drv_step hs α₀ t h) (subset_closure h0)
    hΔ hGt hΔt (by rw [he, hc]; exact hguard)
  simp only [he] at h
  simp only [hc] at h
  exact ⟨fun r hr => DB.closure (fun _ h => h) _ (h.1 r hr), h.2⟩

/-- **Theorem 6(b), the fixed point, for a driven impurity.** If `q = 4 m t² (2T + β)² ≤ 1/3`, the
    map `Δ ↦ t² G[Δ]` sends the closed ball `m ‖Δ‖₁ ≤ 1/8` of `L¹(C × C)` into itself, is a
    `q`-contraction there, and has exactly one fixed point in it. -/
theorem dmft_driven_fixed (D : Drive S) (hs : S.Nil) (α₀ : Fin m) {t : ℝ}
    (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 3) :
    (∀ Δ : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 →
        m * ‖t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δ)‖ ≤ 1 / 8) ∧
      (∀ Δ Δ' : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 → m * ‖Δ'‖ ≤ 1 / 8 →
        ‖t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δ) -
            t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δ')‖ ≤
          4 * m * t ^ 2 * (2 * T + β) ^ 2 * ‖Δ - Δ'‖) ∧
      ∃! Δ : L1C (kel hT hβ), m * ‖Δ‖ ≤ 1 / 8 ∧
        t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δ) = Δ := by
  have hc : (D.drvFun hs α₀).c = m := rfl
  have h := (D.drvFun hs α₀).fixed_point (t := t) (by rw [hc, arcLen_kel]; exact hq)
  simpa only [hc, arcLen_kel] using h

/-- **Theorem 6(b), convergence, for a driven impurity.** Let `q = 4 m t² (2T + β)² ≤ 1/4` and let
    `Δs` be the fixed point in the ball. Iterating from `0` with a solver whose error is at most
    `1/2` and at most `(1 - q) δ / (8 m t² L_C²)`, for `R = ⌈log (1/δ) / log (1/q)⌉` steps, keeps
    all iterates in the ball and gives `‖G[Δt R] - G[Δs]‖_∞ ≤ δ`. -/
theorem dmft_driven_converges (D : Drive S) (hs : S.Nil) (α₀ : Fin m) {t δ η : ℝ}
    (hq : 4 * m * t ^ 2 * (2 * T + β) ^ 2 ≤ 1 / 4) (hδ : 0 < δ) (hη : η ≤ 1 / 2)
    (hη' : 8 * m * t ^ 2 * (2 * T + β) ^ 2 * η ≤ (1 - 4 * m * t ^ 2 * (2 * T + β) ^ 2) * δ)
    {Δs : L1C (kel hT hβ)} (hball : m * ‖Δs‖ ≤ 1 / 8)
    (hfix : t ^ 2 • inc (kel hT hβ) ((D.drvFun hs α₀).green Δs) = Δs) {R : ℕ}
    (hR : R = ⌈Real.log (1 / δ) / Real.log (1 / (4 * m * t ^ 2 * (2 * T + β) ^ 2))⌉₊)
    {Δt : ℕ → L1C (kel hT hβ)} {Gt : ℕ → BM (CT (kel hT hβ))} (h0 : Δt 0 = 0)
    (hGt : ∀ r < R, ‖Gt r - (D.drvFun hs α₀).green (Δt r)‖ ≤ η)
    (hΔt : ∀ r < R, Δt (r + 1) = t ^ 2 • inc (kel hT hβ) (Gt r)) :
    (∀ r ≤ R, m * ‖Δt r‖ ≤ 1 / 8) ∧
      ‖(D.drvFun hs α₀).green (Δt R) - (D.drvFun hs α₀).green Δs‖ ≤ δ := by
  have hc : (D.drvFun hs α₀).c = m := rfl
  have h := (D.drvFun hs α₀).converges (t := t) (δ := δ) (η := η) (Δs := Δs) (R := R) (Δt := Δt)
    (Gt := Gt) (by simpa only [hc, arcLen_kel] using hq) hδ hη
    (by simpa only [hc, arcLen_kel] using hη') (by rw [hc]; exact hball) hfix
    (by simpa only [hc, arcLen_kel] using hR) h0 hGt hΔt
  simpa only [hc] using h

/-- **Baths to start from**: hybridization functions of static baths with any finite spectral
    measure, in particular the empty bath `Δ = 0`, belong to `Drive.baths`. -/
theorem spec_mem_baths (γ : Measure ℝ) [IsFiniteMeasure γ] :
    specL1 (kel hT hβ) γ ∈ Drive.baths hT hβ m := DB.spec γ

end

end ImpurityComplexity.Hyb
