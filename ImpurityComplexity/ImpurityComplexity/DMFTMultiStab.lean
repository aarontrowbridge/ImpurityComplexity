import ImpurityComplexity.DMFTMultiFold

/-!
# Contour stability with drives on any number of folds

`stability_folds` is the contour stability lemma of the paper in continuous time: the impurity
Hamiltonian and the couplings are driven, the contour has any number of folds of length `T`, there
are any number of channels and insertions, `β ≥ 0`, and the perturbed kernel is any integrable
kernel; the constant is `4`. The exact kernel is that of any bath in the sense of `IsBath`: a limit
in `L¹` of kernels of discrete baths. A continuous bath with any matrix-valued spectral density is
such a bath (`isBath_specK`).
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology ComplexConjugate
open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

/-! ### Baths with infinitely many levels -/

/-- **Kernels of baths**: limits in `L¹((C × m)²)` of kernels of discrete baths. -/
def IsBath (Cl : Closed) (K : Lab m → ℂ) : Prop :=
  ∀ e > 0, ∃ (r : ℕ) (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ),
    knr (nu2 Cl m) (bathKer Cl ω V - K) ≤ e

lemma isBath_bathKer (Cl : Closed) {r : ℕ} (ω : Fin r → ℝ) (V : Fin m → Fin r → ℂ) :
    IsBath Cl (bathKer Cl ω V) := fun e he => ⟨r, ω, V, by
  rw [sub_self]; simpa [knr] using he.le⟩

/-- **The kernel of a bath with the spectral density** `V(ω) V(ω)† dγ(ω)`,
    `-ż ż' ∫ (V(ω) V(ω)†)_αα' e^{-iω(z - z')} (θ(z, z') - n(ω)) dγ(ω)`. Every positive matrix-valued
    density `Γ(ω) dω` of finite total weight has this form, with `dγ = ‖Γ(ω)‖ dω` and
    `V = (Γ/‖Γ‖)^{1/2}`. -/
def specK (Cl : Closed) (γ : Measure ℝ) {r : ℕ} (V : Fin m → Fin r → ℝ → ℂ) (y : Lab m) : ℂ :=
  -(Cl.dz y.1.1 * Cl.dz y.2.1) *
    ∫ ω, ∑ j, V y.1.2 j ω * conj (V y.2.2 j ω) * level Cl (y.1.1, y.2.1) ω ∂γ

section
variable (Cl : Closed) {r : ℕ}

/-- The contribution of an energy with its amplitudes. -/
def lvf (y : Lab m) (a : ℝ × (Fin m → Fin r → ℂ)) : ℂ :=
  ∑ j, a.2 y.1.2 j * conj (a.2 y.2.2 j) * level Cl (y.1.1, y.2.1) a.1

lemma continuous_lvf (y : Lab m) : Continuous (lvf (r := r) Cl y) := by
  unfold lvf
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : ∀ α, Continuous fun a : ℝ × (Fin m → Fin r → ℂ) => a.2 α j := fun α =>
    (continuous_apply j).comp ((continuous_apply α).comp continuous_snd)
  exact ((h1 _).mul (Complex.continuous_conj.comp (h1 _))).mul
    ((continuous_level Cl _).comp continuous_fst)

lemma norm_lvf_le (y : Lab m) {a : ℝ × (Fin m → Fin r → ℂ)} (h : ‖a.2‖ ≤ 1) :
    ‖lvf Cl y a‖ ≤ r := by
  have h1 : ∀ α j, ‖a.2 α j‖ ≤ 1 := fun α j =>
    ((norm_le_pi_norm (a.2 α) j).trans (norm_le_pi_norm a.2 α)).trans h
  refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) fun j _ => ?_).trans (by simp)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul (mul_le_mul (h1 _ _) (h1 _ _) (norm_nonneg _) zero_le_one)
    (norm_level_le Cl _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable (γ : Measure ℝ) [IsFiniteMeasure γ]

/-- The integral of a function of a simple function is a finite sum. -/
lemma integral_simpleA {A : Type*} (p : SimpleFunc ℝ A) (g : A → ℂ) :
    ∫ ω, g (p ω) ∂γ = ∑ y ∈ p.range, (γ.real (p ⁻¹' {y}) : ℂ) * g y := by
  classical
  have h : ∀ ω, g (p ω) = ∑ y ∈ p.range, Set.indicator (p ⁻¹' {y}) (fun _ => g y) ω := by
    intro ω
    rw [Finset.sum_eq_single (p ω)]
    · simp
    · intro y _ hy
      exact Set.indicator_of_notMem (by simpa using hy.symm) _
    · intro h; exact absurd (SimpleFunc.mem_range_self p ω) h
  simp_rw [h]
  rw [integral_finsetSum _ fun y _ => (integrable_const _).indicator (p.measurableSet_fiber y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (p.measurableSet_fiber y), Complex.real_smul]

/-- A simple function of the energy gives a discrete bath. -/
lemma simple_bath (p : SimpleFunc ℝ (ℝ × (Fin m → Fin r → ℂ))) :
    ∃ (k : ℕ) (ω : Fin k → ℝ) (V : Fin m → Fin k → ℂ), ∀ y : Lab m,
      bathKer Cl ω V y = -(Cl.dz y.1.1 * Cl.dz y.2.1) * ∫ ω, lvf Cl y (p ω) ∂γ := by
  classical
  let e := Fintype.equivFin (p.range × Fin r)
  refine ⟨_, fun q => (e.symm q).1.1.1,
    fun α q => (Real.sqrt (γ.real (p ⁻¹' {(e.symm q).1.1})) : ℂ) *
      (e.symm q).1.1.2 α (e.symm q).2, fun y => ?_⟩
  rw [bathKer, integral_simpleA]
  congr 1
  rw [e.symm.sum_comp fun x : p.range × Fin r =>
    ((Real.sqrt (γ.real (p ⁻¹' {x.1.1})) : ℝ) : ℂ) * x.1.1.2 y.1.2 x.2 *
      conj (((Real.sqrt (γ.real (p ⁻¹' {x.1.1})) : ℝ) : ℂ) * x.1.1.2 y.2.2 x.2) *
        level Cl (y.1.1, y.2.1) x.1.1.1, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort p.range fun a => (γ.real (p ⁻¹' {a}) : ℂ) * lvf Cl y a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lvf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ((Real.sqrt (γ.real (p ⁻¹' {a.1})) : ℝ) : ℂ) *
      ((Real.sqrt (γ.real (p ⁻¹' {a.1})) : ℝ) : ℂ) = (γ.real (p ⁻¹' {a.1}) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt measureReal_nonneg]
  rw [← h1, map_mul, Complex.conj_ofReal]
  ring

/-- **Continuous baths with matrix-valued spectral densities are baths**: their kernels are
    integrable and limits in `L¹` of kernels of discrete baths. -/
theorem isBath_specK {V : Fin m → Fin r → ℝ → ℂ} (hV : ∀ α j, Measurable (V α j))
    (hV1 : ∀ α j ω, ‖V α j ω‖ ≤ 1) :
    Integrable (specK Cl γ V) (nu2 Cl m) ∧ IsBath Cl (specK Cl γ V) := by
  let G : ℝ → Fin m → Fin r → ℂ := fun ω α j => V α j ω
  have hGm : Measurable G := measurable_pi_iff.mpr fun α => measurable_pi_iff.mpr fun j => hV α j
  have hG1 : ∀ ω, ‖G ω‖ ≤ 1 := fun ω =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun α =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => hV1 α j ω
  let p : ℕ → SimpleFunc ℝ (ℝ × (Fin m → Fin r → ℂ)) := fun n =>
    ((stronglyMeasurable_id (α := ℝ)).approx n).pair (hGm.stronglyMeasurable.approxBounded 1 n)
  have hp1 : ∀ n ω, ‖(p n ω).2‖ ≤ 1 := fun n ω =>
    hGm.stronglyMeasurable.norm_approxBounded_le zero_le_one n ω
  have hplim : ∀ ω, Tendsto (fun n => p n ω) atTop (𝓝 (ω, G ω)) := fun ω =>
    ((stronglyMeasurable_id (α := ℝ)).tendsto_approx ω).prodMk_nhds
      (hGm.stronglyMeasurable.tendsto_approxBounded_of_norm_le (hG1 ω))
  have hpt : ∀ y : Lab m, Tendsto (fun n => ∫ ω, lvf Cl y (p n ω) ∂γ) atTop
      (𝓝 (∫ ω, lvf Cl y (ω, G ω) ∂γ)) := fun y =>
    tendsto_integral_of_dominated_convergence (fun _ => (r : ℝ))
      (fun n => ((continuous_lvf Cl y).measurable.comp (p n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => norm_lvf_le Cl y (hp1 n ω))
      (Eventually.of_forall fun ω => ((continuous_lvf Cl y).tendsto _).comp (hplim ω))
  choose k ω₁ V₁ hk using fun n => simple_bath Cl γ (p n)
  have hpt2 : ∀ y : Lab m, Tendsto (fun n => bathKer Cl (ω₁ n) (V₁ n) y) atTop
      (𝓝 (specK Cl γ V y)) := fun y => by
    simp only [hk]
    exact (hpt y).const_mul _
  have hbd : ∀ n (y : Lab m), ‖bathKer Cl (ω₁ n) (V₁ n) y‖ ≤ Cl.M * Cl.M * (r * γ.real Set.univ) :=
    fun n y => by
      rw [hk]
      exact norm_weight_le y _ (norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun ω => norm_lvf_le Cl y (hp1 n ω)))
  have hbd2 : ∀ y : Lab m, ‖specK Cl γ V y‖ ≤ Cl.M * Cl.M * (r * γ.real Set.univ) := fun y =>
    le_of_tendsto (hpt2 y).norm (Eventually.of_forall fun n => hbd n y)
  have hm : AEStronglyMeasurable (specK Cl γ V) (nu2 Cl m) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (integrable_bathKer Cl (ω₁ n) (V₁ n)).aestronglyMeasurable)
      (Eventually.of_forall hpt2)
  have hi : Integrable (specK Cl γ V) (nu2 Cl m) :=
    Integrable.mono' (integrable_const _) hm (Eventually.of_forall hbd2)
  refine ⟨hi, fun e he => ?_⟩
  have hconv : Tendsto (fun n => knr (nu2 Cl m) (bathKer Cl (ω₁ n) (V₁ n) - specK Cl γ V)) atTop
      (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂nu2 Cl m := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => Cl.M * Cl.M * (r * γ.real Set.univ) + Cl.M * Cl.M * (r * γ.real Set.univ))
      (fun n => ((integrable_bathKer Cl (ω₁ n) (V₁ n)).sub hi).norm.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hbd n y) (hbd2 y))
    · have t := ((hpt2 y).sub_const (specK Cl γ V y)).norm
      rw [sub_self, norm_zero] at t
      exact t
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds he)).exists
  exact ⟨_, ω₁ n, V₁ n, hn.le⟩

end

/-! ### The lemma -/

variable {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} {P : ℕ}

/-- The kernel of a bath with driven couplings on several folds is the kernel of a driven bath on
    the one-fold contour of length `(P + 1) T`. -/
lemma folds_isBath (Λ : CouplingDrive m) {K₀ : Lab m → ℂ}
    (hi : Integrable K₀ (nu2 (multi T β P hT hβ) m)) (h₀ : IsBath (multi T β P hT hβ) K₀) :
    Integrable (cpl (Λ.folds T β P) K₀) (nu2 (kel (Tp hT P) hβ) m) ∧
      DB (Tp hT P) hβ (cpl (Λ.folds T β P) K₀) := by
  have hm := Λ.measurable_folds T β P
  have h1 := Λ.folds_le T β P
  have hint : ∀ L : Lab m → ℂ, Integrable L (nu2 (multi T β P hT hβ) m) →
      Integrable (cpl (Λ.folds T β P) L) (nu2 (kel (Tp hT P) hβ) m) := fun L hL =>
    integrable_cpl (Cl := multi T β P hT hβ) hm h1 hL
  refine ⟨hint _ hi, DB.limit (hint _ hi) fun e he => ?_⟩
  obtain ⟨r, ω, V, h⟩ := h₀ e he
  have hb := integrable_bathKer (multi T β P hT hβ) ω V
  refine ⟨_, hint _ hb, folds_db Λ ω V, ?_⟩
  rw [← cpl_sub]
  exact (knr_cpl_le (Cl := multi T β P hT hβ) h1 (hb.sub hi)).trans h

/-- **Contour stability in continuous time with drives on any number of folds.** The contour has
    `P + 1` folds of real time `T > 0` and the imaginary leg of length `β ≥ 0`; its length is
    `2 (P + 1) T + β` (`arcLen_multi`). The impurity `S` has a finite dimension and starts in the
    thermal state of its Hamiltonian at time `0`; it is driven with the propagators `D.u` of a
    time-dependent parity-even Hamiltonian (`Drive.exists_of_hamiltonian_folds`), and couples to the
    bath through the nilpotent odd operators `a_α` of `m` channels with the amplitudes `λ_α(x)`,
    `|λ_α| ≤ 1`, continuous in the physical time on the real branches. The exact kernel is
    `K = λ_α K₀_αα' λ̄_α'` for the kernel `K₀` of any bath, discrete or continuous. For every
    integrable kernel `K'` with `‖K' - K‖₁ ≤ 1/4`, `‖K‖₁ = ∑_αα' ∫∫ |K_αα'|`, and all insertions `X`
    of any number of contractions of definite parity at distinct points of the contour,
    `Z_{K'} ≠ 0`, the correlator at `K` is bounded by one, and the correlators at `K'` and `K`
    differ by at most `4 ‖K' - K‖₁`. -/
theorem stability_folds {S : ImpM hT hβ P m} (D : Drive S) (hs : S.Nil) (Λ : CouplingDrive m)
    {K₀ K K' : Lab m → ℂ} (hi : Integrable K₀ (nu2 (multi T β P hT hβ) m))
    (h₀ : IsBath (multi T β P hT hβ) K₀) (hKd : K = cpl (Λ.folds T β P) K₀)
    (hK' : Integrable K' (nu2 (multi T β P hT hβ) m))
    (hε : knr (nu2 (multi T β P hT hβ) m) (K' - K) ≤ 1 / 4) {X : List (Ins S.N)} (hX : Adx S X) :
    D.mPhi K' [] ≠ 0 ∧ ‖D.mPhi K X / D.mPhi K []‖ ≤ 1 ∧
      ‖D.mPhi K' X / D.mPhi K' [] - D.mPhi K X / D.mPhi K []‖ ≤
        4 * knr (nu2 (multi T β P hT hβ) m) (K' - K) := by
  subst hKd
  obtain ⟨h1, h2⟩ := folds_isBath Λ hi h₀
  have hX' : Adw S.fold X := ⟨hX.graded, hX.norm, hX.mem, (List.pairwise_append.mp hX.dis).2.1⟩
  simp only [Drive.mPhi_eq]
  exact stability_driven D.fold hs h1 hK' h2 hε hX'

end

end ImpurityComplexity.Hyb
