import ImpurityComplexity.DMFTFullApp

/-!
# The limit of many copies

`App.add`: if the functional of `K` is approximable, so is that of `K + w K_A` for every `w ≥ 0` and
every system `A` without anomalous correlators; couple `N²` copies of `A` with strength `O(1/N)`.
`App.limit` passes to `L¹` limits. `App.dom`: for an approximable kernel the functional without
insertions is real and positive and bounds the functional with any admissible insertions.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator

variable {Cl : Closed} {k : Kicks Cl} {m : ℕ} {S₀ : Sys k m}

/-- `j` copies of `A`. -/
def Rz.iter (R : Rz S₀) (A : Sys k m) (g : ℝ) : ℕ → Rz S₀
  | 0 => R
  | j + 1 => (R.iter A g j).next A g

lemma knr_add_le {K K' : Lab m → ℂ} (hK : Integrable K (nu2 Cl m))
    (hK' : Integrable K' (nu2 Cl m)) :
    knr (nu2 Cl m) (K + K') ≤ knr (nu2 Cl m) K + knr (nu2 Cl m) K' := by
  rw [knr, knr, knr, ← integral_add hK.norm hK'.norm]
  exact integral_mono (hK.add hK').norm (hK.norm.add hK'.norm) fun y => norm_add_le _ _

lemma knr_smul {K : Lab m → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    knr (nu2 Cl m) (r • K) = r * knr (nu2 Cl m) K := by
  change ∫ y, ‖(r • K) y‖ ∂nu2 Cl m = r * ∫ y, ‖K y‖ ∂nu2 Cl m
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [abs_of_nonneg hr]

/-- The error after `j ≤ M` copies. -/
lemma close_iter (hs : S₀.Nil) {R : Rz S₀} {A : Sys k m} (hA : Sys.NoAnom A) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 Cl m)) {e g h a c Q : ℝ} {M : ℕ} (hR : Close R K e)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : (g * (2 * m : ℝ)⁻¹) ^ 2 = h)
    (hκ : h * knr (nu2 Cl m) A.K ≤ 1)
    (hQ : S₀.Z * Real.exp (knr (nu2 Cl m) K + M * h * knr (nu2 Cl m) A.K) ≤ Q)
    (ha : h * knr (nu2 Cl m) A.K + len Cl ^ 3 * Real.exp (len Cl) * g ^ 3 = a)
    (hc : len Cl ^ 3 * Real.exp (len Cl) * g ^ 3 * Q + Q * (h * knr (nu2 Cl m) A.K) ^ 2 = c) :
    ∀ j ≤ M, Close (R.iter A g j) (K + (j * h : ℝ) • A.K) ((e + j * c) * (1 + a) ^ j) := by
  have hh0 : 0 ≤ h := by rw [← hh]; exact sq_nonneg _
  have hκ0 : 0 ≤ knr (nu2 Cl m) A.K := knr_nonneg _
  have hℓ := len_nonneg Cl
  have hQ0 : 0 ≤ Q := (mul_nonneg S₀.Z_pos.le (Real.exp_pos _).le).trans hQ
  have ha0 : 0 ≤ a := by rw [← ha]; positivity
  have hc0 : 0 ≤ c := by rw [← hc]; positivity
  have hAi := A.integrable_K
  intro j
  induction j with
  | zero =>
    intro _
    simpa [Rz.iter] using hR
  | succ j ih =>
    intro hj
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast (by omega : j ≤ M)
    have hKj : Integrable (K + (j * h : ℝ) • A.K) (nu2 Cl m) := hK.add (hAi.smul _)
    have hQj : S₀.Z * Real.exp (knr (nu2 Cl m) (K + (j * h : ℝ) • A.K)) ≤ Q := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S₀.Z_pos.le) hQ
      refine (knr_add_le hK (hAi.smul _)).trans ?_
      rw [knr_smul (by positivity)]
      have : j * h * knr (nu2 Cl m) A.K ≤ M * h * knr (nu2 Cl m) A.K := by gcongr
      linarith
    have h1 := close_next hs hA hKj (ih (by omega)) hg hg1 hQj (by rw [hh]; exact hκ)
    rw [hh, ha, hc] at h1
    have e1 : K + (j * h : ℝ) • A.K + h • A.K = K + ((j + 1 : ℕ) * h : ℝ) • A.K := by
      rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
    rw [e1] at h1
    intro X hX
    refine (h1 X hX).trans ?_
    have hp : 1 ≤ (1 + a) ^ (j + 1) := one_le_pow₀ (by linarith)
    have h2 : c * 1 ≤ c * (1 + a) ^ (j + 1) := mul_le_mul_of_nonneg_left hp hc0
    push_cast
    rw [pow_succ] at h2 ⊢
    nlinarith

/-- **Many copies.** The functional of `K + w K_A` is approximable if that of `K` is. -/
theorem App.add (hs : S₀.Nil) {A : Sys k m} (hA : Sys.NoAnom A) {K : Lab m → ℂ}
    (hK : Integrable K (nu2 Cl m)) (h : App S₀ K) {w : ℝ} (hw : 0 ≤ w) :
    App S₀ (K + w • A.K) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : K + w • A.K = K := funext fun y => y.1.2.elim0
    rw [this]; exact h
  intro ε hε
  set κ := knr (nu2 Cl m) A.K
  have hκ0 : 0 ≤ κ := knr_nonneg _
  have hℓ := len_nonneg Cl
  set D := len Cl ^ 3 * Real.exp (len Cl)
  have hD : 0 ≤ D := by positivity
  set G := (2 * m * Real.sqrt w) ^ 3
  have hG : 0 ≤ G := by positivity
  set Q := S₀.Z * Real.exp (knr (nu2 Cl m) K + w * κ)
  have hQ : 0 ≤ Q := mul_nonneg S₀.Z_pos.le (Real.exp_pos _).le
  set ε₀ := ε / (2 * Real.exp (w * κ + 1))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (max 1 (2 * m * Real.sqrt w)) (max (w * κ)
    (max (D * G) ((D * G * Q + Q * (w * κ) ^ 2) / ε₀))))
  simp only [max_le_iff] at hN₀
  obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hN₀
  have hN : (0 : ℝ) < N₀ := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨R, hR⟩ := h ε₀ hε₀
  set g := 2 * m * Real.sqrt w / N₀ with hgd
  have hg : 0 ≤ g := by positivity
  have hg1 : g ≤ 1 := (div_le_one hN).mpr n2
  have hh : (g * (2 * m : ℝ)⁻¹) ^ 2 = w / N₀ ^ 2 := by
    rw [hgd]
    field_simp
    rw [Real.sq_sqrt hw]
  have hg3 : g ^ 3 = G / N₀ ^ 3 := by rw [hgd, div_pow]
  have hκ1 : w / N₀ ^ 2 * κ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hM : ((N₀ ^ 2 : ℕ) : ℝ) * (w / N₀ ^ 2) = w := by push_cast; field_simp
  have h1 := close_iter (M := N₀ ^ 2) (Q := Q) hs hA hK hR hg hg1 hh hκ1
    (by rw [hM]) rfl rfl (N₀ ^ 2) le_rfl
  rw [hM] at h1
  refine ⟨_, fun X hX => (h1 X hX).trans ?_⟩
  set a := w / N₀ ^ 2 * κ + len Cl ^ 3 * Real.exp (len Cl) * g ^ 3 with had
  set c := len Cl ^ 3 * Real.exp (len Cl) * g ^ 3 * Q + Q * (w / N₀ ^ 2 * κ) ^ 2 with hcd
  have ha0 : 0 ≤ a := by rw [had]; positivity
  have ha : ((N₀ ^ 2 : ℕ) : ℝ) * a ≤ w * κ + 1 := by
    have e : ((N₀ ^ 2 : ℕ) : ℝ) * a = w * κ + D * G / N₀ := by
      rw [had, hg3]; push_cast; simp only [D]; field_simp
    rw [e]
    have : D * G / N₀ ≤ 1 := (div_le_one hN).mpr n4
    linarith
  have hc : ((N₀ ^ 2 : ℕ) : ℝ) * c ≤ ε₀ := by
    have e : ((N₀ ^ 2 : ℕ) : ℝ) * c = D * G * Q / N₀ + Q * (w * κ) ^ 2 / N₀ ^ 2 := by
      rw [hcd, hg3]; push_cast; simp only [D]; field_simp
    have e2 : Q * (w * κ) ^ 2 / N₀ ^ 2 ≤ Q * (w * κ) ^ 2 / N₀ := by
      refine div_le_div_of_nonneg_left (by positivity) hN ?_
      nlinarith
    have e3 : (D * G * Q + Q * (w * κ) ^ 2) / N₀ ≤ ε₀ := by
      rw [div_le_iff₀ hN]
      rw [div_le_iff₀ hε₀] at n5
      linarith
    rw [e]
    rw [add_div] at e3
    linarith
  have hpow : (1 + a) ^ (N₀ ^ 2) ≤ Real.exp (w * κ + 1) := by
    calc (1 + a) ^ (N₀ ^ 2) ≤ Real.exp a ^ (N₀ ^ 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) _
      _ = Real.exp (((N₀ ^ 2 : ℕ) : ℝ) * a) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr ha
  calc (ε₀ + ((N₀ ^ 2 : ℕ) : ℝ) * c) * (1 + a) ^ (N₀ ^ 2)
      ≤ (ε₀ + ε₀) * Real.exp (w * κ + 1) :=
        mul_le_mul (by linarith) hpow (by positivity) (by linarith)
    _ = ε := by
      simp only [ε₀]
      field_simp
      ring

/-- The impurity without a bath. -/
lemma App.zero : App S₀ 0 := fun e he => ⟨Rz.refl S₀, fun X _ => by
  have h1 : (Rz.refl S₀).L X = S₀.cor X := by
    rw [Rz.L, show (Rz.refl S₀).z = 1 from rfl, Complex.ofReal_one, div_one]
    exact congrArg S₀.cor (List.map_id X)
  rw [h1, Sys.Phi, phyb_zero, sub_self, norm_zero]
  exact he.le⟩

/-- **Limits of approximable kernels in `L¹` are approximable.** -/
theorem App.limit (hs : S₀.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m))
    (h : ∀ e > 0, ∃ K', Integrable K' (nu2 Cl m) ∧ App S₀ K' ∧ knr (nu2 Cl m) (K' - K) ≤ e) :
    App S₀ K := by
  intro ε hε
  have hb := S₀.base hs
  set W := S₀.Z * Real.exp (knr (nu2 Cl m) K)
  have hW : 0 < W := mul_pos S₀.Z_pos (Real.exp_pos _)
  have ht : Tendsto (fun x => W * (Real.exp x - 1)) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).sub_const 1).const_mul W
    simpa using this
  obtain ⟨d, hd, hdW⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨K', hK', hA, hd'⟩ := h (d / 2) (half_pos hd)
  obtain ⟨R, hR⟩ := hA (ε / 2) (half_pos hε)
  refine ⟨R, fun X hX => ?_⟩
  have h1 := norm_phyb_sub_le hb hX.norm hK hK'
  have h2 : W * (Real.exp (knr (nu2 Cl m) (K' - K)) - 1) < ε / 2 := hdW (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (knr_nonneg _)]; linarith)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (R.L X) (S₀.Phi K' X) (S₀.Phi K X)
  have h4 := hR X hX
  have h5 : ‖S₀.Phi K' X - S₀.Phi K X‖ ≤ _ := h1
  linarith

lemma Sys.Phi_congr {K K' : Lab m → ℂ} (h : K =ᵐ[nu2 Cl m] K') (X : List (Ins S₀.N)) :
    S₀.Phi K X = S₀.Phi K' X := phyb_congr h X

lemma App.congr {K K' : Lab m → ℂ} (h : App S₀ K) (he : K =ᵐ[nu2 Cl m] K') : App S₀ K' :=
  fun e h0 => by
    obtain ⟨R, hR⟩ := h e h0
    exact ⟨R, fun X hX => by rw [← Sys.Phi_congr he]; exact hR X hX⟩

/-- **The functional of an approximable kernel is dominated by its partition function.** -/
theorem App.dom (hs : S₀.Nil) {K : Lab m → ℂ} (hK : Integrable K (nu2 Cl m)) (h : App S₀ K) :
    ∃ Z : ℝ, 0 < Z ∧ S₀.Phi K [] = Z ∧ ∀ X, Adx S₀ X → ‖S₀.Phi K X‖ ≤ Z := by
  have hb := S₀.base hs
  -- approximants with error `e`
  have key : ∀ e > 0, ∃ z : ℝ, 0 < z ∧ ‖(z : ℂ) - S₀.Phi K []‖ ≤ e ∧
      ∀ X, Adx S₀ X → ‖S₀.Phi K X‖ ≤ z + e := by
    intro e he
    obtain ⟨R, hR⟩ := h e he
    refine ⟨R.S.Z / R.z, R.L_nil_pos, by rw [← R.L_nil]; exact hR [] (adx_nil S₀), fun X hX => ?_⟩
    have h1 := hR X hX
    have h2 := R.norm_L_le hX.norm
    have h3 := norm_sub_norm_le (S₀.Phi K X) (R.L X)
    rw [norm_sub_rev] at h3
    linarith
  have him : (S₀.Phi K []).im = 0 := by
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun e he => ?_) (abs_nonneg _))
    obtain ⟨z, -, hz, -⟩ := key e he
    have := (Complex.abs_im_le_norm _).trans hz
    simpa using this
  have hbound : ∀ X, Adx S₀ X → ‖S₀.Phi K X‖ ≤ (S₀.Phi K []).re := by
    intro X hX
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨z, -, hz, hz2⟩ := key (e / 2) (half_pos he)
    have h1 := (Complex.abs_re_le_norm _).trans hz
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
    have h2 := hz2 X hX
    linarith
  have hre : S₀.Phi K [] = ((S₀.Phi K []).re : ℂ) := Complex.ext rfl (by simp [him])
  refine ⟨_, lt_of_le_of_ne ((norm_nonneg _).trans (hbound [] (adx_nil S₀))) fun h0 => ?_, hre,
    hbound⟩
  -- a vanishing partition function would vanish at every kernel, but at `0` it is that of `S₀`
  have h1 := norm_phyb_add_sub_le hb (X := []) (by simp) hK hK.neg (B' := 0) fun a => by
    filter_upwards [(adx_nil S₀).labels a] with u hu
    exact (hbound _ hu).trans h0.symm.le
  rw [zero_mul, add_neg_cancel, phyb_zero] at h1
  have h2 : phyb S₀.cor (nu2 Cl m) S₀.blk K [] = 0 := by
    change S₀.Phi K [] = 0
    rw [hre, ← h0, Complex.ofReal_zero]
  rw [h2, sub_zero, Sys.cor, List.append_nil, S₀.ctr_E, Complex.norm_real,
    Real.norm_of_nonneg S₀.Z_pos.le] at h1
  exact absurd h1 (not_le.mpr S₀.Z_pos)

end

end ImpurityComplexity.Hyb
