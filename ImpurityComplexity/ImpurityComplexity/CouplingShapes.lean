import ImpurityComplexity.AnalyticCost

/-!
# Finitely many coupling shapes

Proposition 3(b), `d_α` coupled to `Σ_r λ_{αr} B_{αr}`, for amplitudes `λ_{αr}(s) = ν_α(s) μ_{αr}`.
`HS_eq`: the shape Hamiltonian is that of the model with couplings `Σ_r λ_{αr} V_{αr}`. `mix` lets
`d_α` couple to the `m R` channels `(α, r)`; `shape_kernels` bounds their kernels by `R² (ε + ε')`
for any two amplitudes. `shapes_full`, `shapes_full_analytic`: Theorem 1 with these channels;
`shapes_dens`, `shapes_cost`, `shapes_cost_analytic`: with the density `Λ_μ Γ Λ_μ†` of `m` channels.
-/

namespace ImpurityComplexity.Shapes

set_option linter.unusedSectionVars false

open Matrix DiscreteModel Exchange Folds Sectorial MeasureTheory ComplexConjugate Arith
open AnalyticSectorial (IsAnalyticSectorial)
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192

universe u

variable {m R L P : ℕ}

/-- A discrete bath with `R` coupling shapes for each spin-orbital: `B_{αr} = Σ_p V_{αrp} c_p`. -/
structure ShapeModel (m R L : ℕ) where
  Himp : IOp m
  ε : Fin L → ℝ
  V : Fin m → Fin R → Fin L → ℂ

namespace ShapeModel

variable (S : ShapeModel m R L)

/-- The model in which `d_α` couples to `Σ_r μ_{αr} B_{αr}`. -/
def comb (μ : Fin m → Fin R → ℂ) : DiscreteModel m L :=
  ⟨S.Himp, S.ε, fun α p => ∑ r, μ α r * S.V α r p⟩

/-- `B_{αr} = Σ_p V_{αrp} c_p`. -/
noncomputable def B (α : Fin m) (r : Fin R) : Matrix (Occ m L) (Occ m L) ℂ :=
  ∑ p, S.V α r p • (S.comb 0).c p

/-- **The Hamiltonian with shape amplitudes** `λ_{αr}`:
    `h + Σ_{αr} (λ_{αr} d_α† B_{αr} + conj λ_{αr} B_{αr}† d_α) + H_bath`. -/
noncomputable def HS (h : IOp m) (lam : Fin m → Fin R → ℂ) : Matrix (Occ m L) (Occ m L) ℂ :=
  imp h + ∑ α, ∑ r, (lam α r • ((d α)ᴴ * S.B α r) + conj (lam α r) • ((S.B α r)ᴴ * d α)) +
    (S.comb 0).Hbath

lemma B_comb (μ : Fin m → Fin R → ℂ) (α : Fin m) : (S.comb μ).B α = ∑ r, μ α r • S.B α r := by
  rw [DiscreteModel.B]
  simp only [B, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (∑ r, μ α r * S.V α r p) • (S.comb μ).c p = _
  rw [Finset.sum_smul]; rfl

/-- **Separable amplitudes** `λ_{αr} = ν_α μ_{αr}`: the shape Hamiltonian is the Hamiltonian of
    the model with couplings `Σ_r μ_{αr} B_{αr}` and drive `ν`. -/
theorem HS_sep (h : IOp m) (ν : Fin m → ℂ) (μ : Fin m → Fin R → ℂ) :
    S.HS h (fun α r => ν α * μ α r) = HW (S.comb μ) h ν := by
  have e : (S.comb 0).Hbath = (S.comb μ).Hbath := rfl
  rw [HS, HW, HD, e]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [B_comb, conjTranspose_sum, Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, map_mul]
  rfl

/-- **The shape Hamiltonian** with amplitudes `λ` is the Hamiltonian of the model with couplings
    `Σ_r λ_{αr} B_{αr}`. For amplitudes that change in time this model changes with them. -/
theorem HS_eq (h : IOp m) (lam : Fin m → Fin R → ℂ) :
    S.HS h lam = HW (S.comb lam) h fun _ => 1 := by
  rw [← HS_sep]; simp

/-- The joint bath of the `m R` operators `B_{αr}`, as a model with `m R` channels; only its bath
    enters. -/
def flat : DiscreteModel (m * R) L :=
  ⟨0, S.ε, fun i p => S.V (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 p⟩

end ShapeModel

/-! ## Amplitudes -/

/-- The channel `(α, r)`. -/
def ix (α : Fin m) (r : Fin R) : Fin (m * R) := finProdFinEquiv (α, r)

lemma sum_ix {M : Type*} [AddCommMonoid M] (f : Fin (m * R) → M) :
    ∑ i, f i = ∑ α, ∑ r, f (ix α r) := by
  rw [← finProdFinEquiv.sum_comp]; exact Fintype.sum_prod_type _

/-- `Λ_{α,(α'r)} = δ_{αα'} μ_{αr}`. -/
def amp (μ : Fin m → Fin R → ℂ) : Matrix (Fin m) (Fin (m * R)) ℂ :=
  Matrix.of fun α i => if (finProdFinEquiv.symm i).1 = α then μ α (finProdFinEquiv.symm i).2 else 0

lemma amp_ix (μ : Fin m → Fin R → ℂ) (α α' : Fin m) (r : Fin R) :
    amp μ α (ix α' r) = if α' = α then μ α r else 0 := by
  simp only [amp, ix, of_apply, Equiv.symm_apply_apply]

lemma amp_mul_apply {n : Type*} [Fintype n] (μ : Fin m → Fin R → ℂ)
    (X : Matrix (Fin (m * R)) n ℂ) (α : Fin m) (j : n) :
    (amp μ * X) α j = ∑ r, μ α r * X (ix α r) j := by
  rw [Matrix.mul_apply, sum_ix,
    Finset.sum_eq_single α (fun α' _ h => by simp [amp_ix, h]) (by simp)]
  simp [amp_ix]

lemma mul_ampH_apply {n : Type*} [Fintype n] (μ : Fin m → Fin R → ℂ)
    (Y : Matrix n (Fin (m * R)) ℂ) (i : n) (α : Fin m) :
    (Y * (amp μ)ᴴ) i α = ∑ r, Y i (ix α r) * conj (μ α r) := by
  rw [Matrix.mul_apply, sum_ix,
    Finset.sum_eq_single α (fun α' _ h => by simp [amp_ix, h]) (by simp)]
  simp [amp_ix]

/-- Entries of `Λ_μ X Λ_{μ'}†`. -/
lemma sand_apply (μ μ' : Fin m → Fin R → ℂ) (X : Matrix (Fin (m * R)) (Fin (m * R)) ℂ)
    (α α' : Fin m) : (amp μ * X * (amp μ')ᴴ) α α' =
      ∑ r, ∑ r', μ α r * X (ix α r) (ix α' r') * conj (μ' α' r') := by
  rw [mul_ampH_apply]
  simp_rw [amp_mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma norm_sand_le {μ μ' : Fin m → Fin R → ℂ} (hμ : ∀ α r, ‖μ α r‖ ≤ 1)
    (hμ' : ∀ α r, ‖μ' α r‖ ≤ 1) {X : Matrix (Fin (m * R)) (Fin (m * R)) ℂ} {η : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ η) (α α' : Fin m) : ‖(amp μ * X * (amp μ')ᴴ) α α'‖ ≤ R ^ 2 * η := by
  rw [sand_apply]
  have h : ∀ r r', ‖μ α r * X (ix α r) (ix α' r') * conj (μ' α' r')‖ ≤ η := fun r r' => by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := hX (ix α r) (ix α' r')
    have h0 : 0 ≤ η := (norm_nonneg _).trans this
    calc _ ≤ 1 * η * 1 := by gcongr <;> simp [hμ, hμ']
      _ = η := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun r' _ => h r r')).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; rfl

/-! ## Families seen through amplitudes -/

/-- The kernels of a family as a matrix. -/
noncomputable def kmat {I : Type*} [Fintype I] {n : ℕ} (G : Fam I n) (β s u : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => G.K β i j s u

/-- The family `G` of `m R` channels seen by the spin-orbitals: `d_α` emits into channel `(α, r)`
    with amplitude `μ_{αr}` and absorbs from it with amplitude `conj μ'_{αr}`. -/
def mix {I : Type*} (G : Fam I (m * R)) (μ μ' : Fin m → Fin R → ℂ) : Fam I m :=
  ⟨G.w, fun α i => ∑ r, μ α r * G.a (ix α r) i, fun α i => ∑ r, conj (μ' α r) * G.b (ix α r) i⟩

/-- **Kernels through amplitudes**: `K_mix = Λ_μ K Λ_{μ'}†`. -/
theorem mix_K {I : Type*} [Fintype I] (G : Fam I (m * R)) (μ μ' : Fin m → Fin R → ℂ) (β s u : ℝ)
    (α α' : Fin m) : (mix G μ μ').K β α α' s u = (amp μ * kmat G β s u * (amp μ')ᴴ) α α' := by
  rw [sand_apply]
  simp only [Fam.K, mix, kmat, of_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

/-- The bath of the model with couplings `Σ_r μ_{αr} B_{αr}` is the joint bath through `μ`. -/
theorem physFam_comb (S : ShapeModel m R L) (μ : Fin m → Fin R → ℂ) :
    physFam (S.comb μ) = mix (physFam S.flat) μ μ := by
  simp only [physFam, mix, ShapeModel.comb, ShapeModel.flat, ix, Equiv.symm_apply_apply, map_sum,
    map_mul]

/-- **Close families stay close through amplitudes**, up to `R²`. -/
theorem mix_close {I I' : Type*} [Fintype I] [Fintype I'] {G : Fam I (m * R)}
    {G' : Fam I' (m * R)} {β T η : ℝ} (h : Fam.Close G G' β T η) {μ μ' : Fin m → Fin R → ℂ}
    (hμ : ∀ α r, ‖μ α r‖ ≤ 1) (hμ' : ∀ α r, ‖μ' α r‖ ≤ 1) :
    Fam.Close (mix G μ μ') (mix G' μ μ') β T (R ^ 2 * η) := by
  intro α α' s u hs hsT hu huβ
  rw [mix_K, mix_K, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact norm_sand_le hμ hμ' (fun i j => by simpa [kmat] using h i j s u hs hsT hu huβ) α α'

/-! ## Continuous baths -/

/-- The density of the channels `Σ_r μ_{αr} B_{αr}`: `Λ_μ Γ Λ_μ†`. -/
noncomputable def dens (Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ) (μ : Fin m → Fin R → ℂ)
    (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  amp μ * Γ z * (amp μ)ᴴ

/-- The sandwich `X ↦ Λ_μ X Λ_{μ'}†`. -/
noncomputable def sandL (μ μ' : Fin m → Fin R → ℂ) :
    Matrix (Fin (m * R)) (Fin (m * R)) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => amp μ * X * (amp μ')ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

lemma sandL_apply (μ μ' : Fin m → Fin R → ℂ) (X : Matrix (Fin (m * R)) (Fin (m * R)) ℂ) :
    sandL μ μ' X = amp μ * X * (amp μ')ᴴ := rfl

/-- The kernels of `Λ_μ Γ Λ_μ†` are `Λ_μ K Λ_μ†`. -/
theorem dens_KΓ {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ} (hi : Integrable fun x : ℝ => Γ x)
    (μ : Fin m → Fin R → ℂ) {β u : ℝ} (hu : 0 ≤ u) (huβ : u ≤ β) (s : ℝ) :
    KΓ (dens Γ μ) β s u = amp μ * KΓ Γ β s u * (amp μ)ᴴ := by
  have hint := integrable_FF (g := fun x : ℝ => Γ x) hi hu huβ (s := s)
  have e : ∀ x : ℝ, FF β s u x • dens Γ μ x = sandL μ μ (FF β s u x • Γ x) := fun x => by
    rw [sandL_apply, dens, Matrix.mul_smul, Matrix.smul_mul]
  show ∫ x : ℝ, FF β s u x • dens Γ μ x = amp μ * (∫ x : ℝ, FF β s u x • Γ x) * (amp μ)ᴴ
  rw [funext e, (sandL μ μ).integral_comp_comm hint, sandL_apply]

/-- **A shape bath close to `Γ` gives a bath close to `Λ_μ Γ Λ_μ†`.** -/
theorem approx_comb (S : ShapeModel m R L) {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ}
    (hi : Integrable fun x : ℝ => Γ x) {μ : Fin m → Fin R → ℂ} (hμ : ∀ α r, ‖μ α r‖ ≤ 1)
    {β T ε : ℝ} (h : Approximates S.flat Γ β T ε) :
    Approximates (S.comb μ) (dens Γ μ) β T (R ^ 2 * ε) := by
  intro α α' s u hs hsT hu huβ
  rw [physFam_comb, mix_K, dens_KΓ hi μ hu huβ, ← Matrix.sub_apply, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  exact norm_sand_le hμ hμ (fun i j => by simpa [kmat] using h i j s u hs hsT hu huβ) α α'

/-- Shape baths approximate every positive integrable joint density. -/
theorem exists_shape {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ}
    (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef) {β T ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (S : ShapeModel m R L), Approximates S.flat Γ β T ε := by
  obtain ⟨L, D, hD⟩ := exists_discrete hi hp (β := β) (T := T) hε
  refine ⟨L, ⟨0, D.ε, fun α r p => D.V (ix α r) p⟩, ?_⟩
  have e : physFam (ShapeModel.flat ⟨0, D.ε, fun α r p => D.V (ix α r) p⟩) = physFam D := by
    simp only [physFam, ShapeModel.flat, ix, Prod.mk.eta, Equiv.apply_symm_apply]
  intro i j s u h1 h2 h3 h4
  rw [e]; exact hD i j s u h1 h2 h3 h4

/-- **The legs of the model with couplings `Σ_r μ_{αr} B_{αr}`** evolve with the shape Hamiltonian
    for the amplitudes `λ_{αr}(s) = ν_α(s) μ_{αr}`, `ν` the couplings of the leg. -/
theorem legH_comb (S : ShapeModel m R L) (μ : Fin m → Fin R → ℂ) (g : Leg m) (s : ℝ) :
    legH (S.comb μ) g s = S.HS (g.h s) fun α r => g.lam s α * μ α r :=
  (S.HS_sep _ _ _).symm

/-- `c` is the correlator of the continuous shape bath with joint density `Γ` for the legs `l` and
    the amplitudes `λ_{αr}(s) = ν_α(s) μ_{αr}`, `ν` the couplings of the legs: the limit over
    discrete shape baths that approximate `Γ` of the correlators given by Schrödinger's equation,
    in the thermal state of `S.HS h₀ μ`. -/
def IsShapeCorr (Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ) (μ : Fin m → Fin R → ℂ)
    (β T : ℝ) (h₀ : IOp m) (l : List (FLeg m P)) (c : ℂ) : Prop :=
  ∀ κ > 0, ∃ ε > 0, ∀ (L : ℕ) (S : ShapeModel m R L), Approximates S.flat Γ β T ε →
    ∀ U, Props (S.comb μ) l U → ‖corrD (S.comb μ) β h₀ l U - c‖ ≤ κ

variable {Γ : ℂ → Matrix (Fin (m * R)) (Fin (m * R)) ℂ} {μ : Fin m → Fin R → ℂ} {β T : ℝ}
  {h₀ : IOp m} {l : List (FLeg m P)}

/-- The correlator of the bath `Λ_μ Γ Λ_μ†` is the shape correlator. -/
theorem shape_of_driven (hi : Integrable fun x : ℝ => Γ x) (hμ : ∀ α r, ‖μ α r‖ ≤ 1) {c : ℂ}
    (h : IsDrivenCorrF (dens Γ μ) β T h₀ l c) : IsShapeCorr Γ μ β T h₀ l c := by
  intro κ hκ
  obtain ⟨e, he, h⟩ := h κ hκ
  refine ⟨e / (R ^ 2 + 1), by positivity, fun L S hS U hU =>
    h L (S.comb μ) ((approx_comb S hi hμ hS).mono ?_) U hU⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The shape correlator is unique. -/
theorem IsShapeCorr.unique (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ) {c c' : ℂ}
    (h : IsShapeCorr Γ μ β T h₀ l c) (h' : IsShapeCorr Γ μ β T h₀ l c') : c = c' := by
  refine eq_of_forall_dist_le fun κ hκ => ?_
  obtain ⟨e, he, h⟩ := h (κ / 2) (by positivity)
  obtain ⟨e', he', h'⟩ := h' (κ / 2) (by positivity)
  obtain ⟨L, S, hS⟩ := exists_shape hi hp (β := β) (T := T) (lt_min he he')
  obtain ⟨U, hU⟩ := exists_props (S.comb μ) hℓ hl
  have a1 := h L S (hS.mono (min_le_left _ _)) U hU
  have a2 := h' L S (hS.mono (min_le_right _ _)) U hU
  rw [norm_sub_rev] at a1
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub c (corrD (S.comb μ) β h₀ l U) c']

/-! ## Sectorial densities -/

lemma norm_dens_le (μ : Fin m → Fin R → ℂ) (X : Matrix (Fin (m * R)) (Fin (m * R)) ℂ) :
    ‖amp μ * X * (amp μ)ᴴ‖ ≤ ‖amp μ‖ * ‖X‖ * ‖(amp μ)ᴴ‖ :=
  (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))

/-- `Λ_μ Γ Λ_μ†` is sectorial if `Γ` is. -/
theorem sectorial_dens {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (μ : Fin m → Fin R → ℂ) : IsSectorial (dens Γ μ) S σ (‖amp μ‖ * C * ‖(amp μ)ᴴ‖) r a where
  zero_mem := G.zero_mem
  σ_pos := G.σ_pos
  σ_le := G.σ_le
  r_pos := G.r_pos
  a_pos := G.a_pos
  diff := (sandL μ μ).differentiable.comp_differentiableOn G.diff
  near z hz hd := by
    refine (norm_dens_le μ (Γ z)).trans ?_
    calc _ ≤ ‖amp μ‖ * (C * dS S z.re ^ (r - 1)) * ‖(amp μ)ᴴ‖ := by gcongr; exact G.near z hz hd
      _ = _ := by ring
  far z hz hd := by
    refine (norm_dens_le μ (Γ z)).trans ?_
    calc _ ≤ ‖amp μ‖ * (C * dS S z.re ^ (-1 - a)) * ‖(amp μ)ᴴ‖ := by gcongr; exact G.far z hz hd
      _ = _ := by ring

/-- `Λ_μ Γ Λ_μ†` is analytic sectorial if `Γ` is. -/
theorem analytic_dens {S : Finset ℝ} {σ h₁ C c₁ : ℝ} (G : IsAnalyticSectorial Γ S σ h₁ C c₁)
    (μ : Fin m → Fin R → ℂ) :
    IsAnalyticSectorial (dens Γ μ) S σ h₁ (‖amp μ‖ * C * ‖(amp μ)ᴴ‖) c₁ where
  zero_mem := G.zero_mem
  σ_pos := G.σ_pos
  σ_le := G.σ_le
  h_pos := G.h_pos
  c_pos := G.c_pos
  diff := (sandL μ μ).differentiable.comp_differentiableOn G.diff
  bound z hz := by
    refine (norm_dens_le μ (Γ z)).trans ?_
    calc _ ≤ ‖amp μ‖ * (C * Real.exp (-(c₁ * dS S z.re))) * ‖(amp μ)ᴴ‖ := by
          gcongr; exact G.bound z hz
      _ = _ := by ring

lemma dens_psd (hp : ∀ x : ℝ, (Γ x).PosSemidef) (μ : Fin m → Fin R → ℂ) (x : ℝ) :
    (dens Γ μ x).PosSemidef :=
  (hp x).mul_mul_conjTranspose_same _

/-- **Dimension of the auxiliary model for `m R` channels on `m` spin-orbitals**:
    `4^(p m (R M + 1))` for `p = P + 1` folds and `M` nodes. -/
theorem card_shapes (m R P M : ℕ) :
    Fintype.card (AuxIxF m P (Lex (Fin M × Fin (m * R)))) = 4 ^ ((P + 1) * m * (R * M + 1)) := by
  have h1 : Fintype.card (Lex (Fin M × Fin (m * R))) = M * (m * R) := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h : Fintype.card (Lex (Fin (P + 1) × Lex (Lex (Fin M × Fin (m * R)) ⊕
      Lex (Fin M × Fin (m * R))))) = (P + 1) * (2 * (M * (m * R))) := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, h1,
      Fintype.card_fin]; ring
  rw [Fintype.card_prod, Fintype.card_finset, h, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_add, ← pow_mul, ← pow_add,
    show 4 = 2 ^ 2 from rfl, ← pow_mul]
  congr 1; ring

lemma card_shapes_le {K x : ℝ} {M : ℕ} (hR : 0 < R) (hx : 1 ≤ 6 * x) (hM : (M : ℝ) ≤ K * x) :
    (Fintype.card (AuxIxF m P (Lex (Fin M × Fin (m * R)))) : ℝ) ≤
      4 ^ ((K + 6) * ((P + 1) * (m * R)) * x) := by
  rw [card_shapes]
  push_cast
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm : (0 : ℝ) ≤ (P + 1) * m := by positivity
  calc ((P : ℝ) + 1) * m * (R * M + 1) ≤ (P + 1) * m * (R * M + R) := by gcongr
    _ = (P + 1) * (m * R) * (M + 1) := by ring
    _ ≤ (P + 1) * (m * R) * (K * x + 6 * x) := by gcongr
    _ = _ := by ring

/-! ## Proposition 3(b) -/

/-- **Kernels for amplitudes that change in time.** For a shape bath that approximates `Γ` up to
    `ε'` and a rule for `Γ` with error `ε`, the kernels `Λ_μ K Λ_{μ'}†` between a coupling with
    amplitudes `μ` and an earlier one with amplitudes `μ'` are reproduced by the rule through the
    same amplitudes up to `R² (ε + ε')`, uniformly in `μ` and `μ'`. -/
theorem shape_kernels (S : ShapeModel m R L) {q : List (ℂ × ℂ)} {ε ε' : ℝ} (hq : IsQuad Γ β T ε q)
    (hS : Approximates S.flat Γ β T ε') {μ μ' : Fin m → Fin R → ℂ} (hμ : ∀ α r, ‖μ α r‖ ≤ 1)
    (hμ' : ∀ α r, ‖μ' α r‖ ≤ 1) :
    Fam.Close (mix (physFam S.flat) μ μ') (mix (ruleFam Γ q) μ μ') β T (R ^ 2 * (ε + ε')) :=
  mix_close (hq.close hS) hμ hμ'

lemma integrable_dens (hi : Integrable fun x : ℝ => Γ x) (μ : Fin m → Fin R → ℂ) :
    Integrable fun x : ℝ => dens Γ μ x := by
  simpa only [sandL_apply, dens] using (sandL μ μ).integrable_comp hi

/-- **Error bound for a rule of the joint density.** If `q` reproduces the kernels of the joint
    density `Γ` of the `m R` operators `B_{αr}` up to `ε`, the auxiliary model in which `d_α`
    couples to the `m R` channels `(α, r)` with amplitudes `μ_{αr}` gives the shape correlator up
    to `4 R² ε W² + 4 (P + 1) ℓ (1 + b) T²/N`, `W = 4 m (P + 1)(T + β)`, where `b` depends only on
    `Γ` and `μ`. -/
theorem shape_quad (hi : Integrable fun x : ℝ => Γ x) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hμ : ∀ α r, ‖μ α r‖ ≤ 1) (hβ : 0 < β) (hT : 0 ≤ T) {ε : ℝ} {q : List (ℂ × ℂ)}
    (hq : IsQuad Γ β T ε q) (hε : 0 ≤ ε)
    (h1 : 4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) < 1) (H : pp m * h₀ = h₀ * pp m)
    (hh : h₀.IsHermitian) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hl : ∀ g ∈ l, g.toLeg.Good ℓ)
    (hlT : (l.map fun g => g.t).sum ≤ T) {c : ℂ} (hc : IsShapeCorr Γ μ β T h₀ l c) :
    auxValF (mix (ruleFam Γ q) μ μ) β h₀ ([] : List (FStep m P)) ≠ 0 ∧ ∀ N : ℕ, N ≠ 0 →
      ‖auxCorrF (mix (ruleFam Γ q) μ μ) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ (dens Γ μ)) * T ^ 2 / N) := by
  have hid := integrable_dens hi μ
  have key : ∀ N : ℕ, N ≠ 0 → ∀ κ > 0,
      auxValF (mix (ruleFam Γ q) μ μ) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
      ‖auxCorrF (mix (ruleFam Γ q) μ μ) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤
        4 * (R ^ 2 * ε * (4 * m * (P + 1) * (T + β)) ^ 2) +
          4 * (P + 1) * (ℓ * (1 + bΓ (dens Γ μ)) * T ^ 2 / N) + κ := by
    intro N hN κ hκ
    set W : ℝ := 4 * m * (P + 1) * (T + β)
    obtain ⟨r1, r2⟩ := refine_okF hN l hl
    obtain ⟨e, he, h⟩ := exists_err W (show 0 < min (κ / 2) (1 - 4 * (R ^ 2 * ε * W ^ 2)) from
      lt_min (by positivity) (by linarith))
    obtain ⟨e', he', h'⟩ := hc (κ / 2) (by positivity)
    have hR : (0 : ℝ) < R ^ 2 + 1 := by positivity
    set a := min (e / (R ^ 2 + 1)) (min e' (1 / (R ^ 2 + 1))) with ha
    have ha0 : 0 < a := lt_min (by positivity) (lt_min he' (by positivity))
    have hRa : ∀ y : ℝ, 0 ≤ y → a ≤ y / (R ^ 2 + 1) → (R : ℝ) ^ 2 * a ≤ y := fun y hy hay => by
      rw [le_div_iff₀ hR] at hay; nlinarith
    have ha1 : (R : ℝ) ^ 2 * a ≤ e := hRa e he.le (min_le_left _ _)
    have ha2 : (R : ℝ) ^ 2 * a ≤ 1 :=
      hRa 1 zero_le_one ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨L, S, hS⟩ := exists_shape hi hp (β := β) (T := T) ha0
    obtain ⟨U, hU⟩ := exists_props (S.comb μ) hℓ hl
    have hcl : Fam.Close (physFam (S.comb μ)) (mix (ruleFam Γ q) μ μ) β T (R ^ 2 * (ε + a)) := by
      rw [physFam_comb]; exact shape_kernels S hq hS hμ hμ
    have b1 := h.trans (min_le_left _ _)
    have b2 := h.trans (min_le_right _ _)
    have hW : 0 ≤ W ^ 2 := sq_nonneg _
    have c1 : R ^ 2 * (ε + a) * W ^ 2 ≤ R ^ 2 * ε * W ^ 2 + e * W ^ 2 := by nlinarith
    obtain ⟨a1, a2⟩ := folds (mix (ruleFam Γ q) μ μ) (S.comb μ) H hh hβ (l.flatMap (FLeg.refine N))
      r1 (r2.trans_le hlT) (by positivity) hcl (by linarith)
    have a3 := h' L S (hS.mono ((min_le_right _ _).trans (min_le_left _ _))) U hU
    have a4 := corrD_sub_le (S.comb μ) hβ.le hℓ
      (v_le_bΓ hid hβ.le hT (approx_comb S hi hμ hS) ha2) hN hh hl hlT hU
    rw [norm_sub_rev] at a4
    refine ⟨a1, ?_⟩
    have t1 := norm_sub_le_norm_sub_add_norm_sub
      (auxCorrF (mix (ruleFam Γ q) μ μ) β h₀ (l.flatMap (FLeg.refine N)))
      (corrF (S.comb μ) β h₀ (l.flatMap (FLeg.refine N))) c
    have t2 := norm_sub_le_norm_sub_add_norm_sub (corrF (S.comb μ) β h₀ (l.flatMap (FLeg.refine N)))
      (corrD (S.comb μ) β h₀ l U) c
    linarith
  exact ⟨(key 1 one_ne_zero 1 one_pos).1, fun N hN =>
    le_of_forall_pos_le_add fun κ hκ => (key N hN κ hκ).2⟩

/-- **Proposition 3(b), sectorial joint density, amplitudes `ν_α(s) μ_{αr}`.** Let the joint
    density `Γ` of the `m R` operators `B_{αr}` be sectorial and positive on the real axis,
    `|μ_{αr}| ≤ 1`, `W = 4m(P + 1)(T + β) ≥ 1` and `W_R = R W`. The shape correlator exists, and
    at most `K log²(W_R/δ)` nodes of a rule for `Γ` and `N ≥ K (P + 1) ℓ T²/δ` constant steps for
    each leg give it up to `δ` in the auxiliary model in which `d_α` couples to the `m R`
    channels `(α, r)` with amplitudes `μ_{αr}`, of dimension at most
    `4^(K (P + 1) m R log²(W_R/δ))`. `K` depends only on `Γ` and `μ`. -/
theorem shapes_full (hR : 0 < R) {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hμ : ∀ α r, ‖μ α r‖ ≤ 1) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2 ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin (m * R)))) : ℝ) ≤
          4 ^ (K * ((P + 1) * (m * R)) * Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ^ 2) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsShapeCorr Γ μ β T h₀ l c ∧
            auxValF (mix (ruleFam Γ q) μ μ) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (mix (ruleFam Γ q) μ μ) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := sectorial_rules G
  have hi := sectorial_int G
  have hid := integrable_dens hi μ
  have hb := bΓ_nonneg (dens Γ μ)
  refine ⟨K + 6 + 8 * (1 + bΓ (dens Γ μ)), by positivity, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hWW : 4 * ((m : ℝ) * R) * (P + 1) * (T + β) = R * W := by rw [hWdef]; ring
  have hW' : 1 ≤ 4 * ((m : ℝ) * R) * (P + 1) * (T + β) := by rw [hWW]; nlinarith
  obtain ⟨q, h1, h2, h3⟩ := hr _ δ hW' hδ hδ2
  have hx := log_ge hW' hδ hδ2
  refine ⟨q, h2, h1.trans (by gcongr; linarith), (card_shapes_le hR (by nlinarith) h1).trans ?_,
    fun h₀ l ℓ H hh hℓ hl hlT => ?_⟩
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : K + 6 ≤ K + 6 + 8 * (1 + bΓ (dens Γ μ)) := by linarith
    gcongr
  obtain ⟨c, hc⟩ := exists_corrD hid (dens_psd hp μ) hβ hT H hh hℓ hl hlT
  have hc' := shape_of_driven hi hμ hc
  have hW0 : 0 < W := by linarith
  have e1 : 4 * (R ^ 2 * (δ / (16 * (4 * ((m : ℝ) * R) * (P + 1) * (T + β)) ^ 2)) * W ^ 2) =
      δ / 4 := by
    rw [hWW]; field_simp; ring
  obtain ⟨a1, a2⟩ := shape_quad hi hp hμ hβ hT (h3 β T) (by positivity) (by rw [e1]; linarith)
    H hh hℓ hl hlT hc'
  refine ⟨c, hc', a1, fun N hN hNK => (a2 N hN).trans ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have h4 : 4 * (P + 1) * (ℓ * (1 + bΓ (dens Γ μ)) * T ^ 2 / N) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have h5 : 8 * (1 + bΓ (dens Γ μ)) * ((P + 1) * ℓ * T ^ 2) ≤
        (K + 6 + 8 * (1 + bΓ (dens Γ μ))) * ((P + 1) * ℓ * T ^ 2) := by gcongr; linarith
    linarith
  rw [e1]; linarith

/-- **Proposition 3(b), analytic sectorial joint density.** As `shapes_full`, with at most
    `K [log(2 + β) + log log(W_R/δ)] log(W_R/δ)` nodes and an auxiliary model of dimension at most
    `(W_R/δ)^(K (P + 1) m R [log(2 + β) + log log(W_R/δ)])`. -/
theorem shapes_full_analytic (hR : 0 < R) {S : Finset ℝ} {σ h₁ C c₁ : ℝ}
    (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hμ : ∀ α r, ‖μ α r‖ ≤ 1) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * (Real.log (2 + β) +
          Real.log (Real.log (4 * (m * R) * (P + 1) * (T + β) / δ))) *
            Real.log (4 * (m * R) * (P + 1) * (T + β) / δ) ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin (m * R)))) : ℝ) ≤
          (4 * (m * R) * (P + 1) * (T + β) / δ) ^ (K * ((P + 1) * (m * R)) *
            (Real.log (2 + β) + Real.log (Real.log (4 * (m * R) * (P + 1) * (T + β) / δ)))) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsShapeCorr Γ μ β T h₀ l c ∧
            auxValF (mix (ruleFam Γ q) μ μ) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (mix (ruleFam Γ q) μ μ) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, hr⟩ := analytic_rules G
  have hi := analytic_int G
  have hid := integrable_dens hi μ
  have hb := bΓ_nonneg (dens Γ μ)
  refine ⟨2 * (K + 6) + 8 * (1 + bΓ (dens Γ μ)), by positivity,
    fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set W : ℝ := 4 * m * (P + 1) * (T + β) with hWdef
  have hWW : 4 * ((m : ℝ) * R) * (P + 1) * (T + β) = R * W := by rw [hWdef]; ring
  have hW' : 1 ≤ 4 * ((m : ℝ) * R) * (P + 1) * (T + β) := by rw [hWW]; nlinarith
  obtain ⟨q, h1, h2, h3⟩ := hr β _ δ hβ hW' hδ hδ2
  have hx := log_ge hW' hδ hδ2
  have hX := loglog_ge hW' hδ hδ2 hβ
  set Y := 4 * ((m : ℝ) * R) * (P + 1) * (T + β) / δ with hY
  have hy : 1 ≤ Y := by rw [hY, le_div_iff₀ hδ]; linarith
  set X := Real.log (2 + β) + Real.log (Real.log Y) with hXdef
  refine ⟨q, h2, h1.trans (by gcongr; linarith), ?_, fun h₀ l ℓ H hh hℓ hl hlT => ?_⟩
  · rw [mul_assoc] at h1
    refine (card_shapes_le hR (by nlinarith) h1).trans ?_
    rw [← mul_assoc]
    refine (four_rpow_le (by positivity) hy).trans (Real.rpow_le_rpow_of_exponent_le hy ?_)
    calc 2 * ((K + 6) * ((P + 1) * (m * R)) * X) = 2 * (K + 6) * ((P + 1) * (m * R)) * X := by
          ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨c, hc⟩ := exists_corrD hid (dens_psd hp μ) hβ hT H hh hℓ hl hlT
  have hc' := shape_of_driven hi hμ hc
  have hW0 : 0 < W := by linarith
  have e1 : 4 * (R ^ 2 * (δ / (16 * (4 * ((m : ℝ) * R) * (P + 1) * (T + β)) ^ 2)) * W ^ 2) =
      δ / 4 := by
    rw [hWW]; field_simp; ring
  obtain ⟨a1, a2⟩ := shape_quad hi hp hμ hβ hT (h3 T) (by positivity) (by rw [e1]; linarith)
    H hh hℓ hl hlT hc'
  refine ⟨c, hc', a1, fun N hN hNK => (a2 N hN).trans ?_⟩
  have hN0 : (0 : ℝ) < N := by positivity
  have h4 : 4 * (P + 1) * (ℓ * (1 + bΓ (dens Γ μ)) * T ^ 2 / N) ≤ δ / 2 := by
    rw [div_le_iff₀ hδ] at hNK
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have h5 : 8 * (1 + bΓ (dens Γ μ)) * ((P + 1) * ℓ * T ^ 2) ≤
        (2 * (K + 6) + 8 * (1 + bΓ (dens Γ μ))) * ((P + 1) * ℓ * T ^ 2) := by gcongr; linarith
    linarith
  rw [e1]; linarith

/-- **Amplitudes constant in time, through the density `Λ_μ Γ Λ_μ†`.** The channels
    `Σ_r μ_{αr} B_{αr}` have the sectorial density `Λ_μ Γ Λ_μ†`, so Theorem 1 holds with `m`
    channels: the dimension `4^(K (P + 1) m log²(W/δ))` contains no `R` in the exponent. -/
theorem shapes_dens {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hμ : ∀ α r, ‖μ α r‖ ≤ 1) : ∃ K : ℝ, 0 < K ∧
    ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 → 1 ≤ 4 * m * (P + 1) * (T + β) →
      ∃ q : List (ℂ × ℂ), (∀ p ∈ q, p.1.im < 0) ∧
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        (Fintype.card (AuxIxF m P (Lex (Fin q.length × Fin m))) : ℝ) ≤
          4 ^ (K * ((P + 1) * m) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) ∧
        ∀ (h₀ : IOp m) (l : List (FLeg m P)) (ℓ : ℝ), pp m * h₀ = h₀ * pp m → h₀.IsHermitian →
          0 ≤ ℓ → (∀ g ∈ l, g.toLeg.Good ℓ) → (l.map fun g => g.t).sum ≤ T →
          ∃ c, IsShapeCorr Γ μ β T h₀ l c ∧
            auxValF (ruleFam (dens Γ μ) q) β h₀ ([] : List (FStep m P)) ≠ 0 ∧
            ∀ N : ℕ, N ≠ 0 → K * (P + 1) * ℓ * T ^ 2 / δ ≤ N →
              ‖auxCorrF (ruleFam (dens Γ μ) q) β h₀ (l.flatMap (FLeg.refine N)) - c‖ ≤ δ := by
  obtain ⟨K, hK, h⟩ := theorem_one_full (sectorial_dens G μ) (dens_psd hp μ)
  refine ⟨K, hK, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, a1, a2, a3, a4⟩ := h P β T δ hβ hT hδ hδ2 hW
  refine ⟨q, a1, a2, a3, fun h₀ l ℓ H hh hℓ hl hlT => ?_⟩
  obtain ⟨c, hc, b1, b2⟩ := a4 h₀ l ℓ H hh hℓ hl hlT
  exact ⟨c, shape_of_driven (sectorial_int G) hμ hc, b1, b2⟩

/-- **Cost, amplitudes constant in time, sectorial joint density.** `theorem_one_cost_smooth_exp`
    for the density `Λ_μ Γ Λ_μ†`: one program computes the shape correlators of driven legs up to
    `3δ` in at most `exp(K (P + 1) log²(W/δ)) ((n + 1)(1 + B)(1 + ℓ))^K` operations,
    `W = 4m(P + 1)(T + β)`. -/
theorem shapes_cost {S : Finset ℝ} {σ C r a : ℝ} (G : IsSectorial Γ S σ C r a)
    (hp : ∀ x : ℝ, (Γ x).PosSemidef) (hμ : ∀ α r, ‖μ α r‖ ≤ 1) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤ K * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2 ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs (dens Γ μ) q β h₀ l
              (⌈4 * (1 + bΓ (dens Γ μ)) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ Real.exp (K * (P + 1) * Real.log (4 * m * (P + 1) * (T + β) / δ) ^ 2) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsShapeCorr Γ μ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K, h⟩ := theorem_one_cost_smooth_exp.{u} (sectorial_dens G μ) (dens_psd hp μ)
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, a1, a2⟩ := h P β T δ hβ hT hδ hδ2 hW
  refine ⟨q, a1, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨z, k, b1, b2, b3⟩ := a2 Ω B ℓ h₀ l hB hℓ H
  refine ⟨z, k, b1, b2, fun ω => ?_⟩
  obtain ⟨c, hc, hz⟩ := b3 ω
  exact ⟨c, shape_of_driven (sectorial_int G) hμ hc, hz⟩

/-- **Cost, amplitudes constant in time, analytic sectorial joint density.**
    `theorem_one_cost_analytic_smooth_exp` for the density `Λ_μ Γ Λ_μ†`. -/
theorem shapes_cost_analytic {S : Finset ℝ} {σ h₁ C c₁ : ℝ}
    (G : IsAnalyticSectorial Γ S σ h₁ C c₁) (hp : ∀ x : ℝ, (Γ x).PosSemidef)
    (hμ : ∀ α r, ‖μ α r‖ ≤ 1) :
    ∃ K : ℕ, ∀ (P : ℕ) (β T δ : ℝ), 0 < β → 0 ≤ T → 0 < δ → δ < 1 / 2 →
      1 ≤ 4 * m * (P + 1) * (T + β) → ∃ q : List (ℂ × ℂ),
        (q.length : ℝ) ≤
          K * (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ))) *
            Real.log (4 * m * (P + 1) * (T + β) / δ) ∧
        ∀ (Ω : Type u) (B ℓ : ℝ) (h₀ : Ω → IOp m) (l : List (Ω → FLeg m P)), 0 ≤ B → 0 ≤ ℓ →
          DriveAdmissible T B ℓ h₀ l → ∃ (z : Ω → ℂ) (k : ℕ),
            Computes (smoothInputs (dens Γ μ) q β h₀ l
              (⌈4 * (1 + bΓ (dens Γ μ)) * (P + 1) * ℓ * T ^ 2 / δ⌉₊ + 1)) {z} k ∧
            (k : ℝ) ≤ (4 * m * (P + 1) * (T + β) / δ) ^ ((K : ℝ) * (P + 1) *
                (Real.log (2 + β) + Real.log (Real.log (4 * m * (P + 1) * (T + β) / δ)))) *
              ((l.length + 1) * (1 + B) * (1 + ℓ)) ^ K ∧
            ∀ ω, ∃ c, IsShapeCorr Γ μ β T (h₀ ω) (l.map fun g => g ω) c ∧ ‖z ω - c‖ ≤ 3 * δ := by
  obtain ⟨K, h⟩ := theorem_one_cost_analytic_smooth_exp.{u} (analytic_dens G μ) (dens_psd hp μ)
  refine ⟨K, fun P β T δ hβ hT hδ hδ2 hW => ?_⟩
  obtain ⟨q, a1, a2⟩ := h P β T δ hβ hT hδ hδ2 hW
  refine ⟨q, a1, fun Ω B ℓ h₀ l hB hℓ H => ?_⟩
  obtain ⟨z, k, b1, b2, b3⟩ := a2 Ω B ℓ h₀ l hB hℓ H
  refine ⟨z, k, b1, b2, fun ω => ?_⟩
  obtain ⟨c, hc, hz⟩ := b3 ω
  exact ⟨c, shape_of_driven (analytic_int G) hμ hc, hz⟩

end ImpurityComplexity.Shapes
