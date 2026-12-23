import ImpurityComplexity.DMFTRuntimeBath
import ImpurityComplexity.DMFTRuntimeProgram

/-!
# The Green's function of the DMFT map at a discrete bath

For an impurity with a constant Hamiltonian the solver `G[Δ]` of the DMFT theorem is defined by the
hybridization functional. At the hybridization function of a discrete bath it is the contour Green's
function of the Hamiltonian of impurity and bath, with one bath of the same levels and amplitudes
for every spin-orbital (`eqG_discrete`). `Drive.static` is the drive of an impurity that is not
driven, and `eqG` the resulting solver.
-/

namespace ImpurityComplexity.Hyb

set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory Complex Filter Topology DiscreteModel Exchange
open scoped Matrix.Norms.L2Operator Kronecker

open private ctr_greenIns_div_eq from ImpurityComplexity.DMFTUnconditional

variable {m k : ℕ}

/-! ### One bath for each channel, as a model on Fock space -/

/-- The discrete model in which every channel couples to its own copy of a bath with levels `e_p`
    and amplitudes `v_p`. -/
def chD (h : IOp m) (e : Fin k → ℝ) (v : Fin k → ℂ) : DiscreteModel m (m * k) where
  Himp := h
  ε q := e (finProdFinEquiv.symm q).2
  V α q := if (finProdFinEquiv.symm q).1 = α then v (finProdFinEquiv.symm q).2 else 0

/-- The mode `p` of the bath of the channel `α`. -/
def chC (h : IOp m) (e : Fin k → ℝ) (v : Fin k → ℂ) (α : Fin m) (p : Fin k) :
    Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ := (chD h e v).c (finProdFinEquiv (α, p))

lemma jw_parity' (α : Fin m) : jw α * parity (Fin m) = -(parity (Fin m) * jw α) := jw_parity α

lemma chD_bath {h : IOp m} (hh : h.IsHermitian) (hp : parity (Fin m) * h = h * parity (Fin m))
    (e : Fin k → ℝ) (v : Fin k → ℂ) :
    ChanBath (imp h : Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ) DiscreteModel.d (chC h e v) := by
  have hB := bathOf (chD h e v)
  have two : ∀ (X : Matrix (Finset (Fin (m * k))) (Finset (Fin (m * k))) ℂ) (α : Fin m),
      (DiscreteModel.d α : Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ) * (parity (Fin m) ⊗ₖ X) =
        -((parity (Fin m) ⊗ₖ X) * DiscreteModel.d α) := by
    intro X α
    rw [DiscreteModel.d, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, jw_parity' α]
    ext i j; simp
  refine ⟨fun α p β q => ?_, fun α p β q => (bathOf (chD h e v)).cc _ _, fun α β p => two _ α,
    fun α β p => ?_, fun α p => ?_, ?_, fun α => ?_, fun α => ?_⟩
  · refine ((bathOf (chD h e v)).car _ _).trans ?_
    simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  · rw [chC, cH_eq]; exact two _ α
  · rw [chC, DiscreteModel.c, imp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hp]
  · rw [Matrix.IsHermitian, imp, conjTranspose_kronecker, hh.eq, conjTranspose_one]
  · exact (norm_imp_le _).trans (Exchange.norm_jw_le α)
  · rw [DiscreteModel.d, imp, ← mul_kronecker_mul, DiscreteModel.jw_sq, Matrix.one_mul,
      zero_kronecker]

lemma sum_ch {E : Type*} [AddCommMonoid E] (f : Fin (m * k) → E) :
    ∑ q, f q = ∑ α : Fin m, ∑ p : Fin k, f (finProdFinEquiv (α, p)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

lemma chD_Hbath (h : IOp m) (e : Fin k → ℝ) (v : Fin k → ℂ) : (chD h e v).Hbath =
    ∑ α : Fin m, ∑ p, (e p : ℂ) • ((chC h e v α p)ᴴ * chC h e v α p) := by
  rw [DiscreteModel.Hbath, sum_ch]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun p _ => ?_
  have : (chD h e v).ε (finProdFinEquiv (α, p)) = e p := by
    show e (finProdFinEquiv.symm (finProdFinEquiv (α, p))).2 = _
    rw [Equiv.symm_apply_apply]
  rw [this]; rfl

/-- All channels coupled: the Hamiltonian of impurity and bath. -/
lemma chH_all (h : IOp m) (e : Fin k → ℝ) (v : Fin k → ℂ) :
    chH (imp h) DiscreteModel.d (chC h e v) e v Finset.univ = HW (chD h e v) h fun _ => 1 := by
  have h1 : ∀ α : Fin m, (chD h e v).B α = ∑ p, v p • chC h e v α p := by
    intro α
    rw [DiscreteModel.B, sum_ch, Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun p _ => ?_
      have : (chD h e v).V α (finProdFinEquiv (α, p)) = v p := by
        show (if (finProdFinEquiv.symm (finProdFinEquiv (α, p))).1 = α then
          v (finProdFinEquiv.symm (finProdFinEquiv (α, p))).2 else 0) = _
        rw [Equiv.symm_apply_apply]; simp
      rw [this]; rfl
    · intro b _ hb
      refine Finset.sum_eq_zero fun p _ => ?_
      have : (chD h e v).V α (finProdFinEquiv (b, p)) = 0 := by
        show (if (finProdFinEquiv.symm (finProdFinEquiv (b, p))).1 = α then
          v (finProdFinEquiv.symm (finProdFinEquiv (b, p))).2 else 0) = _
        rw [Equiv.symm_apply_apply]; simp [hb]
      rw [this, zero_smul]
    · intro h0; exact absurd (Finset.mem_univ α) h0
  rw [chH, HW, HD, chD_Hbath, add_right_comm]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [h1, hybB, conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  · rw [one_smul]
    exact Finset.sum_congr rfl fun p _ => by rw [Matrix.mul_smul]
  · rw [map_one, one_smul]
    exact Finset.sum_congr rfl fun p _ => by
      rw [conjTranspose_smul, Matrix.smul_mul, Complex.star_def]

/-- No channel coupled: impurity and bath are independent. -/
lemma chH_none (h : IOp m) (e : Fin k → ℝ) (v : Fin k → ℂ) :
    ∃ Hb : Matrix (Finset (Fin (m * k))) (Finset (Fin (m * k))) ℂ, Hb.IsHermitian ∧
      chH (imp h) DiscreteModel.d (chC h e v) e v ∅ =
        h ⊗ₖ (1 : Matrix (Finset (Fin (m * k))) (Finset (Fin (m * k))) ℂ) +
          (1 : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ) ⊗ₖ Hb := by
  refine ⟨diagonal fun S => (eB (chD h e v) S : ℂ), ?_, ?_⟩
  · rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
  · rw [chH, Finset.sum_empty, add_zero, ← chD_Hbath, Hbath_diag]; rfl

/-! ### The static impurity -/

/-- The propagators `e^{-iHx}` of an impurity that is not driven. -/
def Drive.static {Cl : Closed} {k₀ : Kicks Cl} (S : Sys k₀ m) : Drive S where
  u x := heat S.H (I * x)
  u0 := by simp [heat_zero]
  unit x := by
    rw [heat_conj S.H_herm, ← heat_add]
    have : star (I * (x : ℂ)) + I * x = 0 := by
      rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [this, heat_zero]
  cont := (differentiable_heat S.H).continuous.comp
    (continuous_const.mul Complex.continuous_ofReal)
  par x := (commute_heat S.PH _)

lemma Drive.static_W {Cl : Closed} {k₀ : Kicks Cl} (S : Sys k₀ m) (x : ℝ) :
    (Drive.static S).W x = 1 := by
  rw [Drive.W, drvW]
  change heat S.H (I * x) * heat S.H (-(I * x)) = 1
  rw [← heat_add, add_neg_cancel, heat_zero]

/-- The functional without a drive. -/
lemma Drive.static_Phi {T β : ℝ} {hT : 0 < T} {hβ : 0 ≤ β} (S : Imp hT hβ m) (K : Lab m → ℂ)
    (X : List (Ins S.N)) : (Drive.static S).Phi K X =
      phyb (ctr (kel hT hβ).toContour S.H) (nu2 (kel hT hβ) m) S.blk K X := by
  have h : (Drive.static S).cor = ctr (kel hT hβ).toContour S.H := by
    funext L
    have hw : (Drive.static S).wd T β = fun _ => (1 : Matrix S.N S.N ℂ) := by
      funext t; exact Drive.static_W S _
    rw [Drive.cor, hw, tctr_one]
  rw [Drive.Phi, h]

section
variable {T β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (h : IOp m) (hh : h.IsHermitian)
  (hp : parity (Fin m) * h = h * parity (Fin m))

/-- **The impurity solver** `Δ ↦ G[Δ]` for the constant Hamiltonian `h` with `m` spin-orbitals and
    equal baths: the Green's function of the spin-orbital `α₀` on the contour. -/
def eqG (α₀ : Fin m) : L1C (kel hT hβ) → BM (CT (kel hT hβ)) :=
  ((Drive.static (fockSys (kel hT hβ) h hh hp : Imp hT hβ m)).drvFun
    (fockSys_nil (kel hT hβ) h hh hp) α₀).green

lemma lift_ins (e : Fin k → ℝ) (v : Fin k → ℂ) {X : List (Ins (Finset (Fin m)))}
    (hX : Adw (fockSys (kel hT hβ) h hh hp : Imp hT hβ m) X) (hev : Even (nodd X)) :
    ChanIns (kel hT hβ) (chC h e v) (liftIns (b := Finset (Fin (m * k))) X) := by
  have hmem : ∀ y ∈ liftIns (b := Finset (Fin (m * k))) X, ∃ x ∈ X,
      y = ⟨x.t, x.op ⊗ₖ (1 : Matrix (Finset (Fin (m * k))) (Finset (Fin (m * k))) ℂ), x.odd⟩ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, rfl⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, ?_, fun y hy β p => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem y hy
    exact (norm_imp_le (m := m) (L := m * k) x.op).trans (hX.norm x hx)
  · obtain ⟨x, hx, rfl⟩ := hmem y hy
    exact hX.mem x hx
  · rw [nodd, liftIns, List.countP_map]; exact hev
  · obtain ⟨x, hx, rfl⟩ := hmem y hy
    have hg : parity (Fin m) * x.op = (if x.odd then -1 else 1 : ℂ) • (x.op * parity (Fin m)) :=
      hX.graded x hx
    constructor
    · rw [chC, DiscreteModel.c, ← mul_kronecker_mul, ← mul_kronecker_mul, hg, Matrix.mul_one,
        Matrix.one_mul, smul_kronecker]
    · rw [chC, cH_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, hg, Matrix.mul_one,
        Matrix.one_mul, smul_kronecker]

lemma lift_blk {a : ℕ} (u : Fin a → Lab m) :
    bl (gblk (fun α => (DiscreteModel.d α : Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ)ᴴ)
      DiscreteModel.d) u =
      liftIns (b := Finset (Fin (m * k))) (bl (gblk (fun α : Fin m => (jw α)ᴴ) jw) u) := by
  rw [bl, bl, liftIns, List.map_flatMap]
  refine List.flatMap_congr fun y _ => ?_
  rw [gblk, gblk, List.map_cons, List.map_cons, List.map_nil]
  have : ∀ α, (DiscreteModel.d α : Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ)ᴴ =
      (jw α)ᴴ ⊗ₖ (1 : Matrix (Finset (Fin (m * k))) (Finset (Fin (m * k))) ℂ) := fun α => by
    rw [DiscreteModel.d, imp_conj]; rfl
  rw [this]; rfl

/-- Functionals of two systems that agree up to a factor. -/
lemma phyb_scale {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} {c : List (Ins n) → ℂ}
    {c' : List (Ins n') → ℂ} {b : Λ → List (Ins n)} {b' : Λ → List (Ins n')} (K : Λ → ℂ)
    {X : List (Ins n)} {X' : List (Ins n')} {z : ℂ}
    (hz : ∀ a : ℕ, ∀ᵐ u ∂pnu ν a, c (X ++ bl b u) = z * c' (X' ++ bl b' u)) :
    phyb c ν b K X = z * phyb c' ν b' K X' := by
  rw [phyb, phyb, ← tsum_mul_left]
  congr 1
  funext a
  rw [pterm, pterm, mul_left_comm z, ← integral_const_mul z]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hz a] with u hu
  rw [hu]; ring

/-- The functional at the kernel of a discrete bath is the trace of impurity and bath, relative to
    the partition function of the bath. -/
lemma static_exact (e : Fin k → ℝ) (v : Fin k → ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ X : List (Ins (Finset (Fin m))),
      Adw (fockSys (kel hT hβ) h hh hp : Imp hT hβ m) X → Even (nodd X) →
      ctr (kel hT hβ).toContour (HW (chD h e v) h fun _ => 1) (liftIns X) =
        z * (Drive.static (fockSys (kel hT hβ) h hh hp : Imp hT hβ m)).Phi
          (labK (bathK (kel hT hβ) e v)) X := by
  obtain ⟨Hb, hHb, e0⟩ := chH_none (m := m) h e v
  refine ⟨(heat Hb (β : ℂ)).trace, ?_, fun X hX hev => ?_⟩
  · have h1 := (partition_pos hHb hβ)
    intro h0
    have h2 := h1.1
    rw [h0, Complex.zero_re] at h2
    exact lt_irrefl _ h2
  let S : Imp hT hβ m := fockSys (kel hT hβ) h hh hp
  refine Eq.trans ?_ (congrArg ((heat Hb (β : ℂ)).trace * ·)
    (Drive.static_Phi S (labK (bathK (kel hT hβ) e v)) X).symm)
  rw [← chH_all, channels_integration (kel hT hβ) (chD_bath hh hp e v) e v Finset.univ _
    (lift_ins hT hβ h hh hp e v hX hev), chK_univ]
  refine phyb_scale _ fun a => ?_
  filter_upwards [ae_dis (Cl := kel hT hβ) hX.dis
    (fun α => ((fockSys (kel hT hβ) h hh hp : Imp hT hβ m).a α)ᴴ)
    (fockSys (kel hT hβ) h hh hp : Imp hT hβ m).a a] with u hu
  have h1 : liftIns (b := Finset (Fin (m * k))) X ++
      bl (gblk (fun α => (DiscreteModel.d α : Matrix (Occ m (m * k)) (Occ m (m * k)) ℂ)ᴴ)
        DiscreteModel.d) u = liftIns (b := Finset (Fin (m * k)))
          (X ++ bl (gblk (fun α : Fin m => (jw α)ᴴ) jw) u) := by
    rw [lift_blk u, liftIns, liftIns, liftIns, List.map_append]
  have h2 := ctr_kronecker (b := Finset (Fin (m * k))) (kel hT hβ).toContour h Hb
    (X ++ bl (gblk (fun α : Fin m => (jw α)ᴴ) jw) u) hu.1
  rw [h1, e0, h2]
  rfl

/-- **The solver at a discrete bath.** If `Δ` is the hybridization function of the discrete bath
    with levels `e_p` and amplitudes `v_p`, then `G[Δ]` is the contour Green's function of the
    Hamiltonian of impurity and bath, with a copy of the bath for every spin-orbital. -/
theorem eqG_discrete (α₀ : Fin m) (e : Fin k → ℝ) (v : Fin k → ℂ) {Δ : L1C (kel hT hβ)}
    (hΔ : ker (kel hT hβ) Δ =ᵐ[cm2 (kel hT hβ)] bathK (kel hT hβ) e v)
    (q : CT (kel hT hβ) × CT (kel hT hβ)) : (eqG hT hβ h hh hp α₀ Δ).1 q =
      contourGreen (HW (chD h e v) h fun _ => 1) β (DiscreteModel.d α₀) (kz T β) q.1.1 q.2.1 := by
  let S : Imp hT hβ m := fockSys (kel hT hβ) h hh hp
  let D := Drive.static S
  have h1 : (eqG hT hβ h hh hp α₀ Δ).1 q =
      D.Phi (labK (ker (kel hT hβ) Δ)) (Drive.gi S α₀ q) /
        D.Phi (labK (ker (kel hT hβ) Δ)) [] := rfl
  have h2 : ∀ X, D.Phi (labK (ker (kel hT hβ) Δ)) X = D.Phi (labK (bathK (kel hT hβ) e v)) X :=
    fun X => phyb_congr (labK_congr hΔ) X
  obtain ⟨z, hz, hex⟩ := static_exact hT hβ h hh hp e v
  have h3 := hex (Drive.gi S α₀ q) (Drive.gi_adw α₀ q) (by
    show Even (nodd (greenIns (jw α₀) q.1.1 q.2.1))
    unfold greenIns; split_ifs <;> simp [nodd])
  have h4 := hex [] ⟨fun _ hx => absurd hx List.not_mem_nil, fun _ hx => absurd hx
    List.not_mem_nil, fun _ hx => absurd hx List.not_mem_nil, List.Pairwise.nil⟩ (by simp [nodd])
  have h5 : liftIns (b := Finset (Fin (m * k))) (Drive.gi S α₀ q : List (Ins (Finset (Fin m)))) =
      greenIns (DiscreteModel.d α₀) q.1.1 q.2.1 := by
    have e1 : ∀ s s' : ℝ, liftIns (b := Finset (Fin (m * k))) (greenIns (jw α₀) s s') =
        greenIns (DiscreteModel.d α₀) s s' := by
      intro s s'
      unfold greenIns liftIns DiscreteModel.d
      split_ifs
      · simp [imp, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul]
      · simp [imp, conjTranspose_kronecker, conjTranspose_one]
    exact e1 _ _
  have h3' := (congrArg (ctr (kel hT hβ).toContour (HW (chD h e v) h fun _ => 1)) h5).symm.trans h3
  have h7 : liftIns (b := Finset (Fin (m * k))) ([] : List (Ins (Finset (Fin m)))) = [] := rfl
  rw [h7] at h4
  have h6 := ctr_greenIns_div_eq (kel hT hβ).toContour (H := HW (chD h e v) h fun _ => 1)
    (d := DiscreteModel.d α₀) (herm_HW _ hh _) q.1.1 q.2.1
  rw [h3', h4, mul_div_mul_left _ _ hz] at h6
  rw [h1, h2, h2]
  exact h6

end

end

end ImpurityComplexity.Hyb
